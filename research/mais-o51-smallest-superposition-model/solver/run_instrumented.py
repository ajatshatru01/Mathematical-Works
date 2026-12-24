"""Run an exact computation with independent resource sampling and durable logs.

Usage: python run_instrumented.py --log-dir NEW_DIRECTORY -- PROGRAM ARG ...
No timeout is imposed. Statistics are sampled by this supervisor even while
the worker is inside a long native call or holds Python's interpreter lock.
"""
import argparse
import ctypes
from ctypes import wintypes
import json
import os
from pathlib import Path
import subprocess
import time


def windows_stats(pid):
    kernel=ctypes.WinDLL('kernel32',use_last_error=True)
    psapi=ctypes.WinDLL('psapi',use_last_error=True)
    kernel.OpenProcess.argtypes=[wintypes.DWORD,wintypes.BOOL,wintypes.DWORD]
    kernel.OpenProcess.restype=wintypes.HANDLE
    kernel.CloseHandle.argtypes=[wintypes.HANDLE]
    kernel.GetProcessTimes.argtypes=[wintypes.HANDLE,*([ctypes.POINTER(wintypes.FILETIME)]*4)]
    class Memory(ctypes.Structure):
        _fields_=[('cb',wintypes.DWORD),('PageFaultCount',wintypes.DWORD),
                  *[(name,ctypes.c_size_t) for name in ('PeakWorkingSetSize','WorkingSetSize',
                    'QuotaPeakPagedPoolUsage','QuotaPagedPoolUsage','QuotaPeakNonPagedPoolUsage',
                    'QuotaNonPagedPoolUsage','PagefileUsage','PeakPagefileUsage')]]
    psapi.GetProcessMemoryInfo.argtypes=[wintypes.HANDLE,ctypes.POINTER(Memory),wintypes.DWORD]
    handle=kernel.OpenProcess(0x0400|0x0010,False,pid)
    if not handle:
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        creation,exit_time,kernel_time,user_time=[wintypes.FILETIME() for _ in range(4)]
        if not kernel.GetProcessTimes(handle,*map(ctypes.byref,(creation,exit_time,kernel_time,user_time))):
            raise ctypes.WinError(ctypes.get_last_error())
        seconds=lambda t:((t.dwHighDateTime<<32)|t.dwLowDateTime)/10**7
        memory=Memory();memory.cb=ctypes.sizeof(memory)
        if not psapi.GetProcessMemoryInfo(handle,ctypes.byref(memory),memory.cb):
            raise ctypes.WinError(ctypes.get_last_error())
        return {'cpu_seconds':seconds(kernel_time)+seconds(user_time),
                'rss_bytes':memory.WorkingSetSize,'peak_rss_bytes':memory.PeakWorkingSetSize,
                'private_commit_bytes':memory.PagefileUsage}
    finally:
        kernel.CloseHandle(handle)


def stats(pid):
    if os.name=='nt':
        return windows_stats(pid)
    # Linux fallback; unsupported systems report a sampling error explicitly.
    fields=Path(f'/proc/{pid}/stat').read_text().rsplit(')',1)[1].split()
    status=Path(f'/proc/{pid}/status').read_text().splitlines()
    memory={line.split(':')[0]:int(line.split()[1])*1024 for line in status
            if line.startswith(('VmRSS:','VmHWM:'))}
    return {'cpu_seconds':(int(fields[11])+int(fields[12]))/os.sysconf('SC_CLK_TCK'),
            'rss_bytes':memory.get('VmRSS'),'peak_rss_bytes':memory.get('VmHWM')}


def run(command,log_dir,interval,cache_dir=None):
    directory=Path(log_dir).resolve()
    directory.mkdir(parents=True,exist_ok=False)
    environment=os.environ.copy()
    environment['MAIS_PROGRESS_LOG']=str(directory/'events.jsonl')
    environment['MAIS_RAY_CELLS_LOG']=str(directory/'ray-cells.jsonl')
    environment['PYTHONUNBUFFERED']='1'
    if cache_dir:
        environment['MAIS_RESULTANT_CACHE']=str(Path(cache_dir).resolve())
        environment['MAIS_PROJECTION_CACHE']=str(Path(cache_dir).resolve()/'projections')
    started=time.monotonic()
    record={'command':command,'cwd':str(Path.cwd()),'interval_seconds':interval,
            'started_unix_seconds':time.time(),'supervisor_pid':os.getpid()}
    with (directory/'stdout.jsonl').open('wb') as out,(directory/'stderr.log').open('wb') as err,\
            (directory/'stats.jsonl').open('a',encoding='utf-8',buffering=1) as samples:
        child=subprocess.Popen(command,stdout=out,stderr=err,env=environment,
                               creationflags=subprocess.CREATE_NO_WINDOW if os.name=='nt' else 0)
        record['worker_pid']=child.pid
        (directory/'run.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
        print(f'Worker {child.pid}; logs: {directory}',flush=True)
        previous=None
        while child.poll() is None:
            # Windows virtualenv launchers can spawn the actual interpreter.
            # The instrumentation identifies that process without relying on
            # privileged process enumeration or mistaking the idle launcher
            # for the busy computation.
            actual=directory/'computation-pid.json'
            target=child.pid
            role='launcher'
            if actual.exists():
                try:
                    target=int(json.loads(actual.read_text(encoding='utf-8'))['pid'])
                    role='computation'
                except (ValueError,KeyError):
                    pass  # Retry if the worker is still writing its identity.
            sample={'elapsed_seconds':time.monotonic()-started,'pid':target,'role':role}
            try:
                sample.update(stats(target))
                if previous is not None and previous['pid']==target:
                    sample['cpu_percent_one_core']=100*(sample['cpu_seconds']-previous['cpu_seconds'])/(sample['elapsed_seconds']-previous['elapsed_seconds'])
                previous=sample.copy()
            except (OSError,ValueError) as error:
                sample['sampling_error']=str(error)
            samples.write(json.dumps(sample)+'\n');samples.flush()
            try:
                child.wait(timeout=interval)
            except subprocess.TimeoutExpired:
                pass
        record.update(exit_code=child.returncode,elapsed_seconds=time.monotonic()-started,
                      finished_unix_seconds=time.time(),status='completed' if child.returncode==0 else 'failed')
    (directory/'completion.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8')
    print(f"Worker exited {child.returncode} after {record['elapsed_seconds']:.1f}s",flush=True)
    return child.returncode


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--log-dir',required=True)
    parser.add_argument('--interval',type=float,default=30)
    parser.add_argument('--cache-dir',help='Reuse exact resultant checkpoints across runs')
    parser.add_argument('command',nargs=argparse.REMAINDER)
    args=parser.parse_args()
    command=args.command[1:] if args.command[:1]==['--'] else args.command
    if not command or args.interval<=0:
        parser.error('A command and positive sampling interval are required')
    raise SystemExit(run(command,args.log_dir,args.interval,args.cache_dir))
