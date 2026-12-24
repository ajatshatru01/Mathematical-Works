"""Opt-in diagnostic events; never used to make mathematical decisions."""
from contextlib import contextmanager
import json
import os
import sys
import time
from pathlib import Path

_start=time.monotonic()
_path=os.environ.get('MAIS_PROGRESS_LOG')
_stream=open(_path,'a',encoding='utf-8',buffering=1) if _path else None
if _path:
    Path(_path).with_name('computation-pid.json').write_text(json.dumps({'pid':os.getpid()}),encoding='utf-8')
_serial=0

def emit(event,**fields):
    if _stream is None:
        return
    record={'event':event,'pid':os.getpid(),'elapsed_seconds':time.monotonic()-_start,
            'cpu_seconds':time.process_time(),**fields}
    _stream.write(json.dumps(record)+'\n')
    _stream.flush()

@contextmanager
def stage(name,**fields):
    global _serial
    if _stream is None:
        yield
        return
    _serial+=1
    number=_serial
    started=time.monotonic()
    emit('begin',operation=name,operation_id=number,**fields)
    try:
        yield
    except BaseException as error:
        emit('failed',operation=name,operation_id=number,error_type=type(error).__name__,
             duration_seconds=time.monotonic()-started)
        raise
    else:
        emit('end',operation=name,operation_id=number,duration_seconds=time.monotonic()-started)
