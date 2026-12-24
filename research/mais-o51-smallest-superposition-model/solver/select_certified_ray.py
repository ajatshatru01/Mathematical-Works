"""Select exact reconstruction recipes from a previously assembled ray.

T, A and C denote exact joint-root objects, never their decimal centers.
This consumes an established ray certificate; it is not an unrestricted
classification algorithm for new sparsity/importance parameters.
"""
import argparse,json,hashlib
from pathlib import Path
from certified_low_ray_v2 import ROOT,select,dual
from progress_log import stage


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('penalty',help='positive rational or exact event name T, A, C')
    p.add_argument('--input',type=Path,required=True);p.add_argument('--report',type=Path,required=True)
    p.add_argument('--dual',action='store_true');args=p.parse_args()
    if args.report.exists():p.error('Fresh report required')
    with stage('certified-ray-query'):
        record=json.loads(args.input.read_text())
        assert record['assembler_sha256']==hashlib.sha256((ROOT/'solver/certified_low_ray_v2.py').read_bytes()).hexdigest()
        for dependency in record['evidence'].values():
            assert hashlib.sha256((ROOT/dependency['path']).read_bytes()).hexdigest()==dependency['sha256']
        if args.dual:record=dual(record)
        result=select(record,args.penalty)
        result['source_ray_sha256']=hashlib.sha256(args.input.read_bytes()).hexdigest()
        args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
        print('SELECTED',args.penalty,'configurations',result['cell']['configurations'],flush=True)
