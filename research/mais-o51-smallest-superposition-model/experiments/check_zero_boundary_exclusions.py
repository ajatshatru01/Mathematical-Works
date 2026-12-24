"""Replay low-sparsity exclusions directly on U=0 near S1 and S2.

Certifies chamber/interference/ratio localization, not the entire phase atlas.
"""
import argparse,json,hashlib,platform
from pathlib import Path
from check_unequal_low_exchange_preconditioned import observable_cover,controls,ROOT
import probe_dense_finite_bias as weak
from check_intermediate_exchange import clipped_tests
from check_central_rays import P,Q,d,f,g,parts,unit
from progress_log import stage

def zero_tests(code):
    one=next(z for z in parts(-1,1,f) if z[0]=='++-+')
    two=next(z for z in parts(-1,d*d,g) if z[0]==code)
    _,A,B,D,N=one
    U=(B+two[2])*D-N*(A+two[1])
    return [U,-U],D,N

def main(args):
    controls();records=[]
    for label,band in [('S1',(Q('.26639'),Q('.26641'))),('S2',(Q('.29359'),Q('.29361')))]:
        with stage('zero-boundary-localization',boundary=label):
            zz,_,_=zero_tests('++--')
            def weak_cover(tests,box):
                n=observable_cover(tests+zz,box)
                records.append({'boundary':label,'test':'weak ++-- exclusion','leaves':n})
                return n
            weak.cover=weak_cover
            weak.proof('++--',band)
            zz,D,N=zero_tests('++-+')
            n=observable_cover(clipped_tests(Q(1,2))+zz,[unit,unit,unit,band])
            records.append({'boundary':label,'test':'asymmetric common interference below one half','leaves':n})
            print('PASSED interference',label,n,flush=True)
            tests=clipped_tests()+zz+[P(d)*N-D/2]
            for ratio in [(Q(0),Q(9,25)),(Q(2,3),Q(1))]:
                n=observable_cover(tests,[ratio,unit,unit,band])
                records.append({'boundary':label,'test':'common ratio exclusion','ratio':list(map(str,ratio)),'leaves':n})
                print('PASSED ratio',label,ratio,n,flush=True)
    files=[Path(__file__),*[Path(__file__).with_name(n) for n in ('probe_dense_finite_bias.py',
           'check_intermediate_exchange.py','check_central_rays.py','probe_low_chambers.py',
           'check_unequal_low_exchange_preconditioned.py','integer_bernstein_cover.py')]]
    result={'status':'verified','scope':'zero-penalty weak chamber, asymmetric interference and ratio exclusions near S1 and S2',
            'records':records,'false_sign_rejected':True,'python':platform.python_version(),
            'source_hashes':{p.relative_to(ROOT).as_posix():hashlib.sha256(p.read_bytes()).hexdigest() for p in files}}
    args.report.write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('VERIFIED zero-boundary exclusions',args.report,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--report',type=Path,required=True);args=p.parse_args()
    if args.report.exists():p.error('Use a fresh report')
    with stage('zero-boundary-exclusions'):main(args)
