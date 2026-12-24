"""Verify the scope, provenance and joins of existing singularity certificates."""
from fractions import Fraction as F
from pathlib import Path
import sys,hashlib,json,copy,platform
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'solver'))
from progress_log import emit,stage
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def verify(rows,base,target):
    end=base
    for row in rows:
        assert F(row['lower'])<=end<F(row['upper'])
        end=F(row['upper'])
        assert row['leaves']>0 and sum(row['counts'].values())>=row['leaves']
    assert end==target
def run():
    result={}
    for tag,keys,lo,hi in [('common',['c01','c02','c36','c69b'],F(1,32),F(9,32)),('mixed',['m16','m18','m20','m22'],F(13,25),F(3,4))]:
        rows=[];provenance={}
        prior=ROOT/'certificates'/('common-low-ordinary-v1.json' if tag=='common' else 'mixed-ordinary-13_25-v1.json')
        if tag=='mixed':assert F(json.loads(prior.read_text())['upper'])==lo
        else:assert '0<S<=1/32' in json.loads(prior.read_text())['status']
        with stage('band-hashes',chart=tag,total=len(keys)):
            for key in keys:
                src=ROOT/f'certificates/{tag}-band-{key}-v1.json'
                row=json.loads(src.read_text());rows.append(row)
                if tag=='mixed':
                    inp='mixed-band-proof-'+key;module='audit_mixed_hybrid' if key=='m22' else 'audit_mixed_band'
                    assert row['wrong_sign_and_missing_leaf_rejected']
                else:
                    assert row['missing_leaf_rejected']
                    assert row['parent']==digest(ROOT/'certificates/interior-transverse-regularity-v1.json')
                    inp='cross-'+key if key=='c69b' else 'common-joint-'+key
                    module='audit_signal_free' if key=='c69b' else 'audit_joint_band'
                assert row['input_hash']==digest(ROOT/f'experiments/output/{inp}.json')
                assert row['source']==digest(ROOT/f'experiments/{module}.py')
                source=json.loads((ROOT/f'experiments/output/{inp}.json').read_text())
                assert F(source['lo'],32)==F(row['lower']) and F(source['hi'],32)==F(row['upper'])
                assert len(source['rows'])==row['leaves']
                provenance[key]=digest(src)
                emit('certificate',chart=tag,key=key,completed=len(rows),total=len(keys),leaves=row['leaves'])
            verify(rows,lo,hi)
            bad=copy.deepcopy(rows);bad[1]['lower']=str(F(rows[0]['upper'])+F(1,10000))
            for trial,top in [(bad,hi),(rows,hi+F(1,10000)),(rows[:-1],hi)]:
                try:verify(trial,lo,top)
                except AssertionError:pass
                else:raise AssertionError('false coverage accepted')
            result[tag]=dict(through=str(hi),prior=digest(prior),certificates=provenance,new_leaves=sum(r['leaves'] for r in rows))
    return dict(status='verified certificate joins and file hashes only',bands=result,python=platform.python_version(),source=digest(Path(__file__)),rejected=['gap','inflated endpoint','omitted final band'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    out=ROOT/'certificates/ordinary-band-joins-v2.json';assert not out.exists()
    out.write_text(json.dumps(run(),indent=2))
