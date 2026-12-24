"""Bind the two new replays to their evidence and to the eight earlier bands."""
from check_singular_bands import *
import check_singular_bands as older

def run_extended():
    cert=ROOT/'certificates'
    with stage('old-joins'):
        prev=older.run()
        frozen=json.loads((cert/'ordinary-band-joins-v2.json').read_text())
        assert prev['bands']==frozen['bands']
    result={}
    for tag,key,top,module,inputs in [
        ('common','c910',F(5,16),'audit_diagonal_band',['cross-c910','paired-full910','diagonal-910a']),
        ('mixed','m24a',F(13,16),'audit_mixed_batches',['mixed-band-proof-m24a'])]:
        with stage('join',chart=tag):
            old=prev['bands'][tag]
            path=cert/f'{tag}-band-{key}-v1.json'
            row=json.loads(path.read_text())
            assert row['source']==digest(ROOT/f'experiments/{module}.py')
            hashes=[digest(ROOT/f'experiments/output/{n}.json') for n in inputs]
            data=[json.loads((ROOT/f'experiments/output/{n}.json').read_text()) for n in inputs]
            assert row['leaves']==sum(len(r['rows']) for r in data)
            assert F(data[0]['lo'],32)==F(row['lower']) and F(data[0]['hi'],32)==F(row['upper'])
            if tag=='common':
                assert row['inputs']==hashes and row['missing_rejected'] and row['opposite_sign_rejected']
                assert row['parent']==digest(cert/'interior-transverse-regularity-v1.json')
                pilot=json.loads((cert/'paired-cubic-154-v1.json').read_text())
                assert pilot['parent']==hashes[0] and pilot['pilot']==digest(ROOT/'experiments/output/paired-pilot1.json')
                assert pilot['source']==digest(ROOT/'experiments/audit_paired_cubic.py')
                assert pilot['cusp_rejected'] and pilot['missing_rejected'] and sum(pilot['counts'].values())==154
            else:
                assert row['input_hash']==hashes[0] and row['wrong_sign_and_missing_leaf_rejected']
                assert sum(r['length'] for r in row['increments'])==row['counts']['scalar']
                assert all(r['source']==digest(ROOT/'experiments/audit_mixed_increment.py') for r in row['increments'])
            lo=F(old['through'])
            verify([row],lo,top)
            for trial,end in [([dict(row,lower=str(lo+F(1,10000)))],top),([row],top+F(1,10000)),([],top)]:
                try:verify(trial,lo,end)
                except AssertionError:pass
                else:raise AssertionError('false join')
            result[tag]=dict(through=str(top),previous=old['through'],leaves=row['leaves'],certificate=digest(path))
            emit('joined',chart=tag,**result[tag])
    return dict(bands=result,prior=digest(cert/'ordinary-band-joins-v2.json'),source=digest(Path(__file__)),rejected=['gap','inflated endpoint','omitted band'])
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    dest=ROOT/'certificates/ordinary-band-joins-v3.json';assert not dest.exists()
    report=run_extended();dest.write_text(json.dumps(report,indent=2));print(json.dumps(report))
