"""Recompute the MAIS half-slice endpoint, interval comparisons and crossover."""
from pathlib import Path
import argparse
import json
import sys
import time
from fractions import Fraction

def main():
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args=parser.parse_args()
    from check_half_endpoint_cover import replay,ROOT
    from check_half_low_lambda_tail import verify as low
    from check_half_tail_identities import verify as identities
    from check_half_slice_unequal_window import verify as local
    import check_half_continuum as continuum
    started=time.monotonic()
    low(); identities(); local()
    cert=json.loads((ROOT/'certificates/half-endpoint-cover.json').read_text())
    bad=dict(cert,trees=[])
    try:replay(bad)
    except ValueError:pass
    else:raise RuntimeError('Missing endpoint region accepted')
    counts=replay(cert)
    if counts.get('local',0) or sum(counts.values())!=33100:
        raise RuntimeError('Unexpected endpoint proof')
    large=continuum.certify_C3_large_t_envelope()
    middle=continuum.certify_C4_middle_t_exclusion()
    small=continuum.certify_C5_small_t_regime()
    cross=continuum.certify_transition_crossover()
    assert large['t_bounds'][0]==middle['t_interval'][1]
    assert middle['t_interval'][0]==small['t_max']
    lo,hi=map(Fraction,cross['lam_tr_bracket'])
    assert Fraction(23,1000)<lo<hi<Fraction('0.02329825932')
    report=dict(status='verified',S='1/2',I='1',domain='all lambda>0',
                lambda_c='5*sqrt(10)/48-235/768',crossover_bracket=cross['lam_tr_bracket'],
                counts_in_order=[2,6,4,4],endpoint_cover=counts,
                large=large,middle=middle,small=small,crossover=cross,
                elapsed_seconds=time.monotonic()-started)
    if args.output:args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report,indent=2))

if __name__=='__main__':main()
