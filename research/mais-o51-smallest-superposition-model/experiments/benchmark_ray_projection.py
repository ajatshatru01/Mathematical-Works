"""Instrumented exact one- or two-layer benchmark on a feasible chamber.

This is a performance measurement, not a global-optimality certificate.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
import sympy as sp
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'solver'))
import disappearance_selector as ds
from threshold_cells import factors,project
from progress_log import stage

def benchmark(index,variable,layers=1):
    _,charts=ds.build(sp.Rational(3,5),sp.Rational(9,10),'ray')
    chart=charts[index]
    symbols={'h1':ds.H,'h2':ds.J}
    eliminated=symbols[variable]
    remaining=symbols['h2' if variable=='h1' else 'h1']
    polynomials=[p for p,_ in chart.tests]+[chart.boundary,ds.R-1]
    active=tuple(sorted({p for expr in polynomials for p in factors(expr)},key=sp.default_sort_key))
    print(json.dumps({'event':'input','chamber':chart.codes,'eliminate':variable,
                      'polynomials':len(active),'degrees':[sp.degree(p,eliminated) for p in active]},default=int),flush=True)
    for layer in range(1,layers+1):
        started=time.perf_counter()
        with stage('benchmark_projection_layer',chamber=list(chart.codes),variable=str(eliminated),layer=layer):
            result=project(active,eliminated)
        elapsed=time.perf_counter()-started
        # Report algebraic completion before potentially costly diagnostics.
        print(json.dumps({'event':'projection_finished','layer':layer,'eliminate':str(eliminated),
                          'elapsed_seconds':elapsed,'output_polynomials':len(result)}),flush=True)
        with stage('benchmark_summary',layer=layer):
            report={'event':'completed','layer':layer,'chamber':chart.codes,'eliminate':str(eliminated),
                    'elapsed_seconds':elapsed,'output_polynomials':len(result),
                    'remaining_variable':str(remaining),'max_remaining_degree':max(int(sp.degree(p,remaining)) for p in result),
                    'output_terms':sum(len(sp.Poly(p,*sorted(p.free_symbols,key=str)).terms()) for p in result),
                    'output_hash':hashlib.sha256('\n'.join(sp.srepr(p) for p in result).encode()).hexdigest()}
        print(json.dumps(report),flush=True)
        active=result
        eliminated,remaining=remaining,ds.R

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--chamber',type=int,choices=range(7),default=0)
    parser.add_argument('--eliminate',choices=('h1','h2'),default='h2')
    parser.add_argument('--layers',type=int,choices=(1,2),default=1)
    args=parser.parse_args()
    benchmark(args.chamber,args.eliminate,args.layers)
