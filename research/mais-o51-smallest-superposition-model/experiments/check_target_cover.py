"""Independent exact cover replay. Does not import the cover generator."""
from fractions import Fraction as F
from pathlib import Path
import copy
import json

ROOT = Path(__file__).resolve().parents[1]

def check(cert):
    if cert['schema'] != 'target-scalar-cover-v1' or cert['params'] != ['1/2','1','1/100']:
        raise ValueError('Wrong target')
    box = tuple(map(F,cert['root']))
    if box != (F(13,200),F(107,50),F(13,200),F(9)) or F(cert['threshold']) != F(91,1000):
        raise ValueError('Wrong root or comparison threshold')
    counts = {'excluded':0,'outside_orientation':0,'pending':0}
    areas = {k:F(0) for k in counts}
    pending_hull = None

    def scalar_interval_min(x,y):
        # Derived separately from the two exact scalar minimum branches:
        # decreasing on (0,1), increasing on (1,infinity).
        if x > 1:
            return F(1,6)*((x-1)/(x+1))**2
        if y < 1:
            return F(5,48)*(y-1)**2
        return F(0)

    def visit(node,b,depth):
        nonlocal pending_hull
        if depth > 24:
            raise ValueError('Excessive tree depth')
        if 'leaf' not in node:
            if set(node) != {'axis','cut','left','right'} or node['axis'] not in (0,1):
                raise ValueError('Invalid split or missing child')
            k = 2*node['axis']; cut = F(node['cut'])
            if not b[k] < cut < b[k+1]:
                raise ValueError('Split outside parent')
            left,right = list(b),list(b)
            left[k+1],right[k] = cut,cut
            visit(node['left'],tuple(left),depth+1)
            visit(node['right'],tuple(right),depth+1)
            return
        kind=node['leaf']
        if kind not in counts:
            raise ValueError('Unknown leaf reason')
        t0,t1,a0,a1=b
        if kind=='outside_orientation' and not a1<t0:
            raise ValueError('Invalid orientation exclusion')
        if kind=='excluded':
            bound=(scalar_interval_min(a0,a1)
                   +scalar_interval_min(t0**2/a1,t1**2/a0)+F(1,50)*t0**2)
            if bound<=F(91,1000) or F(node['lower'])!=bound:
                raise ValueError('Invalid lower-bound exclusion')
        if kind=='pending':
            if pending_hull is None:
                pending_hull=list(b)
            else:
                for k in (0,2):
                    pending_hull[k]=min(pending_hull[k],b[k])
                    pending_hull[k+1]=max(pending_hull[k+1],b[k+1])
        counts[kind]+=1
        areas[kind]+=(t1-t0)*(a1-a0)

    visit(cert['tree'],box,0)
    if sum(areas.values()) != (box[1]-box[0])*(box[3]-box[2]):
        raise ValueError('Coverage area mismatch')
    return {'coverage_verified':True,'global_optimality_verified':False,
            'status':'UNRESOLVED','leaves':counts,
            'areas':{k:str(v) for k,v in areas.items()},
            'pending_hull':list(map(str,pending_hull)) if pending_hull else None}

def adversarial_checks(cert):
    bad=copy.deepcopy(cert); del bad['tree']['right']
    try: check(bad)
    except (ValueError,KeyError): pass
    else: raise AssertionError('Missing child accepted')
    bad=copy.deepcopy(cert); bad['tree']={'leaf':'excluded','lower':'1'}
    try: check(bad)
    except ValueError: pass
    else: raise AssertionError('Forged root exclusion accepted')
    bad=copy.deepcopy(cert); bad['root'][0]='1/2'
    try: check(bad)
    except ValueError: pass
    else: raise AssertionError('Shrunken domain accepted')

if __name__=='__main__':
    cert=json.loads((ROOT/'certificates'/'target-scalar-cover.json').read_text())
    report=check(cert)
    adversarial_checks(cert)
    print(json.dumps(report,indent=2))
    print('PASS: deleted coverage, forged exclusion and shrunken domain rejected')
