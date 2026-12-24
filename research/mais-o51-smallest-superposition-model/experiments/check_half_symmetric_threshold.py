"""Algebraic threshold at which equal-magnitude non-axis weights cease to beat the axes."""
from check_half_preemption import S,V,Q,sp,chamber_moment,compare

def verify():
    a,h,x=sp.symbols('a h x')
    lo,hi=Q('0.02329825933'),Q('0.02329825934')
    compare(hi,V)
    winners=[]
    for sign in (-1,1):
        cuts=sorted({0,-1,-sign,-1-sign})
        for left,right in zip([-sp.oo]+cuts,cuts+[sp.oo]):
            m0=right-1 if left==-sp.oo else left+1 if right==sp.oo else Q(left+right,2)
            code=''.join('+' if m0+i>0 else '-' for i in (0,1,sign,1+sign))
            moment=chamber_moment(S,a,sign,h,code)
            cross=sp.diff(moment,a).subs(a,1)/2
            threshold=sp.Poly(2*cross**2/(Q(1,3)-V)-moment.subs(a,1),h)
            # All finite junctions must be strictly below lo.
            for end in (left,right):
                if end not in (-sp.oo,sp.oo) and threshold.eval(end)>=lo:
                    raise ValueError('Competitive endpoint')
                if end in (-sp.oo,sp.oo) and sp.limit(threshold.as_expr(),h,end)>=lo:
                    raise ValueError('Competitive infinite endpoint')
            if threshold.degree()<1:continue
            diff=threshold.diff()
            # A maximum beating lo lies inside a component of threshold>lo.
            # Count its crossings and stationary roots, without float comparisons.
            crossings=(threshold-lo).count_roots(left,right)
            if crossings==0:continue
            if crossings!=2 or diff.count_roots(left,right)!=1:
                raise ValueError('Unresolved competing critical values')
            if sign!=-1 or code!='++-+':
                raise ValueError('Unexpected chamber or repeated level root')
            if (threshold-lo).gcd(diff).degree()!=0:raise ValueError('Multiple level root')
            resultant=sp.Poly(sp.resultant(diff.as_expr(),x-threshold.as_expr(),h),x)
            factors=[f.monic() for f,e in resultant.factor_list()[1] if f.count_roots(lo,hi)]
            if len(factors)!=1 or factors[0].count_roots(lo,hi)!=1:raise ValueError('Ambiguous critical value')
            winners.append((code,factors[0].clear_denoms(convert=True)[1].primitive()[1]))
    if len(winners)!=1:raise ValueError('Maximum not unique')
    print('Unique restricted threshold in',lo,hi,'from',winners[0])

if __name__=='__main__':verify()
