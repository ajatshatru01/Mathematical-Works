"""Eliminate inactive strong-bias chambers of asymmetric candidates at low sparsity."""
from check_central_rays import (sp,Q,d,f,g,s,h,a,b,q,v,unit,axes,parts,P,checks)
from bernstein_separation import cover
from check_intermediate_disappearance import chamber_moment

band=(Q(0),Q(".5017"))


def clean(poly):
    if poly.is_zero:
        return poly
    for fac in [d,1-d,s,1-s]:
        p=P(fac)
        while poly.rem(p).is_zero:
            poly=poly.exquo(p)
    return poly


def axis_charts(tests):
    # Cover the two orderings of the positive distances d and 1-f.
    # At f=1 the adjacent ++-+ chart already represents this configuration.
    totals=[]
    for d_smaller in (True,False):
        rows=[]
        for row in tests:
            if row.is_zero:
                continue
            terms=row.shift_list([0,1,0,0]).terms()
            items=[(((i+j,j if not d_smaller else i,k,l)),coef*(-1)**j)
                   for (i,j,k,l),coef in terms]
            power=min(key[0] for key,coef in items)
            rows.append(sp.Poly.from_dict({(i-power,j,k,l):val for (i,j,k,l),val in items},axes))
        totals.append(cover(rows,[unit,unit,unit,band]))
    return sum(totals)


def verify(sparse=False):
    for one in parts(-1,1,f):
        ca,A1,B1,D1,N1=one
        for two in parts(-1,d*d,g):
            cb,A2,B2,D2,N2=two
            if ca=="++++" or (ca=="++-+" and cb in ("++++","++-+","++--")):
                continue
            if sparse and cb=="++++":
                continue  # Covered uniformly in check_sparse_affine_exclusion.py.
            # D,N in the strong row: physical squared strong weight r=N/D.
            tests=checks(-1,one,two)[1:]
            if sparse:
                tests.extend([N1-25*D1,P(2*q/3-v)-50*(B1+B2)])
            if ca in ("-+--","-+-+"):
                tests.append(D1-N1)
            if cb in ("-+--","-+-+"):
                tests.append(D1-P(d*d)*N1)
            # Extract both signal derivatives before substituting chart biases.
            for alpha,coordinate,code,Bval in [(1,f,ca,B1),(d*d,g,cb,B2)]:
                if code=="++++":
                    # optimal fully active loss has signal derivative 2v*(r*alpha-1)
                    tests.append(N1*P(alpha)-D1)
                    continue
                corners=(0,alpha,-d,alpha-d)
                cuts=sorted((-sp.sympify(x) for x in corners),key=lambda x:x.subs(d,Q(1,2)))
                for lo,hi in zip(cuts,cuts[1:]):
                    mid=(lo+hi)/2
                    region="".join("+" if (mid+x).subs(d,Q(1,2))>0 else "-" for x in corners)
                    if region==code:
                        M=chamber_moment(s,a,-d,b,code)
                        Ba=P(sp.cancel(sp.diff(M,a,2).subs({a:alpha,b:lo+(hi-lo)*coordinate})/2))
                        tests.append(N1*Bval-D1*Ba)
                        break
            # Complete compact scalar bound r<25 already used by checks.
            tests=[clean(row) for row in tests]
            if sparse:
                for i,t in enumerate(tests):
                    for fac,code in [(f,ca),(g,cb)]:
                        if code=="-+--" and not t.is_zero:
                            while t.rem(P(fac)).is_zero:
                                t=t.exquo(P(fac))
                    tests[i]=t
            count=(axis_charts(tests) if (ca,cb)==("-+-+","++++")
                   else cover(tests,[unit,unit,unit,band]))
            print(ca,cb,count,flush=True)


if __name__=="__main__":
    verify()
