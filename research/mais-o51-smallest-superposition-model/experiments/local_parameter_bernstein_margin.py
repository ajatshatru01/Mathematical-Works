"""Local first-derivative Bernstein bounds plus an exact parameter Taylor tail."""
import numpy as np
import sympy as sp
from functools import lru_cache
from expand_unequal_parameter_rectangle import QuadraticRadiusAudit
from integer_bernstein_cover import coefficients,packed,packed_halves
Q=sp.Rational

class LocalRadiusAudit(QuadraticRadiusAudit):
    def __init__(self,shape,parameters,center,maximum=Q(1,10000),shape_radii=None):
        super().__init__(shape,parameters,center,maximum,shape_radii)
        self.outer=maximum
        assert all(0<c-maximum<c+maximum<1 for c in center)

    @lru_cache(maxsize=64)
    def derivative_data(self,p):
        p=sp.Poly(p.as_expr(),*self.shape,*self.parameters).to_field()
        shifted=p.shift_list([Q(0)]*len(self.shape)+[self.center[x] for x in self.parameters])
        tail=Q(0)
        for powers,c in shifted.terms():
            degree=sum(powers[len(self.shape):])
            if degree>=2:
                tail+=abs(c)*degree*self.outer**(degree-1)*sp.prod(r**e for r,e in zip(self.shape_radii,powers))
        derivatives=[self.anchor(p.diff(x)) for x in self.parameters]
        return derivatives,tail

    @staticmethod
    def pack_polynomial(p,box):
        arr,scale=coefficients(p,box,with_scale=True)
        maximum=max(1,int(abs(arr).max()))
        return packed(arr),Q(maximum,scale*(1<<53))

    def cover(self,polynomials,box,label,depth_limit=80):
        entries=[]
        for p in polynomials:
            pair,scale=self.pack_polynomial(self.anchor(p),box)
            derivatives,tail=self.derivative_data(p)
            entries.append((pair,scale,[self.pack_polynomial(dp,box) for dp in derivatives],tail))
        count=0
        def visit(entries,region,depth):
            nonlocal count
            valid=[]
            for pair,scale,derivatives,tail in entries:
                minimum=int(pair[0].min())
                if minimum>0:
                    margin=minimum*scale
                    variation=tail+sum(max(int(abs(dp[0]).max()),int(abs(dp[1]).max()))*ds for dp,ds in derivatives)
                    valid.append((margin/(2*variation) if variation else self.outer,margin,variation))
            if valid:
                limit,margin,variation=max(valid,key=lambda row:row[0])
                self.positive(margin,variation,label);count+=1;return
            entries=[entry for entry in entries if entry[0][1].max()>0]
            if depth>=depth_limit or not entries:raise ValueError('Unresolved local parameter box: '+label)
            scores=[max(np.abs(np.diff(pair[0],axis=j)).max()/max(1,np.abs(pair[0]).max())
                        if pair[0].shape[j]>1 else 0 for pair,scale,derivatives,tail in entries) for j in range(len(box))]
            axis=int(np.argmax(scores));lo,hi=region[axis];mid=(lo+hi)/2
            children=[(packed_halves(pair,axis),scale,[(packed_halves(dp,axis),ds) for dp,ds in derivatives],tail)
                      for pair,scale,derivatives,tail in entries]
            for side,part in enumerate(((lo,mid),(mid,hi))):
                visit([(pp[side],scale,[(dp[side],ds) for dp,ds in derivatives],tail)
                       for pp,scale,derivatives,tail in children],region[:axis]+[part]+region[axis+1:],depth+1)
        visit(entries,list(box),0)
        self.leaves+=count
        return count

    def interval(self,p,box):
        arr,scale=coefficients(self.anchor(p),box,with_scale=True)
        derivatives,variation=self.derivative_data(p)
        for dp in derivatives:
            da,ds=coefficients(dp,box,with_scale=True)
            variation+=Q(int(abs(da).max()),ds)
        return Q(int(arr.min()),scale),Q(int(arr.max()),scale),variation

def controls():
    x,S,I=sp.symbols('x S I');p=lambda value:sp.Poly(value,x,S,I)
    audit=LocalRadiusAudit((x,),(S,I),(Q(3,5),Q(9,10)),maximum=Q(1,100))
    # Quadratic parameter tail is indispensable: its first derivative at
    # the anchor vanishes, but a sufficiently large rectangle is false.
    audit.cover([p(1-10**8*(S-Q(3,5))**2+x*x)],[(Q(0),Q(1))],'quadratic control')
    assert audit.radius<Q(1,10000)
    assert 1-10**8*Q(1,1000)**2<0
    try:audit.cover([p(-1)],[(Q(0),Q(1))],'false positive')
    except ValueError:pass
    else:raise AssertionError('Accepted false parameter sign')
    mat=[[p(1) if i==j else p(1000*(I-Q(9,10))) for j in range(3)] for i in range(3)]
    audit.positive_matrix(mat,[(Q(0),Q(1))],'matrix control')
    assert audit.radius<=Q(1,4000)
    print('Local derivative and nonlinear-tail false-claim controls passed',flush=True)
