"""Exact parameter-radius bounds extending strict anchor Bernstein signs.

For |S-S0|,|I-I0|<=epsilon, the mean-value theorem bounds change by
epsilon*(sup |p_S|+sup |p_I|). Bernstein signs are used only at the anchor;
the derivative bound covers the entire fixed outer parameter box.
"""
import json
import sympy as sp
import numpy as np
from integer_bernstein_cover import coefficients,packed,packed_halves

Q=sp.Rational

class RadiusAudit:
    def __init__(self,shape,parameters,center,maximum=Q(1,100),shape_radii=None):
        self.shape=tuple(shape);self.parameters=tuple(parameters)
        self.center=dict(zip(parameters,center))
        self.radius=maximum
        self.shape_radii=tuple(shape_radii or [Q(1)]*len(shape))
        self.restrictions=[]
        self.leaves=0

    def anchor(self,p):
        return sp.Poly(p.as_expr().subs(self.center),*self.shape)

    def variation(self,p):
        # All shape coordinates have the stated absolute bounds. Each S,I
        # coordinate stays inside (0,1) in the outer rectangle.
        if tuple(p.gens)!=self.shape+self.parameters:
            p=sp.Poly(p.as_expr(),*self.shape,*self.parameters)
        radii=self.shape_radii+(Q(1),)*len(self.parameters)
        result=Q(0)
        for variable in self.parameters:
            for powers,coef in p.diff(variable).terms():
                result+=abs(coef)*sp.prod(r**e for r,e in zip(radii,powers))
        return result

    def restrict(self,limit,label,margin=None,variation=None):
        if limit<=0:
            raise ValueError(f'Nonpositive robustness bound: {label}')
        if limit<self.radius:
            self.radius=limit
            self.restrictions.append({'label':label,'radius':str(limit),
                                      'margin':str(margin),'variation':str(variation)})

    def positive(self,margin,variation,label):
        if margin<=0:
            raise ValueError(f'No strict anchor margin: {label}')
        if variation:
            self.restrict(margin/(2*variation),label,margin,variation)

    def cover(self,polynomials,box,label,depth_limit=80):
        entries=[]
        for p in polynomials:
            base=self.anchor(p)
            arr,scale=coefficients(base,box,with_scale=True)
            maximum=max(1,int(abs(arr).max()))
            entries.append((packed(arr),Q(maximum,scale*(1<<53)),self.variation(p)))
        count=0
        def visit(entries,region,depth):
            nonlocal count
            valid=[]
            for pair,scale,L in entries:
                minimum=int(pair[0].min())
                if minimum>0:
                    margin=minimum*scale
                    valid.append((margin/(2*L) if L else self.radius,margin,L))
            if valid:
                limit,margin,L=max(valid,key=lambda x:x[0])
                self.positive(margin,L,label)
                count+=1
                return
            entries=[e for e in entries if e[0][1].max()>0]
            if depth>=depth_limit or not entries:
                raise ValueError(f'Unresolved anchor box: {label}: {region}')
            scores=[max(np.abs(np.diff(pair[0],axis=j)).max()/max(1,np.abs(pair[0]).max())
                        if pair[0].shape[j]>1 else 0 for pair,scale,L in entries)
                    for j in range(len(box))]
            axis=int(np.argmax(scores));lo,hi=region[axis];mid=(lo+hi)/2
            children=[(packed_halves(pair,axis),scale,L) for pair,scale,L in entries]
            for index,part in enumerate(((lo,mid),(mid,hi))):
                visit([(kids[index],scale,L) for kids,scale,L in children],
                      region[:axis]+[part]+region[axis+1:],depth+1)
        visit(entries,list(box),0)
        self.leaves+=count
        return count

    def interval(self,p,box):
        arr,scale=coefficients(self.anchor(p),box,with_scale=True)
        return Q(int(arr.min()),scale),Q(int(arr.max()),scale),self.variation(p)

    def positive_matrix(self,matrix,box,label):
        bounds={}
        for i in range(3):
            for j in range(i,3):
                low,high,L=self.interval(matrix[i][j],box)
                bounds[i,j]=(low if i==j else max(abs(low),abs(high)),L)
        for i in range(3):
            a,L=bounds[i,i]
            self.positive(a,L,f'{label}:diagonal-{i}')
        for i in range(3):
            for j in range(i+1,3):
                a,La=bounds[i,i];b,Lb=bounds[j,j];c,Lc=bounds[i,j]
                margin=a*b-4*c*c
                if margin<=0:
                    raise ValueError(f'Anchor matrix bound fails: {label}, {i}, {j}')
                # Bound the absolute coefficient sum of g(e)-g(0) for e<=1,
                # g(e)=(a-e La)(b-e Lb)-4(c+e Lc)^2.
                loss=a*Lb+b*La+8*c*Lc+La*Lb+4*Lc*Lc
                self.positive(margin,loss,f'{label}:pair-{i}-{j}')

    def decimal_radius(self):
        result=Q(1)
        while result>self.radius:
            result/=10
        return result


def controls():
    x,S,I=sp.symbols('x S I')
    audit=RadiusAudit((x,),(S,I),(Q(3,5),Q(9,10)))
    p=sp.Poly(1-1000*(S-Q(3,5))+x*x,x,S,I)
    audit.cover([p],[(Q(0),Q(1))],'control')
    assert 0<audit.decimal_radius()<=Q(1,2000)
    # False claim: the same polynomial stays positive on radius 1/100.
    assert p.as_expr().subs({x:0,S:Q(61,100),I:Q(9,10)})<0
    assert Q(1,100)>audit.radius
    try:
        audit.cover([sp.Poly(-1,x,S,I)],[(Q(0),Q(1))],'false-positive')
    except ValueError:
        pass
    else:
        raise AssertionError('Accepted false Bernstein sign')
    print('Parameter-margin negative controls passed',flush=True)

if __name__=='__main__':
    controls()
