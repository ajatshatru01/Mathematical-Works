"""Corrected local slope and general-I cubic-zero curve; exact identities."""
import sympy as sp

S,I,k,th,z=sp.symbols('S I k th z',real=True)
q=1-S
v=q/3-q**2/4
a=1+k*z
c=z**2/a
u=(1-th)*z
F1=((1-a)**2+z**2)*v+(th*z-(1-a+z)*q/2)**2-q*u**3*(4*S*a**2+q*(a+1)*u)/(12*a**2*z)
series=sp.series(F1+I*v*((1-c)**2+z**2),z,0,5).removeO().expand()
C=sp.simplify(series.coeff(z,2)+I*v)
ks=sp.Rational(3,4)*(q-2*th)
assert sp.simplify(sp.diff(C,k).subs(k,ks))==0
Cr=sp.simplify(C.subs(k,ks))
assert sp.simplify(sp.diff(Cr,th,2)-(4*S*q*th+4*(S-sp.Rational(1,8))**2+sp.Rational(15,16))/2)==0
assert sp.simplify(sp.diff(Cr,th).subs(th,0)+q**2/4)==0
assert sp.simplify(sp.diff(Cr,th).subs(th,q/2)-S*q*(S+1)**2/4)==0
R=sp.sqrt(12*S**4+4*S**3-3*S**2+2*S+1)
ths=(R-(q+4*S**2))/(4*S*q)
assert sp.simplify(sp.diff(Cr,th).subs(th,ths))==0
Ctrue=(18*S**7-18*S**6+82*S**5-24*S**4-3*S**3+5*S**2+3*S+1-R**3)/(96*S**2*q**2)
assert sp.simplify(Cr.subs(th,ths)-Ctrue)==0
cubic=sp.factor(series.coeff(z,3).subs(k,ks))
assert sp.simplify(cubic-(2*I*v*ks-q**2*(1-th)**4/6))==0
Izero=4*q*(1-th)**4/(3*(1+3*S)*(q-2*th))
assert sp.simplify(cubic.subs(I,Izero))==0
print('VERIFIED strict convexity of reduced quadratic coefficient on theta>=0 and unique root in (0,q/2)')
print('VERIFIED general-I cubic = 2*I*v*kappa_star - q^2*(1-theta_star)^4/6')
print('VERIFIED cubic-zero I(S) =',Izero)
# Correct effective quartic: minimize over next-order corrections in k and th.
vars=sp.Matrix([k,th])
H=sp.hessian(C,(k,th))
g=sp.Matrix([sp.diff(series.coeff(z,3),vv) for vv in vars])
eff=series.coeff(z,4)-(g.T*H.inv()*g)[0]/2
# Diagnostic only; these decimal evaluations are not sign certificates.
poly=144*S**6-360*S**5+129*S**4-12*S**3-26*S**2-4*S+1
assert sp.Poly(poly,S).count_roots(0,1)==1
root=sp.polys.polytools.intervals(poly,eps=sp.Rational(1,10**30))
interval=next(iv for iv,mult in root if 0<iv[0]<iv[1]<1)
mid=(interval[0]+interval[1])/2
thmid=ths.subs(S,mid)
quartic=eff.subs({k:ks}).subs({th:thmid,S:mid,I:1})
print('Exact isolating interval for I=1 cubic-zero polynomial:',interval)
print('Diagnostic effective quartic at interval midpoint:',sp.N(quartic,20))

def poly_interval(expr,variables,boxes):
    low=sp.S.Zero
    high=sp.S.Zero
    for powers,coef in sp.Poly(sp.expand(expr),*variables).terms():
        l=h=sp.S.One
        for power,(vl,vh) in zip(powers,boxes):
            assert vl>=0
            l*=vl**power
            h*=vh**power
        low+=coef*(l if coef>=0 else h)
        high+=coef*(h if coef>=0 else l)
    return low,high

# Decimal approximation only chooses the box; all certification below is rational.
grid=10**8
center=sp.floor(sp.N(thmid,40)*grid)
theta_box=(sp.Rational(center-1,grid),sp.Rational(center+2,grid))
der=sp.diff(Cr,th)
assert poly_interval(der.subs(th,theta_box[0]),(S,),(interval,))[1]<0
assert poly_interval(der.subs(th,theta_box[1]),(S,),(interval,))[0]>0
num,den=sp.fraction(sp.cancel(eff.subs({k:ks,I:1})))
num_box=poly_interval(num,(S,th),(interval,theta_box))
den_box=poly_interval(den,(S,th),(interval,theta_box))
assert (num_box[0]>0 and den_box[0]>0) or (num_box[1]<0 and den_box[1]<0)
print('VERIFIED exact theta isolating box:',theta_box)
print('VERIFIED positive reduced quartic at the I=1 cubic-zero point by rational interval bounds')

# Exclude a resultant artifact: exhibit theta as a rational function of S at
# the polynomial root, verify both equations modulo that polynomial, and
# isolate theta in the admissible interval using rational inequalities.
dnum=sp.fraction(sp.together(der))[0]
cnum=sp.fraction(sp.together(cubic.subs(I,1)))[0]
rem=sp.rem(cnum,dnum,th)
assert sp.degree(rem,th)==1
theta_tri=sp.cancel(-rem.subs(th,0)/sp.diff(rem,th))
for expr in (der,cubic.subs(I,1)):
    nn,dd=sp.fraction(sp.cancel(expr.subs(th,theta_tri)))
    assert sp.rem(nn,poly,S)==0
    dl,dh=poly_interval(dd,(S,),(interval,))
    assert dl>0 or dh<0
tn,td=sp.fraction(theta_tri)
dl,dh=poly_interval(td,(S,),(interval,))
lo_expr=tn-theta_box[0]*td
hi_expr=theta_box[1]*td-tn
if dl>0:
    assert poly_interval(lo_expr,(S,),(interval,))[0]>0
    assert poly_interval(hi_expr,(S,),(interval,))[0]>0
else:
    assert dh<0
    assert poly_interval(lo_expr,(S,),(interval,))[1]<0
    assert poly_interval(hi_expr,(S,),(interval,))[1]<0
print('VERIFIED admissible branch satisfies cubic=0 exactly; no resultant artifact')
