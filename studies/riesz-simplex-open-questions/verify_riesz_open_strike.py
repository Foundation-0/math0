"""Independent rational and symbolic checks. No numerical search or imported witnesses.
The report supplies the analytic and topological arguments. Run with -I -B.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import sympy as s

def check(ok, name):
    if not ok:
        raise AssertionError(name)

def identity(expr, name):
    check(not s.sympify(expr).has(s.Float), 'inexact ' + name)
    check(s.cancel(expr) == 0, name)

def must_fail(test, name):
    try:
        test()
    except AssertionError as exc:
        check(str(exc) == name, 'wrong failure ' + name)
    else:
        raise AssertionError('negative control accepted ' + name)

def up(x):
    scale = 10**12
    return str(Q(-((-x * scale) // 1), scale))

def area(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def krawczyk(P, weights, alpha, center, radius, kind):
    # F = grad U / alpha, J = Hess U / alpha. |D J_ij| <= s(s+5) w/r.
    x,y=center
    check(type(alpha) is int and alpha>0 and alpha%2==0,'even exponent')
    check(len(P)==len(weights)==4 and min(weights)>0, 'positive four')
    check(all(type(v) in (Q,int) for v in (*weights,*center,radius,*sum(P,()))), 'exact data')
    check(radius>0 and kind in (1,-1), 'box specification')
    for i in range(4):
        a,b=P[i-1],P[i]
        check(area(a,b,P[(i+1)%4])>0,'strict convexity')
        margin=radius*(abs(a[0]-b[0])+abs(a[1]-b[1]))
        check(area(a,b,center)>margin,'box outside hull')
    gx=gy=A=B=C=E=Q(0)
    power=alpha+2
    for (i,j),q in zip(P,weights,strict=True):
        dx,dy=i-x,j-y
        rr=dx*dx+dy*dy
        lower=rr-2*radius*(abs(dx)+abs(dy))
        check(lower>0,'site separation')
        w=Q(q)/rr**(power//2)
        gx+=w*dx
        gy+=w*dy
        m=power*w/rr
        A+=m*dx*dx-w
        B+=m*dx*dy
        C+=m*dy*dy-w
        # All four entries of J(X)-J(c) belong to [-E,E].
        E+=2*radius*power*(power+5)*q*max(1,1/lower)/lower**(power//2)
    det=A*C-B*B
    check(det*kind>0 and A+C>0,'wrong inertia')
    norm=(max(abs(C),abs(A))+abs(B))/abs(det)
    contraction=2*E*norm
    shift=max(abs(C*gx-B*gy),abs(A*gy-B*gx))/abs(det)
    K=shift/radius+contraction
    check(K<1,'Krawczyk containment')
    check(K<Q(1,100000),'Krawczyk margin')
    check(det*kind>E*(abs(A)+abs(C)+2*abs(B))+2*E**2,'determinant interval')
    if kind==1:
        check(A>E,'leading minor')
    return dict(center=list(map(str,center)),index=kind,
                K_over_radius_upper=up(K),norm_I_minus_CJ_upper=up(contraction),
                center_shift_over_radius_upper=up(shift/radius))

def quad():
    examples=[
        (20,7,9,(1,10**14,1,10**19),[
            (0,-339229261305754,1),(174859114896447,1153675267284341,1),
            (889266408219095,-996583324142541,-1),(0,-53335361055711,-1),
            (0,1144987481581740,-1),(549367630740684,1228614854054711,-1)]),
        (30,5,5,(1,10**13,1,10**20),[
            (0,-302728287191233,1),(249543427486258,1289202005701740,1),
            (815407721871205400182135547375,-922961390489179017572186043078,-1),(0,-11560959722369,-1),
            (0,1273345856074028,-1),(560930812792735,1356744312776606,-1)]),
        (50,3,3,(10,1,10,10**23),[
            (0,-196432911623389,1),(83229269735902,1435742816969154,1),
            (729733719141475442492591836799,-810798842575573669524328996426,-1),(0,-2419481859348,-1),
            (0,1432774555531275,-1),(448123426602044,1522307722782726,-1)])]
    records=[]
    radius=Q(1,10**10)
    for a,t,b,q,rows in examples:
        P=((1,0),(0,t),(-1,0),(0,-b))
        boxes=[]
        pts=[]
        for X,Y,kind in rows:
            for sign in ((1,-1) if X else (1,)):
                scale,rad=(10**30,Q(1,10**23)) if X>10**15 else (10**15,radius)
                c=Q(sign*X,scale),Q(Y,scale)
                check(all(max(abs(u-c[0]),abs(v-c[1]))>2*radius for u,v in pts),'overlap')
                pts.append(c)
                boxes.append(dict(krawczyk(P,q,a,c,rad,kind),radius=str(rad)))
        check(len(boxes)==9 and sum(v['index'] for v in boxes)==-3,'nine roots')
        records.append(dict(alpha=a,points=P,charges=q,boxes=boxes))
        must_fail(lambda:krawczyk(P,q,a,pts[0],radius,-1),'wrong inertia')
        must_fail(lambda:krawczyk(P,q,a,(0,0),radius,-1),'Krawczyk containment')
        must_fail(lambda:krawczyk(P,q,a,P[0],radius,1),'box outside hull')
        must_fail(lambda:krawczyk(P,q[:-1],a,pts[0],radius,1),'positive four')
        must_fail(lambda:krawczyk(P,q,a,(False,0),radius,1),'exact data')
    return records

def asymptotic():
    P=((1,0),(0,Q(10,3)),(-1,0),(0,Q(-11,3)))
    scale=(1,Q(225,221),1,9)
    out=[]
    for p in [(0,Q(-5,12)),(Q(1,4),Q(19,12)),(Q(-1,4),Q(19,12))]:
        r=[(i-p[0])**2+(j-p[1])**2 for i,j in P]
        z=[Q(x)/w for x,w in zip(r,scale,strict=True)]
        active=[i for i in range(4) if z[i]==min(z)]
        check(len(active)==3,'triple tie')
        g=[((P[i][0]-p[0])/r[i],(P[i][1]-p[1])/r[i]) for i in active]
        bary=[area(g[i-2],g[i-1],(0,0))/area(*g) for i in range(3)]
        check(min(bary)>0 and sum(bary)==1,'interior of active gradient triangle')
        check(all(sum(w*e[j] for w,e in zip(bary,g,strict=True))==0 for j in (0,1)),'balance')
        out.append(dict(p=list(map(str,p)),weighted_R=list(map(str,z)),active=active,
                        gradient_barycentrics=list(map(str,bary))))
    return out

def triangle():
    # Work in Cartesian coordinates, with arbitrary displacements.
    x=s.symbols('x:3')
    y=s.symbols('y:3')
    v=list(zip(x,y,strict=True))
    R=[a*a+b*b for a,b in v]
    cross=[x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]
    double=area(*v)
    identity(sum(cross)-double,'subtriangle areas')
    # Each row is the homogeneous lift R_i (1, Re e_i, Im e_i).
    lift=s.Matrix([[a*a+b*b,a*a-b*b,2*a*b] for a,b in v])
    identity(lift.det()+4*s.prod(cross),'orientation reversal')
    U,V,W=s.symbols('U V W')
    S=sum((a*s.Matrix(u)*s.Matrix(u).T for a,u in zip((U,V,W),v,strict=True)),s.zeros(2))
    identity(S.det()-(V*W*cross[0]**2+W*U*cross[1]**2+U*V*cross[2]**2),'Cauchy Binet')
    a,b,c,A,B,C=s.symbols('a b c A B C')
    # Clear R1 R2 R3. These three checks use formal barycentrics and squared ranges.
    detN=b*c*(double*a)**2*A+c*a*(double*b)**2*B+a*b*(double*c)**2*C
    identity(detN-double**2*a*b*c*(a*A+b*B+c*C),'discriminant numerator')
    d,u,h=s.symbols('d u h')
    S2=s.Matrix([[1+u,h],[h,1-u]])/2
    identity((2*d*S2-s.eye(2)).det()-(d-1)**2+d*d*(u*u+h*h),'trace one')
    # Independent complex symbols and conjugates. Affine interpolation on the sites.
    z,w,Z,Y,T,L,p,q,g,k=s.symbols('z w Z Y T L p q g k')
    # p,q are the two slopes, g,k their conjugates. Y=conj Z and L=conj T.
    point=(Z+p*z+q*w)
    identity((point/z)-(Z/z+p+q*w/z),'interpolate inverse displacement')
    identity(point/w-(Z/w+p*z/w+q),'interpolate second quotient')
    X,H=s.symbols('X H')
    ratio=(z-X)/(w-H)
    identity(s.diff(ratio,X).subs({X:0,H:0})+1/w,'Wirtinger p')
    identity(s.diff(ratio,H).subs({X:0,H:0})-z/w**2,'Wirtinger pbar')
    DZ=p-T
    DconjZ=2*k+Y*(L+g)
    rhs=2*Z*k+Y*Z*g-q*Y**2
    identity((Y*DZ+Z*DconjZ-rhs).subs(T,Z*L+p+q*Y),'gradient cancellation')
    # Directional cubic after substituting charge, differentiated at fixed q.
    al,t,beta,rr=s.symbols('al t beta rr',positive=True)
    jet=(1+(-2*beta*t+t*t)/rr)**(-al/2)
    D3=s.diff(jet,t,3).subs(t,0)*rr/(al*(al+2))
    identity(D3-((al+4)*beta**3/rr**2-3*beta/rr),'null cubic')
    # Real rational cross-check of the full moving-barycentric derivative and
    # exact Krawczyk test of a non-equilateral image cusp with rational data.
    example=triangle_cusp()
    return dict(orientation_factor=-4,gradient='2 Z conj(c) + |Z|^2 conj(b) - c conj(Z)^2',
                discriminant='4 d^2 A^2 prod(mu) J - (2 d - 1) prod(R)',
                ordinary_image_example=example)

def fourth():
    r,m,V,B,C,t=s.symbols('r m V B C t')
    moments=[1,m,V+m*m,B+3*m*V+m**3,C+4*m*B+6*m*m*V+m**4]
    # Direct fourth derivative of a composite function via Faà di Bruno.
    def falling(x,n):
        return s.prod(x-j for j in range(n))
    a,b,c,d=[falling(r,i)*moments[i] for i in range(1,5)]
    raw=d/r+falling(1/r,2)*(4*a*c+3*b*b)+6*falling(1/r,3)*a*a*b+falling(1/r,4)*a**4
    slack=C-V**2-B**2/V
    sos=12*V*(m+(2-r)*B/(3*V))**2+(1+r)*(3-2*r)*V**2
    sos+=(2-r)*(3-r)*slack+(1+r)*(2-r)*B**2/(3*V)
    identity(raw-(r-1)*sos,'fourth derivative SOS')
    h,b0,c0,e0,f0=s.symbols('h b0 c0 e0 f0')
    # Tangent derivative of (K dot grad) Schur at a null tangency.
    x,y=s.symbols('x y')
    F=h*x*x/2+b0*x*y*y/2+c0*x*x*y/2+e0*y**4/24+f0*x*y**3/6
    A=s.diff(F,x,2)
    B=s.diff(F,x,y)
    C=s.diff(F,y,2)
    D=C-B**2/A
    K_D=s.diff(D,y)-B*s.diff(D,x)/A
    identity(s.diff(K_D,y).subs({x:0,y:0})-e0+3*b0**2/h,'crossing sign')
    # Along a critical graph x=x(y), gamma'=x'(1,w_x).
    u,v,w=s.symbols('u v w')
    identity(s.det(s.Matrix([[u,u*v],[t,t*v+2*u*w]]))-2*u**2*w,'cusp jet determinant')
    return dict(fourth_SOS='M4=(r-1) M0 times positive sum in report',
                kernel_crossing='F_yyyy - 3 F_xyy^2/F_xx',
                cusp_area='2 xpp^2 w_xy')

def triangle_cusp():
    # Vertices (1,0),(-1,0),(0,2). Variables are displacements from (0,1).
    x,y=s.symbols('x y')
    v=[s.Matrix([a-x,b-1-y]) for a,b in ((1,0),(-1,0),(0,2))]
    w=[(1-y+2*x)/4,(1-y-2*x)/4,(1+y)/2]
    R=[u.dot(u) for u in v]
    at={x:0,y:0}
    q=[(a*b**2).subs(at) for a,b in zip(w,R,strict=True)]
    check(q==[1,1,s.Rational(1,2)],'cusp charges')
    H=-s.eye(2)*s.prod(R)
    for i in range(3):
        H+=4*w[i]*v[i]*v[i].T*R[i-2]*R[i-1]
    H=H.applyfunc(s.expand)
    check(H.subs(at)==s.diag(0,8),'cusp kernel')
    u=s.Matrix([H[1,1],-H[0,1]])
    Z=s.Poly(0,x,y,domain=s.QQ)
    # Build cubic in polynomial arithmetic with sparse coefficient dictionaries.
    def poly(f):
        return s.Poly(f,x,y,domain=s.QQ)
    for i in range(3):
        h=poly(v[i].dot(u))
        Z+=poly(w[i]*R[i-2]**2*R[i-1]**2)*(6*h**3-3*h*poly(R[i])*(poly(u[0])**2+poly(u[1])**2))
    equations=[poly(H.det()),Z]
    check(all(f.coeff_monomial(1)==0 for f in equations),'simultaneous root')
    J=s.Matrix([[f.coeff_monomial(t) for t in (x,y)] for f in equations])
    check(J.det()!=0,'cusp transversality')
    inverse=J.inv()
    rad=s.Rational(1,10**6)
    # Bound polynomial Jacobian in centered coordinates by the absolute coefficient sum.
    errors=s.Matrix(2,2,lambda i,j:sum(abs(v)*rad**sum(e) for e,v in
                     equations[i].diff((x,y)[j]).terms() if sum(e)))
    prod=inverse.applyfunc(abs)*errors
    K=max(sum(prod.row(i)) for i in (0,1))
    check(K<1 and 3*rad<1,'cusp Krawczyk')
    potential=sum(a/b for a,b in zip(q,R,strict=True))
    check([s.diff(potential,t).subs(at) for t in (x,y)]==[0,0],'fixed gradient')
    check(s.hessian(potential,(x,y)).subs(at)==s.diag(0,4),'fixed Hessian')
    identity(s.diff(potential,x,3).subs(at),'fixed cubic')
    # At this example the fixed and substituted determinant gradients need not agree.
    moving=(H.det()/s.prod(R)**2)
    check(s.diff(moving,y).subs(at)!=0,'smooth physical level')
    return dict(vertices=[[1,0],[-1,0],[0,2]],charges=list(map(str,q)),alpha=2,p=[0,1],
                det_jacobian=str(J.det()),radius=str(rad),K_over_radius_upper=up(Q(K)))


def fixed_gradient():
    # D^3 U[e_y,e_y,.] in complex notation, with alpha*kappa*s stripped.
    a,b,r=s.symbols('a b r', real=True)
    z=a+s.I*b
    w=a-s.I*b
    S=2/(1-r)
    vector=((S+2)*b*b/(z*w)-1)/w-2*s.I*b/(z*w)
    identity(4*vector-(2*(S-2)/w-(S+2)*z/w**2+(2-S)/z),'mixed cubic harmonic expansion')
    for e,ratio in ((1,(r*r-r+2)/(r*(3-r))),(-1,(r+2)/r)):
        # e=1 takes real components, e=-1 imaginary components.
        T=(a+r*b)/(1-e*r)
        M=r*(T+a)+b
        v=2*(S-2)*T-(S+2)*M+(2-S)*e*T
        identity(v+4*r*(1+e/S)/(1-e*r)*(a+ratio*b),'fixed determinant factor')
        gap=2*(1-r)**2/(r*(3-r)) if e==1 else 2/r
        identity(ratio-1-gap,'strict slope ratio')
    # Direct Cartesian differentiation, independent of the interpolation reduction.
    X,Y=s.symbols('X Y',real=True)
    for i,j in [(2,3),(-2,4),(1,-6)]:
        pts=[(0,0),(5,0),(i,j)]
        m=[(5-X-(5-i)*Y/j)/5,(X-i*Y/j)/5,Y/j]
        point={X:s.Rational(5+i,3),Y:s.Rational(j,3)}
        dz=[a-X+s.I*(b-Y) for a,b in pts]
        E=[p/s.conjugate(p) for p in dz]
        field=sum(t*u for t,u in zip(m,E,strict=True))
        f=field*s.conjugate(field)
        left=(s.diff(f,X)-s.I*s.diff(f,Y)).subs(point)/2
        val=s.cancel(field.subs(point))
        matrix=s.Matrix([[1,p.subs(point),s.conjugate(p).subs(point)] for p in dz])
        a0,b0,c0=map(s.cancel,matrix.inv()*s.Matrix([e.subs(point) for e in E]))
        identity(val-a0,'affine intercept')
        right=2*val*s.conjugate(c0)+val*s.conjugate(val)*s.conjugate(b0)-s.conjugate(val)**2*c0
        identity(left-right,'moving determinant Cartesian check')
        check(s.expand(c0*s.conjugate(c0)-b0*s.conjugate(b0))>0,'orientation check')
    return dict(fixed_slope_ratios=['(r^2-r+2)/(r(3-r))','(r+2)/r'],cartesian_replays=3)

def simplex():
    n,m,t,u,h,w=s.symbols('n m t u h w')
    l=n-m
    D=n-1
    A=D-2*l*t+m*l*t*t
    B=D+2*m*t+m*l*t*t
    L=(1+l*t)/n
    M=(1-m*t)/n
    common=1+m*L**2+l*M**2
    identity(n*(common-2*L)-A,'high radius')
    identity(n*(common-2*M)-B,'low radius')
    identity(m*L+l*M-1,'normalization')
    identity(s.diff(A,t)+2*l*(1-m*t),'high radial derivative')
    identity(s.diff(B,t)-2*m*(1+l*t),'low radial derivative')
    a=D+2*n*(m-1)*u+m*n*(m-1)*u**2
    b=D+2*m*n*u+m*n*(m+1)*u**2
    c=D+2*m*D*u+m*n*(m-1)*u*u
    sub=t/(1-m*t)
    identity(a.subs(u,sub)*(1-m*t)**2-A,'odds A')
    identity(b.subs(u,sub)*(1-m*t)**2-B,'odds B')
    identity((s.diff(b,u)*a-b*s.diff(a,u))-2*n*c,'log derivative')
    identity((L/M).subs(t,u/(1+m*u))-(1+n*u),'odds')
    identity(a-2*(1+m*u)-((n-3)+2*(n*(m-1)-m)*u+m*n*(m-1)*u**2),'lower wall')
    identity(b-a-2*n*u*(1+m*u),'radius gap')
    identity(s.diff(a/(1+m*u),m)*(1+m*u)**2-u*(n*(1+m*u)**2+n*u+1),
             'wall ordering')
    denom=[D,D*(2*m+n),m*n*(m+2*n-3),m*n**2*(m-1)]
    rho=[D,2*n*(2*m-1)/(2*m+n),2*(3*m*n-m-2*n)/(m+2*n-3),2*(2*m+1)]
    tail=m**2*n**2*(m-1)*(m+1)
    polynomial=w*c*(1+n*u)-a*b
    identity(polynomial-sum(denom[j]*(w-rho[j])*u**j for j in range(4))+tail*u**4,'Descartes coefficients')
    identity(rho[1]-rho[0]-(2*m-n)*(n+1)/(2*m+n),'ratio 10')
    xi=m*n*(4*m-n)+2*m*(n-m)-3*n
    identity(rho[2]-rho[1]-2*xi/((2*m+n)*(m+2*n-3)),'ratio 21')
    identity(rho[3]-rho[2]-2*(2*m**2+m*n-4*m+4*n-3)/(m+2*n-3),'ratio 32')
    identity(rho[2].subs(m,1)-1,'vertex coefficient')
    # Independent moment and trace calculation on the three irreducible blocks.
    high=w*L*n/A-1
    low=w*M*n/B-1
    radial=w*(m*L*l*(1-m*t)**2/(m*A)+l*M*m*(1+l*t)**2/(l*B))-1
    identity((m-1)*high+(l-1)*low+radial-(w-D),'Hessian trace')
    identity(radial-(1+l*t)*(1-m*t)*(w*(D-m*l*t*t)/(A*B)-1/((1+l*t)*(1-m*t))),'radial sign')
    for val in [high,low,radial]:
        identity(val.subs(t,0)-(w-D)/D,'center eigenvalue')
    # Equality of the binomial coefficient sums follows by telescoping Pascal.
    for dimension in range(2,121):
        N=dimension+1
        total=(-1)**dimension*(1-N)
        term=lambda j: (-1)**(N-j)*comb(N,j)
        check(1+sum(term(i) for i in range(2,N))==total,'supercritical sum')
        check((-1)**dimension-term(1)==total,'subcritical sum')
        j=dimension//2
        flat=(-1)**(dimension+j)*comb(dimension,j)
        check(flat+sum(term(i) for i in range(2,j+1))==total,'flat sum')
        check(1+sum(comb(N,i) for i in range(2,N))==2**N-N-1,'total count')
    abc={n:5,m:2}
    aa,bb=A.subs(abc),B.subs(abc)
    cubic=9*t**3-6*t**2+13*t-3
    identity(bb**2*(1-2*t)-aa**2*(1+3*t)+20*t**2*cubic,'D4 cubic')
    check(s.discriminant(cubic,t)==-57375,'D4 discriminant')
    check(cubic.subs(t,Q(31,125))<0<cubic.subs(t,Q(249,1000)),'D4 bracket')
    check(all(v<0 for v in s.Poly(polynomial.subs({**abc,w:3}),u).all_coeffs()),'D4 Coulomb no edges')
    def balance(v):
        return bb.subs(t,v)**39*(1-2*v)**20-aa.subs(t,v)**39*(1+3*v)**20
    check([s.sign(balance(v)) for v in (Q(1,200),Q(1,10),Q(1,4))]==[-1,1,-1],'D4 pair')
    return dict(center='alpha q n R^(-alpha-2) (alpha+2-D)/D',
                radial='(B/A)^((alpha+2)/2)=(1+l t)/(1-m t)',
                ratios=list(map(str,rho)),degree='(-1)^(D+floor(D/2)) binom(D,floor(D/2))',
                sum_regression_D=[2,120],D4=dict(alpha1='no edge roots',
                alpha_19_over_10='two per edge',alpha2_cubic=str(cubic),alpha2_origin_index=6))

if __name__=='__main__':
    results=dict(schema='RIESZ_OPEN_STRIKE_V1',kernel='q |x-p|^(-alpha)',
                 coverage='Exact boxes, polynomial identities and finite checks. General proofs in report.',
                 quadrilaterals=quad(),large_alpha=asymptotic(),triangle=triangle(),
                 fourth_derivative=fourth(),fixed_gradient=fixed_gradient(),simplex=simplex())
    payload=(json.dumps(results,sort_keys=True,indent=2,allow_nan=False)+'\n').encode('ascii')
    out=Path(__file__).resolve().with_name('RIESZ_OPEN_STRIKE_CERT.json')
    out.write_bytes(payload)
    print('PASS | 27 quad boxes | triangle + charge cusp | simplex')
    print('CERT_SHA256='+sha256(payload).hexdigest())
