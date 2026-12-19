/* Projective coordinates (X/Z, Y/Z) for (x,2y+1). The second summand
   in each addition is an integral generator, possibly negated. */
typedef struct { i128 X, Y, Z; } MPoint;
typedef struct { int x, y, multiple; } Generator;

static MPoint m_add(Model a, MPoint p, Generator gen, int sign)
{
    i128 x=gen.x, w=sign*(2*gen.y+1);
    if (!p.Z) return (MPoint){x,w,1};
    i128 n, d;
    if (p.X == x*p.Z) {
        if (p.Y == -w*p.Z) return (MPoint){0,1,0};
        check(p.Y == w*p.Z, "tangent input");
        n = x*(3*x+2*a.a2)+a.a4;
        d = w;
    } else {
        n = p.Y - w*p.Z;
        d = 2*(p.X - x*p.Z);
    }
    i128 Z = d*d*p.Z;
    i128 X = n*n*p.Z - d*d*p.X - (a.a2+x)*Z;
    i128 Y = 2*n*(x*Z-X) - w*d*Z;
    i128 g = common(common(X*d,Y),Z*d) * (d<0 ? -1 : 1);
    MPoint q={X*d/g,Y/g,Z*d/g};
    check(magnitude(q.X) < (1<<24) && magnitude(q.Y) < (1<<24) &&
          q.Z>0 && q.Z < (1<<24), "projective range");
    i128 r=q.X, s=q.Z;
    check(q.Y*q.Y*s == 4*r*(r*(r+a.a2*s)+a.a4*s*s)+(4*a.a6+1)*s*s*s,
          "projective group law");
    return q;
}

static void m_lutz(const char *name, Model a, Generator gen)
{
    int x=gen.x, y=gen.y;
    check(y*(y+1) == ((x+a.a2)*x+a.a4)*x+a.a6, "generator equation");
    MPoint p={0,1,0};
    for (int i=0; i<gen.multiple; ++i) p=m_add(a,p,gen,1);
    check(p.Z > 0 && (36*p.X)%p.Z, "Nagell-Lutz");
    i128 X=36*p.X+12*a.a2*p.Z, Y=108*p.Y;
    Inv z=invariants(a);
    check(Y*Y*p.Z == X*X*X - 27*z.c4*X*p.Z*p.Z - 54*z.c6*p.Z*p.Z*p.Z,
          "short cubic");
    i128 g=common(p.X,p.Z), h=common(p.Y-p.Z,2*p.Z);
    emit("lutz %s %d %d %d %d %d %d %d\n",name,x,y,gen.multiple,
         (int)(p.X/g),(int)(p.Z/g),(int)((p.Y-p.Z)/h),(int)(2*p.Z/h));
}

static int m_eval(Model a, int x)
{
    return ((x+2*a.a2)*x + 4*a.a4)*x + 8*a.a6 + 2;
}

static int m_prime(int n)
{
    for (int d=2; d*d<=n; ++d) if (n%d==0) return 0;
    return n>=2;
}

/* Evaluate the dual of the quotient by principal ideal relations.
   A character is a bit vector orthogonal to each relation. */
static void m_class(const char *name, Model a, int rank)
{
    int D=(int)invariants(a).delta;
    check(a.a1==0 && a.a3==1 && m_prime(D) && D%2 && (m_eval(a,0)%4)==2,
          "cubic field hypotheses");
    int B=0;
    while (81*(B+1)*(B+1) <= 16*D) ++B;
    int primes[16], roots[16], rel[32], n=0, r=0;
    for (int q=2; q<=B; ++q) {
        if (!m_prime(q)) continue;
        int start=n;
        for (int t=0; t<q; ++t) {
            if (m_eval(a,t)%q) continue;
            check(n<16,"ideal array");
            primes[n]=q;
            roots[n++]=t;
        }
        if (q==2 || n-start==3)
            rel[r++]=(1<<n)-(1<<start);
    }
    const int shifts[][9]={{0},{1},{-1,1,3,-5,5,-8,9,-18,0}};
    const int length[]={0,1,9};
    for (int j=0; j<length[rank-1]; ++j) {
        int x=shifts[rank-1][j], norm=abs(m_eval(a,x)), mask=0;
        check(norm>0,"nonzero norm");
        while (norm>1) {
            int i=0;
            while (i<n && (norm%primes[i] || (x-roots[i])%primes[i])) ++i;
            check(i<n,"norm factor");
            norm/=primes[i];
            mask ^= 1<<i;
        }
        rel[r++]=mask;
    }
    int count=0;
    for (int ch=0; ch<(1<<n); ++ch) {
        int ok=1;
        for (int j=0; j<r; ++j) {
            int parity=0;
            for (int v=ch&rel[j]; v; v&=v-1) parity ^= 1;
            if (parity) ok=0;
        }
        count+=ok;
    }
    int free_bits=0;
    while ((1<<free_bits)<count) ++free_bits;
    int cut=m_eval(a,1)==-1 && m_eval(a,0)>0;
    check((1<<free_bits)==count && free_bits+2-cut==rank,"rank upper bound");
    emit("class %s %d %d %d %d %d",name,B,n,n-free_bits,cut,rank);
    for (int j=0; j<r; ++j) emit(" %d",rel[j]);
    emit("\n");
}

/* Homogeneous duplication from the completed cubic, without y. */
static i128 m_double(Model a, i128 *u, i128 *v)
{
    i128 x=*u, z=*v, c=4*a.a6+1;
    i128 d=x*x-a.a4*z*z;
    *u = d*d - c*(2*x+a.a2*z)*z*z*z;
    *v = z*(4*x*(x*(x+a.a2*z)+a.a4*z*z)+c*z*z*z);
    return magnitude(*u)>magnitude(*v) ? magnitude(*u) : magnitude(*v);
}

static void m_distortion(Model a)
{
    i128 c=magnitude(4*a.a6+1), h=magnitude(a.a4);
    check((1+h)*(1+h) + c*(2+magnitude(a.a2)) <= 128 &&
          4*(1+magnitude(a.a2)+h) + c <= 128,"coefficient norm");
    /* Check both edges at spacing 1/4096, with slack for the derivative. */
    i128 m=4096;
    for (int j=-4096; j<=4096; ++j) {
        i128 u=m, v=j, x=j, z=m;
        i128 required=m*m*m*(m/4+256);
        check(m_double(a,&u,&v)>=required && m_double(a,&x,&z)>=required,
              "duplication distortion");
    }
}

static int m_bits(Model a, MPoint p, int steps)
{
    i128 g=common(p.X,p.Z), H=0;
    check(p.Z>0 && g>0,"height at infinity");
    i128 x=p.X/g, v=p.Z/g;
    for (int i=0; i<steps; ++i) {
        check(magnitude(x)<((i128)1<<29) && v>0 && v<((i128)1<<29), "quartic range");
        H=m_double(a,&x,&v);
        check(common(x,v)==1 && v>0,"duplication gcd");
    }
    int bits=0;
    for (; H; H/=2) ++bits;
    return bits;
}

static void m_heights(const char *name, Model a, const Generator *P, int rank)
{
    m_distortion(a);
    int margin[3], trace=0;
    MPoint gen[3];
    for (int i=0; i<rank; ++i) {
        gen[i]=m_add(a,(MPoint){0,1,0},P[i],1);
        int b=m_bits(a,gen[i],3);
        margin[i]=3*b-5;
        trace += 3*b+7;
        emit("height %s %d %d %d %d 192\n",name,i,i,margin[i],3*b+7);
    }
    for (int i=0; i<rank; ++i) {
        for (int j=i+1; j<rank; ++j) {
            int plus=m_bits(a,m_add(a,gen[i],P[j],1),2);
            int minus=m_bits(a,m_add(a,gen[i],P[j],-1),2);
            int mid=3*(plus-minus);
            int radius=12;
            emit("height %s %d %d %d %d 192\n",name,i,j,mid-radius,mid+radius);
            int bound=abs(mid)+radius;
            if (rank==2) {
                check(margin[0]*margin[1]>bound*bound,"height determinant");
            } else {
                margin[i]-=bound;
                margin[j]-=bound;
            }
        }
    }
    for (int i=0; i<rank; ++i) check(margin[i]>0,"nonpositive pairing");
    check(trace<1024,"coset height");
}

static void m_small(const char *name, Model a, const Generator *P, int rank)
{
    /* A preimage for each possible small x. Missing entries are zeros. */
    static const int coeff[3][7][3]={
        {{0},{0},{3},{1},{2},{4},{0}},
        {{0},{1,2},{1},{0,1},{1,1},{0},{0,2}},
        {{1,1},{1,-1},{0,1,1},{0,0,1},{1},{0,1},{1,0,1}}
    };
    for (int x=-3; x<=3; ++x) {
        int d=4*((x*x+a.a2*x+a.a4)*x+a.a6)+1;
        int w=1;
        while (w*w<d) w+=2;
        if (w*w!=d) continue;
        MPoint q={0,1,0};
        emit("small %s %d",name,x);
        for (int i=0; i<rank; ++i) {
            int k=coeff[rank-1][x+3][i];
            emit(" %d",k);
            for (int j=0; j<abs(k); ++j) q=m_add(a,q,P[i],k>0 ? 1 : -1);
        }
        check(q.Z && q.X==x*q.Z && magnitude(q.Y)==w*q.Z,"coset representative");
        emit("\n");
    }
}

static void mordell_rows(void)
{
    static const Generator basis[3][3]={
        {{0,0,8}},{{-1,1,3},{0,0,4}},{{1,0,3},{2,0,3},{0,2,2}}
    };
    for (int rank=1; rank<=3; ++rank) {
        const char *name=curves[4+rank].name;
        Model a=curves[4+rank].a;
        const Generator *P=basis[rank-1];
        for (int i=0; i<rank; ++i) m_lutz(name,a,P[i]);
        m_class(name,a,rank);
        m_heights(name,a,P,rank);
        m_small(name,a,P,rank);
        emit("basis %s %d 1\n",name,rank);
    }
}
