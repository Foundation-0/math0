/* Closed intervals in units of 2^-100. Every operation rounds out. */
typedef struct { i128 l, h; } Interval;
static const i128 S = (i128)1 << 100;

static Interval cm_exact(i128 x) { return (Interval){x, x}; }
static Interval cm_add(Interval a, Interval b)
{
    return (Interval){a.l + b.l, a.h + b.h};
}

static Interval cm_scale(Interval a, int k)
{
    return k < 0 ? (Interval){a.h*k, a.l*k} : (Interval){a.l*k, a.h*k};
}

static Interval cm_div(Interval a, int k)
{
    return (Interval){a.l/k - (a.l%k < 0), a.h/k + (a.h%k > 0)};
}

/* floor(x*y/S) with base-2^50 limbs. */
static i128 cm_floor(i128 x, i128 y)
{
    i128 w = (i128)1 << 50;
    i128 a = magnitude(x), b = magnitude(y);
    check(a <= 256*S && b <= 256*S, "interval overflow guard");
    i128 cross = (a/w)*(b%w) + (b/w)*(a%w);
    i128 low = (cross%w)*w + (a%w)*(b%w);
    i128 high = (a/w)*(b/w) + cross/w + low/S;
    return (x < 0) != (y < 0) ? -high - (low%S != 0) : high;
}

static Interval cm_mul(Interval a, Interval b)
{
    i128 x[] = {a.l,a.h}, y[] = {b.l,b.h};
    Interval out = {cm_floor(a.l,b.l), -cm_floor(-a.l,b.l)};
    for (int i=0; i<2; ++i) {
        for (int j=0; j<2; ++j) {
            i128 l = cm_floor(x[i],y[j]), h = -cm_floor(-x[i],y[j]);
            if (l < out.l) out.l = l;
            if (h > out.h) out.h = h;
        }
    }
    return out;
}

static Interval cm_atan(int k)
{
    Interval p = cm_div(cm_exact(S), k), sum = {0, 1};
    for (int i=0; i<26; ++i) {
        sum = cm_add(sum,cm_scale(cm_div(p,2*i+1), i%2 ? -1 : 1));
        p = cm_div(p,k*k);
    }
    /* First omitted term is positive and smaller than 2^-100. */
    return sum;
}

static Interval cm_argument(int d)
{
    i128 l=0, h=16*S;
    while (l+1 < h) {
        i128 m=(l+h)/2;
        if (cm_floor(m,m) < d*S) l=m;
        else h=m;
    }
    Interval pi = cm_add(cm_scale(cm_atan(5),16),cm_scale(cm_atan(239),-4));
    return cm_div(cm_mul(pi,(Interval){l,h}),64);
}

/* Return exp(64*x) / 2^e, with e chosen to keep mantissas small. */
static Interval cm_exp(Interval x, int *e)
{
    Interval z = cm_exact(S);
    check(x.l > -S && x.h < S, "exponential domain");
    for (int i=36; i; --i)
        z = cm_add(cm_exact(S), cm_div(cm_mul(x,z),i));
    z = cm_add(z,(Interval){-1,1});
    *e=0;
    for (int i=0; i<6; ++i) {
        z = cm_mul(z,z);
        *e *= 2;
        if (z.h > 2*S) {
            z = cm_div(z,2);
            ++*e;
        }
    }
    return z;
}

static void cm_isolate(int d, i64 j)
{
    int forms=0;
    for (int a=1; 3*a*a<=d; ++a) {
        for (int b=-a+1; b<=a; ++b) {
            int c = (d+b*b)/(4*a);
            if (4*a*c-b*b == d && (a<c || (a==c && b>=0)) &&
                common(common(a,b),c)==1) ++forms;
        }
    }
    check(forms == 1, "class number");
    Interval x = cm_argument(d);
    int e, tiny, sign = d%2 ? -1 : 1;
    Interval t = cm_scale(cm_exp(x,&e),sign);
    Interval q = cm_scale(cm_exp(cm_scale(x,-1),&tiny),sign);
    check(!tiny && e>=0 && e<80 && q.l*200 > -S && q.h*200 < S, "nome");
    Interval E = cm_exact(S), D = cm_exact(S), power = q;
    for (int n=1; n<=20; ++n) {
        int sigma=0;
        for (int i=1; i<=n; ++i) if (!(n%i)) sigma += i*i*i;
        E = cm_add(E,cm_scale(power,240*sigma));
        D = cm_mul(D,cm_add(cm_exact(S),cm_scale(power,-1)));
        power = cm_mul(power,q);
    }
    /* Bounds for the Eisenstein tail and the omitted product factors. */
    E = cm_add(E,(Interval){-1,1});
    D = cm_add(D,(Interval){-1,1});
    Interval product = cm_exact(S);
    for (int k=0; k<24; ++k) product = cm_mul(product,D);
    Interval numerator = cm_mul(t,cm_mul(E,cm_mul(E,E)));
    i128 unit = (i128)1 << (99-e);
    Interval left = cm_mul(cm_exact((2*(i128)j-1)*unit),product);
    Interval right = cm_mul(cm_exact((2*(i128)j+1)*unit),product);
    check(product.l > 0 && left.h < numerator.l && numerator.h < right.l,
          "singular modulus");
}

static void cm_factor(i64 x)
{
    if (!x) { emit("0"); return; }
    if (x < 0) { emit("-"); x = -x; }
    if (x == 1) { emit("1"); return; }
    int first=1;
    for (int p=2; x>1; ++p) {
        check(p <= 1000, "unfactored residue");
        if (x%p) continue;
        int k=0;
        do { ++k; x/=p; } while (!(x%p));
        emit("%s%d^%d",first ? "" : "*",p,k);
        first=0;
    }
}

static const struct { int d, a; i64 b; } cm_models[] = {
    {3,0,1}, {4,-1,0}, {7,-35,98}, {8,-30,56}, {11,-264,1694},
    {12,-15,22}, {16,-11,14}, {19,-152,722}, {27,-120,506},
    {28,-595,5586}, {43,-3440,77658}, {67,-29480,1948226},
    {163,-8697680,9873093538LL}
};

static void cm_rows(void)
{
    for (size_t i=0; i<LENGTH(cm_models); ++i) {
        int d=cm_models[i].d, a=cm_models[i].a;
        i64 b=cm_models[i].b;
        Inv z=invariants((Model){0,0,0,a,b});
        i128 cube=z.c4*z.c4*z.c4;
        check(cube%z.delta == 0 && magnitude(cube/z.delta) <= INT64_MAX-1728 &&
              magnitude(z.delta) <= INT64_MAX, "CM range");
        i64 j = (i64)(cube/z.delta);
        cm_isolate(d,j);
        emit("cm %d %d %" PRId64,-d,a,b);
        i128 values[]={z.b2,z.b4,z.b6,z.b8,z.c4,z.c6,z.delta,j};
        for (size_t k=0; k<LENGTH(values); ++k) {
            check(magnitude(values[k])<=INT64_MAX,"CM invariant range");
            emit(" %" PRId64,(i64)values[k]);
        }
        emit(" ");
        cm_factor(j);
        emit(" ");
        cm_factor(j-1728);
        emit("\n");
    }
}
