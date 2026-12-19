#include "natural.h"

#define MAXIMUM (((Int)1 << 55) - 1)
#define RADIX ((Int)1000000000000000000LL)

static Int gcd(Int a, Int b)
{
    while (b) {
        Int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

/* p < 2^55, so both products fit in the signed accumulator. */
static Int modpow(Int g, Int e, Int p)
{
    Int r = 1;
    for (; e; e /= 2) {
        if (e % 2) r = r * g % p;
        g = g * g % p;
    }
    return r;
}

static void primes(Int a, Int b, Int c, Int radical)
{
    Int prime[256], remaining[] = {a, b, c};
    int used[256] = {0};
    int count = (int)bounded(1, 256);
    for (int i = 0; i < count; ++i) {
        Int p = prime[i] = bounded(i ? prime[i-1]+1 : 2, MAXIMUM);
        Int g = bounded(1, p-1);
        int children = (int)bounded(0, 16);
        Int rest = p - 1;
        require(modpow(g, rest, p) == 1);
        int j = 0;
        for (int h = 0; h < children; ++h) {
            Int q = bounded(2, p-1);
            while (j < i && prime[j] < q) ++j;
            require(j < i && prime[j] == q);
            used[j++] = 1;
            int exp = (int)bounded(1, 54);
            while (exp--) {
                require(rest % q == 0);
                rest /= q;
            }
            Int val = modpow(g, (p-1)/q, p);
            require(val && gcd(p, val-1) == 1);
        }
        require(rest == 1);

        /* Recover valuations from the summands, not from the supplied tree. */
        for (int k = 0; k < 3; ++k) {
            int exp = 0;
            while (remaining[k] % p == 0) {
                remaining[k] /= p;
                ++exp;
            }
            require(take() == exp);
            if (exp) {
                used[i] = 1;
                require(radical % p == 0);
                radical /= p;
            }
        }
    }
    require(radical == 1 && remaining[0] == 1 && remaining[1] == 1 && remaining[2] == 1);
    for (int i = 0; i < count; ++i) require(used[i]);
}

/* Translate the colliding pair to 0 and L. In the tangent coordinates
   y -> y+x, a1 = 2, a3 = a6 = 0. See docs/abc.md for the blow-up tests. */
static int tate(Int a, Int b, Int c, Int radical, Int *conductor)
{
    Int L = a % 2 == 0 ? a : b % 2 == 0 ? -b : c;
    Int H = L == a ? b : L == -b ? -a : -b;
    Int a2 = H - L - 1, a4 = -L*H;
    Int t = a4;
    int k = 0;
    while (t % 2 == 0) {
        t /= 2;
        ++k;
    }
    int v = 4 + 2*k, m, scaled = 0;
    if (a4 % 4) {
        m = 2;                           /* III */
    } else if ((a4 / 4) % 2) {
        m = a2 % 4 ? 5 : 6;             /* I0* or I1* */
    } else if (a2 % 4) {
        m = 5;
        for (t = a4 / 4; t % 2 == 0; t /= 2) m += 2;
    } else if (a4 % 16) {
        m = 8;                           /* III* */
    } else {
        scaled = 1;                      /* divide x,y by 4,8 */
        v -= 12;
        m = v ? v : 1;                  /* multiplicative or good */
    }
    int f = v + 1 - m;
    require(0 <= f && f <= 5 && v >= 0);
    *conductor = (radical / 2) << f;
    require(take() == k);
    require(take() == f);
    require(take() == v);
    require(take() == m);
    require(take() == *conductor);
    return scaled;
}

static void discriminant(Nat *out, Int a, Int b, Int c, int scaled)
{
    /* Delta_min = (4abc)^2 or (abc/16)^2. */
    Nat x, y, ab, root;
    if (scaled) {
        if (a % 16 == 0) a /= 16;
        else if (b % 16 == 0) b /= 16;
        else {
            require(c % 16 == 0);
            c /= 16;
        }
    } else {
        a *= 4;
    }
    natural(&x, a);
    natural(&y, b);
    times(&ab, &x, &y);
    natural(&x, c);
    times(&root, &ab, &x);
    times(out, &root, &root);
    for (unsigned i = 0; i < 6; ++i) {
        UInt rem = 0;
        for (unsigned j = out->n; j > 0; --j) {
            UInt cur = (rem << 64) | out->w[j-1];
            out->w[j-1] = (uint64_t)(cur / RADIX);
            rem = cur % RADIX;
        }
        require(take() == (Int)rem);
    }
    for (unsigned j = 0; j < out->n; ++j) require(!out->w[j]);
    times(out, &root, &root);
}

typedef struct { unsigned a, b, c, d; } Bounds;

static Bounds read_bounds(Int y)
{
    Bounds r;
    r.a = (unsigned)bounded(1, 16384);
    r.b = (unsigned)bounded(1, 10000);
    r.c = (unsigned)bounded(1, 16384);
    r.d = (unsigned)bounded(1, 10000);
    unsigned bits = 0;
    for (; y; y /= 2) ++bits;
    require(r.a*bits <= 390000 && r.c*bits <= 390000);
    return r;
}

static void check_bounds(const Nat *x, Int y, Bounds r)
{
    unsigned bits = 64*(x->n-1);
    for (uint64_t w = x->w[x->n-1]; w; w >>= 1) ++bits;
    require(r.b*bits <= 390000 && r.d*bits <= 390000);
    Int gap = (Int)r.b*r.c - (Int)r.a*r.d;
    require(gap >= 0 && gap*1000 <= r.b*r.d);
    int order = power_test(x, r.b, y, r.a);
    if (!gap) require(order == 0);
    else {
        require(order > 0);
        require(power_test(x, r.d, y, r.c) < 0);
    }
}

void abc(void)
{
    Int a = bounded(1, MAXIMUM);
    Int b = bounded(1, MAXIMUM);
    Int c = bounded(1, MAXIMUM);
    require(a+b == c && gcd(a, b) == 1);
    Int radical = bounded(2, ((Int)1 << 120)-1);
    Int conductor;
    int scaled = tate(a, b, c, radical, &conductor);
    Nat delta, sum;
    discriminant(&delta, a, b, c, scaled);
    Bounds q = read_bounds(radical);
    Bounds s = read_bounds(conductor);
    primes(a, b, c, radical);
    natural(&sum, c);
    check_bounds(&sum, radical, q);
    check_bounds(&delta, conductor, s);
}
