/* Exact certificate reader. See verify.py for the record grammar and generators. */
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

typedef __uint128_t U;
typedef uint64_t W;
#define MAXU (~(U)0)
#define SIX_TOP UINT64_C(1000000000000000)
#define INPUT_LIMIT UINT64_C(8589934592)
_Static_assert(DBL_MANT_DIG == 53 && FLT_RADIX == 2 && DBL_MAX_EXP == 1024,
               "negative control needs binary64");

static int cmp(U x, U y) { return (x > y) - (x < y); }

/* Compare m*2^t with z, with h-1 further powers of two on the left.
   When z is bounded the only comparison still needed is against floor(log2 z). */
static int scalar(unsigned h, U t, unsigned m, U z) {
    if (h == 0) return cmp(t, z);
    if (h == 1) {
        if (t >= 128 || m > (MAXU >> (unsigned)t)) return 1;
        return cmp((U)m << (unsigned)t, z);
    }
    if (!z) return 1;
    W high = (W)(z >> 64);
    unsigned k = high ? 127u - __builtin_clzll(high) : 63u - __builtin_clzll((W)z);
    int sub = scalar(h - 1, t, m, k);
    return sub ? sub : cmp((U)1 << k, z);
}

static int cells(unsigned h, U t, unsigned m, unsigned j, U u, unsigned r) {
    while (h > 1 && j > 1) { --h; --j; }
    if (!h) return -scalar(j, u, r, t);
    if (!j) return scalar(h, t, m, u);
    if (h > 1) return -cells(j, u, r, h, t, m);
    /* 2^(t+1) < 3 * 2^t < 2^(t+2). Input tops are strictly below MAXU. */
    U floor_exp = t + (m == 3);
    if (j == 1) {
        int d = cmp(floor_exp, u + (r == 3));
        return d ? d : cmp(m, r);
    }
    int d = scalar(j - 1, u, r, floor_exp);
    return d ? -d : (m == 3);
}

static bool valid(const U *a) {
    return (a[0] == 2 || a[0] == 3) && a[1] >= 2 && a[1] <= 6 &&
           a[2] != MAXU && (a[3] == 1 || (a[3] == 3 && a[1] > 2));
}

static int towers(const U *a, const U *b) {
    int d = cells(a[1]-2, a[2], a[3], b[1]-2, b[2], b[3]);
    return d ? d : cmp(a[0], b[0]);
}

static bool hierarchy(const U *v) {
    U n = v[0], s = v[1];
    if (!n || n > UINT64_MAX || s > 1) return false;
    const U *a = v+2, *b = v+6, *c = v+10;
    return a[0] == 2 && a[1] == 3 && a[2] == 12*(n-s)+90 && a[3] == 1 &&
           b[0] == 3 && b[1] == 4 && b[2] == 50*64000*(n+2*s) && b[3] == 3 &&
           c[0] == 2 && c[1] == 6 && c[2] == SIX_TOP*(n+s) && c[3] == 1 &&
           towers(a,b) < 0 && towers(b,c) < 0 &&
           scalar(1, a[2], 1, (U)1 << (102 - 12*(unsigned)s)) >= 0;
}

static bool overflow_control(const U *v) {
    /* Only the negative control uses floating point or intentional wrap. */
    volatile double two = 2, three = 3;
    double a = pow(two, pow(two, pow(two, 102)));
    double b = pow(three, pow(two, pow(pow(two, pow(pow(two, 64000), 50)), 3)));
    double c = SIX_TOP;
    for (unsigned i = 0; i < 6; ++i) c = pow(two, c);
    W even = 1, odd = 3;
    for (unsigned i = 0; i < 64; ++i) even *= 2;
    for (unsigned i = 0; i < 63; ++i) odd *= odd;
    const U t3[] = {2,3,102,1}, t4[] = {3,4,3200000,3}, t6[] = {2,6,SIX_TOP,1};
    return isinf(a) && a > 0 && a == b && b == c && !(a < b) &&
           v[0] == even && v[1] == odd && v[2] == even &&
           v[3] == (U)(1+towers(t3,t4)) && v[4] == (U)(1+towers(t4,t6));
}

/* Base 2^64 digits, exact 128-bit multiply/add. Only powers below
   2^1024 are accepted after cancelling common exponents. Every carry beyond the array rejects. */
enum { LIMBS = 16 };
typedef struct { W d[LIMBS]; } Wide;

static bool multiply(Wide *x, U y) {
    W hi = (W)(y >> 64), lo = (W)y;
    Wide out = {{0}};
    for (unsigned j = 0; j <= (unsigned)(hi != 0); ++j) {
        U carry = 0;
        for (unsigned i = 0; i < LIMBS-j; ++i) {
            U z = (U)x->d[i]*(j ? hi : lo) + out.d[i+j] + carry;
            out.d[i+j] = (W)z;
            carry = z >> 64;
        }
        if (carry || (j && x->d[LIMBS-1])) return false;
    }
    *x = out;
    return true;
}

static bool times_pow(Wide *x, U y, unsigned p) {
    for (unsigned i = 0; i < p; ++i)
        if (!multiply(x,y)) return false;
    return true;
}

static int wide_cmp(const Wide *x, const Wide *y) {
    for (unsigned i = LIMBS; i-- > 0;)
        if (x->d[i] != y->d[i]) return cmp(x->d[i], y->d[i]);
    return 0;
}

static bool limbs(const Wide *x, const U *claim) {
    Wide y = {{(W)claim[0], (W)(claim[0] >> 64), (W)claim[1], (W)(claim[1] >> 64)}};
    return wide_cmp(x,&y) == 0;
}

static W rad(W n) {
    W r = 1;
    for (W p = 2; p*p <= n; p = (p == 2 ? 3 : p+2)) {
        if (n%p) continue;
        r *= p;
        do { n /= p; } while (n%p == 0);
    }
    return r*n;
}

static bool primitive(const U *v) {
    if (!v[0] || !v[1] || v[0] >= INPUT_LIMIT || v[1] >= INPUT_LIMIT ||
        v[0]+v[1] >= INPUT_LIMIT) return false;
    W a = v[0], b = v[1];
    while (b) { W rem = a%b; a = b; b = rem; }
    return a == 1 && v[2] == (U)rad(v[0])*rad(v[1])*rad(v[0]+v[1]);
}

static bool quality(const U *v) {
    if (!primitive(v) || !v[3] || !v[4] || v[3] > 10 || v[4] > 16) return false;
    W p = v[3], q = v[4], g = p, d = q;
    while (d) { W rem = g%d; g = d; d = rem; }
    p /= g; q /= g;
    U c = v[0]+v[1], r = v[2];
    if (p <= 3 && q <= 3 && r < ((U)1<<42)) {
        U x = p == 1 ? c : p == 2 ? c*c : c*c*c;
        U y = q == 1 ? r : q == 2 ? r*r : r*r*r;
        return v[5] == (U)(1+cmp(x,y));
    }
    Wide x = {{1}}, y = {{1}};
    return times_pow(&x,c,p) && times_pow(&y,r,q) && v[5] == (U)(1+wide_cmp(&x,&y));
}

static bool frey(const U *v) {
    if (!primitive(v) || v[6] != 6) return false;
    W a = v[0], b = v[1], c = a+b;
    W even = !(a&1) ? a : !(b&1) ? b : c;
    unsigned k = __builtin_ctzll(even);
    /* Residue of the odd parameter after translating colliding roots. */
    W h = !(a&1) ? b%4 : !(b&1) ? 4-a%4 : 4-b%4;
    bool scale = k >= 4 && h == 1;
    unsigned ord = 4 + 2*k - (scale ? 12 : 0);
    unsigned components = k == 1 ? 2 : h == 3 ? 2*k+1 :
                          k == 2 ? 6 : k == 3 ? 8 : k == 4 ? 1 : ord;
    unsigned f = ord+1-components;
    U n = (v[2]/2) << f;
    if (v[3] != k || v[4] != f || v[5] != n) return false;
    U abc = (U)a*b*c;
    if (abc < ((U)1 << 62) && n < ((U)1 << 21)) {
        U raw = 16*abc*abc, minimal = raw >> (scale ? 12 : 0);
        U n3 = n*n*n, n6 = n3*n3;
        return v[7] == raw && !v[8] && v[9] == minimal && !v[10] &&
               v[11] == n6 && !v[12] && v[13] == (U)(1+cmp(minimal,n6));
    }
    Wide raw = {{1}}, minimal = {{1}}, n6 = {{1}};
    return times_pow(&raw,4*abc,2) && limbs(&raw,v+7) &&
           times_pow(&minimal,scale ? abc/16 : 4*abc,2) && limbs(&minimal,v+9) &&
           times_pow(&n6,n,6) && limbs(&n6,v+11) &&
           v[13] == (U)(1+wide_cmp(&minimal,&n6));
}

static bool crossing(const U *v) {
    if (v[0] > 1 || !v[1] || v[1] > ((U)1 << 36)) return false;
    Wide x = {{1}}, y = {{1}}, threshold = {{1}};
    unsigned power = v[0] ? 4 : 27;
    if (v[0]) {
        if (!times_pow(&x,11,25) || !times_pow(&y,11,25) ||
            !times_pow(&threshold,500,25)) return false;
    } else {
        threshold.d[0] = 0;
        threshold.d[800 / 64] = (W)1 << (800 % 64);
    }
    return times_pow(&x,v[1]-1,power) && times_pow(&y,v[1],power) &&
           wide_cmp(&x,&threshold) <= 0 && wide_cmp(&y,&threshold) > 0;
}

/* The reviewed rows in lexicographic filename order. The Python audit
   additionally checks the complete digest and the signature anchors. */
static bool statement(const U *v) {
    static const unsigned lines[41] = {
        89, 51, 72, 62, 331, 228, 428, 194, 142, 26,
        124, 433, 123, 126, 55, 29, 104, 77, 65, 16,
        39, 284, 21, 312, 381, 72, 58, 113, 245, 787,
        215, 183, 195, 255, 90, 104, 75, 118, 390, 315,
        397,
    };
    static const unsigned code[41] = {[1]=3, [3]=1, [19]=2, [22]=4};
    return v[0] < 41 && v[1] == code[v[0]] && v[2] == lines[v[0]] && v[3] == 1;
}

enum { NODES = 7 };
static bool diagram(const U *v) {
    /* Weaker predicates have larger truth sets. These are the required
       proper containments and no other pairs are comparable. */
    static const unsigned strict[NODES] = {6,4,0,32,96,0,0};
    unsigned reach[NODES];
    for (unsigned i = 0; i < NODES; ++i) {
        if (v[i] >= (1u << NODES)) return false;
        reach[i] = (unsigned)v[i];
    }
    for (unsigned k = 0; k < NODES; ++k)
        for (unsigned i = 0; i < NODES; ++i)
            if (reach[i] & (1u<<k)) reach[i] |= reach[k];
    for (unsigned i = 0; i < NODES; ++i) {
        if ((reach[i] & (1u<<i)) || reach[i] != strict[i]) return false;
        for (unsigned j = 0; j < NODES; ++j)
            if ((v[i] & (1u<<j)) && (v[i] & reach[j])) return false;
    }
    return true;
}

typedef struct { char kind; unsigned size; U v[14]; } Record;

static bool verify(const Record *rec) {
    const U *v = rec->v;
    unsigned n = rec->size;
    switch (rec->kind) {
    case 'T': return n == 9 && valid(v) && valid(v+4) && v[8] == (U)(1+towers(v,v+4));
    case 'H': return n == 14 && hierarchy(v);
    case 'O': return n == 5 && overflow_control(v);
    case 'S': return n == 4 && statement(v);
    case 'D': return n == NODES && diagram(v);
    case 'Q': return n == 6 && quality(v);
    case 'F': return n == 14 && frey(v);
    case 'R': return n == 2 && crossing(v);
    default: return false;
    }
}

/* Decimal, non-negative, one space between fields, newline terminated. */
static bool parse(Record *rec, const char *s) {
    if (!*s) return false;
    rec->size = 0;
    rec->kind = *s++;
    if (!strchr("THOSDQFR",rec->kind)) return false;
    while (*s == ' ') {
        ++s;
        if (*s < '0' || *s > '9' || rec->size >= 14) return false;
        U value = 0;
        do {
            unsigned digit = (unsigned)(*s++ - '0');
            if (value > (MAXU-digit)/10) return false;
            value = value*10+digit;
        } while (*s >= '0' && *s <= '9');
        rec->v[rec->size++] = value;
    }
    return *s == '\n' && !s[1];
}

static int bench(const Record *batch, unsigned n) {
    if (!n) return 2;
    const unsigned passes = 1 + 32000000/n;
    W accepted = 0;
    clock_t start = clock();
    for (unsigned j = 0; j < passes; ++j)
        for (unsigned i = 0; i < n; ++i) accepted += verify(&batch[i]);
    clock_t elapsed = clock()-start;
    if (elapsed <= 0) return 2;
    W total = (W)n*passes;
    W rate = total*CLOCKS_PER_SEC/(W)elapsed;
    printf("%" PRIu64 " checks, %" PRIu64 " accepted, %" PRIu64 " checks/s\n",
           total, accepted, rate);
    return 0;
}

int main(int argc, char **argv) {
    bool timing = argc == 2 && !strcmp(argv[1],"--bench");
    if (argc != 1 && !timing) return 2;
    static Record batch[4096];
    unsigned used = 0;
    char buf[1024];
    while (fgets(buf,sizeof buf,stdin)) {
        if (used >= 4096 || !parse(&batch[used],buf)) return 2;
        if (timing) ++used;
        else printf("[\"%c\",%d]\n",batch[0].kind,(int)verify(batch));
    }
    if (ferror(stdin) || fflush(stdout)) return 2;
    return timing ? bench(batch,used) : 0;
}
