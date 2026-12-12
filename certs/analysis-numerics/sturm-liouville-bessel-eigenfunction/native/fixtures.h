/* Closed input domain. The program never accepts external numbers.
 * |b*d-a*w| <= 14 and (b*p)^2 <= 16, hence the absolute sum of
 * matching products for k sites is bounded by 16^k <= 2^48.
 * |Lu| <= 70, so |<Lu,v>-<u,Lv>| <= 12*2*70*7.
 *
 * For the sphere, R0=1, R1=24, R[j+1]=(2j+1)*8*R[j]+256*R[j-1]
 * majorizes the absolute coefficient sums of both scaled polynomials
 * evaluated at the maximum magnitudes. R5=184385536. Derivatives
 * cost at most another 8*j, so even (8*5+16)*R5^2 < 2^61 bounds
 * the sum of absolute Wronskian products. */
enum { BATCH = 256, N = 12, M = 5 };
typedef int64_t Row[BATCH];
typedef struct {
    int n;
    Row a, b, p[N+1], q[N], w[N], u[N+2], v[N+2];
} Chain;
typedef struct {
    Row minor[N], count, green, residual;
} Spectrum;
typedef struct {
    int m;
    Row a, b;
} Point;
typedef struct {
    Row p, q, dp, dq, w;
} Pair;

enum fault { OK, BAD_MINOR, BAD_COUNT, BAD_FLUX, BAD_ORDER, BAD_DERIVATIVE, BAD_SIGN };

static int64_t sample(uint32_t *state, int range)
{
    *state = *state * UINT32_C(1664525) + UINT32_C(1013904223);
    return (*state >> 8) % (uint32_t)range;
}

static void make_chain(Chain *c, int n)
{
    c->n = n;
    uint32_t state = (uint32_t)n;
    for (int i = 0; i < BATCH; ++i) {
        c->a[i] = sample(&state, 7) - 1;
        c->b[i] = sample(&state, 2) + 1;
        for (int j = 0; j <= n; ++j)
            c->p[j][i] = sample(&state, 2) + 1;
        for (int j = 0; j < n; ++j) {
            c->q[j][i] = sample(&state, 5) - 2;
            c->w[j][i] = sample(&state, 2) + 1;
        }
        for (int j = 0; j < n+2; ++j) {
            c->u[j][i] = sample(&state, 15) - 7;
            c->v[j][i] = sample(&state, 15) - 7;
        }
        /* Force alternating zeros in lane 0 and large minors in lane 1. */
        if (i < 2) {
            c->a[i] = i == 0 ? 2 : -1;
            c->b[i] = i+1;
            for (int j = 0; j <= n; ++j)
                c->p[j][i] = i+1;
            for (int j = 0; j < n; ++j) {
                c->w[j][i] = i+1;
                c->q[j][i] = 2*i;
            }
        }
        if (i % 4 != 0) {
            /* Dirichlet, Neumann and a separated Robin condition. */
            int multiplier = i % 4 == 1 ? 0 : (i % 4 == 2 ? 1 : -1);
            c->u[0][i] = multiplier*c->u[1][i];
            c->v[0][i] = multiplier*c->v[1][i];
            c->u[n+1][i] = multiplier*c->u[n][i];
            c->v[n+1][i] = multiplier*c->v[n][i];
        }
    }
}

static void make_point(Point *z, int m)
{
    z->m = m;
    for (int i = 0; i < BATCH; ++i) {
        z->a[i] = i == BATCH-1 ? 8 : i%17 - 8;
        z->b[i] = i/17 + 1;
    }
}

/* Expand the determinant into all disjoint adjacent transpositions.
 * Accumulate each signed product individually, without a minor table. */
static int64_t expansion(const Chain *c, int i, int j, int k, int64_t product)
{
    if (j == k)
        return product;
    int64_t diag = c->p[j][i] + c->q[j][i] + c->p[j+1][i];
    int64_t factor = diag*c->b[i] - c->w[j][i]*c->a[i];
    int64_t sum = expansion(c, i, j+1, k, product*factor);
    if (j+1 < k) {
        int64_t off = c->b[i]*c->p[j+1][i];
        sum += expansion(c, i, j+2, k, -product*off*off);
    }
    return sum;
}

/* Exact scalar congruence. A zero pivot and its neighbor make an
 * indefinite 2 by 2 block with zero trailing Schur correction.
 * A zero final pivot contributes no negative eigenvalue. */
static int64_t inertia(const Chain *c, int i)
{
    int64_t count = 0, num = 1, den = 0;
    for (int j = 0; j < c->n; ++j) {
        int64_t diagonal = c->b[i]*(c->p[j][i] + c->p[j+1][i] + c->q[j][i]);
        int64_t edge = c->b[i]*c->p[j][i];
        int64_t pivot = (diagonal - c->a[i]*c->w[j][i])*num - edge*edge*den;
        if (pivot == 0) {
            ++j;
            count += j < c->n;
            num = 1;
            den = 0;
        } else {
            count += (pivot < 0) != (num < 0);
            den = num;
            num = pivot;
        }
    }
    return count;
}

static void reference_chain(const Chain *c, Spectrum *s)
{
    int n = c->n;
    for (int i = 0; i < BATCH; ++i) {
        for (int k = 1; k <= n; ++k)
            s->minor[k-1][i] = expansion(c, i, 0, k, 1);
        s->count[i] = inertia(c, i);
        int64_t left = c->u[0][i]*c->v[1][i] - c->v[0][i]*c->u[1][i];
        int64_t right = c->u[n][i]*c->v[n+1][i] - c->v[n][i]*c->u[n+1][i];
        s->green[i] = c->p[n][i]*right - c->p[0][i]*left;
        s->residual[i] = 0;
    }
}

static int64_t power(int64_t x, int n)
{
    int64_t value = 1;
    for (int i = 0; i < n; ++i)
        value *= x;
    return value;
}

static int64_t factorial(int n)
{
    int64_t value = 1;
    for (int i = 2; i <= n; ++i)
        value *= i;
    return value;
}

/* P+iQ = sum_r i^(r-m) (m+r)! z^r / (2^r r! (m-r)!).
 * Apply -z^2 d/dz termwise. The Wronskian uses its closed constant. */
static void reference_sphere(const Point *z, Pair *r)
{
    int m = z->m;
    for (int i = 0; i < BATCH; ++i) {
        int64_t a = z->a[i], b = z->b[i];
        int64_t value[2] = {0}, derivative[2] = {0};
        for (int k = 0; k <= m; ++k) {
            int phase = (k-m+8)%4;
            int64_t coefficient = factorial(m+k)/(power(2,k)*factorial(k)*factorial(m-k));
            int64_t term = coefficient*power(a,k)*power(b,m-k);
            if (phase >= 2)
                term = -term;
            value[phase%2] += term;
            derivative[phase%2] -= k*a*term;
        }
        r->p[i] = value[0];
        r->q[i] = value[1];
        r->dp[i] = derivative[0];
        r->dq[i] = derivative[1];
        r->w[i] = (m%2 ? 1 : -1)*power(b,2*m+1);
    }
}
