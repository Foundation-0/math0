#include "corpus.h"

#include <stdio.h>
#include <stdlib.h>

void require(bool ok, const char *message)
{
    if (!ok) {
        fprintf(stderr, "native check failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static uint32_t draw(uint32_t n)
{
    static uint32_t state = UINT32_C(0x6b61d42b);
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return state % n;
}

static int pick(int bound)
{
    return (int)draw(2*bound + 1) - bound;
}

static Vec sample(int bound)
{
    int x = pick(bound);
    int y = pick(bound);
    int z = pick(bound);
    return (Vec){x, y, z};
}

static Vec add(Vec a, int k, Vec b)
{
    return (Vec){a.x + k*b.x, a.y + k*b.y, a.z + k*b.z};
}

static int64_t det(Vec a, Vec b, Vec c)
{
    return a.x*(b.y*c.z - b.z*c.y) + a.y*(b.z*c.x - b.x*c.z)
         + a.z*(b.x*c.y - b.y*c.x);
}

static int64_t dot(Vec a, Vec b)
{
    return a.x*b.x + a.y*b.y + a.z*b.z;
}

static bool nonzero(Vec v)
{
    return v.x != 0 || v.y != 0 || v.z != 0;
}

static void triangles(Triple t[6], size_t lane)
{
    Vec a[3], h[3], o;
    do {
        o = sample(3);
        for (int j = 0; j < 3; ++j) {
            a[j] = sample(7);
            int k = (int)draw(3) + 1;
            h[j] = add(a[j], draw(2) ? k : -k, o);
        }
    } while (!det(a[0], a[1], a[2]) || !det(h[0], h[1], h[2])
             || !det(o, a[0], a[1]) || !det(o, a[1], a[2]) || !det(o, a[2], a[0]));
    for (int j = 0; j < 3; ++j) {
        put(&t[j], lane, a[j]);
        put(&t[j+3], lane, h[j]);
    }
}

/* Sample without replacement from the integers [-5,5]. */
static void parameters(int *out, int n)
{
    int pool[11];
    for (int j = 0; j < 11; ++j)
        pool[j] = j - 5;
    for (int j = 0; j < n; ++j) {
        int k = (int)draw(11-j);
        out[j] = pool[k];
        pool[k] = pool[10-j];
    }
}

static void two_lines(Triple t[6], size_t lane)
{
    Vec a, b, s;
    do {
        a = sample(3);
        b = sample(3);
        s = sample(3);
    } while (!det(a, b, s));
    int u[3], v[3];
    parameters(u, 3);
    parameters(v, 3);
    for (int j = 0; j < 3; ++j) {
        put(&t[j], lane, add(a, u[j], s));
        put(&t[j+3], lane, add(b, v[j], s));
    }
}

static void conic(Triple p[6], Triple l[6], size_t lane)
{
    int uv[][2] = {
        {0,1}, {1,0}, {1,1}, {1,-1}, {1,2}, {1,-2}, {2,1}, {2,-1},
        {1,3}, {1,-3}, {3,1}, {3,-1}, {2,3}, {2,-3}, {3,2}, {3,-2}
    };
    for (int j = 0; j < 6; ++j) {
        int k = (int)draw(16-j);
        int u = uv[k][0], v = uv[k][1];
        uv[k][0] = uv[15-j][0];
        uv[k][1] = uv[15-j][1];
        put(&p[j], lane, (Vec){u*u, u*v, v*v});
        put(&l[j], lane, (Vec){v*v, -2*u*v, u*u});
    }
}

static void line_map(Batch *b, size_t lane)
{
    Vec a, s, x, y, z;
    do {
        a = sample(3);
        s = sample(3);
        x = sample(BOUND);
        y = sample(BOUND);
        z = sample(BOUND);
    } while (a.x*s.y == a.y*s.x || !det(x,y,z) || (!x.z && !y.z)
             || dot(x,a)*dot(y,s) == dot(x,s)*dot(y,a));
    int u[4];
    parameters(u, 4);
    for (int j = 0; j < 4; ++j)
        put(&b->point[j], lane, add(a, u[j], s));
    put(&b->row[0], lane, x);
    put(&b->row[1], lane, y);
    put(&b->row[2], lane, z);
}

void generate(Batch *b)
{
    for (size_t i = 0; i < LANES; ++i) {
        Vec a = sample(DET_BOUND/2);
        Vec c = sample(DET_BOUND/2);
        put(&b->det[0], i, a);
        put(&b->det[1], i, c);
        put(&b->det[2], i, add(a, 1, c));
        triangles(b->hex[DESARGUES], i);
        two_lines(b->hex[PAPPUS], i);
        conic(b->hex[PASCAL], b->hex[BRIANCHON], i);
        line_map(b, i);
    }
}

static Vec rotate(Vec v, int steps)
{
    for (int k = 0; k < steps; ++k)
        v = (Vec){v.z, v.x, v.y};
    return v;
}

/* Exercise high halves even before injecting faults. */
void boundary_cases(Batch *b)
{
    const int m = DET_BOUND, n = BOUND;
    put(&b->det[0], 0, (Vec){m, m, -m});
    put(&b->det[1], 0, (Vec){-m, m, m});
    put(&b->det[2], 0, (Vec){0, m, 0});
    put(&b->point[0], 0, (Vec){n, n, n});
    put(&b->point[1], 0, (Vec){n, -n, n});
    put(&b->point[2], 0, (Vec){0, n, 0});
    put(&b->point[3], 0, (Vec){n, 0, n});
    put(&b->row[0], 0, (Vec){n, n, n});
    put(&b->row[1], 0, (Vec){n, -n, n});
    put(&b->row[2], 0, (Vec){0, 0, n});

    /* Rotate a line at infinity and its image independently through all
       nine chart pairs. The shear detects a fourth point off that line. */
    for (int src = 0; src < 3; ++src)
        for (int dst = 0; dst < 3; ++dst) {
            size_t i = 1 + 3*src + dst;
            Vec p[4] = {{1,0,0}, {0,1,0}, {1,1,0}, {1,2+dst,0}};
            Vec h[3] = {{1+src,1,1}, {0,1+dst,0}, {0,0,1}};
            for (int j = 0; j < 4; ++j)
                put(&b->point[j], i, rotate(p[j], src));
            for (int j = 0; j < 3; ++j)
                put(&b->row[(j+dst)%3], i, rotate(h[j], src));
        }
}

static bool in_range(const Triple *p, int count, int m)
{
    for (int j = 0; j < count; ++j)
        for (size_t i = 0; i < LANES; ++i) {
            Vec v = get(&p[j], i);
            if (v.x < -m || v.x > m || v.y < -m || v.y > m || v.z < -m || v.z > m)
                return false;
        }
    return true;
}

bool bounded(const Batch *b)
{
    for (int f = 0; f < FAMILIES; ++f)
        if (!in_range(b->hex[f], 6, BOUND))
            return false;
    return in_range(b->det, 3, DET_BOUND) && in_range(b->point, 4, BOUND)
        && in_range(b->row, 3, BOUND);
}

static void passed(const Test *t, size_t i)
{
    require(t->residual[i] == 0 && t->zero[i] == -1, "identity failed");
}

void check_valid(const Batch *b, const Results *r)
{
    for (size_t i = 0; i < LANES; ++i) {
        passed(&r->det, i);
        require(nonzero(get(&r->product, i)), "undefined line");
        for (int f = 0; f < FAMILIES; ++f) {
            const HexResult *h = &r->hex[f];
            passed(&h->test, i);
            for (int j = 0; j < 3; ++j) {
                Vec m = get(&h->meet[j], i);
                require(nonzero(m) && !dot(m, get(&h->side[j], i))
                        && !dot(m, get(&h->side[j+3], i)), "invalid meet");
            }
        }
        passed(&r->ratio, i);
        require(r->num[i] && r->den[i] && r->num[i] != r->den[i]
                && r->hnum[i] && r->hden[i] && r->hnum[i] != r->hden[i],
                "collapsed ratio");
        require(det(get(&b->row[0], i), get(&b->row[1], i), get(&b->row[2], i)),
                "singular map");
        for (int j = 2; j < 4; ++j)
            require(!det(get(&b->point[0], i), get(&b->point[1], i),
                         get(&b->point[j], i)), "off-line ratio");
    }
}

static void check_negative(const Test *t)
{
    bool high = false, low = false;
    for (size_t i = 0; i < LANES; ++i) {
        require(t->residual[i] && !t->zero[i], "missed negative control");
        high |= t->residual[i] > INT32_MAX;
        low |= t->residual[i] < INT32_MIN;
    }
    require(high && low, "missing wide signed controls");
}

/* Change one input per identity until each is a strict negative control.
   Two lanes also use unconstrained six-tuples to stress large minors. */
void corrupt(Batch *b, Results *r)
{
    for (int attempt = 0; attempt < 64; ++attempt) {
        bool done = true;
        for (size_t i = 0; i < LANES; ++i) {
            if (r->det.zero[i]) {
                Vec c = sample(DET_BOUND);
                if (!i)
                    c = (Vec){DET_BOUND, DET_BOUND, DET_BOUND};
                put(&b->det[2], i, c);
                done = false;
            }
            for (int f = 0; f < FAMILIES; ++f)
                if (r->hex[f].test.zero[i]) {
                    for (int j = 0; j < (i < 2 ? 6 : 1); ++j)
                        put(&b->hex[f][j], i, sample(BOUND));
                    done = false;
                }
            if (r->ratio.zero[i]) {
                put(&b->point[3], i, sample(BOUND));
                done = false;
            }
        }
        if (done) {
            require(r->det.residual[0] == INT64_C(4000000000000000000),
                    "incorrect large determinant");
            check_negative(&r->det);
            check_negative(&r->ratio);
            for (int f = 0; f < FAMILIES; ++f)
                check_negative(&r->hex[f].test);
            return;
        }
        require(bounded(b), "mutated input range");
        scalar(b, r);
    }
    require(false, "mutation did not change a residual");
}
