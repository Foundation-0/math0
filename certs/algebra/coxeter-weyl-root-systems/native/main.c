#include "e8.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef int64_t root[D];

static void require(bool ok, const char *why)
{
    if (!ok) {
        fprintf(stderr, "native verification failed: %s\n", why);
        exit(EXIT_FAILURE);
    }
}

static int compare_root(const void *left, const void *right)
{
    const int64_t *a = left, *b = right;
    for (int d = 0; d < D; ++d)
        if (a[d] != b[d])
            return a[d] > b[d] ? 1 : -1;
    return 0;
}

static void construct(struct lattice *e)
{
    memset(e, 0, sizeof *e);
    root roots[N] = {{0}};
    int n = 0;
    for (int a = 0; a < D; ++a)
        for (int b = a + 1; b < D; ++b)
            for (int u = -2; u <= 2; u += 4)
                for (int v = -2; v <= 2; v += 4) {
                    roots[n][a] = u;
                    roots[n++][b] = v;
                }
    require(n == 112, "integer count");
    for (int mask = 0; mask < 128; ++mask) {
        int sign = 1;
        for (int d = 0; d < D - 1; ++d) {
            roots[n][d] = (mask >> d) & 1 ? -1 : 1;
            sign *= (int)roots[n][d];
        }
        roots[n++][D - 1] = sign;
    }
    require(n == N, "total count");
    qsort(roots, N, sizeof(root), compare_root);
    for (int k = 0; k < SLOTS; ++k)
        e->table[k] = N;
    int integer = 0, spinor = 0;
    for (int i = 0; i < N; ++i) {
        int64_t key = 0, norm = 0, parity = 1;
        int doubles = 0;
        for (int d = D - 1; d >= 0; --d) {
            int64_t x = roots[i][d];
            require(x == -roots[N - 1 - i][d], "antipodal order");
            doubles += x == 2 || x == -2;
            parity *= x;
            norm += x * x;
            key = key * RADIX + x;
            e->x[d][i] = x;
        }
        require(norm == 8, "root norm");
        integer += doubles == 2;
        spinor += parity == 1;
        e->key[i] = key;
        e->id[i] = i;
        require(e->table[slot(key)] == N, "duplicate root or slot collision");
        e->table[slot(key)] = STRIDE * key + i;
    }

    require(integer == 112 && spinor == 128, "root families and spinor parity");

    /* The first two simple roots precede 2(e2-e1), ..., 2(e7-e6). */
    const root a = {1, -1, -1, -1, -1, -1, -1, 1};
    memcpy(e->simple[0], a, sizeof a);
    e->simple[1][0] = e->simple[1][1] = 2;
    for (int s = 2; s < D; ++s) {
        e->simple[s][s - 2] = -2;
        e->simple[s][s - 1] = 2;
    }
}

/* Replay the certificate using ordinary coordinate arithmetic. In particular,
 * no packed key or hash table is trusted for membership or periodicity. */
static bool replay(const struct lattice *e, const struct result *r)
{
    int simple[D];
    for (int s = 0; s < D; ++s) {
        simple[s] = -1;
        for (int i = 0; i < N; ++i) {
            int d = 0;
            while (d < D && e->simple[s][d] == e->x[d][i])
                ++d;
            if (d == D)
                simple[s] = i;
        }
        if (simple[s] < 0)
            return false;
    }
    for (int i = 0; i < N; ++i) {
        int histogram[5] = {0};
        for (int j = 0; j < N; ++j) {
            int64_t dot = 0;
            for (int d = 0; d < D; ++d)
                dot += e->x[d][i] * e->x[d][j];
            if (dot != r->dot[i][j] || dot % 4 || dot < -8 || dot > 8)
                return false;
            int64_t twice_inner = dot / 2;
            if (twice_inner != -4 && twice_inner != -2 && twice_inner != 0 &&
                twice_inner != 2 && twice_inner != 4)
                return false;
            int64_t q = twice_inner / 2;
            ++histogram[q + 2];
            int64_t k = r->image[i][j];
            if (r->product[i][j] != q * q || k < 0 || k >= N)
                return false;
            if (r->image[i][k] != j)
                return false;
            for (int d = 0; d < D; ++d)
                if (e->x[d][k] != e->x[d][j] - q * e->x[d][i])
                    return false;
        }
        const int expected[5] = {1, 56, 126, 56, 1};
        for (int b = 0; b < 5; ++b)
            if (histogram[b] != expected[b])
                return false;
    }
    for (int i = 0; i < N; ++i) {
        int64_t k = i;
        for (int t = 0; t < H; ++t) {
            for (int s = D - 1; s >= 0; --s)
                k = r->image[simple[s]][k];
            if (r->orbit[t][i] != k || (k == i) != (t == H - 1))
                return false;
            if (t == H / 2 - 1 && k != N - 1 - i)
                return false;
        }
    }
    return true;
}

static bool identical(const struct result *a, const struct result *b)
{
    return !memcmp(a->dot, b->dot, sizeof a->dot) &&
           !memcmp(a->product, b->product, sizeof a->product) &&
           !memcmp(a->image, b->image, sizeof a->image) &&
           !memcmp(a->orbit, b->orbit, sizeof a->orbit);
}

static void mutations(const struct engine *engine, const struct lattice *e,
                      const struct result *reference, struct result *work)
{
    struct lattice bad = *e;
    ++bad.x[0][0];
    require(!engine->pairs(&bad, work), "nonintegral dot accepted");

    bad = *e;
    for (int d = 0; d < D; ++d)
        bad.x[d][1] = bad.x[d][0];
    bad.key[1] = bad.key[0];
    require(!engine->pairs(&bad, work), "extra parallel root accepted");

    bad = *e;
    bad.table[slot(e->key[0])] = N;
    require(!engine->pairs(&bad, work), "missing reflection accepted");
    require(!engine->orbit(&bad, work), "missing orbit point accepted");

    bad = *e;
    memcpy(bad.simple[0], e->simple[1], sizeof(root));
    require(!engine->orbit(&bad, work), "incorrect Coxeter period accepted");

    *work = *reference;
    work->dot[N - 1][0] ^= 1;
    require(!replay(e, work) && !identical(reference, work), "corrupt dot accepted");
    *work = *reference;
    work->product[3][5] ^= 1;
    require(!replay(e, work) && !identical(reference, work), "corrupt product accepted");
    *work = *reference;
    work->image[4][8] ^= 1;
    require(!replay(e, work) && !identical(reference, work), "corrupt reflection accepted");
    *work = *reference;
    work->orbit[H - 1][N - 1] ^= 1;
    require(!replay(e, work) && !identical(reference, work), "corrupt orbit accepted");
}

static void dump(const struct lattice *e, const struct result *r)
{
    for (int j = 0; j < N; ++j)
        for (int d = 0; d < D; ++d)
            printf("%" PRId64 "%c", e->x[d][j], d + 1 == D ? '\n' : ' ');
    for (int i = 0; i < N; ++i)
        for (int j = 0; j < N; ++j)
            printf("%" PRId64 " %" PRId64 " %" PRId64 "\n",
                   r->dot[i][j], r->product[i][j], r->image[i][j]);
    for (int t = 0; t < H; ++t)
        for (int j = 0; j < N; ++j)
            printf("%" PRId64 "\n", r->orbit[t][j]);
    require(fflush(stdout) == 0 && !ferror(stdout), "dump write error");
}

static int compare_time(const void *left, const void *right)
{
    double a = *(const double *)left, b = *(const double *)right;
    return (a > b) - (a < b);
}

static double measure(kernel run, const struct lattice *e, struct result *r)
{
    enum { SAMPLES = 9, REPETITIONS = 32 };
    double elapsed[SAMPLES];
    for (int i = 0; i < SAMPLES; ++i) {
        clock_t start = clock();
        for (int rep = 0; rep < REPETITIONS; ++rep)
            require(run(e, r), "benchmark batch failed");
        clock_t end = clock();
        require(start != (clock_t)-1 && end > start, "timer resolution");
        elapsed[i] = 1e6 * (double)(end - start) / CLOCKS_PER_SEC / REPETITIONS;
    }
    qsort(elapsed, SAMPLES, sizeof(double), compare_time);
    return elapsed[SAMPLES / 2];
}

int main(int argc, char **argv)
{
    bool bench = argc == 2 && !strcmp(argv[1], "--bench");
    bool emit = argc == 2 && !strcmp(argv[1], "--dump");
    if (argc != 1 && !bench && !emit) {
        fprintf(stderr, "usage: %s [--dump|--bench]\n", argv[0]);
        return EXIT_FAILURE;
    }
    static struct lattice e;
    static struct result reference, work, scratch;
    struct engine engines[3];
    int count = available(engines);
    const struct engine *selected = &engines[count - 1];
    construct(&e);

    for (int i = 0; i < count; ++i) {
        const struct engine *engine = &engines[i];
        memset(&work, 0xff, sizeof work);
        require(engine->pairs(&e, &work), "pairs");
        require(engine->orbit(&e, &work), "orbits");
        require(replay(&e, &work), "coordinate replay");
        if (i == 0)
            reference = work;
        require(identical(&reference, &work), "bit mismatch");
        mutations(engine, &e, &work, &scratch);
        if (!emit)
            printf("%s PASS pairs=%d nonparallel=%d orbit_points=%d differing_bits=0 mutations=9\n",
                   engine->name, N * N, N * (N - 2), H * N);
    }
    if (argc == 1)
        require(check_finite(), "finite systems");
    if (emit) {
        /* Dispatch to the widest supported engine for the exported trace. */
        require(selected->pairs(&e, &work) && selected->orbit(&e, &work) &&
                identical(&reference, &work), "trace mismatch");
        dump(&e, &work);
    } else {
        printf("dispatch=%s integer=112 spinor=128 roots=%d\n", selected->name, N);
    }
    if (bench) {
        double scalar_pairs = 0, scalar_orbit = 0;
        for (int i = 0; i < count; ++i) {
            const struct engine *engine = &engines[i];
            double pairs = measure(engine->pairs, &e, &work);
            double orbit = measure(engine->orbit, &e, &work);
            require(identical(&reference, &work), "benchmark output mismatch");
            if (i == 0) {
                scalar_pairs = pairs;
                scalar_orbit = orbit;
            }
            printf("%s median batch CPU us pairs=%.2f (%.2fx) orbit=%.2f (%.2fx)\n",
                   engine->name, pairs, scalar_pairs / pairs, orbit, scalar_orbit / orbit);
        }
    }
    return EXIT_SUCCESS;
}
