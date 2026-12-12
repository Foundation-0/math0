#define _POSIX_C_SOURCE 200809L

#include "kernels.h"
#include "fixtures.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define LENGTH(a) (sizeof(a) / sizeof((a)[0]))
#define CHECK(condition) do { if (!(condition)) { \
    fprintf(stderr, "native check failed at line %d: %s\n", __LINE__, #condition); \
    exit(EXIT_FAILURE); \
} } while (0)

typedef struct {
    const Solid *solid;
    size_t n;
    Points p;
} Block;

static const Kernels *impl[3];
static size_t nimpl, nblocks, npoints;
static Block *blocks;
static unsigned rejected;

static int bounded(int64_t x)
{
    return -LIMIT <= x && x <= LIMIT;
}

/* Reject out-of-domain fixtures before arithmetic, allocation or dispatch. */
static size_t box_size(const Solid *s)
{
    if (s->t < 1 || s->t > MAX_T || s->nplanes < 4 || s->nplanes > 16 ||
        !bounded(s->closed) || s->interior < 0 || s->interior > s->closed ||
        s->c6[0] != 6 || s->h[0] != 1 || (s->t == 1 && s->h[3] != s->interior))
        return 0;
    int64_t volume6 = 0;
    for (int j = 0; j < 4; j++) {
        if (!bounded(s->c6[j]) || !bounded(s->h[j]) || s->h[j] < 0)
            return 0;
        volume6 += s->h[j];
    }
    if (volume6 != s->c6[3])
        return 0;
    for (int j = 0; j < s->nplanes; j++) {
        for (int k = 0; k < 4; k++)
            if (!bounded(s->planes[j][k]))
                return 0;
        if (!s->planes[j][0] && !s->planes[j][1] && !s->planes[j][2])
            return 0;
    }
    size_t n = 1;
    for (int j = 0; j < 3; j++) {
        if (!bounded(s->lo[j]) || !bounded(s->hi[j]) || s->hi[j] <= s->lo[j])
            return 0;
        size_t span = (size_t)(s->hi[j] - s->lo[j] + 1);
        if (n > LIMIT/span)
            return 0;
        n *= span;
    }
    return n;
}

static void prepare(void)
{
    for (size_t i = 0; i < LENGTH(picks); i++) {
        const Pick *p = &picks[i];
        CHECK(bounded(p->area2) && bounded(p->interior) && bounded(p->boundary));
        CHECK(p->area2 > 0 && p->interior >= 0 && p->boundary >= 3);
    }
    for (size_t i = 0; i < LENGTH(solids); i++) {
        size_t n = box_size(&solids[i]);
        CHECK(n > 0);
        npoints += n;
        nblocks += (n + LANES - 1)/LANES;
        CHECK(nblocks <= 8192);
    }
    blocks = calloc(nblocks, sizeof(*blocks));
    CHECK(blocks);
    size_t next = 0;
    for (size_t i = 0; i < LENGTH(solids); i++) {
        const Solid *s = &solids[i];
        Block *block = NULL;
        for (int64_t x = s->lo[0]; x <= s->hi[0]; x++)
            for (int64_t y = s->lo[1]; y <= s->hi[1]; y++)
                for (int64_t z = s->lo[2]; z <= s->hi[2]; z++) {
                    if (!block || block->n == LANES) {
                        CHECK(next < nblocks);
                        block = &blocks[next++];
                        block->solid = s;
                    }
                    size_t j = block->n++;
                    block->p.x[j] = x;
                    block->p.y[j] = y;
                    block->p.z[j] = z;
                }
    }
    CHECK(next == nblocks);
}

static int equal_masks(const Masks *a, const Masks *b, size_t n)
{
    for (size_t j = 0; j < (n + 7)/8; j++)
        if (a[j].closed != b[j].closed || a[j].interior != b[j].interior)
            return 0;
    return 1;
}

static void verify_boxes(void)
{
    const Kernels *primary = impl[nimpl-1];
    Counts sum = {0, 0};
    unsigned extrema = 0;
    for (size_t i = 0; i < nblocks; i++) {
        const Block *b = &blocks[i];
        Masks expected[LANES/8], result[LANES/8];
        Counts ref = primary->classify(b->solid, &b->p, b->n, expected);
        for (size_t k = 0; k + 1 < nimpl; k++) {
            Counts c = impl[k]->classify(b->solid, &b->p, b->n, result);
            CHECK(equal_masks(expected, result, b->n));
            CHECK(c.closed == ref.closed && c.interior == ref.interior);
        }
        /* Each coordinate extremum of an integral polytope is attained
         * at a lattice vertex. Enlarging a box can leave both counts fixed. */
        for (size_t j = 0; j < b->n; j++) {
            if (!(expected[j/8].closed & (1u << (j%8))))
                continue;
            int64_t point[] = {b->p.x[j], b->p.y[j], b->p.z[j]};
            for (int d = 0; d < 3; d++) {
                extrema |= (point[d] == b->solid->lo[d]) << d;
                extrema |= (point[d] == b->solid->hi[d]) << (d+3);
            }
        }
        sum.closed += ref.closed;
        sum.interior += ref.interior;
        if (i+1 == nblocks || blocks[i+1].solid != b->solid) {
            CHECK(sum.closed == b->solid->closed);
            CHECK(sum.interior == b->solid->interior);
            CHECK(extrema == 63);
            sum = (Counts){0, 0};
            extrema = 0;
        }
    }
}

static void put_area(Areas *a, size_t i, const Pick *p)
{
    a->area2[i] = p->area2;
    a->interior[i] = p->interior;
    a->boundary[i] = p->boundary;
}

static void put_terms(Terms *a, size_t i, const Solid *s)
{
    a->t[i] = s->t;
    a->closed[i] = s->closed;
    a->interior[i] = s->interior;
    for (int j = 0; j < 4; j++) {
        a->c6[j][i] = s->c6[j];
        a->h[j][i] = s->h[j];
    }
}

/* Compare signed residuals before reducing them to pass/fail. */
static void check_areas(const Areas *a, size_t n, int corrupt)
{
    int64_t expected[LANES], got[LANES];
    impl[0]->pick(a, n, expected);
    for (size_t i = 0; i < n; i++)
        CHECK((expected[i] != 0) == corrupt);
    for (size_t k = 1; k < nimpl; k++) {
        impl[k]->pick(a, n, got);
        CHECK(memcmp(expected, got, n*sizeof(*got)) == 0);
    }
    rejected += corrupt ? n : 0;
}

static void check_terms(const Terms *a, size_t n, int corrupt)
{
    Residuals ref, r;
    impl[0]->ehrhart(a, n, &ref);
    for (size_t i = 0; i < n; i++)
        CHECK((ref.even[i] || ref.odd[i] || ref.hstar[i]) == corrupt);
    for (size_t k = 1; k < nimpl; k++) {
        impl[k]->ehrhart(a, n, &r);
        for (size_t i = 0; i < n; i++) {
            CHECK(r.even[i] == ref.even[i] && r.odd[i] == ref.odd[i]);
            CHECK(r.hstar[i] == ref.hstar[i]);
        }
    }
    rejected += corrupt ? n : 0;
}

static void verify_algebra(void)
{
    Areas areas = {0};
    Terms a = {0};
    for (size_t i = 0; i < LENGTH(picks); i += LANES) {
        size_t n = LENGTH(picks)-i < LANES ? LENGTH(picks)-i : LANES;
        for (size_t j = 0; j < n; j++)
            put_area(&areas, j, &picks[i+j]);
        check_areas(&areas, n, 0);
        /* A nonzero discrepancy in every real lane detects dropped stores. */
        for (size_t j = 0; j < n; j++)
            areas.boundary[j]++;
        check_areas(&areas, n, 1);
    }
    for (size_t i = 0; i < LENGTH(solids); i += LANES) {
        size_t n = LENGTH(solids)-i < LANES ? LENGTH(solids)-i : LANES;
        for (size_t j = 0; j < n; j++)
            put_terms(&a, j, &solids[i+j]);
        check_terms(&a, n, 0);
        for (size_t j = 0; j < n; j++) {
            a.closed[j]++;
            a.interior[j]++;
        }
        check_terms(&a, n, 1);
    }
}

static void mutation_tests(void)
{
    Areas p = {0};
    for (int i = 0; i < 3; i++)
        put_area(&p, i, &picks[0]);
    p.area2[0]++;
    p.interior[1]++;
    p.boundary[2]--;
    check_areas(&p, 3, 1);

    /* The cube at t=2 refutes replacing the difference by the sum in
     * the even-part identity. The incorrect left side is too large by 12. */
    Solid cube = {.t = 2, .closed = 27, .interior = 1,
                  .c6 = {6, 18, 18, 6}, .h = {1, 4, 1, 0}};
    Terms a = {0};
    put_terms(&a, 0, &cube);
    check_terms(&a, 1, 0);
    CHECK(6*(cube.closed + cube.interior) - 2*cube.c6[2]*cube.t*cube.t - 12 == 12);
    rejected++;

    /* Corrupt each field in its own lane. Some residuals exceed 32 bits. */
    cube.t = MAX_T;
    cube.closed = 65*65*65;
    cube.interior = 63*63*63;
    for (int i = 0; i < 11; i++)
        put_terms(&a, i, &cube);
    check_terms(&a, 11, 0);
    a.t[0]--;
    a.closed[1]++;
    a.interior[2]--;
    for (int j = 0; j < 4; j++) {
        a.c6[j][j + 3] = -LIMIT;
        a.h[j][j + 7] = LIMIT;
    }
    check_terms(&a, 11, 1);

    Solid invalid = solids[0];
    invalid.nplanes = 17;
    CHECK(!box_size(&invalid));
    invalid = solids[0];
    invalid.lo[1] = INT64_MIN;
    CHECK(!box_size(&invalid));
    invalid = solids[0];
    invalid.planes[0][1] = INT64_MAX;
    CHECK(!box_size(&invalid));
    rejected += 3;
}

static void check_tails(void)
{
    /* Cube [-1,1]^3 with scaled normals and exterior products of ±2^40.
     * Interior, boundary, high exterior and low exterior repeat in order. */
    Solid cube = {.t = 1, .nplanes = 6};
    for (int j = 0; j < 6; j++) {
        cube.planes[j][j/2] = j%2 ? LIMIT : -LIMIT;
        cube.planes[j][3] = LIMIT;
    }
    const int64_t xs[] = {0, 1, LIMIT, -LIMIT};
    Points p = {0};
    for (size_t i = 0; i < LANES; i++)
        p.x[i] = xs[i % 4];
    for (size_t n = 1; n <= 17; n++) {
        Masks expected[LANES/8] = {{0, 0}};
        for (size_t i = 0; i < n; i++) {
            expected[i/8].closed |= (i%4 < 2) << (i%8);
            expected[i/8].interior |= (i%4 == 0) << (i%8);
        }
        for (size_t k = 0; k < nimpl; k++) {
            Masks got[LANES/8];
            Counts c = impl[k]->classify(&cube, &p, n, got);
            CHECK(equal_masks(expected, got, n));
            CHECK(c.closed == (int64_t)((n+3)/4 + (n+2)/4));
            CHECK(c.interior == (int64_t)((n+3)/4));
            if (n == 17) {
                got[0].interior ^= 3; /* Swap two labels, preserving totals. */
                CHECK(!equal_masks(expected, got, n));
                Solid bad = cube;
                bad.planes[1][3] = 0;
                impl[k]->classify(&bad, &p, n, got);
                CHECK(!equal_masks(expected, got, n));
            }
        }
    }
    rejected += 2;
}

static double now(void)
{
    struct timespec t;
    CHECK(clock_gettime(CLOCK_MONOTONIC, &t) == 0);
    return t.tv_sec + 1e-9*t.tv_nsec;
}

static double median(double times[7])
{
    for (size_t i = 1; i < 7; i++) {
        double x = times[i];
        size_t j = i;
        while (j && times[j-1] > x) {
            times[j] = times[j-1];
            j--;
        }
        times[j] = x;
    }
    return times[3];
}

static volatile int64_t sink;

static void benchmark(void)
{
    Areas a;
    Terms t;
    for (size_t i = 0; i < LANES; i++) {
        put_area(&a, i, &picks[i % LENGTH(picks)]);
        put_terms(&t, i, &solids[i % LENGTH(solids)]);
    }
    const size_t visits = 4000000/npoints + 1;
    const size_t repeats = 8192;
    const char *names[] = {"facets", "pick", "ehrhart"};
    for (int job = 0; job < 3; job++) {
        double times[3][7];
        for (size_t trial = 0; trial < 7; trial++) {
            for (size_t offset = 0; offset < nimpl; offset++) {
                size_t k = (trial + offset) % nimpl;
                const Kernels *op = impl[k];
                int64_t checksum = 0;
                double start = now();
                if (job == 0) {
                    Masks masks[LANES/8];
                    for (size_t r = 0; r < visits; r++)
                        for (size_t i = 0; i < nblocks; i++) {
                            const Block *b = &blocks[i];
                            Counts c = op->classify(b->solid, &b->p, b->n, masks);
                            checksum += c.closed + c.interior;
                        }
                } else if (job == 1) {
                    int64_t out[LANES];
                    for (size_t r = 0; r < repeats; r++) {
                        op->pick(&a, LANES, out);
                        checksum += out[r % LANES];
                    }
                } else {
                    Residuals out;
                    for (size_t r = 0; r < repeats; r++) {
                        op->ehrhart(&t, LANES, &out);
                        size_t j = r % LANES;
                        checksum += out.even[j] + out.odd[j] + out.hstar[j];
                    }
                }
                sink = checksum;
                times[k][trial] = now() - start;
            }
        }
        size_t rows = job == 0 ? npoints*visits : LANES*repeats;
        double baseline = median(times[0]);
        for (size_t k = 0; k < nimpl; k++) {
            double elapsed = median(times[k]);
            printf("median7 %-7s %-8s rows=%zu %.3f ns/row %.2fx\n",
                   names[job], impl[k]->name, rows, 1e9*elapsed/rows, baseline/elapsed);
        }
    }
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench"))) {
        fprintf(stderr, "usage: %s [--bench]\n", argv[0]);
        return EXIT_FAILURE;
    }
    nimpl = detect(impl);
    prepare();
    verify_boxes();
    verify_algebra();
    mutation_tests();
    check_tails();
    printf("native PASS picks=%zu solids=%zu points=%zu rejected=%u differing_bits=0 kernels=",
           LENGTH(picks), LENGTH(solids), npoints, rejected);
    for (size_t i = 0; i < nimpl; i++)
        printf("%s%s", i ? "," : "", impl[i]->name);
    printf(" dispatch=%s\n", impl[nimpl-1]->name);
    if (argc == 2)
        benchmark();
    free(blocks);
    return EXIT_SUCCESS;
}
