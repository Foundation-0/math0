/* Exercise dispatch, exact allocation boundaries, long BFS and error exits. */
#include "network.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(test) do { if (!(test)) { \
    fprintf(stderr, "failed at line %d\n", __LINE__); exit(EXIT_FAILURE); \
} } while (0)

static void exercise(int mode, int n) {
    size_t cells = (size_t)n * n;
    int64_t *c = calloc(cells, sizeof(*c));
    int64_t *f = calloc(cells, sizeof(*f));
    int64_t *out = calloc(cells, sizeof(*out));
    int64_t *side = calloc(n, sizeof(*side));
    int64_t *net = calloc(n, sizeof(*net));
    uint64_t *reach = calloc((n + 63) / 64, sizeof(*reach));
    CHECK(c && f && out && side && net && reach);
    struct gf_result r;
    int t = n - 1;
    side[0] = 1;
    for (int i = 0; i < t; ++i) {
        c[i*n + i + 1] = 9;
        f[i*n + i + 1] = 1;
    }
#define RUN(m) gf_evaluate(m, n, 0, t, c, f, side, out, net, reach, &r)
    if (gf_available(mode)) {
        CHECK(RUN(mode) == GF_OK);
        CHECK(r.value == 1 && r.cut == 9 && r.feasible);
        for (int i = 0; i < n; ++i)
            CHECK((reach[i / 64] >> (i % 64)) & 1);
        CHECK(net[t] == -1 && net[0] == 1 && out[1] == 8);
        c[1] = 1;
        CHECK(RUN(mode) == GF_OK);
        CHECK(r.value == r.cut && reach[0] == 1);
        for (int i = 1; i < (n + 63) / 64; ++i)
            CHECK(reach[i] == 0);
        c[1] = INT64_MAX;
        c[n + 1] = INT64_MAX;
        f[n + 1] = INT64_MAX;
        CHECK(RUN(mode) == GF_OVERFLOW);
        f[0] = INT64_MIN;
        CHECK(RUN(mode) == GF_BOUNDS);
        f[0] = f[n + 1] = 0;
        c[cells - 1] = -1;
        CHECK(RUN(mode) == GF_BOUNDS);
        side[0] = 2;
        CHECK(RUN(mode) == GF_ARGUMENT);
        side[0] = 1;
        if (n > 2) {
            side[1] = 2;
            CHECK(RUN(mode) == GF_ARGUMENT);
        }
    } else {
        CHECK(RUN(mode) == GF_UNSUPPORTED);
    }
#undef RUN
    free(reach);
    free(net);
    free(side);
    free(out);
    free(f);
    free(c);
}

int main(void) {
    const int sizes[] = {2, 3, 4, 7, 8, 9, 63, 64, 65, 257, 511, 512, 513};
    for (size_t q = 0; q < sizeof(sizes)/sizeof(*sizes); ++q) {
        for (int mode = GF_AUTO; mode <= GF_AVX512F + 1; ++mode)
            exercise(mode, sizes[q]);
    }
    CHECK(gf_evaluate(0, 2, 0, 1, NULL, NULL, NULL, NULL, NULL, NULL, NULL) == GF_ARGUMENT);
    puts("native boundary checks passed");
    return 0;
}
