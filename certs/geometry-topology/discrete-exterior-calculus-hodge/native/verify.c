#include "dec.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { BLOCKS = 64, SCALE = 1 << 21 };
enum { A = 0, B = SECTORS, SPOKE = 2 * SECTORS, DIAG = 3 * SECTORS };
static const int weights[2][4] = {{1, 1, 1, 1}, {2, 3, 2, 1}};

static void require(int ok, const char *where)
{
    if (!ok) {
        fprintf(stderr, "native verification failed at %s\n", where);
        exit(EXIT_FAILURE);
    }
}

/* Ring edges point forward. Spokes and diagonals point from A to B.
 * Triangles (A_i,A_next,B_next) and (A_i,B_next,B_i) fill each sector.
 */
static Mesh annulus(int profile)
{
    Mesh m = {0};
    for (int i = 0; i < SECTORS; ++i) {
        int n = (i + 1) % SECTORS;
        m.tail[A+i] = m.tail[SPOKE+i] = m.tail[DIAG+i] = A+i;
        m.tail[B+i] = B+i;
        m.head[A+i] = A+n;
        m.head[B+i] = m.head[DIAG+i] = B+n;
        m.head[SPOKE+i] = B+i;
        m.edge[2*i][0] = A+i;
        m.edge[2*i][1] = SPOKE+n;
        m.edge[2*i][2] = DIAG+i;
        m.edge[2*i+1][0] = DIAG+i;
        m.edge[2*i+1][1] = B+i;
        m.edge[2*i+1][2] = SPOKE+i;
        m.sign[2*i][0] = m.sign[2*i][1] = m.sign[2*i+1][0] = 1;
        m.sign[2*i][2] = m.sign[2*i+1][1] = m.sign[2*i+1][2] = -1;
    }
    for (int e = 0; e < E; ++e)
        m.weight[e] = weights[profile][e / SECTORS];
    return m;
}

static int64_t sample(void)
{
    static uint32_t state = UINT32_C(0x3e572d6b);
    state ^= state << 13;
    state ^= state >> 17;
    state ^= state << 5;
    return (int64_t)(state % (2 * SCALE + 1)) - SCALE;
}

/*
 * Independent oracle. Construct the three summands by sector formulas
 * without reading the incidence tables. Unlisted residuals must vanish.
 * A horizontal step of (ws+wd)t and a vertical step of -wd*t give
 * diagonal step ws*t and cancelling weighted transverse flux.
 */
static void certificates(int profile, Input *in, Output *expected)
{
    int wa = weights[profile][0], wb = weights[profile][1];
    int ws = weights[profile][2], wd = weights[profile][3];
    memset(expected, 0, sizeof *expected);
    for (int j = 0; j < BATCH; ++j) {
        for (int i = 0; i < V; ++i)
            in->alpha[i][j] = (INT64_C(1) << 36) + sample();
        for (int i = 0; i < F; ++i)
            in->beta[i][j] = 6 * sample();
        int64_t t = sample();
        if (!t)
            t = 1;
        for (int i = 0; i < SECTORS; ++i) {
            int n = (i + 1) % SECTORS, p = (i + SECTORS - 1) % SECTORS;
            int64_t a = in->alpha[A+i][j], b = in->alpha[B+i][j];
            int64_t r = in->beta[2*i][j], s = in->beta[2*i+1][j];
            expected->gradient[A+i][j] = in->alpha[A+n][j] - a;
            expected->gradient[B+i][j] = in->alpha[B+n][j] - b;
            expected->gradient[SPOKE+i][j] = b - a;
            expected->gradient[DIAG+i][j] = in->alpha[B+n][j] - a;
            in->coexact[A+i][j] = r / wa;
            in->coexact[B+i][j] = -s / wb;
            in->coexact[SPOKE+i][j] = (in->beta[2*p][j] - s) / ws;
            in->coexact[DIAG+i][j] = (s - r) / wd;
            in->harmonic[A+i][j] = in->harmonic[B+i][j] = (ws + wd) * t;
            in->harmonic[SPOKE+i][j] = -wd * t;
            in->harmonic[DIAG+i][j] = ws * t;
        }
        for (int e = 0; e < E; ++e) {
            int64_t g = expected->gradient[e][j], c = in->coexact[e][j];
            int64_t h = in->harmonic[e][j], x = g + c + h;
            in->flow[e][j] = expected->reconstructed[e][j] = x;
            const int64_t values[] = {x, g, c, h};
            for (int k = 0; k < 4; ++k)
                expected->energy[k][j] += values[k] * values[k] * weights[profile][e / SECTORS];
        }
        for (int i = 0; i < SECTORS; ++i) {
            int n = (i + 1) % SECTORS, p = (i + SECTORS - 1) % SECTORS;
            int64_t a = in->flow[A+i][j], b = in->flow[B+i][j];
            int64_t u = in->flow[SPOKE+i][j], d = in->flow[DIAG+i][j];
            expected->curl[2*i][j] = a + in->flow[SPOKE+n][j] - d;
            expected->curl[2*i+1][j] = d - b - u;
            expected->divergence[A+i][j] = wa * (in->flow[A+p][j] - a) - ws * u - wd * d;
            expected->divergence[B+i][j] = wb * (in->flow[B+p][j] - b) + ws * u
                                           + wd * in->flow[DIAG+p][j];
        }
        for (int k = 0; k < 4; ++k)
            require(expected->energy[k][j] > 0, "degenerate input");
    }
}

/* Compare arrays individually so structure padding is irrelevant. */
static int equal(const Output *x, const Output *y)
{
#define SAME(field) (memcmp(x->field, y->field, sizeof x->field) == 0)
    return SAME(gradient) && SAME(curl) && SAME(divergence) && SAME(reconstructed)
        && SAME(nil) && SAME(coexact_error) && SAME(harmonic_curl)
        && SAME(harmonic_div) && SAME(coexact_div) && SAME(dot)
        && SAME(energy) && SAME(balance);
#undef SAME
}

/* Probe each output word once, cycling through all 64 bit positions by lane. */
static int flips(Output *out, const Output *expected, Row *rows, int count)
{
    for (int i = 0; i < count; ++i) {
        for (int j = 0; j < BATCH; ++j) {
            int64_t bit = j % 64 == 63 ? INT64_MIN : INT64_C(1) << (j % 64);
            rows[i][j] ^= bit;
            require(!equal(out, expected), "undetected output bit flip");
            rows[i][j] ^= bit;
        }
    }
    return count * BATCH;
}

static int mutations(Kernel *run, Mesh *m, Input *in, const Output *expected)
{
    int killed = 0;
    Output bad;
    const int j = BATCH - 1;
#define INJECT(field, delta, detector) do { \
    (field) += (delta); \
    run(m, in, &bad); \
    (field) -= (delta); \
    require(!equal(&bad, expected) && (detector), #field); \
    ++killed; \
} while (0)
    INJECT(in->alpha[A][j], 1, bad.reconstructed[A][j] != in->flow[A][j]);
    INJECT(in->beta[0][j], 1, bad.coexact_error[A][j]);
    INJECT(in->flow[A][j], 1, bad.balance[j] != 0
           && bad.curl[0][j] != expected->curl[0][j]
           && bad.divergence[A][j] != expected->divergence[A][j]);
    INJECT(in->coexact[A][j], 1, bad.coexact_div[A][j] && bad.dot[0][j] && bad.dot[2][j]);
    INJECT(in->harmonic[A][j], 1, bad.harmonic_curl[0][j] && bad.harmonic_div[A][j]
           && bad.dot[1][j] && bad.dot[2][j]);
    INJECT(m->head[A], 1, bad.nil[0][j]);
    INJECT(m->sign[0][0], -2, bad.nil[0][j]);
    INJECT(m->weight[A], 1, bad.harmonic_div[A][j]);
#undef INJECT
    run(m, in, &bad);
    require(equal(&bad, expected), "restored inputs");
#define FLIPS(field) killed += flips(&bad, expected, bad.field, sizeof bad.field / sizeof(Row))
    FLIPS(gradient);
    FLIPS(curl);
    FLIPS(divergence);
    FLIPS(reconstructed);
    FLIPS(nil);
    FLIPS(coexact_error);
    FLIPS(harmonic_curl);
    FLIPS(harmonic_div);
    FLIPS(coexact_div);
    FLIPS(dot);
    FLIPS(energy);
#undef FLIPS
    killed += flips(&bad, expected, &bad.balance, 1);
    require(equal(&bad, expected), "restored output");
    return killed;
}

static void bench(const Engine *list, int count, const Mesh *m, const Input *in,
                  const Output *expected)
{
    enum { ROUNDS = 7, REPEATS = 2048 };
    double seconds[3][ROUNDS];
    Output out;
    for (int r = 0; r < ROUNDS; ++r) {
        for (int i = 0; i < count; ++i) {
            int id = (r + i) % count;
            Kernel *run = list[id].run;
            run(m, in, &out);
            clock_t start = clock();
            for (int rep = 0; rep < REPEATS; ++rep)
                run(m, in, &out);
            clock_t end = clock();
            require(start != (clock_t)-1 && end > start, "benchmark timer");
            require(equal(&out, expected), "benchmark output");
            double elapsed = (double)(end - start) / CLOCKS_PER_SEC;
            int k = r;
            while (k > 0 && seconds[id][k-1] > elapsed) {
                seconds[id][k] = seconds[id][k-1];
                --k;
            }
            seconds[id][k] = elapsed;
        }
    }
    for (int id = 0; id < count; ++id) {
        double median = seconds[id][ROUNDS / 2];
        printf("bench %s flows/round=%d rounds=%d median_ns/flow=%.2f speedup=%.3fx\n",
               list[id].name, BATCH * REPEATS, ROUNDS, 1e9 * median / (BATCH * REPEATS),
               seconds[0][ROUNDS / 2] / median);
    }
}

int main(int argc, char **argv)
{
    if (argc > 2 || (argc == 2 && strcmp(argv[1], "--bench"))) {
        fputs("usage: dec [--bench]\n", stderr);
        return EXIT_FAILURE;
    }
    Engine list[3];
    int count = engines(list), killed = 0;
    Mesh m;
    Input in;
    Output expected, actual;
    for (int profile = 0; profile < 2; ++profile) {
        m = annulus(profile);
        for (int b = 0; b < BLOCKS; ++b) {
            certificates(profile, &in, &expected);
            for (int id = 0; id < count; ++id) {
                memset(&actual, 0xa5, sizeof actual);
                list[id].run(&m, &in, &actual);
                require(equal(&actual, &expected), list[id].name);
                if (b == 0)
                    killed += mutations(list[id].run, &m, &in, &expected);
            }
        }
    }
    printf("native flows/engine=%d mutations_rejected=%d differing_bits=0 engines=",
           2 * BLOCKS * BATCH, killed);
    for (int id = 0; id < count; ++id)
        printf("%s%s", id ? "," : "", list[id].name);
    putchar('\n');
    if (argc == 2)
        bench(list, count, &m, &in, &expected);
    return EXIT_SUCCESS;
}
