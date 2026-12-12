#define _POSIX_C_SOURCE 200809L
#include "native.h"

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { SAMPLES = 7 };
enum { B32, B64, FROB, MATRIX };

static double seconds(void)
{
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts)) {
        perror("clock_gettime");
        exit(EXIT_FAILURE);
    }
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static double median(double times[SAMPLES])
{
    for (int i = 1; i < SAMPLES; ++i) {
        double x = times[i];
        int j = i;
        while (j > 0 && times[j - 1] > x) {
            times[j] = times[j - 1];
            --j;
        }
        times[j] = x;
    }
    return times[SAMPLES / 2];
}

void benchmark(const Engine *engines[], size_t count, const Field *binary,
               const Field *odd, uint32_t p, uint32_t d, const Matrix *a)
{
    const char *names[] = {"gf2_u32", "gf2_u64", "trace_norm", "matvec"};
    uint32_t x[ORDER], y[ORDER], z[ORDER];
    uint64_t u[ORDER], v[ORDER], w[ORDER];
    Elements input, tr, norm;
    Vectors probes, residual;
    for (uint32_t i = 0; i < ORDER; ++i) {
        u[i] = x[i] = i;
        v[i] = y[i] = (i * 397 + 17) % binary->q;
    }
    for (uint32_t l = 0; l < LANES; ++l) {
        uint32_t c = (l * 311 + 37) % odd->q;
        for (uint32_t j = 0; j < odd->n; ++j, c /= odd->p)
            input.c[j][l] = c % odd->p;
        for (uint32_t j = 0; j < d; ++j)
            probes.c[j][l] = (l * (j + 1) + j * j) % p;
    }
    printf("benchmark GF(2^10) GF(3^6) matrix_p=%" PRIu32 " d=%" PRIu32
           " median_of=%d\n", p, d, SAMPLES);
    for (int k = B32; k <= MATRIX; ++k) {
        uint32_t repeats = k <= B64 ? 1024 : k == FROB ? 512 : 1000000 / (d * d);
        double times[3][SAMPLES];
        /* Untimed warm-up and rotated backend order. Indirect calls into
           a separate translation unit keep every batch observable. */
        for (int s = -1; s < SAMPLES; ++s)
            for (size_t step = 0; step < count; ++step) {
                size_t i = (step + (size_t)(s + 1)) % count;
                const Engine *e = engines[i];
                double start = seconds();
                for (uint32_t r = 0; r < repeats; ++r) {
                    if (k == B32)
                        e->binary32(binary, ORDER, x, y, z);
                    else if (k == B64)
                        e->binary64(binary, ORDER, u, v, w);
                    else if (k == FROB)
                        e->conjugates(odd, &input, &tr, &norm);
                    else
                        e->matvec(p, d, a, &probes, &residual);
                }
                if (s >= 0)
                    times[i][s] = seconds() - start;
            }
        double baseline = median(times[count - 1]);
        printf("  %s items=%" PRIu32 " scalar=%.3fms", names[k - B32],
               repeats * (k <= B64 ? ORDER : LANES), baseline * 1000.0);
        for (size_t i = count - 1; i-- > 0;) {
            double elapsed = median(times[i]);
            printf(" %s=%.3fms(%.2fx)", engines[i]->name, elapsed * 1000.0, baseline / elapsed);
        }
        putchar('\n');
    }
}
