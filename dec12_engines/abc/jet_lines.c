/* Binary64 decoder for line restrictions. Try small clean subsets, construct
   Newton/Hermite polynomials and check consensus over all packets. */
#include <math.h>
#include <stdbool.h>
#include <stdio.h>

enum { N = 7, D = 4 };
static const int nodes[N] = {-3, -2, -1, 1, 2, 3, 4};
static const double tolerance = 1e-8;

struct packet {
    double value, derivative;
};

static bool interpolate(const struct packet *samples, unsigned mask, int order, double *p)
{
    int x[D+2], size = 0;
    double differences[D+2], derivatives[D+2];
    for (int i = 0; i < N; i++) {
        if (!(mask & (1u << i)))
            continue;
        for (int j = 0; j < order; j++) {
            if (size == D+2)
                return false;
            x[size] = nodes[i];
            differences[size] = samples[i].value;
            derivatives[size] = samples[i].derivative;
            size++;
        }
    }
    if (size != (D / order + 1) * order)
        return false;
    for (int level = 1; level < size; level++) {
        for (int i = size-1; i >= level; i--) {
            int delta = x[i] - x[i-level];
            differences[i] = delta ? (differences[i]-differences[i-1])/delta
                                   : derivatives[i];
        }
    }
    /* Convert Newton basis to ascending powers by nested multiplication. */
    for (int j = 0; j < D+2; j++)
        p[j] = 0;
    for (int i = size-1; i >= 0; i--) {
        for (int j = size-1-i; j > 0; j--)
            p[j] = p[j-1] - x[i]*p[j];
        p[0] = differences[i] - x[i]*p[0];
    }
    for (int j = 0; j < size; j++)
        if (!isfinite(p[j]))
            return false;
    return fabs(p[D+1]) <= tolerance;
}

static bool agrees(const struct packet *samples, int order, const double *p)
{
    int bad = 0;
    for (int i = 0; i < N; i++) {
        double y = p[D], dy = 0;
        for (int j = D-1; j >= 0; j--) {
            dy = dy*nodes[i] + y;
            y = y*nodes[i] + p[j];
        }
        if (!isfinite(y) || fabs(y - samples[i].value) > tolerance ||
            (order == 2 && (!isfinite(dy) || fabs(dy - samples[i].derivative) > tolerance)))
            bad++;
    }
    return bad <= (N - D/order - 1)/2;
}

static void decode(const struct packet *samples, int order, bool consensus)
{
    double p[D+2];
    unsigned first = (1u << (D/order + 1)) - 1;
    for (unsigned mask = first; mask < (1u << N); mask++) {
        if (interpolate(samples, mask, order, p) &&
            (!consensus || agrees(samples, order, p))) {
            for (int j = 0; j <= D; j++)
                printf("%.17g%c", p[j], j == D ? '\n' : ' ');
            return;
        }
        if (!consensus)
            break;
    }
    puts("reject");
}

int main(void)
{
    double slope;
    int rc;
    while ((rc = scanf("%lf", &slope)) == 1) {
        struct packet samples[N];
        for (int i = 0; i < N; i++) {
            double y, dx, dy;
            if (scanf("%lf%lf%lf", &y, &dx, &dy) != 3 ||
                !isfinite(y) || !isfinite(dx + slope*dy))
                return 2;
            samples[i] = (struct packet){y, dx + slope*dy};
        }
        decode(samples, 2, true);
        decode(samples, 1, true);
        decode(samples, 1, false);
    }
    return rc == EOF && !ferror(stdin) ? 0 : 2;
}
