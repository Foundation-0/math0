/* Equitable quotients of a graph with parameters (99,14,1,2). */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void require(int condition)
{
    if (!condition) {
        fputs("inconsistent quotient certificate\n", stderr);
        exit(EXIT_FAILURE);
    }
}

/* Equal cells force symmetry, and each internal degree is even. */
static int feasible(int x, int y, int z)
{
    return x + y <= 14 && x + z <= 14 && y + z <= 14
        && ((x + y) % 2 == 0) && ((x + z) % 2 == 0);
}

/* Upper triangle of Q² + Q = 12I + 66J. */
int conway_check(int x, int y, int z)
{
    if ((unsigned)x > 14 || (unsigned)y > 14 || (unsigned)z > 14 ||
        !feasible(x, y, z))
        return 0;
    int a = 14 - x - y, b = 14 - x - z, c = 14 - y - z;
    return a*(a+1) + x*x + y*y == 78 && b*(b+1) + x*x + z*z == 78
        && c*(c+1) + y*y + z*z == 78 && (a+b+1)*x + y*z == 66
        && (b+c+1)*z + x*y == 66 && (a+c+1)*y + x*z == 66;
}

static void spectral(void)
{
    int f = 0;
    while (f <= 98 && 14 + 3*f != 4*(98-f))
        ++f;
    require(f <= 98 && 196 + 9*f + 16*(98-f) == 99*14);
    printf("{\"spectrum\":[[14,1],[3,%d],[-4,%d]],\"triangles\":%d,"
           "\"krein49\":[", f, 98-f, 99*14/6);

    /* Coefficients on I, A and J-I-A, after scaling both projectors by 693. */
    const int e[2][3] = {{7*f, 99-18, -18}, {7*(98-f), 11-99, 11}};
    const int eigen[3] = {14, 3, -4};
    for (int i = 0; i < 2; ++i) {
        for (int j = i; j < 2; ++j) {
            printf("%s[", j ? "," : "");
            for (int k = 0; k < 3; ++k) {
                int t = eigen[k], u = k ? -1-t : 84;
                int q = e[i][0]*e[j][0] + t*e[i][1]*e[j][1] + u*e[i][2]*e[j][2];
                require(q >= 0 && q % 99 == 0);
                printf("%s%d", k ? "," : "", q/99);
            }
            putchar(']');
        }
    }
    putchar(']');
}

static void partitions(void)
{
    int count = 0, survivors = 0;
    int pairs[8][3];
    for (int a = 1; a <= 49; ++a) {
        int b = 99-a;
        for (int x = 1; x <= 14; ++x) {
            for (int y = 1; y <= 14; ++y) {
                if (a*x != b*y || 14-x >= a || 14-y >= b ||
                    (a*(14-x)) % 2 || (b*(14-y)) % 2)
                    continue;
                ++count;
                int t = 14-x-y;
                if ((t-3)*(t+4) == 0) {
                    require(survivors < 8);
                    pairs[survivors][0] = a;
                    pairs[survivors][1] = x;
                    pairs[survivors++][2] = y;
                }
            }
        }
    }
    require(count == 19 && survivors == 8);
    printf(",\"two_balanced\":%d,\"two_survivors\":[", count);
    for (int i = 0; i < survivors; ++i)
        printf("%s[%d,%d,%d]", i ? "," : "", pairs[i][0], pairs[i][1], pairs[i][2]);

    count = 0;
    survivors = 0;
    int triple[3] = {0};
    for (int x = 0; x <= 14; ++x) {
        for (int y = 0; y <= 14; ++y) {
            for (int z = 0; z <= 14; ++z) {
                count += feasible(x, y, z);
                if (conway_check(x, y, z)) {
                    ++survivors;
                    triple[0] = x;
                    triple[1] = y;
                    triple[2] = z;
                }
            }
        }
    }
    require(count == 260 && survivors == 1);
    printf("],\"three_even\":%d,\"three_survivors\":[[%d,%d,%d]]",
           count, triple[0], triple[1], triple[2]);
}

static void perturbation(void)
{
    const int64_t d = INT64_C(1) << 54;
    /* First two entries of the perturbed first row, multiplied by d. */
    int64_t a = 2*d-1, b = 6*d+1;
    int64_t eigen = a-b;
    require(a + b + 6*d == 14*d && eigen < -4*d);
    /* Half the spacing below 2 and above 6, in units of 1/d. */
    int rounds = 2*d-a < (d >> 53) && b-6*d < (d >> 51);
    int fractional = (a % d != 0 && b % d != 0);
    /* The factors are bounded by 8d and 2. Remove the factor 4 from d². */
    __int128 r = (__int128)(eigen-3*d)*(eigen+4*d);
    require(rounds && fractional && r > 0 && r % 4 == 0 && r/4 <= INT64_MAX);
    printf(",\"dyadic\":[54,%d,%d,%" PRId64 "]", rounds, fractional, (int64_t)(r/4));

    /* Switching complements the edges between the first cell and the rest. */
    int across = 33-6;
    require(33 - 2*across == -(33 - 2*6));
    printf(",\"switch_degrees\":[%d,%d,%d]}\n", 2+2*across, 8+across, 8+across);
}

void conway(void)
{
    spectral();
    partitions();
    perturbation();
}
