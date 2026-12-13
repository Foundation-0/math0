/* Actual binary32 division after loss of all forward mass. */
#include <float.h>
#include <inttypes.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && FLT_MIN_EXP == -125 &&
               sizeof(float) == sizeof(uint32_t), "requires binary32");

enum { STEPS = 60 };
typedef struct { float a, b; } pair;

static pair update(pair p)
{
    /* Symmetric matrix, so this is also the backward pass. */
    return (pair){p.a * (7.0f / 512) + p.b * (2.0f / 512),
                  p.a * (2.0f / 512) + p.b * (4.0f / 512)};
}

static pair normalized(pair p)
{
    float z = p.a + p.b;
    return (pair){p.a / z, p.b / z};
}

static uint32_t bits(float x)
{
    uint32_t u;
    memcpy(&u, &x, sizeof u);
    return u;
}

int main(void)
{
    pair raw = {2.0f / 3, 1.0f / 3}, fwd[STEPS + 1], smooth[STEPS + 1];
    int first = 0;
    fwd[0] = raw;
    for (int t = 1; t <= STEPS; ++t) {
        raw = update(raw);
        if (first == 0 && raw.a + raw.b == 0.0f)
            first = t;
        fwd[t] = normalized(update(fwd[t - 1]));
    }
    volatile float z = raw.a + raw.b;
    if (z != 0.0f || !isnan(raw.a / z))
        return 1;
    pair rev = {1.0f, 1.0f};
    for (int t = STEPS; t >= 0; --t) {
        smooth[t] = normalized((pair){rev.a * fwd[t].a, rev.b * fwd[t].b});
        if (!(smooth[t].a > 0 && smooth[t].b > 0))
            return 1;
        rev = normalized(update(rev));
    }
    printf("{\"first_zero\":%d,\"zero_over_zero\":\"NaN\",\"smoothed_bits\":[", first);
    for (int t = 0; t <= STEPS; ++t)
        printf("%s[%" PRIu32 ",%" PRIu32 "]", t ? "," : "",
               bits(smooth[t].a), bits(smooth[t].b));
    puts("]}");
    return 0;
}
