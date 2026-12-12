#include "walk.h"

#include <float.h>
#include <string.h>

_Static_assert(sizeof(float) == 4 && FLT_RADIX == 2 && FLT_MANT_DIG == 24 &&
               FLT_MAX_EXP == 128, "binary32 required");

/* Isolate the deliberately rounded computation from the integer kernels.
   Force separate rounding on every product and every addition. */
void drift(float *out)
{
    const float a = 3.0f/128, b = 25.0f/128, c = b + 0x1p-24f;
    const float p[3][3] = {
        { 1-a-b, a, b }, { a, 1-a-c, c }, { b, c, 1-b-c }
    };
    float state[3][3] = {{1,0,0}, {0,1,0}, {0,0,1}};
    for (int t = 0; t < 5; ++t) {
        float next[3][3];
        for (int i = 0; i < 3; ++i) {
            for (int j = 0; j < 3; ++j) {
                volatile float sum = 0;
                for (int k = 0; k < 3; ++k) {
                    volatile float product = state[i][k] * p[k][j];
                    sum = sum + product;
                }
                next[i][j] = sum;
            }
            const float left = (next[i][0] + next[i][1]) + next[i][2];
            if (t < 4) {
                out[6*t+i] = left;
                out[6*t+i+3] = next[i][(i+1)%3] + next[i][(i+2)%3];
            } else {
                out[33+i] = left;
                out[36+i] = next[i][0] + (next[i][1] + next[i][2]);
            }
        }
        memcpy(state, next, sizeof state);
        if (t == 3)
            memcpy(out + 24, state, sizeof state);
    }
}
