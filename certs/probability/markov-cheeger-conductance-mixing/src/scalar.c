#include "walk.h"
#include <stdlib.h>

void scalar(const Graph *g, const int32_t *masks, size_t count, int32_t *out)
{
    const int w = g->total;
    for (size_t k = 0; k < count; ++k) {
        int inside[MAX_N], f[MAX_N], vol = 0, mean = 0;
        for (int i = 0; i < g->n; ++i) {
            inside[i] = (masks[k] >> i) & 1;
            f[i] = (i + 1) * (2 * inside[i] - 1);
            vol += g->degree[i] * inside[i];
            mean += g->degree[i] * f[i];
        }
        int boundary = 0, tv = 0, lazy = 0, energy = g->second;
        for (int i = 0; i < g->n; ++i) {
            const int d = g->degree[i];
            int incoming = 0, image = 0;
            for (int j = 0; j < d; ++j) {
                const int v = g->neighbour[i][j];
                incoming += inside[v];
                image += f[v];
            }
            boundary += inside[i] * (d - incoming);
            const int delta = w * incoming - vol * d;
            tv += abs(delta);
            lazy += abs(delta + d * (w * inside[i] - vol));
            energy -= f[i] * image;
        }
        out[k] = vol;
        out[count + k] = boundary;
        out[2 * count + k] = vol * (w - vol);
        out[3 * count + k] = g->denominator * boundary - g->numerator * vol;
        out[4 * count + k] = tv;
        out[5 * count + k] = lazy;
        out[6 * count + k] = energy;
        out[7 * count + k] = w * g->second - mean * mean;
        out[8 * count + k] = 2 * g->low * vol * vol - g->grid * boundary * boundary;
        out[9 * count + k] = g->grid * w * boundary - g->high * vol * (w - vol);
    }
}
