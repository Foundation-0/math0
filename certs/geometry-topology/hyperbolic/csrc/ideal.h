#ifndef HYPERBOLIC_IDEAL_H
#define HYPERBOLIC_IDEAL_H

#include <stdbool.h>
#include <stdint.h>

/* Projective complex arithmetic in Z[sqrt(-rad)]. Each shape and each
   affine transport keeps its denominator. No approximate division. */
typedef struct { __int128 a, b; } ideal_pair;

static ideal_pair ideal_sum(ideal_pair x, ideal_pair y) {
    return (ideal_pair){x.a + y.a, x.b + y.b};
}

static ideal_pair ideal_diff(ideal_pair x, ideal_pair y) {
    return (ideal_pair){x.a - y.a, x.b - y.b};
}

static ideal_pair ideal_mul(int rad, ideal_pair x, ideal_pair y) {
    return (ideal_pair){x.a * y.a - rad * x.b * y.b, x.b * y.a + x.a * y.b};
}

static bool ideal_eq(ideal_pair x, ideal_pair y) {
    return x.a == y.a && x.b == y.b;
}

static int ideal_gcd(int a, int b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        int r = a % b;
        a = b;
        b = r;
    }
    return a;
}

static int ideal_root(const int *parent, int tag) {
    while (tag != parent[tag]) tag = parent[tag];
    return tag;
}

/* Vertex number 16*t+4*i+j represents the end at i of edge ij in t.
   Joining ordered ends simultaneously tests absence of reversed edges. */
static bool ideal_edges(int rad, const int64_t *p, const ideal_pair *z, const ideal_pair *d) {
    int parent[32];
    for (int i = 0; i < 32; ++i) parent[i] = i;
    for (int f = 0; f < 4; ++f) {
        const int64_t *q = p + 4*f;
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < 4; ++j) {
                if (i == f || j == f || i == j) continue;
                int l = ideal_root(parent, 4*i + j);
                int r = ideal_root(parent, 16 + 4*q[i] + q[j]);
                parent[r] = l;
            }
        }
    }
    int classes = 0;
    for (int k = 0; k < 32; ++k) {
        int i = k/4 % 4, j = k % 4;
        if (i == j || parent[k] != k) continue;
        if (ideal_root(parent, k - 3*(i-j)) == k) return false;
        ideal_pair num = {1, 0}, den = {1, 0};
        int degree = 0, turns = 0;
        __int128 previous = 0;
        for (int edge = 0; edge < 32; ++edge) {
            if (ideal_root(parent, edge) != k) continue;
            if (++degree > 6) return false;
            int t = edge/16;
            switch ((edge/4 % 4) ^ (edge % 4)) {
            case 1:
                num = ideal_mul(rad, num, z[t]);
                den = ideal_mul(rad, den, d[t]);
                break;
            case 2:
                num = ideal_mul(rad, num, d[t]);
                den = ideal_mul(rad, den, ideal_diff(d[t], z[t]));
                break;
            case 3:
                num = ideal_mul(rad, num, ideal_diff(z[t], d[t]));
                den = ideal_mul(rad, den, z[t]);
                break;
            default:
                return false;
            }
            __int128 imag = num.b * den.a - num.a * den.b;
            turns += previous > 0 && imag <= 0;
            previous = imag;
        }
        if (degree != 6 || !ideal_eq(num, den) || turns != 1) return false;
        ++classes;
    }
    return classes == 4;
}

/* Compose local maps around the five fundamental loops. At a cusp corner
   coordinates are scaled by the shape denominator of its tetrahedron. */
static bool ideal_link(int rad, const int64_t *p, const ideal_pair *z, const ideal_pair *d,
                       const int64_t *period) {
    const int corners[4][4] = {{-1,0,1,2}, {0,-1,2,1}, {1,2,-1,0}, {2,1,0,-1}};
    const ideal_pair point[2][3] = {{{0,0}, d[0], z[0]}, {{0,0}, d[1], z[1]}};
    const int loops[5][8] = {
        {3,1,4,7,0,5,2,9}, {6,3}, {9,2,8,9}, {3,1,4,7,10,5,2,9}, {3,1,11,4,1,3}
    };
    const int length[5] = {8,2,4,8,6};
    const int chord[5] = {0,6,8,10,11};
    unsigned visited = 1;
    int index = 0;
    ideal_pair translations[5], denominators[5];
    for (int k = 0; k < 5; ++k) {
        ideal_pair scale = {1,0}, shift = {0,0}, den = {1,0};
        int node = 0, crossing = 0;
        for (int h = 0; h < length[k]; ++h) {
            int side = loops[k][h], f = side / 3, v = side % 3;
            if (v >= f) ++v;
            const int64_t *q = p + 4*f;
            int w = q[v];
            bool back = (h % 2 != 0);
            if (node != (back ? 4 + w : v)) return false;
            node = back ? v : 4 + w;
            visited |= 1u << node;
            for (int l = 0; l < 5; ++l) {
                if (side == chord[l]) {
                    if (k != l || back) return false;
                    ++crossing;
                }
            }
            int i = 0;
            while (i == f || i == v) ++i;
            int j = 6 - i - f - v;
            ideal_pair a[2] = {point[0][corners[v][i]], point[1][corners[w][q[i]]]};
            ideal_pair b[2] = {point[0][corners[v][j]], point[1][corners[w][q[j]]]};
            ideal_pair r = ideal_diff(b[back], a[back]);
            ideal_pair s = ideal_diff(b[!back], a[!back]);
            ideal_pair u = ideal_diff(ideal_mul(rad, a[back], s), ideal_mul(rad, a[!back], r));
            shift = ideal_sum(ideal_mul(rad, scale, u), ideal_mul(rad, shift, s));
            scale = ideal_mul(rad, scale, r);
            den = ideal_mul(rad, den, s);
        }
        if (node || crossing != 1 || !ideal_eq(scale, den)) return false;
        translations[k] = shift;
        denominators[k] = den;
    }
    for (int k = 0; k < 5; ++k) {
        ideal_pair shift = translations[k], den = denominators[k];
        int m = period[2*k], n = period[2*k+1];
        ideal_pair twice = {2*m+n, n};
        if (!ideal_eq(ideal_sum(shift, shift), ideal_mul(rad, ideal_mul(rad, den, d[0]), twice)))
            return false;
        for (int l = 0; l < k; ++l)
            index = ideal_gcd(index, m * period[2*l+1] - n * period[2*l]);
    }
    return visited == 255 && index == 4;
}

static void ideal_shapes(const int64_t *args, ideal_pair *z, ideal_pair *d) {
    for (int t = 0; t < 2; ++t) {
        z[t] = (ideal_pair){args[3*t], args[3*t+1]};
        d[t] = (ideal_pair){args[3*t+2], 0};
    }
}

static bool ideal_check_edges(const int64_t *args, int count) {
    /* With this box the complex modulus of a coordinate is <=24, of
       a difference <=48. A loop has <=8 steps, so homogeneous slopes
       and denominators have modulus <=48^8. Shifts have modulus
       <=8 * 48^7 * 2304. Cross products easily fit signed 128 bits. */
    if (count != 33) return false;
    for (int i = 0; i < count; ++i)
        if (args[i] < -8 || args[i] > 8) return false;
    if (args[32] != 3 && args[32] != 7) return false;
    const int table[16] = {3,0,1,2, 1,2,3,0, 1,3,0,2, 2,0,3,1};
    for (int i = 0; i < 16; ++i)
        if (args[6+i] != table[i]) return false;
    for (int t = 0; t < 2; ++t) {
        int a = args[3*t], b = args[3*t+1], c = args[3*t+2];
        if (b <= 0 || c <= 0 || ideal_gcd(ideal_gcd(a,b),c) != 1) return false;
    }
    ideal_pair z[2], d[2];
    ideal_shapes(args, z, d);
    return ideal_edges(args[32], args+6, z, d);
}

static bool check_ideal(const int64_t *args, int count) {
    if (!ideal_check_edges(args, count)) return false;
    ideal_pair z[2], d[2];
    ideal_shapes(args, z, d);
    return ideal_link(args[32], args+6, z, d, args+22);
}

#endif
