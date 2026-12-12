/* Exact winding counts, integer slices and binomial-basis interpolation. */
#ifndef POLYTOPE_LATTICE_H
#define POLYTOPE_LATTICE_H

typedef struct { i128 x, y; } lat_point;

static i128 lat_gcd(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        i128 rem = a % b;
        a = b;
        b = rem;
    }
    return a;
}

static void lat_emit(const char *name, const char *field, int n, const i128 *a) {
    char key[96];
    int length = snprintf(key, sizeof key, "lattice.%s.%s", name, field);
    CHECK(length > 0 && length < (int)sizeof key);
    record(key, n, a);
}

static i128 lat_det(lat_point a, lat_point b) {
    return a.x * b.y - a.y * b.x;
}

/* A half-open crossing rule counts a shared vertex just once. */
static int lat_winding(const lat_point *p, int n, i128 x, i128 y) {
    int winding = 0;
    for (int i = 0; i < n; ++i) {
        lat_point a = p[i], b = p[(i + 1) % n];
        i128 side = (b.x - a.x) * (y - a.y) - (b.y - a.y) * (x - a.x);
        if (side == 0 && (x - a.x) * (x - b.x) + (y - a.y) * (y - b.y) <= 0)
            return 0;
        if (a.y <= y && y < b.y && side > 0) ++winding;
        if (b.y <= y && y < a.y && side < 0) --winding;
    }
    CHECK(winding == 0 || winding == 1);
    return winding ? 1 : -1;
}

static void lat_pick(const char *name, const lat_point *p, int n) {
    CHECK(n >= 3 && n <= 6);
    i128 vertices[12], triangles[4], boundary[6];
    i128 xmin = p[0].x, xmax = p[0].x, ymin = p[0].y, ymax = p[0].y;
    i128 twice_area = 0, steps = 0, fan = 0;
    for (int i = 0; i < n; ++i) {
        lat_point a = p[i], b = p[(i + 1) % n];
        vertices[2 * i] = a.x;
        vertices[2 * i + 1] = a.y;
        if (a.x < xmin) xmin = a.x;
        if (a.x > xmax) xmax = a.x;
        if (a.y < ymin) ymin = a.y;
        if (a.y > ymax) ymax = a.y;
        twice_area += lat_det(a, b);
        boundary[i] = lat_gcd(b.x - a.x, b.y - a.y);
        steps += boundary[i];
        for (int j = 0; j < n; ++j) {
            if (j == i || j == (i + 1) % n) continue;
            i128 area = lat_det(a, b) + lat_det(b, p[j]) + lat_det(p[j], a);
            CHECK(area > 0);
            if (j == 0) {
                triangles[i - 1] = area;
                fan += area;
            }
        }
    }
    i128 interior = 0, edge = 0;
    for (i128 y = ymin; y <= ymax; ++y) {
        for (i128 x = xmin; x <= xmax; ++x) {
            int kind = lat_winding(p, n, x, y);
            interior += kind == 1;
            edge += kind == 0;
        }
    }
    CHECK(steps == edge && fan == twice_area);
    CHECK(twice_area + 2 == 2 * interior + edge);
    lat_emit(name, "vertices", 2 * n, vertices);
    lat_emit(name, "triangles", n - 2, triangles);
    lat_emit(name, "boundary", n, boundary);
    lat_emit(name, "counts", 3, (i128[]){twice_area, interior, edge});
}

typedef enum { LAT_SIMPLEX, LAT_CUBE, LAT_CROSS, LAT_REEVE } lat_family;

static i128 lat_choose(int n, int k) {
    if (k > n) return 0;
    i128 value = 1;
    for (int j = 1; j <= k; ++j)
        value = value * (n - j + 1) / j;
    return value;
}

static void lat_count(lat_family family, int d, int r, int t, i128 *total, i128 *strict) {
    *total = *strict = 0;
    switch (family) {
    case LAT_SIMPLEX:
        /* Weak or positive compositions of t into d+1 parts. */
        *total = lat_choose(t + d, d);
        *strict = lat_choose(t - 1, d);
        break;
    case LAT_CUBE:
        *total = *strict = 1;
        for (int j = 0; j < d; ++j) {
            *total *= t + 1;
            *strict *= t - 1;
        }
        break;
    case LAT_CROSS:
        /* Choose k nonzero coordinates, signs and positive magnitudes. */
        for (int k = 0; k <= d; ++k) {
            i128 signed_supports = lat_choose(d, k) * (1 << k);
            *total += signed_supports * lat_choose(t, k);
            *strict += signed_supports * lat_choose(t - 1, k);
        }
        break;
    case LAT_REEVE:
        /* For fixed x,y the integer z lie in a single closed interval.
           Strict inequalities remove both ends, or the single coincident end. */
        for (int x = 0; x <= t; ++x) {
            for (int y = 0; y <= t; ++y) {
                i128 low = x + y > t ? r * (x + y - t) : 0;
                i128 high = r * (x < y ? x : y);
                CHECK(low <= high);
                *total += high - low + 1;
                if (low < high) *strict += high - low - 1;
                if (t == 1) CHECK(low == high && low == r * x * y);
            }
        }
        break;
    }
}

static void lat_reeve(const char *name, int r, const i128 *h, const i128 *coeff) {
    i128 vertices[] = {0,0,0, 1,0,0, 0,1,0, 1,1,r};
    /* Scalar triple product of the edge vectors from the origin. */
    const i128 *a = vertices + 3, *b = vertices + 6, *c = vertices + 9;
    i128 det = a[0] * (b[1]*c[2] - b[2]*c[1]) + a[1] * (b[2]*c[0] - b[0]*c[2])
             + a[2] * (b[0]*c[1] - b[1]*c[0]);
    CHECK(det == r && det == coeff[3]);
    i128 heights[7], histogram[4] = {0};
    CHECK(r >= 1 && r <= 7);
    /* At altitude k, lift coefficients scaled by r are fixed modulo r
       by integrality of x, y and the last (homogenizing) coordinate. */
    for (int k = 0; k < r; ++k) {
        int b = (r - k) % r;
        int a = (r - (k + 2 * b) % r) % r;
        CHECK((b + k) % r == 0 && (a + 2 * b + k) % r == 0);
        int height = (a + 2 * b + k) / r;
        CHECK(height == (k == 0 ? 0 : 2));
        heights[k] = height;
        ++histogram[height];
    }
    for (int i = 0; i <= 3; ++i) CHECK(histogram[i] == h[i]);
    CHECK(coeff[0] == 6 && coeff[1] == 12 - r && coeff[2] == 6 && coeff[3] == r);
    lat_emit(name, "vertices", 12, vertices);
    lat_emit(name, "heights", r, heights);
}

static i128 lat_eval(const i128 *coeff, int d, int t) {
    i128 value = coeff[d];
    for (int j = d - 1; j >= 0; --j) value = value * t + coeff[j];
    return value;
}

static void lat_ehrhart(lat_family family, int d, int r) {
    static const char *const names[] = {"simplex", "cube", "cross", "reeve"};
    CHECK(d >= 2 && d <= 4 && (family != LAT_REEVE || d == 3));
    char name[32];
    int size = snprintf(name, sizeof name, "%s%d", names[family], family == LAT_REEVE ? r : d);
    CHECK(size > 0 && size < (int)sizeof name);
    i128 closed[6] = {1}, interior[6] = {0};
    for (int t = 1; t <= 5; ++t) {
        lat_count(family, d, r, t, &closed[t], &interior[t]);
    }

    /* Solve L(i) = sum_j h*_j binom(i+d-j,d) by forward substitution.
       Expand d! L(t) using only integer linear factors. */
    i128 h[5] = {0}, coeff[5] = {0};
    i128 scale = 1, sum = 0;
    for (int i = 0; i <= d; ++i) {
        if (i) scale *= i;
        h[i] = closed[i];
        for (int j = 0; j < i; ++j) h[i] -= h[j] * lat_choose(i + d - j, d);
        CHECK(h[i] >= 0);
        sum += h[i];
        i128 basis[5] = {1};
        for (int m = 1; m <= d; ++m) {
            for (int k = m; k > 0; --k)
                basis[k] = basis[k - 1] + (m - i) * basis[k];
            basis[0] *= m - i;
        }
        for (int k = 0; k <= d; ++k) coeff[k] += h[i] * basis[k];
    }
    i128 volumes[] = {1, scale, 1 << d, r};
    CHECK(sum == volumes[family] && coeff[d] == sum && coeff[0] == scale);
    CHECK(h[d] == interior[1]);
    int sign = d % 2 == 0 ? 1 : -1;
    for (int t = 1; t <= 5; ++t) {
        CHECK(lat_eval(coeff, d, t) == scale * closed[t]);
        CHECK(lat_eval(coeff, d, -t) == sign * scale * interior[t]);
    }
    if (d == 3) CHECK(coeff[3] == closed[2] - 3*closed[1] + 3 + interior[1]);
    if (family == LAT_REEVE) {
        CHECK(closed[1] == 4 && interior[1] == 0);
        lat_reeve(name, r, h, coeff);
    }
    i128 polynomial[6] = {scale};
    for (int i = 0; i <= d; ++i) polynomial[i + 1] = coeff[i];
    i128 gcd = lat_gcd(coeff[d], scale);
    lat_emit(name, "closed", 5, closed + 1);
    lat_emit(name, "interior", 5, interior + 1);
    lat_emit(name, "polynomial", d + 2, polynomial);
    lat_emit(name, "hstar", d + 1, h);
    lat_emit(name, "volume", 2, (i128[]){coeff[d] / gcd, scale / gcd});
}

static void certify_lattice(void) {
    lat_pick("pick.unit", (lat_point[]){{0,0},{1,0},{0,1}}, 3);
    lat_pick("pick.box", (lat_point[]){{-2,-1},{3,-1},{3,2},{-2,2}}, 4);
    lat_pick("pick.skew", (lat_point[]){{-2,1},{4,-2},{2,5}}, 3);
    lat_pick("pick.hex", (lat_point[]){{-3,0},{-1,-2},{3,-1},{4,2},{1,4},{-2,3}}, 6);
    for (int d = 2; d <= 4; ++d) {
        lat_ehrhart(LAT_SIMPLEX, d, 1);
        lat_ehrhart(LAT_CUBE, d, 1);
        lat_ehrhart(LAT_CROSS, d, 1);
    }
    const int indices[] = {1, 2, 3, 5, 7};
    for (int i = 0; i < 5; ++i) lat_ehrhart(LAT_REEVE, 3, indices[i]);
}

#endif
