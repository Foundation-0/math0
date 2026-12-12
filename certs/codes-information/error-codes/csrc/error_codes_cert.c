/* Independent fixed-catalog certificate checker. No generated code or tables. */
#include <inttypes.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 Wide;
typedef uint64_t U;
enum { MAX_N = 24, MAX_FIELDS = 640, MAX_LINE = 8192 };

static U power(int base, int exponent)
{
    U value = 1;
    for (int i = 0; i < exponent; ++i)
        value *= base;
    return value;
}

static U choose(int n, int k)
{
    U value = 1;
    for (int i = 1; i <= k; ++i)
        value = value * (n + 1 - i) / i;
    return value;
}

static U gcd(U a, U b)
{
    while (b) {
        U next = a % b;
        a = b;
        b = next;
    }
    return a;
}

/* Differentiate the coordinate generating function and clear its two
   linear denominators. Output K_0(x),...,K_n(x) in this order. */
static bool column(int n, int q, int x, Wide *out)
{
    out[0] = 1;
    out[1] = (q - 1) * n - q * x;
    for (int k = 1; k < n; ++k) {
        Wide top = ((q - 1) * (n - k) + k - q * x) * out[k]
                 - (q - 1) * (n - k + 1) * out[k - 1];
        if (top % (k + 1))
            return false;
        out[k + 1] = top / (k + 1);
    }
    return true;
}

static bool macwilliams(const U *a, const U *b, int n, int q)
{
    Wide transformed[MAX_N + 1] = {0}, coeff[MAX_N + 1], order = 0;
    for (int j = 0; j <= n; ++j) {
        if (!column(n, q, j, coeff))
            return false;
        order += a[j];
        for (int i = 0; i <= n; ++i)
            transformed[i] += a[j] * coeff[i];
    }
    for (int i = 0; i <= n; ++i)
        if (transformed[i] != order * b[i])
            return false;
    return order > 0;
}

#include "quantum.h"

static bool orthogonal(const U *a, int rows, const U *b, int cols, int q, int n)
{
    for (int i = 0; i < rows; ++i) {
        for (int j = 0; j < cols; ++j) {
            U product = 0;
            for (int t = 0; t < n; ++t)
                product += a[i * n + t] * b[j * n + t];
            if (product % q)
                return false;
        }
    }
    return true;
}

/* A base-q counter adds one row for each digit touched by a carry.
   A unique preimage of zero certifies full row rank by linearity. */
static bool histogram(const U *rows, int k, int n, int q, U *counts)
{
    int word[MAX_N] = {0};
    U total = power(q, k);
    for (U m = 0; m < total; ++m) {
        int w = 0;
        for (int j = 0; j < n; ++j)
            w += word[j] != 0;
        ++counts[w];
        if (m + 1 == total)
            break;
        U carry = m + 1;
        for (int i = 0; i < k; ++i) {
            for (int j = 0; j < n; ++j) {
                word[j] += (int)rows[i * n + j];
                if (word[j] >= q)
                    word[j] -= q;
            }
            if (carry % q)
                break;
            carry /= q;
        }
    }
    return counts[0] == 1;
}

static bool verify_classical(const U *v, size_t len)
{
    int q = v[0], n = v[1], k = v[2], d = v[3];
    if (len != (size_t)(5 + n * n + 2 * (n + 1)))
        return false;
    const U *g = v + 5, *h = g + n * k, *a = g + n * n, *b = a + n + 1;
    for (int j = 0; j < n * n; ++j)
        if (g[j] >= (U)q)
            return false;
    if (!orthogonal(g, k, h, n - k, q, n))
        return false;
    bool self_dual = (2 * k == n && orthogonal(h, k, h, k, q, n));
    if (v[4] != (U)self_dual)
        return false;

    U primal[MAX_N + 1] = {0}, dual[MAX_N + 1] = {0};
    if (!histogram(g, k, n, q, primal) || !histogram(h, n - k, n, q, dual))
        return false;
    for (int i = 0; i <= n; ++i) {
        if (primal[i] != a[i] || dual[i] != b[i])
            return false;
        if (i > 0 && i < d && primal[i])
            return false;
    }
    return primal[d] && macwilliams(primal, dual, n, q);
}

static U griesmer(int q, int k, int d)
{
    U result = 0;
    while (k-- > 0) {
        result += d;
        d = (d + q - 1) / q;
    }
    return result;
}

static bool reduced(U num, U den, U a, U b)
{
    return b && gcd(a, b) == 1 && (Wide)num * b == (Wide)den * a;
}

enum Purpose { ATTAINED, BOTH, BOUNDARY, STRICT };

/* Vectors use their first coordinates as common denominators.
   Fixed keys give q^n <= 2^24 here. With coordinates <= 10^9,
   all cross products, including supplied 15-digit fields, fit in Wide. */
static bool verify_lp(const U *v, size_t len, enum Purpose purpose)
{
    int q = v[0], n = v[1], k = v[2], d = v[3];
    if (len != (size_t)(14 + 2 * (n + 1)))
        return false;
    const U *p = v + 14, *a = p + n + 1;
    U pg = 0, ag = 0, sum = 0;
    Wide moments[MAX_N + 1] = {0}, value0 = 0;
    if (!p[0] || !a[0])
        return false;
    for (int j = 0; j <= n; ++j) {
        if (p[j] > 1000000000 || a[j] > 1000000000 || (j && j < d && p[j]))
            return false;
        pg = gcd(pg, p[j]);
        ag = gcd(ag, a[j]);
        sum += p[j];
    }
    if (pg != 1 || ag != 1)
        return false;
    for (int j = 0; j <= n; ++j) {
        Wide col[MAX_N + 1], value = 0;
        if (!column(n, q, j, col))
            return false;
        for (int i = 0; i <= n; ++i) {
            moments[i] += col[i] * p[j];
            value += col[i] * a[i];
        }
        if (j >= d && value > 0)
            return false;
        if (j == 0)
            value0 = value;
    }
    for (int i = 1; i <= n; ++i)
        if (moments[i] < 0)
            return false;
    if (value0 * p[0] != (Wide)sum * a[0] || !reduced(sum, p[0], v[11], v[12]))
        return false;

    U size = power(q, k), ambient = power(q, n), singleton = power(q, n - d + 1);
    U volume = 0;
    for (int i = 0; i <= (d - 1) / 2; ++i)
        volume += choose(n, i) * power(q - 1, i);
    int gap = q * d - (q - 1) * n;
    U pn = gap > 0 ? q * d : 0, pd = gap > 0 ? gap : 1;
    int cap = 0;
    while (cap < n && griesmer(q, cap + 1, d) <= (U)n)
        ++cap;
    U length = griesmer(q, k, d);
    bool strict = (Wide)sum < (Wide)p[0] * singleton
               && (Wide)sum * volume < (Wide)p[0] * ambient
               && (Wide)sum < (Wide)p[0] * power(q, cap);
    if (v[4] != singleton || !reduced(ambient, volume, v[5], v[6]) ||
        !reduced(pn, pd, v[7], v[8]) || v[9] != length || v[10] != (U)cap ||
        v[13] != (U)strict)
        return false;
    switch (purpose) {
    case ATTAINED:
        return sum == size * p[0] && size <= singleton && size * volume <= ambient
            && (!pn || size * pd <= pn) && length <= (U)n && k <= cap;
    case BOTH:
        return sum < size * p[0] && length > (U)n;
    case BOUNDARY:
        return sum == size * p[0] && length == (U)n;
    case STRICT:
        return strict && sum < size * p[0];
    }
    return false;
}

static bool verify_residual(const U *v, size_t len)
{
    if (len < 10 || v[0] != 2)
        return false;
    int n = v[1], k = v[2], d = v[3];
    if (griesmer(2, k, d) != v[4] || v[4] > (U)n ||
        griesmer(2, k, d + 1) != v[5] || v[5] <= (U)n)
        return false;
    return v[6] == 2 && v[7] == (U)(n - d) && v[8] == (U)(k - 1) &&
           v[9] == (U)((d + 1) / 2) && verify_lp(v + 6, len - 6, STRICT);
}

/* Keys fix the theorem being checked, never the evidence for it.
   Validate before any narrowing conversions, array indexing or shifts. */
typedef struct {
    char tag;
    U key[4];
    enum Purpose purpose;
} Case;

#define CODES(tag) \
    {tag, {2,7,4,3}, ATTAINED}, {tag, {2,8,4,4}, ATTAINED}, \
    {tag, {3,11,6,5}, ATTAINED}, {tag, {3,12,6,6}, ATTAINED}, \
    {tag, {2,23,12,7}, ATTAINED}, {tag, {2,24,12,8}, ATTAINED}, \
    {tag, {7,6,3,4}, ATTAINED}, {tag, {7,6,2,5}, ATTAINED}, \
    {tag, {5,5,3,3}, ATTAINED}, {tag, {2,7,3,4}, ATTAINED}, \
    {tag, {2,16,5,8}, ATTAINED}

static const Case cases[] = {
    CODES('C'), CODES('L'),
    {'L', {2,8,5,4}, BOTH}, {'L', {2,15,8,5}, BOUNDARY},
    {'L', {2,9,5,4}, STRICT}, {'L', {2,10,6,4}, STRICT},
    {'L', {2,16,6,7}, STRICT}, {'R', {2,15,8,5}, STRICT},
    {'Q', {5,1,3}, ATTAINED}, {'Q', {7,1,3}, ATTAINED},
    {'Q', {9,1,3}, ATTAINED}, {'Q', {15,7,3}, ATTAINED},
    {'Q', {23,1,7}, ATTAINED}, {'S', {4,1,3}, BOTH}
};
enum { NCASES = sizeof(cases) / sizeof(cases[0]) };

typedef struct {
    char tag;
    size_t len;
    U v[MAX_FIELDS];
} Record;

/* Read a bounded LF-terminated line, draining overlong input in batch mode. */
static int read_record(FILE *input, Record *r)
{
    unsigned char line[MAX_LINE];
    size_t len = 0;
    int c;
    while ((c = fgetc(input)) != EOF && c != '\n')
        if (len < MAX_LINE)
            line[len++] = (unsigned char)c;
    if (c == EOF)
        return len ? -1 : 0;
    if (len < 3 || len >= MAX_LINE || line[1] != ' ')
        return -1;
    r->tag = (char)line[0];
    r->len = 0;
    for (size_t i = 2; i < len;) {
        size_t start = i;
        U x = 0;
        while (i < len && line[i] >= '0' && line[i] <= '9') {
            if (i - start == 15)
                return -1;
            x = x * 10 + line[i++] - '0';
        }
        if (i == start || (i > start + 1 && line[start] == '0') || r->len == MAX_FIELDS)
            return -1;
        r->v[r->len++] = x;
        if (i < len && (line[i++] != ' ' || i == len))
            return -1;
    }
    return 1;
}

static bool check(const Record *r, int index)
{
    const U *v = r->v;
    size_t width = r->tag == 'Q' || r->tag == 'S' ? 3 : 4;
    if (r->len < width)
        return false;
    for (int i = 0; i < NCASES; ++i) {
        if ((index >= 0 && i != index) || cases[i].tag != r->tag ||
            memcmp(cases[i].key, v, width * sizeof(U)))
            continue;
        switch (r->tag) {
        case 'C': return verify_classical(v, r->len);
        case 'L': return verify_lp(v, r->len, cases[i].purpose);
        case 'R': return verify_residual(v, r->len);
        case 'Q': return verify_quantum(v, r->len);
        case 'S': return r->len == 5 && v[3] == v[0] - v[1] &&
                         v[4] == 2 * (v[2] - 1) && v[3] < v[4];
        }
    }
    return false;
}

#define NUM "%" PRIu64
static void print_lp(const U *v)
{
    printf("L [" NUM "," NUM "," NUM "]_" NUM " LP=" NUM "/" NUM
           " Singleton=" NUM " Hamming=" NUM "/" NUM " Plotkin=",
           v[1], v[2], v[3], v[0], v[11], v[12], v[4], v[5], v[6]);
    if (v[7])
        printf(NUM "/" NUM, v[7], v[8]);
    else
        putchar('-');
    printf(" Griesmer=" NUM " kmax=" NUM " strict=" NUM "\n", v[9], v[10], v[13]);
}

static void report(const Record *r)
{
    const U *v = r->v;
    if (r->tag == 'C') {
        const U *b = v + r->len - v[1] - 1;
        U i = 1;
        while (i <= v[1] && !b[i])
            ++i;
        printf("C [" NUM "," NUM "," NUM "]_" NUM " dual_d=" NUM " self_dual=" NUM "\n",
               v[1], v[2], v[3], v[0], i, v[4]);
    } else if (r->tag == 'L') {
        print_lp(v);
    } else if (r->tag == 'R') {
        printf("R [15,8,5]_2 impossible via residual ");
        print_lp(v + 6);
    } else if (r->tag == 'Q') {
        const U *a = v + 7 + v[0] - v[1], *b = a + v[0] + 1;
        printf("Q [[" NUM "," NUM "," NUM "]] CSS=" NUM " low=" NUM " ball=" NUM
               " syndromes=" NUM " logical=" NUM " B_d-A_d=" NUM "\n",
               v[0], v[1], v[2], v[3], v[4], v[5], power(2, v[0] - v[1]),
               v[6], b[v[2]] - a[v[2]]);
    } else {
        printf("S [[4,1,3]] impossible redundancy=" NUM " required=" NUM "\n", v[3], v[4]);
    }
}

int main(int argc, char **argv)
{
    if (argc == 2 && !strcmp(argv[1], "--batch")) {
        Record r;
        bool failed = false, any = false;
        int status;
        while ((status = read_record(stdin, &r)) != 0) {
            any = true;
            bool valid = status == 1 && check(&r, -1);
            puts(valid ? "OK" : "REJECT");
            failed |= !valid;
        }
        return failed || !any || ferror(stdin);
    }
    if (argc > 2 || (argc == 2 && argv[1][0] == '-')) {
        fputs("usage: error_codes_cert [FILE | --batch]\n", stderr);
        return 2;
    }
    FILE *input = fopen(argc == 2 ? argv[1] : "certs/catalog.txt", "rb");
    if (!input) {
        fputs("REJECT input\n", stderr);
        return 1;
    }
    static Record records[NCASES];
    bool valid = true;
    for (int i = 0; i < NCASES; ++i) {
        if (read_record(input, &records[i]) != 1 || !check(&records[i], i)) {
            valid = false;
            break;
        }
    }
    if (fgetc(input) != EOF || ferror(input))
        valid = false;
    if (fclose(input) != 0 || !valid) {
        fputs("REJECT catalog\n", stderr);
        return 1;
    }
    for (int i = 0; i < NCASES; ++i)
        report(&records[i]);
    return 0;
}
