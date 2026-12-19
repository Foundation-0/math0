/* Independent algebra checks. No kernel tables or generated input are used. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef uint8_t gf;
enum { LIMIT = 255 };

/* Horner evaluation of the multiplier, reducing after each shift. */
static unsigned product(unsigned a, unsigned b, unsigned modulus, unsigned bits)
{
    unsigned p = 0;
    for (unsigned i = bits; i-- > 0;) {
        p <<= 1;
        if (p & (1u << bits))
            p ^= modulus;
        if ((b >> i) & 1u)
            p ^= a;
    }
    return p;
}

/* One immutable table per calling thread after initialization. */
static _Thread_local gf mul[256][256], inv[256];

static void init_field(void)
{
    if (inv[1])
        return;
    for (unsigned a = 1; a < 256; ++a)
        for (unsigned b = 1; b < 256; ++b) {
            mul[a][b] = (gf) product(a, b, 0x11b, 8);
            if (mul[a][b] == 1)
                inv[a] = (gf) b;
        }
}

typedef struct {
    unsigned n, k, r;
    gf x[LIMIT], h[LIMIT][LIMIT];
} code;

static void init_code(code *c, unsigned n, unsigned k)
{
    c->n = n;
    c->k = k;
    c->r = n - k;
    c->x[0] = 1;
    for (unsigned i = 1; i < n; ++i)
        c->x[i] = mul[3][c->x[i - 1]];
    for (unsigned i = 0; i < n; ++i) {
        gf d = 1;
        for (unsigned j = 0; j < n; ++j)
            if (j != i)
                d = mul[d][c->x[i] ^ c->x[j]];
        c->h[0][i] = inv[d];
        for (unsigned j = 1; j < c->r; ++j)
            c->h[j][i] = mul[c->x[i]][c->h[j - 1][i]];
    }
}

/* Gauss-Jordan reduction with one right-hand side. Return the determinant. */
typedef gf matrix[LIMIT][LIMIT + 1];

static gf eliminate(matrix a, unsigned n)
{
    gf det = 1;
    for (unsigned j = 0; j < n; ++j) {
        unsigned pivot = j;
        while (pivot < n && !a[pivot][j])
            ++pivot;
        if (pivot == n)
            return 0;
        gf p = a[pivot][j];
        det = mul[det][p];
        for (unsigned k = j; k <= n; ++k) {
            gf t = a[j][k];
            a[j][k] = mul[a[pivot][k]][inv[p]];
            if (j != pivot)
                a[pivot][k] = t;
        }
        for (unsigned i = 0; i < n; ++i) {
            if (i == j || !a[i][j])
                continue;
            gf scale = a[i][j];
            for (unsigned k = j; k <= n; ++k)
                a[i][k] ^= mul[scale][a[j][k]];
        }
    }
    return det;
}

static int syndrome(const code *c, const gf *v, gf *s)
{
    gf any = 0;
    for (unsigned j = 0; j < c->r; ++j) {
        s[j] = 0;
        for (unsigned i = 0; i < c->n; ++i)
            s[j] ^= mul[c->h[j][i]][v[i]];
        any |= s[j];
    }
    return any;
}

static gf evaluate(const gf *a, unsigned count, gf point)
{
    gf v = 0;
    while (count)
        v = mul[v][point] ^ a[--count];
    return v;
}

/* Check all r equations, including the zero tail forced by deg(omega) < d. */
static int key_valid(const gf *s, unsigned r, const gf *lambda,
                     unsigned d, const gf *omega)
{
    if (lambda[0] != 1 || !lambda[d])
        return 0;
    for (unsigned j = 0; j < r; ++j) {
        gf value = 0;
        for (unsigned i = 0; i <= d && i <= j; ++i)
            value ^= mul[lambda[i]][s[j - i]];
        if (value != (j < d ? omega[j] : 0))
            return 0;
    }
    return 1;
}

static int correct(const code *c, const gf *received, const gf *erased,
                   const gf *lambda, const gf *omega, unsigned d, gf *out)
{
    gf derivative[LIMIT] = {0}, candidate[LIMIT], residual[LIMIT];
    unsigned roots = 0;
    for (unsigned j = 1; j <= d; j += 2)
        derivative[j - 1] = lambda[j];
    for (unsigned i = 0; i < c->n; ++i) {
        candidate[i] = received[i];
        gf z = inv[c->x[i]];
        if (evaluate(lambda, d + 1, z)) {
            if (erased[i])
                return -1;
            continue;
        }
        ++roots;
        /* S begins at power zero and the check columns have weights h[0]. */
        gf denominator = mul[c->h[0][i]][evaluate(derivative, d, z)];
        gf numerator = mul[c->x[i]][evaluate(omega, d, z)];
        if (!denominator || (!erased[i] && !numerator))
            return -1;
        candidate[i] ^= mul[numerator][inv[denominator]];
    }
    if (roots != d || syndrome(c, candidate, residual))
        return -1;
    memcpy(out, candidate, c->n);
    return 0;
}

/* Peterson-Gorenstein-Zierler decoding. The tail of E*S is a sum of
   exponentials on the unknown support. Its leading Hankel block has rank
   equal to the number of unknown errors at the correct trial degree. */
static int decode(const code *c, const gf *received, const gf *erased, gf *out)
{
    gf s[LIMIT], t[LIMIT], erasure[LIMIT] = {1};
    unsigned e = 0;
    syndrome(c, received, s);
    for (unsigned i = 0; i < c->n; ++i) {
        if (!erased[i])
            continue;
        if (erased[i] != 1 || e == c->r)
            return -1;
        ++e;
        for (unsigned j = e; j; --j)
            erasure[j] ^= mul[c->x[i]][erasure[j - 1]];
    }
    for (unsigned j = e; j < c->r; ++j) {
        t[j - e] = 0;
        for (unsigned i = 0; i <= e; ++i)
            t[j - e] ^= mul[erasure[i]][s[j - i]];
    }
    matrix a;
    for (unsigned q = 0; e + 2 * q <= c->r; ++q) {
        for (unsigned i = 0; i < q; ++i)
            for (unsigned j = 0; j <= q; ++j)
                a[i][j] = t[i + j];
        if (!eliminate(a, q))
            continue;

        /* Reverse the monic recurrence and multiply by E. */
        unsigned d = e + q;
        gf lambda[LIMIT] = {0}, omega[LIMIT] = {0};
        for (unsigned i = 0; i <= e; ++i) {
            lambda[i] ^= erasure[i];
            for (unsigned j = 0; j < q; ++j)
                lambda[i + q - j] ^= mul[erasure[i]][a[j][q]];
        }
        for (unsigned j = 0; j < d; ++j)
            for (unsigned i = 0; i <= j; ++i)
                omega[j] ^= mul[lambda[i]][s[j - i]];
        if (key_valid(s, c->r, lambda, d, omega) &&
            !correct(c, received, erased, lambda, omega, d, out))
            return 0;
    }
    return -1;
}

/* All three buffers are n bytes. Return 0 on success, -1 on failure.
   Failures leave corrected untouched. Erasure flags are exactly 0 or 1. */
int verify_decode(unsigned n, unsigned k, const uint8_t *received,
                  const uint8_t *erased_mask, uint8_t *corrected)
{
    if (!k || k >= n || n > LIMIT || !received || !erased_mask || !corrected)
        return -1;
    init_field();
    code c;
    init_code(&c, n, k);
    return decode(&c, received, erased_mask, corrected);
}

#ifndef VERIFY_LIBRARY
#define CHECK(expr) do { \
    if (!(expr)) { \
        fprintf(stderr, "verification failed at line %d: %s\n", __LINE__, #expr); \
        exit(EXIT_FAILURE); \
    } \
} while (0)

static unsigned weight(uint32_t word)
{
    unsigned count = 0;
    for (; word; word &= word - 1)
        ++count;
    return count;
}

static unsigned order(unsigned x, unsigned modulus)
{
    unsigned v = 1;
    for (unsigned i = 1; i <= 255; ++i) {
        v = product(v, x, modulus, 8);
        if (v == 1)
            return i;
    }
    return 0;
}

static void check_field(void)
{
    init_field();
    CHECK(order(3, 0x11b) == 255);
    CHECK(order(2, 0x11b) == 51);
    CHECK(order(2, 0x11d) == 255);
    CHECK(order(2, 0x101) == 8);
    CHECK(product(3, 0xff, 0x101, 8) == 0);
    for (unsigned a = 1; a < 256; ++a) {
        CHECK(mul[a][inv[a]] == 1);
        unsigned seen[256] = {0};
        for (unsigned b = 1; b < 256; ++b) {
            gf v = mul[a][b];
            CHECK(v && !seen[v] && v == mul[b][a]);
            seen[v] = 1;
        }
    }
    puts("GF(256) 255 inverses, 65025 unit products, orders 255/51/255/8");
}

/* These concrete matrix proofs enumerate all subsets, so n is small. */
static unsigned check_vandermonde(const code *c)
{
    matrix g, a;
    CHECK(c->n <= 11);
    for (unsigned i = 0; i < c->n; ++i) {
        g[0][i] = 1;
        for (unsigned j = 1; j < c->k; ++j)
            g[j][i] = mul[g[j - 1][i]][c->x[i]];
    }
    for (unsigned j = 0; j < c->k; ++j) {
        gf s[LIMIT];
        CHECK(!syndrome(c, g[j], s));
    }
    unsigned minors = 0;
    for (unsigned mask = 0; mask < (1u << c->n); ++mask) {
        if (weight(mask) != c->k)
            continue;
        gf expected = 1;
        unsigned col = 0;
        for (unsigned i = 0; i < c->n; ++i) {
            if (!(mask & (1u << i)))
                continue;
            for (unsigned j = 0; j < i; ++j)
                if (mask & (1u << j))
                    expected = mul[expected][c->x[i] ^ c->x[j]];
            for (unsigned row = 0; row < c->k; ++row)
                a[row][col] = g[row][i];
            ++col;
        }
        for (unsigned row = 0; row < c->k; ++row)
            a[row][c->k] = 0;
        CHECK(expected && eliminate(a, c->k) == expected);
        ++minors;
    }
    return minors;
}

static void check_obstructions(const code *c)
{
    gf minimum[LIMIT], v[LIMIT] = {0}, erased[LIMIT] = {0}, out[LIMIT], s[LIMIT];
    unsigned t = c->r / 2, w = 0;
    for (unsigned i = 0; i < c->n; ++i) {
        minimum[i] = 1;
        for (unsigned j = 0; j + 1 < c->k; ++j)
            minimum[i] = mul[minimum[i]][c->x[i] ^ c->x[j]];
        if (minimum[i]) {
            ++w;
            if (w <= t + 1)
                v[i] = minimum[i];
        }
    }
    CHECK(w == c->r + 1 && !syndrome(c, minimum, s));
    CHECK(w - (t + 1) == t && syndrome(c, v, s));
    CHECK(!decode(c, v, erased, out));
    CHECK(!memcmp(out, minimum, c->n) && !syndrome(c, out, s));

    /* Single-symbol corruption with a prescribed locator and evaluator. */
    memset(v, 0, sizeof v);
    v[1] = 1;
    CHECK(syndrome(c, v, s));
    gf lambda[] = {1, c->x[1]}, omega[] = {c->h[0][1]};
    CHECK(key_valid(s, c->r, lambda, 1, omega));
    lambda[1] ^= 1;
    CHECK(!key_valid(s, c->r, lambda, 1, omega));
    lambda[1] ^= 1;
    omega[0] ^= 1;
    CHECK(!key_valid(s, c->r, lambda, 1, omega));
}

static void check_rs(unsigned n, unsigned k, unsigned minors, unsigned cases)
{
    code c;
    init_code(&c, n, k);
    CHECK(check_vandermonde(&c) == minors);
    check_obstructions(&c);

    gf message[LIMIT], sent[LIMIT], received[LIMIT], erased[LIMIT], out[LIMIT];
    for (unsigned i = 0; i < k; ++i)
        message[i] = (gf) (17 + 31 * i);
    for (unsigned i = 0; i < n; ++i)
        sent[i] = evaluate(message, k, c.x[i]);
    unsigned full = (1u << n) - 1, tested = 0;
    for (unsigned e = 0; e <= full; ++e) {
        if (weight(e) > c.r)
            continue;
        unsigned remaining = full ^ e;
        for (unsigned u = remaining;; u = (u - 1) & remaining) {
            if (weight(e) + 2 * weight(u) <= c.r) {
                for (unsigned i = 0; i < n; ++i) {
                    erased[i] = (e >> i) & 1;
                    received[i] = sent[i];
                    if ((u | e) & (1u << i))
                        received[i] ^= (gf) (1 + (37 * i + 13 * e + u) % 255);
                }
                CHECK(!decode(&c, received, erased, out));
                CHECK(!memcmp(out, sent, n));
                ++tested;
            }
            if (!u)
                break;
        }
    }
    CHECK(tested == cases);

    memset(erased, 0, sizeof erased);
    for (unsigned i = 0; i < n; ++i) {
        memcpy(received, sent, n);
        for (unsigned m = 1; m <= 255; ++m) {
            received[i] = sent[i] ^ m;
            CHECK(!decode(&c, received, erased, out));
            CHECK(!memcmp(out, sent, n));
        }
    }
    /* A declared erasure may already contain the correct value. */
    memset(erased, 1, c.r);
    CHECK(!verify_decode(n, k, sent, erased, out) && !memcmp(out, sent, n));
    erased[c.r] = 1;
    CHECK(verify_decode(n, k, sent, erased, out) == -1);
    CHECK(!memcmp(out, sent, n));
    printf("RS [%u,%u,%u] %u minors, %u supports, %u single errors, "
           "miscorrection %u -> %u, two key forgeries rejected\n",
           n, k, c.r + 1, minors, tested, 255 * n, c.r / 2 + 1, c.r / 2);
}

/* At k=1 every codeword is constant. This reaches the largest possible
   locator degrees while giving an independent test for unique recovery. */
static void check_limits(void)
{
    gf v[255] = {0}, erased[255] = {0}, out[255], zero[255] = {0};
    CHECK(verify_decode(255, 0, v, erased, out) == -1);
    CHECK(verify_decode(256, 1, v, erased, out) == -1);
    CHECK(verify_decode(255, 1, NULL, erased, out) == -1);
    erased[254] = 2;
    CHECK(verify_decode(255, 1, v, erased, out) == -1);
    erased[254] = 0;

    for (unsigned i = 0; i < 127; ++i)
        v[i] = (gf) (i + 1);
    CHECK(!verify_decode(255, 1, v, erased, out) && !memcmp(out, zero, 255));
    v[127] = 128;
    /* No symbol occurs at least 128 times. */
    CHECK(verify_decode(255, 1, v, erased, out) == -1 && !memcmp(out, zero, 255));
    for (unsigned i = 0; i < 254; ++i) {
        erased[i] = 1;
        v[i] = (gf) (i + 1);
    }
    CHECK(!verify_decode(255, 1, v, erased, out) && !memcmp(out, zero, 255));
    puts("RS [255,1,255] recovered 127 errors and 254 erasures in separate trials");
}

static int inverse17(int x)
{
    for (int y = 1; y < 17; ++y)
        if (x * y % 17 == 1)
            return y;
    return 0;
}

static void check_cauchy(void)
{
    int g[5][9] = {{0}}, h[4][9] = {{0}};
    for (int i = 0; i < 5; ++i) {
        g[i][i] = 1;
        for (int j = 0; j < 4; ++j) {
            g[i][5 + j] = inverse17(17 + i - (5 + j));
            h[j][i] = 17 - g[i][5 + j];
            h[j][5 + j] = 1;
        }
    }
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < 4; ++j) {
            int dot = 0;
            for (int col = 0; col < 9; ++col)
                dot += g[i][col] * h[j][col];
            CHECK(dot % 17 == 0);
        }
    unsigned count = 0;
    for (unsigned mask = 0; mask < 512; ++mask) {
        if (weight(mask) != 5)
            continue;
        int a[5][5], k = 0;
        for (int i = 0; i < 9; ++i)
            if (mask & (1u << i)) {
                for (int j = 0; j < 5; ++j)
                    a[k][j] = g[j][i];
                ++k;
            }
        for (int j = 0; j < 5; ++j) {
            int p = j;
            while (p < 5 && !a[p][j])
                ++p;
            CHECK(p < 5);
            if (p != j)
                for (int l = j; l < 5; ++l) {
                    int v = a[p][l];
                    a[p][l] = a[j][l];
                    a[j][l] = v;
                }
            for (int i = j + 1; i < 5; ++i)
                for (int l = j + 1; l < 5; ++l)
                    a[i][l] = (a[j][j] * a[i][l] - a[i][j] * a[j][l] + 289) % 17;
        }
        ++count;
    }
    CHECK(count == 126);
    puts("GF(17) Cauchy [9,5,5] 126 minors");
}

/* Systematic Golay construction. Store only the punctured leaders.
   Whole-word parity then determines any correction at coordinate 23. */
static unsigned golay_remainder(uint32_t v)
{
    v &= 0x7fffffu;
    for (int i = 22; i >= 11; --i)
        if (v & (1u << i))
            v ^= 0xae3u << (i - 11);
    return v;
}

static uint32_t golay_word(unsigned message)
{
    uint32_t upper = message << 11;
    uint32_t v = upper ^ golay_remainder(upper);
    return v | ((weight(v) & 1u) << 23);
}

/* Next higher unsigned integer with the same Hamming weight. */
static uint32_t next_mask(uint32_t v)
{
    if (!v)
        return UINT32_MAX;
    uint32_t low = v & (0u - v);
    uint32_t carry = v + low;
    return carry | (((carry ^ v) >> 2) / low);
}

static void check_golay(void)
{
    for (unsigned i = 0; i < 12; ++i)
        for (unsigned j = 0; j < 12; ++j)
            CHECK(!(weight(golay_word(1u << i) & golay_word(1u << j)) & 1u));

    unsigned counts[25] = {0};
    for (unsigned m = 0; m < 4096; ++m) {
        uint32_t w = golay_word(m);
        CHECK(((w >> 11) & 4095u) == m && !golay_remainder(w));
        ++counts[weight(w)];
    }
    CHECK(counts[0] == 1 && counts[8] == 759 && counts[12] == 2576 &&
          counts[16] == 759 && counts[24] == 1);

    uint32_t leader[2048];
    for (unsigned i = 0; i < 2048; ++i)
        leader[i] = UINT32_MAX;
    for (unsigned w = 0; w <= 3; ++w)
        for (uint32_t v = (1u << w) - 1; v < (1u << 23); v = next_mask(v)) {
            unsigned s = golay_remainder(v);
            CHECK(leader[s] == UINT32_MAX);
            leader[s] = v;
        }
    for (unsigned i = 0; i < 2048; ++i)
        CHECK(leader[i] != UINT32_MAX);
    uint32_t wrong = 0x63 ^ leader[golay_remainder(0x63)];
    CHECK(wrong == 0xae3 && weight(wrong ^ 0x63) == 3 && !golay_remainder(wrong));

    unsigned fixed = 0, detected = 0;
    uint32_t base = golay_word(0x5ba);
    for (unsigned w = 0; w <= 4; ++w)
        for (uint32_t v = (1u << w) - 1; v < (1u << 24); v = next_mask(v)) {
            uint32_t y = base ^ v;
            uint32_t flip = leader[golay_remainder(y)];
            flip |= (weight(y ^ flip) & 1u) << 23;
            if (w <= 3) {
                CHECK((y ^ flip) == base);
                ++fixed;
            } else {
                CHECK(weight(flip) == 4);
                ++detected;
            }
        }
    CHECK(fixed == 2325 && detected == 10626);
    puts("Golay [24,12,8] 4096 words, 2325 correctable masks, 10626 detected quads");
}

static unsigned hamming_syndrome(unsigned word)
{
    unsigned s = 0;
    for (unsigned col = 1; word; word >>= 1, ++col)
        if (word & 1u)
            s ^= col;
    return s;
}

static void check_hamming(unsigned n, unsigned k)
{
    unsigned count = 0, min_weight = n, extended = n + 1;
    for (unsigned w = 0; w < (1u << n); ++w) {
        unsigned s = hamming_syndrome(w);
        CHECK(s <= n);
        if (s) {
            CHECK(!hamming_syndrome(w ^ (1u << (s - 1))));
        } else {
            ++count;
            unsigned d = weight(w);
            if (d && d < min_weight)
                min_weight = d;
            d += d & 1u;
            if (d && d < extended)
                extended = d;
        }
    }
    CHECK(count == (1u << k) && min_weight == 3 && count * (n + 1) == (1u << n));
    CHECK(extended == 4 && count * (n + 2) < (1u << (n + 1)));
    printf("Hamming [%u,%u,3] %u words, %u received vectors\n", n, k, count, 1u << n);
}

/* Form the binary BCH generator from the Frobenius closure of its
   consecutive roots, then enumerate every nonzero polynomial multiple. */
static void check_bch(unsigned k, unsigned delta, unsigned expected)
{
    unsigned alpha[16] = {1}, roots[15] = {0};
    for (unsigned i = 1; i <= 15; ++i) {
        alpha[i] = product(alpha[i - 1], 2, 0x13, 4);
        CHECK((alpha[i] == 1) == (i == 15));
    }
    for (unsigned i = 1; i < delta; ++i)
        for (unsigned j = i; !roots[j]; j = 2 * j % 15)
            roots[j] = 1;

    unsigned g[16] = {1}, degree = 0;
    for (unsigned i = 0; i < 15; ++i) {
        if (!roots[i])
            continue;
        ++degree;
        for (unsigned j = degree; j; --j)
            g[j] = g[j - 1] ^ product(g[j], alpha[i], 0x13, 4);
        g[0] = product(g[0], alpha[i], 0x13, 4);
    }
    unsigned generator = 0;
    for (unsigned i = 0; i <= degree; ++i) {
        CHECK(g[i] < 2);
        generator |= g[i] << i;
    }
    CHECK(degree == 15 - k && generator == expected);
    unsigned min_weight = 15;
    for (unsigned m = 1; m < (1u << k); ++m) {
        unsigned v = 0;
        for (unsigned i = 0; i < k; ++i)
            if (m & (1u << i))
                v ^= generator << i;
        for (unsigned i = 1; i < delta; ++i) {
            unsigned value = 0;
            for (int j = 14; j >= 0; --j)
                value = product(value, alpha[i], 0x13, 4) ^ ((v >> j) & 1u);
            CHECK(!value);
        }
        if (weight(v) < min_weight)
            min_weight = weight(v);
    }
    CHECK(min_weight == delta);
    printf("BCH [15,%u,%u] %u consecutive roots, %u words\n",
           k, min_weight, delta - 1, 1u << k);
}

int main(void)
{
    check_field();
    check_rs(8, 4, 70, 423);
    check_rs(11, 5, 462, 8427);
    check_limits();
    check_cauchy();
    check_golay();
    check_hamming(7, 4);
    check_hamming(15, 11);
    check_bch(7, 5, 0x1d1);
    check_bch(5, 7, 0x537);
    return EXIT_SUCCESS;
}
#endif
