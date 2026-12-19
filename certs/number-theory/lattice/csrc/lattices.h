#ifndef LATTICE_CERTS_LATTICES_H
#define LATTICE_CERTS_LATTICES_H

/* Included after the verifier's CHECK, i128 and witnesses definitions. */

static int bit_weight(unsigned x)
{
    int w = 0;
    for (; x; x &= x - 1u)
        ++w;
    return w;
}

/* The 12 rows have distinct lowest set bits. */
static bool in_golay(unsigned x)
{
    for (int i = 0; i < 12; ++i)
        if ((x >> i) & 1u)
            x ^= (unsigned)witnesses[i];
    return x == 0;
}

/* Coordinates in units of 1/sqrt(8). Return the recovered codeword. */
static unsigned leech_member(const int v[24], int norm)
{
    int parity = (v[0] + 8) % 2;
    unsigned word = 0;
    int sum = 0, squares = 0;
    for (int i = 0; i < 24; ++i) {
        CHECK(-8 <= v[i] && v[i] <= 8);
        int residue = (v[i] + 8) % 4;
        CHECK(residue % 2 == parity);
        word |= (unsigned)(residue / 2) << i;
        sum += v[i];
        squares += v[i] * v[i];
    }
    CHECK(squares == 8 * norm);
    CHECK((sum - 4 * parity) % 8 == 0 && in_golay(word));
    return word;
}

/* Modulo two, q(x) = xGx^T/2 polarizes to B = G. Split off
   symplectic planes by elementary changes of basis. A plane has sum
   (-1)^q equal to -2 when both basis vectors have q=1, and +2 otherwise. */
static void gauss_phase(const int g[24][24], int n)
{
    int q[24], b[24][24];
    for (int i = 0; i < n; ++i) {
        q[i] = g[i][i] / 2 % 2;
        for (int j = 0; j < n; ++j)
            b[i][j] = g[i][j] % 2 != 0;
    }
    int value = 1;
    for (int k = 0; k < n; k += 2) {
        int p = k + 1;
        while (p < n && !b[k][p])
            ++p;
        CHECK(p < n);
        int t = q[p];
        q[p] = q[k+1];
        q[k+1] = t;
        for (int j = 0; j < n; ++j) {
            t = b[p][j];
            b[p][j] = b[k+1][j];
            b[k+1][j] = t;
        }
        for (int i = 0; i < n; ++i) {
            t = b[i][p];
            b[i][p] = b[i][k+1];
            b[i][k+1] = t;
        }
        value *= q[k] && q[k+1] ? -2 : 2;
        for (int i = k + 2; i < n; ++i) {
            for (int j = k; j <= k + 1; ++j) {
                if (!b[i][j])
                    continue;
                int h = j == k ? k + 1 : k;
                q[i] ^= q[h] ^ b[i][h];
                for (int r = k; r < n; ++r)
                    if (r != i) {
                        b[i][r] ^= b[h][r];
                        b[r][i] = b[i][r];
                    }
            }
            CHECK(!b[i][k] && !b[i][k+1]);
        }
    }
    CHECK(value == (1 << (n / 2)));
}

/* Fraction-free Gauss-Jordan on [G | I] gives [det(G) I | adj(G)].
   Positive leading minors certify definiteness. Hadamard's inequality
   bounds Gram minors by the product of squared row norms, at most 2^49. */
static i128 certify_gram(const int b[24][24], int n, int width, int scale)
{
    i128 a[24][48] = {{0}};
    int g[24][24];
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int dot = 0;
            for (int k = 0; k < width; ++k)
                dot += b[i][k] * b[j][k];
            CHECK(dot % scale == 0);
            g[i][j] = dot / scale;
            a[i][j] = g[i][j];
        }
        CHECK(g[i][i] % 2 == 0);
        a[i][n+i] = 1;
    }
    i128 previous = 1;
    for (int k = 0; k < n; ++k) {
        i128 pivot = a[k][k];
        CHECK(pivot > 0);
        for (int i = 0; i < n; ++i) {
            if (i == k)
                continue;
            for (int j = 0; j < 2 * n; ++j) {
                if (j == k)
                    continue;
                i128 z = pivot * a[i][j] - a[i][k] * a[k][j];
                CHECK(z % previous == 0);
                a[i][j] = z / previous;
            }
            a[i][k] = 0;
        }
        previous = pivot;
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            i128 dot = 0;
            for (int k = 0; k < n; ++k)
                dot += g[i][k] * a[k][n+j];
            CHECK(dot == (i == j ? previous : 0));
        }
    if (n == 8 || n == 24)
        gauss_phase(g, n);
    return previous;
}

static i128 int_power(int x, int exponent)
{
    i128 value = 1;
    for (int i = 0; i < exponent; ++i)
        value *= x;
    return value;
}

static void check_bases(void)
{
    int a[24][24] = {{1, -1, 0}, {0, 1, -1}};
    for (int i = 0; i < 2; ++i)
        CHECK(a[i][0] + a[i][1] + a[i][2] == 0);
    i128 det = certify_gram(a, 2, 3, 1);
    /* Dividing the root Gram by 2 gives minimum 1 and determinant 3/4. */
    CHECK(det == 3 && witnesses[36] == det && witnesses[37] == 2 * 2);
    CHECK(int_power(2, 2) * 3 == 4 * det);

    for (int n = 4; n <= 8; n *= 2) {
        int b[24][24] = {{0}};
        int first = n == 4 ? 0 : 1;
        int step = n == 4 ? 1 : 2;
        if (first)
            for (int j = 0; j < n; ++j)
                b[0][j] = 1;
        for (int i = first; i < n - 1; ++i) {
            b[i][i] = step;
            b[i][i+1] = -step;
        }
        b[n-1][n-2] = b[n-1][n-1] = step;
        for (int i = 0; i < n; ++i) {
            int sum = 0;
            for (int j = 0; j < n; ++j) {
                CHECK((b[i][j] - b[i][0]) % step == 0);
                sum += b[i][j];
            }
            CHECK(sum % (2 * step) == 0);
        }
        det = certify_gram(b, n, n, step * step);
        int index = n == 4 ? 2 : 256;
        CHECK(index * index == det * int_power(step, 2 * n));
        CHECK(det == witnesses[n == 4 ? 38 : 39]);
        CHECK(int_power(2, n) == det * (n == 4 ? 4 : 256));
    }

    /* The upper triangular basis has index 2^36 before scaling. */
    int l[24][24] = {{0}};
    for (int j = 0; j < 24; ++j)
        l[0][j] = j == 23 ? -3 : 1;
    for (int i = 1; i < 12; ++i)
        for (int j = 0; j < 24; ++j)
            l[i][j] = 2 * ((witnesses[i] >> j) & 1);
    for (int i = 12; i < 23; ++i) {
        l[i][i] = 4;
        l[i][23] = -4;
    }
    l[23][23] = 8;
    i128 index = 1;
    for (int i = 0; i < 24; ++i) {
        leech_member(l[i], i == 23 ? 8 : 4);
        for (int j = 0; j < i; ++j)
            CHECK(l[i][j] == 0);
        index *= l[i][i];
    }
    CHECK(index == int_power(2, 23 + 12 + 1));
    det = certify_gram(l, 24, 24, 8);
    CHECK(det == 1 && det == witnesses[40]);
    CHECK(int_power(4, 24) == det * INT64_C(281474976710656));
}

static void check_lattice_witnesses(void)
{
    for (int i = 0; i < 12; ++i) {
        CHECK(witnesses[i] >= 0 && witnesses[i] < (1 << 24));
        unsigned row = (unsigned)witnesses[i];
        CHECK(bit_weight(row) % 2 == 0);
        CHECK((row & ((2u << i) - 1u)) == (1u << i));
        CHECK(row == ((0xae3u << i) | (1u << 23)));
        for (int j = 0; j <= i; ++j)
            CHECK(bit_weight(row & (unsigned)witnesses[j]) % 2 == 0);
    }
    int sample[24];
    for (int i = 0; i < 24; ++i) {
        CHECK(-4 <= witnesses[12+i] && witnesses[12+i] <= 4);
        sample[i] = (int)witnesses[12+i];
    }
    leech_member(sample, 4);
    check_bases();
}

/* For each fixed point, match the moments of the sphere. Inner products
   in counts are indexed by their value plus the common squared norm r. */
static void check_moments(int n, int r, int size, const int *counts, int strength)
{
    for (int k = 0; k <= strength + 1; ++k) {
        i128 moment = 0;
        for (int j = -r; j <= r; ++j)
            moment += counts[r+j] * int_power(j, k);
        i128 num = (k % 2 ? 0 : size) * int_power(r, k);
        i128 den = 1;
        for (int i = 0; i < k / 2; ++i) {
            num *= (2 * i + 1);
            den *= (n + 2 * i);
        }
        CHECK((moment * den == num) == (k <= strength));
    }
}

struct root_shell {
    int rank, width, count;
    int roots[240][8];
    int64_t theta[6];
};

/* Exhaust a Euclidean ball, pruning only on sums of squares. In doubled E8
   coordinates the entries have one parity and the sum is divisible by 4. */
static void root_search(struct root_shell *s, int v[8], int i,
                        int sum, int squares, int start)
{
    bool e = s->rank == 8;
    if (i < s->width) {
        for (int x = start; x <= -start; x += e ? 2 : 1) {
            if (squares + x * x > (e ? 40 : 2))
                continue;
            v[i] = x;
            root_search(s, v, i + 1, sum + x, squares + x * x, start);
        }
        return;
    }
    if (s->rank == 2 ? sum != 0 : sum % (e ? 4 : 2) != 0)
        return;
    int unit = e ? 8 : 2;
    CHECK(squares % unit == 0);
    ++s->theta[squares / unit];
    if (squares == unit) {
        CHECK(s->count < 240);
        memcpy(s->roots[s->count++], v, sizeof s->roots[0]);
    }
}

static void small_shells(int64_t e8[6])
{
    for (int n = 2; n <= 8; n *= 2) {
        struct root_shell s = {.rank = n, .width = n == 2 ? 3 : n};
        int v[8] = {0};
        root_search(&s, v, 0, 0, 0, n == 8 ? -6 : -1);
        if (n == 8) {
            root_search(&s, v, 0, 0, 0, -5);
            memcpy(e8, s.theta, sizeof s.theta);
        }
        CHECK(s.theta[0] == 1 && s.theta[1] == s.count);
        CHECK(s.count == (n == 2 ? 6 : n == 4 ? 24 : 240));
        for (int i = 0; i < s.count; ++i) {
            int counts[5] = {0};
            for (int j = 0; j < s.count; ++j) {
                int dot = 0, scale = n == 8 ? 4 : 1;
                for (int k = 0; k < s.width; ++k)
                    dot += s.roots[i][k] * s.roots[j][k];
                CHECK(dot % scale == 0 && -2 * scale <= dot && dot <= 2 * scale);
                ++counts[dot / scale + 2];
            }
            CHECK(counts[0] == 1 && counts[4] == 1);
            CHECK(counts[1] == (n == 2 ? 2 : n == 4 ? 8 : 56));
            CHECK(counts[3] == counts[1]);
            check_moments(n, 2, s.count, counts, n == 8 ? 7 : 5);
        }
    }
}

/* Enumerate all words once. Count octad incidences for the moment proof. */
static void golay_words(unsigned words[4096], int weights[25])
{
    words[0] = 0;
    for (int i = 0; i < 12; ++i)
        for (int j = 0; j < 1 << i; ++j)
            words[j + (1 << i)] = words[j] ^ (unsigned)witnesses[i];
    int incidence[24][24] = {{0}};
    for (int k = 0; k < 4096; ++k) {
        unsigned w = words[k];
        CHECK(in_golay(w));
        int wt = bit_weight(w);
        ++weights[wt];
        if (wt == 8)
            for (int i = 0; i < 24; ++i)
                if ((w >> i) & 1u)
                    for (int j = 0; j < 24; ++j)
                        incidence[i][j] += (w >> j) & 1u;
    }
    const int expected[25] = {[0] = 1, [8] = 759, [12] = 2576, [16] = 759, [24] = 1};
    for (int i = 0; i <= 24; ++i)
        CHECK(weights[i] == expected[i]);
    for (int i = 0; i < 24; ++i)
        for (int j = 0; j < 24; ++j)
            CHECK(incidence[i][j] == (i == j ? 253 : 77));
}

/* For codeword weight w and parity m, the sum of the chosen residues
   r_i = m + 2 c_i is 24m + 2w, divisible by 8. Count coordinates
   r_i + 4h_i by total square and sum of h_i mod 2. */
static void leech_theta(const int weights[25], int64_t leech[6])
{
    for (int i = 0; i <= 5; ++i)
        leech[i] = 0;
    for (int w = 0; w <= 24; ++w) {
        if (weights[w] == 0)
            continue;
        for (int m = 0; m <= 1; ++m) {
            CHECK((24 * m + 2 * w) % 8 == 0);
            int64_t tab[81][2] = {{1, 0}};
            for (int i = 0; i < 24; ++i) {
                int64_t next[81][2] = {{0}};
                int residue = m + 2 * (i < w);
                for (int x = residue - 8; x <= 8; x += 4) {
                    int bit = (x - residue + 8) / 4 % 2;
                    for (int j = x * x; j <= 80; ++j)
                        for (int p = 0; p <= 1; ++p)
                            next[j][p ^ bit] += tab[j - x * x][p];
                }
                memcpy(tab, next, sizeof tab);
            }
            for (int j = 0; j <= 80; ++j) {
                if (j % 16 != 0) {
                    CHECK(tab[j][m] == 0);
                    continue;
                }
                i128 sum = leech[j/16] + (i128)weights[w] * tab[j][m];
                CHECK(sum <= INT64_MAX);
                leech[j/16] = (int64_t)sum;
            }
        }
    }
    CHECK(leech[0] == 1 && leech[1] == 0);
}

static void contact(const int v[24], unsigned word, int row[9])
{
    CHECK(leech_member(v, 4) == word);
    int dot = 0;
    for (int i = 0; i < 24; ++i)
        dot += v[i] * (int)witnesses[12+i];
    CHECK(dot % 8 == 0 && -32 <= dot && dot <= 32);
    ++row[4 + dot / 8];
}

/* Three disjoint shapes. The support and signs recover the first two
   parametrizations. In the third the residues and exceptional axis do. */
static int leech_shell(const unsigned words[4096], int row[9])
{
    int pairs = 0, octads = 0, odd = 0;
    for (int i = 0; i < 24; ++i)
        for (int j = i + 1; j < 24; ++j)
            for (int mask = 0; mask < 4; ++mask) {
                int v[24] = {0};
                v[i] = mask & 1 ? -4 : 4;
                v[j] = mask & 2 ? -4 : 4;
                contact(v, 0, row);
                ++pairs;
            }
    for (int k = 0; k < 4096; ++k) {
        unsigned w = words[k];
        if (bit_weight(w) == 8) {
            for (unsigned mask = 0; mask < 256; ++mask) {
                if (bit_weight(mask) % 2)
                    continue;
                int v[24] = {0}, index = 0;
                for (int i = 0; i < 24; ++i)
                    if ((w >> i) & 1u)
                        v[i] = (mask >> index++) & 1u ? -2 : 2;
                contact(v, w, row);
                ++octads;
            }
        }
        for (int j = 0; j < 24; ++j) {
            int v[24];
            for (int i = 0; i < 24; ++i)
                v[i] = (w >> i) & 1u ? -1 : 1;
            v[j] *= -3;
            contact(v, w, row);
            ++odd;
        }
    }
    CHECK(pairs == 1104 && octads == 97152 && odd == 98304);
    return pairs + octads + odd;
}

/* Compute sum y_i^2, sum y_i^4, sum y_i^2 y_j^2 (i != j) over the
   unscaled shell. All terms with an odd exponent vanish through degree
   four by free signs, even octad signs and dual distance eight, respectively.
   Each pair occurs in 77 octads and each position in 253. */
static void leech_distribution(int size, const int counts[9])
{
    int s2 = 4 * 23 * 16 + 128 * 253 * 4 + 4096 * (23 + 9);
    int s4 = 4 * 23 * 256 + 128 * 253 * 16 + 4096 * (23 + 81);
    int s22 = 4 * 256 + 128 * 77 * 16 + 4096 * (22 + 2 * 9);
    CHECK(s4 == 3 * s22);
    /* Integrality, the minimum and antipodality leave absolute products
       0,1,2,4. Their frequencies are fixed by size and moments 2 and 4. */
    const int expected[9] = {1, 0, 4600, 47104, 93150, 47104, 4600, 0, 1};
    int m2 = 0, m4 = 0;
    for (int j = -4; j <= 4; ++j) {
        CHECK(counts[j+4] == expected[j+4]);
        m2 += counts[j+4] * j * j;
        m4 += counts[j+4] * j * j * j * j;
    }
    CHECK(m2 * 64 == s2 * 32);
    CHECK(m4 * 4096 == s4 * 32 * 32);
    check_moments(24, 4, size, counts, 11);
}

static void lattices(int64_t e8[6], int64_t leech[6])
{
    check_lattice_witnesses();
    small_shells(e8);
    unsigned words[4096];
    int weights[25] = {0};
    golay_words(words, weights);
    leech_theta(weights, leech);
    int row[9] = {0};
    int size = leech_shell(words, row);
    CHECK(leech[2] == size && size == 196560);
    leech_distribution(size, row);
}

#endif
