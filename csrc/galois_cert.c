/* Independent verifier. All arithmetic beyond modular factors is on fixed
   problems. Only bounded, canonical factor residues enter from the file. */
#include <limits.h>
#include <setjmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef __int128 i128;

enum { LIMIT = 16384 };
static char input[LIMIT + 1];
static size_t pos, length, row;
static int first;
static jmp_buf reject;
static const char *reason;

static void require(int ok, const char *msg)
{
    if (!ok) {
        reason = msg;
        longjmp(reject, 1);
    }
}

static size_t token(size_t *start)
{
    if (!first) {
        require(pos < length && input[pos] == ' ', "expected one space");
        ++pos;
    }
    first = 0;
    *start = pos;
    while (pos < length && input[pos] != ' ' && input[pos] != '\n') {
        require(input[pos] >= '!' && input[pos] <= '~', "non-ASCII token");
        ++pos;
    }
    require(pos > *start, "missing token");
    return pos - *start;
}

static void expect(const char *word)
{
    size_t start, n = token(&start);
    int match = n == strlen(word) && memcmp(input + start, word, n) == 0;
    require(match, "wrong token");
}

static void number(i128 expected)
{
    char buf[42], *s = buf + sizeof(buf);
    *--s = '\0';
    unsigned __int128 u = (unsigned __int128)expected;
    if (expected < 0) u = 0 - u;
    do {
        *--s = (char)('0' + u % 10);
        u /= 10;
    } while (u);
    if (expected < 0) *--s = '-';
    expect(s);
}

static int bounded(int lo, int hi)
{
    size_t start, n = token(&start);
    require(n <= 3 && (n == 1 || input[start] != '0'), "noncanonical integer");
    int v = 0;
    for (size_t j = start; j < pos; ++j) {
        int digit = input[j] - '0';
        require(0 <= digit && digit <= 9, "nondigit");
        v = 10*v + digit;
    }
    require(lo <= v && v <= hi, "out of range");
    return v;
}

static void endrow(void)
{
    require(pos < length && input[pos] == '\n', "expected line feed");
    ++pos;
    ++row;
    first = 1;
}

static int is_prime(int p)
{
    if (p < 2) return 0;
    for (int d = 2; d <= p/d; ++d)
        if (p % d == 0) return 0;
    return 1;
}

static i128 isqrt(i128 n)
{
    require(n >= 0, "negative radicand");
    i128 lo = 0, hi = (i128)1 << 64;
    while (hi - lo > 1) {
        i128 mid = (hi+lo)/2;
        if (mid > n/mid) hi = mid;
        else lo = mid;
    }
    return lo;
}

static int square(i128 n)
{
    if (n < 0) return 0;
    i128 s = isqrt(n);
    return s*s == n;
}

/* Sylvester determinant by signed subset expansion. dp[S] is the minor
   on the first |S| rows and the increasing column list S. At most 9!
   products of at most 9 entries, each with absolute value <= 300. */
static i128 resultant(const int *a, int m, const int *b, int n)
{
    int k = m+n;
    require(m > 0 && n > 0 && k <= 9, "Sylvester dimension");
    int mat[9][9] = {{0}};
    for (int i = 0; i < k; ++i) {
        int d = i < n ? m : n, shift = i < n ? i : i-n;
        const int *f = i < n ? a : b;
        for (int j = 0; j <= d; ++j) {
            require(-300 <= f[j] && f[j] <= 300, "Sylvester entry");
            mat[i][shift+d-j] = f[j];
        }
    }
    i128 dp[512] = {1};
    for (int s = 1; s < (1<<k); ++s) {
        int size = 0;
        for (int t = s; t; t &= t-1) ++size;
        int sign = 1;
        for (int j = k-1; j >= 0; --j) {
            if (s & (1<<j)) {
                dp[s] += sign * dp[s ^ (1<<j)] * mat[size-1][j];
                sign = -sign;
            }
        }
    }
    return dp[(1<<k)-1];
}

static i128 discriminant(const int *f, int n)
{
    int derivative[5];
    require(n >= 2 && n <= 5 && f[n] != 0, "polynomial degree");
    for (int j = 1; j <= n; ++j) derivative[j-1] = j*f[j];
    i128 r = resultant(f, n, derivative, n-1);
    require(r % f[n] == 0, "nonintegral discriminant");
    return ((n*(n-1)/2) & 1 ? -r : r) / f[n];
}

#include "finite.inc"
#include "quartic.inc"
#include "cayley.inc"
#include "derived.inc"
#include "periods.inc"

typedef struct {
    const char *label;
    int degree, f[6], primes[6];
} problem;

static const problem cases[] = {
    {"sqrt2",  2, {-2,0,1},         {3,7}},
    {"real9",  3, {-1,-3,0,1},      {2,17}},
    {"cube",   3, {-2,0,0,1},       {5,7,31}},
    {"angle",  3, {-1,-6,0,8},      {5,17}},
    {"gold",   4, {5,0,-5,0,1},     {3,11,19}},
    {"biquad", 4, {1,0,-10,0,1},    {5,23}},
    {"fourth", 4, {-2,0,0,0,1},     {3,5,7,73}},
    {"tetra",  4, {12,8,0,0,1},     {5,17,71}},
    {"mixed",  4, {-1,-1,0,0,1},    {2,7,17,71,83}},
    {"gold2",  4, {5,5,0,0,1},      {2,19,31}},
    {"fourth2",4, {1,6,-7,0,1},     {5,11,19,23}},
    {"trin1",  5, {-1,-1,0,0,0,1},  {3,2}},
    {"trin2",  5, {2,-4,0,0,0,1},   {3,7}},
    {"trin3",  5, {3,-6,0,0,0,1},   {5,11,17}},
    {"even",   5, {16,20,0,0,0,1},  {3,7,23}},
    {"even2",  5, {-2,-1,2,2,0,1},  {3,13,43}},
    {"real11", 5, {1,3,-3,-4,1,1},  {2,23}},
    {"pent",   5, {12,-5,0,0,0,1},  {7,3,127}},
    {"fifth",  5, {-2,0,0,0,0,1},   {11,3,19,151}}
};
enum { NCASES = sizeof cases / sizeof *cases };

static int contains(const int *list, int value)
{
    for (; *list; ++list)
        if (*list == value) return 1;
    return 0;
}

static void cycles(const char *name, const int *shapes)
{
    static const struct { const char *group; int types[8]; } possible[] = {
        {"C2",{2,11}}, {"C3",{3,111}}, {"S3",{3,12,111}},
        {"C4",{4,22,1111}}, {"D4",{4,22,112,1111}}, {"V4",{22,1111}},
        {"A4",{13,22,1111}}, {"S4",{4,13,22,112,1111}},
        {"C5",{5,11111}}, {"D5",{5,122,11111}}, {"F20",{5,14,122,11111}},
        {"A5",{5,113,122,11111}}, {"S5",{5,14,23,113,122,1112,11111}}
    };
    for (size_t j = 0; j < sizeof possible / sizeof *possible; ++j) {
        if (!strcmp(name, possible[j].group)) {
            for (; *shapes; ++shapes)
                require(contains(possible[j].types, *shapes), "forbidden cycle");
            return;
        }
    }
    require(0, "unknown group");
}

/* Horner in Laurent polynomials, with exponents shifted by five. */
static void real_eleven(const int *f)
{
    int a[11] = {0};
    a[5] = f[5];
    for (int j = 4; j >= 0; --j) {
        int b[11] = {0};
        for (int k = 1; k < 10; ++k) {
            b[k-1] += a[k];
            b[k+1] += a[k];
        }
        b[5] += f[j];
        memcpy(a, b, sizeof a);
    }
    expect("REAL11");
    for (int j = 0; j <= 10; ++j) {
        require(a[j] == 1, "eleventh cyclotomic lift");
        number(a[j]);
    }
    endrow();
}

static void radical_tower(const int *f, i128 disc)
{
    require(f[0] == -2 && f[5] == 1 && disc == 3125*16, "binomial discriminant");
    for (int j = 1; j < 5; ++j) require(f[j] == 0, "binomial shape");
    /* Eisenstein for x^5-2 and for ((1+x)^5-1)/x. */
    int b = 1;
    for (int j = 1; j <= 4; ++j) {
        b = b*(6-j)/j;
        require(b % 5 == 0 && (j != 1 || b % 25), "cyclotomic Eisenstein");
    }
    require(f[0] % 2 == 0 && f[0] % 4 != 0, "binomial Eisenstein");
    expect("RADICAL");
    number(-f[0]);
    number(5);
    number(4);
    number(5*4);
    endrow();
}

static const char *quintic(int index, i128 disc, const int *types)
{
    const int *f = cases[index].f;
    /* Cache the expensive reconstruction only for this immutable input,
       never a claimed polynomial, group, root, or acceptance decision. */
    static i128 polys[NCASES][7];
    static int ready[NCASES];
    i128 *h = polys[index];
    if (!ready[index]) {
        cayley(f, h);
        /* All eight sextics remain separable at 7. This excludes
           collisions even between nonrational orbit values. */
        fp_poly a = {{0}}, b = {{0}};
        for (int j = 0; j <= 6; ++j) {
            a.c[j] = (int)((h[j] % 7 + 7) % 7);
            if (j) b.c[j-1] = j*a.c[j] % 7;
        }
        require(fp_degree(fp_gcd(a, b, 7)) == 0, "colliding Cayley values");
        ready[index] = 1;
    }
    int roots[6], count = cayley_roots(f, h, roots);
    expect("CAYLEY");
    for (int j = 0; j <= 6; ++j) number(h[j]);
    endrow();
    expect("ROOTS");
    number(count);
    for (int i = 0; i < count; ++i) {
        number(roots[i]);
        i128 derivative = 0;
        for (int j = 6; j >= 1; --j)
            derivative = derivative*roots[i] + j*h[j];
        require(derivative != 0, "ambiguous pentagon invariant");
    }
    endrow();
    require(contains(types, 5), "no irreducible quintic reduction");
    if (contains(types, 23) || contains(types, 1112)) {
        require(!count && !square(disc), "inconsistent transposition");
        return "S5";
    }
    if (contains(types, 113) && square(disc)) {
        require(!count, "3-cycle fixes a pentagon class");
        return "A5";
    }
    require(count == 1, "missing unique rational sextic root");
    if (!square(disc)) {
        radical_tower(f, disc);
        return "F20";
    }
    if (contains(types, 122)) return "D5";
    real_eleven(f);
    return "C5";
}

static void verify_case(int index)
{
    const problem *item = &cases[index];
    int n = item->degree, types[6] = {0};
    const int *f = item->f;
    expect("POLY");
    expect(item->label);
    number(n);
    for (int j = 0; j <= n; ++j) number(f[j]);
    endrow();
    i128 disc = discriminant(f, n);
    require(disc != 0, "repeated root");
    expect("DISC");
    number(disc);
    number(isqrt(disc < 0 ? -disc : disc));
    number(square(disc));
    endrow();
    for (int j = 0; item->primes[j]; ++j) {
        int p = item->primes[j];
        require(is_prime(p) && disc % p && f[n] % p, "bad reduction");
        expect("MOD");
        number(p);
        types[j] = verify_factors(f, n, p);
        endrow();
    }
    const char *group;
    int solvable = 1;
    if (n == 5) {
        group = quintic(index, disc, types);
        static const char *known[NCASES];
        static int result[NCASES];
        if (!known[index] || strcmp(known[index], group)) {
            result[index] = derived_solvable(group);
            known[index] = group;
        }
        solvable = result[index];
    } else if (n == 4) {
        group = quartic(f, disc);
    } else {
        require(contains(types, n), "missing irreducible reduction");
        group = n == 2 ? "C2" : (square(disc) ? "C3" : "S3");
    }
    cycles(group, types);
    expect("GROUP");
    expect(group);
    number(solvable);
    endrow();
    if (!strcmp(item->label, "cube") || !strcmp(item->label, "angle")) {
        int odd = n;
        while (!(odd & 1)) odd /= 2;
        require(odd > 1, "no degree obstruction");
        expect("WANTZEL");
        expect(item->label);
        number(n);
        number(odd);
        endrow();
    }
}

static int verify(void)
{
    pos = 0;
    first = 1;
    row = 1;
    if (setjmp(reject)) return 0;
    require(length > 0 && length <= LIMIT, "invalid certificate size");
    expect("GALOIS");
    number(1);
    endrow();
    for (int i = 0; i < NCASES; ++i) verify_case(i);
    verify_periods();
    expect("END");
    endrow();
    require(pos == length, "trailing bytes");
    return 1;
}

int main(int argc, char **argv)
{
    if (argc < 2) {
        fputs("usage: galois_cert FILE [FILE ...]\n", stderr);
        return 2;
    }
    int failed = 0;
    for (int i = 1; i < argc; ++i) {
        FILE *stream = fopen(argv[i], "rb");
        if (!stream) { perror(argv[i]); return 2; }
        length = fread(input, 1, sizeof input, stream);
        int error = ferror(stream);
        if (fclose(stream) || error) return 2;
        int valid = verify();
        if (!valid && argc == 2)
            fprintf(stderr, "line %zu: %s\n", row, reason);
        puts(valid ? "OK" : "REJECT");
        failed |= !valid;
    }
    return failed;
}
