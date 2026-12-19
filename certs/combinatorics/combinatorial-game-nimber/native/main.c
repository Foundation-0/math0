#include "engine.h"

#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* Reuse bounded storage regardless of the size of the input stream. */
static struct positions input;
static struct moves expected, got;
static word masks[CAPACITY], expected_mex[CAPACITY], got_mex[CAPACITY];
static const struct engine *engines[ENGINES];
static size_t count;

static void fail(const char *message)
{
    fprintf(stderr, "FAIL %s\n", message);
    exit(EXIT_FAILURE);
}

/* Independent references. The highest set bit of the sum alone determines
   which heaps can be reduced. For mex, inspect one bit at a time. */
static void reference(size_t n, size_t k)
{
    for (size_t i = 0; i < n; ++i) {
        word sum = 0;
        for (size_t j = k; j-- > 0;)
            sum ^= input.heap[j][i];
        expected.sum[i] = sum;
        expected.index[i] = k;
        expected.value[i] = 0;
        if (sum != 0) {
            word high = UINT64_C(1) << 63;
            while (!(high & sum))
                high >>= 1;
            for (size_t j = 0; j < k; ++j) {
                if (input.heap[j][i] & high) {
                    expected.index[i] = j;
                    expected.value[i] = input.heap[j][i] ^ sum;
                    break;
                }
            }
        }
        word m = 0;
        while (m < 64 && ((masks[i] >> m) & 1))
            ++m;
        expected_mex[i] = m;
    }
}

static bool matches(size_t nn, size_t nm)
{
    for (size_t i = 0; i < nn; ++i) {
        if (got.sum[i] != expected.sum[i] || got.index[i] != expected.index[i] ||
            got.value[i] != expected.value[i] || got.post[i] != 0)
            return false;
    }
    for (size_t i = 0; i < nm; ++i)
        if (got_mex[i] != expected_mex[i])
            return false;
    return true;
}

static bool compute(const struct engine *e, size_t nn, size_t nm, size_t k)
{
    memset(&got, 0xa5, sizeof got);
    memset(got_mex, 0xa5, sizeof got_mex);
    e->nim(nn, k, &input, &got);
    e->mex(nm, masks, got_mex);
    return matches(nn, nm);
}

static void compare(const struct engine *e, size_t nn, size_t nm, size_t k)
{
    if (!compute(e, nn, nm, k)) {
        fprintf(stderr, "%s: width %zu\n", e->name, k);
        fail("incorrect XOR, move, post-move XOR or mex");
    }
}

/* Fixed, reproducible full-width test words. */
static word sample(void)
{
    static word state = 0;
    state += UINT64_C(0x9e3779b97f4a7c15);
    word x = state;
    x = (x ^ (x >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)) * UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

static void generate(size_t n, size_t k)
{
    for (size_t i = 0; i < n; ++i) {
        word sum = 0;
        for (size_t j = 0; j < k; ++j) {
            word x = sample();
            switch (i % 8) {
            case 0: x = 0; break;
            case 1: x = j + 1 == k ? UINT64_C(1) << 63 : 0; break;
            case 2: x = UINT64_MAX; break;
            case 3: if (j + 1 == k) x = sum; break;
            }
            input.heap[j][i] = x;
            sum ^= x;
        }
        /* Force each possible mex while varying all bits above the gap. */
        unsigned gap = (unsigned)(i % 65);
        if (gap == 64) {
            masks[i] = UINT64_MAX;
        } else {
            word bit = UINT64_C(1) << gap;
            masks[i] = (sample() | (bit - 1)) & ~bit;
        }
    }
    reference(n, k);
}

/* Decimal fields separated by single spaces. Reject signs, extra fields,
   partial lines and overflow instead of converting malformed certificates. */
static size_t fields(const char *s, word row[HEAPS + 4])
{
    size_t n = 0;
    while (*s == ' ') {
        if (n == HEAPS + 4)
            return 0;
        ++s;
        if (*s < '0' || *s > '9')
            return 0;
        word value = 0;
        do {
            unsigned digit = (unsigned)(*s++ - '0');
            if (value > (UINT64_MAX - digit) / 10)
                return 0;
            value = value * 10 + digit;
        } while (*s >= '0' && *s <= '9');
        row[n++] = value;
    }
    return *s == '\n' ? n : 0;
}

static bool parse(const char *line, size_t *nn, size_t *nm)
{
    if (*line != 'N' && *line != 'M')
        return false;
    word row[HEAPS + 4];
    size_t n = fields(line + 1, row);
    if (*line == 'N') {
        if (n < 4 || row[0] > HEAPS || n != row[0] + 4)
            return false;
        size_t k = (size_t)row[0];
        word sum = row[k + 1], index = row[k + 2], value = row[k + 3];
        if (sum == 0 ? index != k || value != 0 : index >= k)
            return false;
        /* Neutral padding lets positions of different widths share a batch. */
        for (size_t h = 0; h < HEAPS; ++h)
            input.heap[h][*nn] = h < k ? row[h + 1] : 0;
        expected.sum[*nn] = sum;
        expected.index[*nn] = sum ? index : HEAPS;
        expected.value[*nn] = value;
        ++*nn;
    } else {
        if (n != 2 || row[1] > 64)
            return false;
        masks[*nm] = row[0];
        expected_mex[*nm] = row[1];
        ++*nm;
    }
    return true;
}

static void verify_file(const char *path, bool all)
{
    FILE *f = fopen(path, "rb");
    if (!f)
        fail("cannot open vector file");
    size_t total_nim = 0, total_mex = 0;
    char line[2048];
    do {
        size_t nn = 0, nm = 0;
        while (nn < CAPACITY && nm < CAPACITY && fgets(line, sizeof line, f)) {
            if (!parse(line, &nn, &nm))
                fail("malformed vector");
        }
        for (size_t j = all ? 0 : count - 1; j < count; ++j)
            compare(engines[j], nn, nm, HEAPS);
        total_nim += nn;
        total_mex += nm;
    } while (!feof(f) && !ferror(f));
    bool error = ferror(f) != 0;
    if (fclose(f) || error || total_nim == 0 || total_mex == 0)
        fail("incomplete vector file");
    printf("external vectors: nim=%zu mex=%zu differing_bits=0\n", total_nim, total_mex);
}

static size_t invalid_records(const struct engine *e)
{
    static const char *const malformed[] = {
        "X 0 0\n", "M 2 0", "M -1 64\n", "M 0 65\n", "M 3 2 1\n",
        "M 18446744073709551616 0\n", "N 65 0 65 0\n", "N 2 0 2 0\n",
        "N 1 9 9 1 0\n", "N 2 2 2 0 0 0\n", "N 0 0 0 1\n"
    };
    static const char *const false_claims[] = {
        "M 7 2\n", "M 18446744073709551615 0\n", "N 3 7 7 7 7 1 0\n",
        "N 1 5 4 0 1\n", "N 1 5 5 0 1\n", "N 2 9 9 8 0 1\n",
        "N 1 9223372036854775808 0 1 0\n"
    };
    size_t nn = 0, nm = 0, killed = 0;
    for (size_t i = 0; i < sizeof malformed / sizeof *malformed; ++i) {
        if (parse(malformed[i], &nn, &nm))
            fail("accepted malformed vector");
        ++killed;
    }
    for (size_t i = 0; i < sizeof false_claims / sizeof *false_claims; ++i) {
        nn = nm = 0;
        /* Repeat to cover all lanes without peeling a scalar prefix. */
        for (size_t lane = 0; lane < 8; ++lane)
            if (!parse(false_claims[i], &nn, &nm))
                fail("invalid syntax in semantic mutation");
        if (compute(e, nn, nm, HEAPS))
            fail("accepted false certificate");
        ++killed;
    }
    return killed;
}

static size_t mutations(const struct engine *e)
{
    /* Multiple valid moves to zero. A later one must still be rejected. */
    for (size_t j = 0; j < 3; ++j)
        input.heap[j][0] = 7;
    masks[0] = UINT64_MAX;
    reference(8, 3);
    compare(e, 8, 8, 3);
    word *outputs[] = {got.sum, got.index, got.value, got.post, got_mex};
    size_t killed = 0;
    for (size_t f = 0; f < sizeof outputs / sizeof *outputs; ++f) {
        for (unsigned b = 0; b < 64; ++b) {
            outputs[f][0] ^= UINT64_C(1) << b;
            if (matches(8, 8))
                fail("undetected output mutation");
            ++killed;
            outputs[f][0] ^= UINT64_C(1) << b;
        }
    }
    return killed;
}

static void selftest(void)
{
    size_t cases = 0;
    /* Exercise empty and short batches, every heap count, every remainder. */
    for (size_t trial = 0; trial <= 18 + HEAPS; ++trial) {
        size_t k = trial < 18 ? 17 : trial - 18;
        size_t n = trial < 18 ? trial : CAPACITY - (k % 8);
        generate(n, k);
        for (size_t j = 0; j < count; ++j)
            compare(engines[j], n, n, k);
        cases += n;
    }
    for (size_t j = 0; j < count; ++j) {
        size_t killed = mutations(engines[j]);
        killed += invalid_records(engines[j]);
        if (killed != 338)
            fail("missing mutation cases");
        printf("%s: nim=%zu mex=%zu differing_bits=0 mutations=%zu/338\n",
               engines[j]->name, cases, cases, killed);
    }
}

enum { TRIALS = 7, BATCH = 4096, WIDTH = 16 };

static double measure(const struct engine *e, bool nim)
{
    const size_t repeats = nim ? 128 : 4096;
    clock_t start = clock();
    if (nim) {
        for (size_t r = 0; r < repeats; ++r)
            e->nim(BATCH, WIDTH, &input, &got);
    } else {
        for (size_t r = 0; r < repeats; ++r)
            e->mex(BATCH, masks, got_mex);
    }
    clock_t stop = clock();
    if (start == (clock_t)-1 || stop <= start)
        fail("CPU clock unavailable or insufficient resolution");
    return 1e9 * (double)(stop - start) / CLOCKS_PER_SEC / (double)(BATCH * repeats);
}

static void benchmark(bool nim)
{
    double times[ENGINES][TRIALS];
    for (size_t trial = 0; trial < TRIALS; ++trial) {
        for (size_t j = 0; j < count; ++j) {
            size_t id = (j + trial) % count;
            compare(engines[id], BATCH, BATCH, WIDTH);
            double t = measure(engines[id], nim);
            size_t pos = trial;
            while (pos && times[id][pos - 1] > t) {
                times[id][pos] = times[id][pos - 1];
                --pos;
            }
            times[id][pos] = t;
        }
    }
    for (size_t j = 0; j < count; ++j) {
        double t = times[j][TRIALS / 2];
        printf("%s %s %.3f ns/position %.3fx\n", nim ? "Nim" : "mex",
               engines[j]->name, t, times[0][TRIALS / 2] / t);
    }
}

int main(int argc, char **argv)
{
    count = detect(engines);
    printf("dispatch=%s\n", engines[count - 1]->name);
    if (argc == 3 && strcmp(argv[1], "--check") == 0) {
        verify_file(argv[2], true);
        selftest();
    } else if (argc == 3 && strcmp(argv[1], "--verify") == 0) {
        verify_file(argv[2], false);
    } else if (argc == 2 && strcmp(argv[1], "--bench") == 0) {
        generate(BATCH, WIDTH);
        printf("median of %d trials, %d positions, %d heaps\n", TRIALS, BATCH, WIDTH);
        benchmark(true);
        benchmark(false);
    } else {
        fail("expected --check FILE, --verify FILE or --bench");
    }
    return EXIT_SUCCESS;
}
