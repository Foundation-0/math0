/* Exact integer replay. All row lengths are at most 97. */
#include <inttypes.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { CAP = 8192, LIMIT = 97 };
typedef struct {
    char bytes[CAP];
    size_t len;
} Buffer;

static void check(int ok)
{
    if (!ok) {
        fputs("arithmetic or buffer invariant failed\n", stderr);
        exit(2);
    }
}

static void append(Buffer *out, const char *fmt, ...)
{
    size_t room = CAP - out->len;
    va_list ap;
    va_start(ap, fmt);
    int count = vsnprintf(out->bytes + out->len, room, fmt, ap);
    va_end(ap);
    check(count >= 0 && (size_t)count < room);
    out->len += (size_t)count;
}

static int pop16(uint32_t x)
{
    x -= (x >> 1) & 0x5555u;
    x = (x & 0x3333u) + ((x >> 2) & 0x3333u);
    x = (x + (x >> 4)) & 0x0f0fu;
    return (int)((x + (x >> 8)) & 31u);
}

static int peak(uint32_t mask, int n)
{
    int max = 0;
    uint32_t all = (UINT32_C(1) << n) - 1;
    for (int d = 1; d < n; ++d) {
        uint32_t rot = ((mask >> d) | (mask << (n-d))) & all;
        int a = abs(n - 2*pop16(rot ^ mask));
        if (a > max) max = a;
    }
    return max;
}

typedef struct {
    int hist[17], minimum, selected, solutions, bound;
    uint32_t witness;
} Scan;

static Scan exhaustive(void)
{
    Scan s = {.minimum = 17};
    for (uint32_t m = 0; m < 65536; ++m) {
        int a = peak(m, 16);
        s.solutions += a == 0;
        if (16 - 2*pop16(m) == 4) {
            ++s.hist[a];
            ++s.selected;
            if (a < s.minimum) s.minimum = a;
        }
        for (int i = 0; i < 8; ++i) {
            int x = (int)((m >> i) & 1u);
            int y = (int)((m >> (i+8)) & 1u);
            if (2*abs(x-y) > s.bound) {
                s.bound = 2*abs(x-y);
                s.witness = m;
            }
        }
    }
    check(s.minimum > 0 && !s.solutions && s.selected == 8008 && s.bound == 2);
    return s;
}

static void real_sections(Buffer *out, const Scan *s)
{
    append(out, "{\n\"ryser_census_1_to_36\":[");
    for (int n = 1; n <= 36; ++n) {
        int count = 0, code = 1;
        if (n == 1 || n == 4) {
            for (uint32_t m = 0; m < (UINT32_C(1) << n); ++m)
                count += peak(m, n) == 0;
            code = 0;
        } else if (n == 16) {
            code = 2;
            count = s->solutions;
        } else if (n == 36) {
            code = 3;
        } else {
            for (int k = 1; 4*k*k <= n; ++k) check(n != 4*k*k);
        }
        append(out, "%s[%d,%d,%d,%d]", n > 1 ? "," : "", n, count > 0, count, code);
    }
    append(out, "],\n\"n16_exhaustion\":{\"histogram\":[");
    for (int i = 0; i <= 16; ++i)
        if (s->hist[i])
            append(out, "%s[%d,%d]", i == s->minimum ? "" : ",", i, s->hist[i]);
    append(out, "],\"masks\":65536,\"min_peak\":%d,\"sum_plus_4\":%d,"
           "\"zero_autocorr\":%d},\n", s->minimum, s->selected, s->solutions);
}

static void cyclotomic(Buffer *out, const Scan *s)
{
    int max = 0;
    uint32_t witness = 0;
    for (unsigned m = 0; m < 64; ++m) {
        int x[6];
        for (int j = 0; j < 6; ++j) x[j] = 1 - 2*(int)((m >> j) & 1u);
        int a = x[0]-x[2]-x[3]+x[5], b = x[1]+x[2]-x[4]-x[5];
        if (abs(a) > max) max = abs(a);
        if (abs(b) > max) max = abs(b);
        if (a == 4 && !witness)
            for (int j = 0; j < 6; ++j)
                if (x[j] < 0) witness |= UINT32_C(1) << (6*j);
    }
    check(max == 4 && witness != 0);
    /* Coordinates of successive powers of y modulo y^2-y+1. */
    int a = 6, b = 0;
    for (int j = 0; j < 6; ++j) {
        check(abs(a) == 6 || abs(b) == 6);
        int next = a+b;
        a = -b;
        b = next;
    }
    append(out, "\"turyn_cyclotomic_bounds\":{\"phi16\":{\"masks\":65536,"
           "\"max_coeff_bound\":%d,\"target\":4,\"witness_mask\":%" PRIu32 "},"
           "\"phi36\":{\"max_coeff_bound\":%d,\"self_conjugacy\":[%d,%d],"
           "\"target\":6,\"witness_mask\":%" PRIu32 "}},\n",
           s->bound, s->witness, max, (2*2*2)%9, 3%4, witness);
}

static int norm4(const int *w, int n, int d)
{
    int re = 0, im = 0;
    for (int i = 0; i < n; ++i) {
        int x = w[i] + 4 - (d ? w[(i+d)%n] : 0);
        switch (x % 4) {
        case 0: ++re; break;
        case 1: ++im; break;
        case 2: --re; break;
        case 3: --im; break;
        }
    }
    return re*re + im*im;
}

static int perfect4(const int *w, int n)
{
    for (int d = 1; d < n; ++d)
        if (norm4(w, n, d)) return 0;
    return 1;
}

/* Multiply the transform polynomial by its conjugate using cyclic convolution.
   Each coefficient is a count of at most 97^2 ordered pairs. */
static int dft_norm(const int *w, int n, int k, int frank)
{
    int freq[LIMIT] = {0};
    int64_t v[LIMIT] = {0};
    for (int i = 0; i < n; ++i) ++freq[(w[i]+k*i)%n];
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            v[(i+n-j)%n] += (int64_t)freq[i]*freq[j];
    int degree = frank ? 8 : n-1;
    for (int i = 0; i < degree; ++i) {
        v[i] -= frank ? v[i+8] : v[n-1];
        check(v[i] == (i ? 0 : n));
    }
    return (int)v[0];
}

static void gaussian(Buffer *out, int counts[8])
{
    int w[6][16] = {{0}, {0,1}, {2,0,0,0}, {0,1,2,1}, {0,0,1,2,0,2,1,0}, {0}};
    const int sizes[] = {1,2,4,4,8,16};
    int frank[16];
    append(out, "\"bh4_census_and_witnesses\":{\"counts_1_to_8\":[");
    for (int n = 1; n <= 8; ++n) {
        int row[8] = {0};
        counts[n-1] = 0;
        for (uint32_t m = 0; m < (UINT32_C(1) << (2*n)); ++m) {
            for (int i = 0; i < n; ++i) row[i] = (int)((m >> (2*i)) & 3u);
            counts[n-1] += perfect4(row, n);
        }
        append(out, "%s%d", n == 1 ? "" : ",", counts[n-1]);
    }
    for (int i = 0; i < 16; ++i) {
        w[5][i] = ((i/4)*(i%4)) % 4;
        frank[i] = 4*w[5][i];
    }
    append(out, "],\"frank_dft_norms\":[");
    for (int k = 0; k < 16; ++k)
        append(out, "%s%d", k ? "," : "", dft_norm(frank, 16, k, 1));
    append(out, "],\"witnesses\":[");
    for (int i = 0; i < 6; ++i) {
        int n = sizes[i], norm = norm4(w[i], n, 0);
        check(norm == n && perfect4(w[i], n));
        append(out, "%s[%d,[", i ? "," : "", n);
        for (int j = 0; j < n; ++j) append(out, "%s%d", j ? "," : "", w[i][j]);
        append(out, "],%d]", norm);
    }
    append(out, "]},\n");
}

static int gcd(int a, int b)
{
    while (b) {
        int r = a%b;
        a = b;
        b = r;
    }
    return a;
}

static int primes(Buffer *out)
{
    int count = 0;
    if (out) append(out, "\"odd_prime_bh_table\":[");
    for (int p = 3; p <= LIMIT; p += 2) {
        int prime = 1;
        for (int q = 2; q*q <= p; ++q)
            if (!(p%q)) prime = 0;
        if (!prime) continue;
        int w[LIMIT], diag = 0, off = 0, sum = 0, top = 0;
        for (int j = 0; j < p; ++j) w[j] = j*j%p;
        for (int d = 0; d < p; ++d) {
            int v[LIMIT] = {0};
            for (int j = 0; j < p; ++j) ++v[(w[j]+p-w[(j+d)%p])%p];
            for (int r = 0; r < p-1; ++r) {
                int a = v[r]-v[p-1];
                if (!d && !r) diag = a;
                else if (abs(a) > off) off = abs(a);
            }
            int power = dft_norm(w, p, d, 0);
            if (power > top) top = power;
            sum += power;
        }
        check(diag == p && !off && sum == p*p && top == p);
        int g = gcd(top*p, sum), h = gcd(top, sum);
        if (out)
            append(out, "%s[%d,%d,%d,%d,%d,%d,%d,%d,%d]", count ? "," : "",
                   p, diag, off, top == p, sum, top*p/g, sum/g, top/h, sum/h);
        ++count;
    }
    check(count == 24);
    if (out) append(out, "],\n");
    return count;
}

static void evens(Buffer *out)
{
    append(out, "\"even_naive_chirp_obstructions\":[");
    for (int n = 4; n <= 12; n += 2) {
        int m = n/2, r = (n-m*m%n)%n, count = 0;
        for (int j = 0; j < n; ++j)
            count += (j*j+n-(j+m)*(j+m)%n)%n == r;
        check(count == n);
        append(out, "%s[%d,%d,%d,%d]", n == 4 ? "" : ",", n, m, r, count*count);
    }
    append(out, "]\n}\n");
}


/* SHA-256 on a bounded file, using big-endian words and unsigned rotations. */
static uint32_t rotr(uint32_t x, unsigned n)
{
    return (x >> n) | (x << (32-n));
}

static void digest(const unsigned char *data, size_t len, Buffer *out)
{
    static const uint32_t k[64] = {
        0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
        0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
        0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
        0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
        0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
        0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
        0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
        0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
    };
    uint32_t state[8] = {0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
                         0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19};
    unsigned char padded[CAP+64] = {0};
    check(len <= CAP);
    memcpy(padded, data, len);
    padded[len] = 128;
    size_t end = (len+72)/64*64;
    uint64_t bits = (uint64_t)len*8;
    for (unsigned i = 0; i < 8; ++i)
        padded[end-1-i] = (unsigned char)(bits >> (8*i));
    for (size_t pos = 0; pos < end; pos += 64) {
        uint32_t w[64] = {0};
        for (int i = 0; i < 64; ++i)
            w[i/4] = (w[i/4] << 8) | padded[pos+i];
        for (int i = 16; i < 64; ++i) {
            uint32_t x = w[i-15], y = w[i-2];
            uint32_t s = rotr(x,7) ^ rotr(x,18) ^ (x >> 3);
            uint32_t t = rotr(y,17) ^ rotr(y,19) ^ (y >> 10);
            w[i] = w[i-16] + s + w[i-7] + t;
        }
        uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
        uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
        for (int i = 0; i < 64; ++i) {
            uint32_t s = rotr(e,6) ^ rotr(e,11) ^ rotr(e,25);
            uint32_t t = rotr(a,2) ^ rotr(a,13) ^ rotr(a,22);
            uint32_t u = h + s + ((e & f) ^ (~e & g)) + k[i] + w[i];
            uint32_t v = t + ((a & b) ^ (a & c) ^ (b & c));
            h = g; g = f; f = e; e = d+u;
            d = c; c = b; b = a; a = u+v;
        }
        state[0] += a; state[1] += b; state[2] += c; state[3] += d;
        state[4] += e; state[5] += f; state[6] += g; state[7] += h;
    }
    for (int i = 0; i < 8; ++i) append(out, "%08" PRIx32, state[i]);
    append(out, "  certificate.json\n");
}

static int read_file(const char *path, Buffer *buf)
{
    FILE *in = fopen(path, "rb");
    if (!in) return 0;
    buf->len = fread(buf->bytes, 1, CAP, in);
    int ok = !ferror(in) && feof(in);
    return !fclose(in) && ok;
}

static int verify(const Buffer *expected)
{
    Buffer actual = {0}, hash = {0}, computed = {0};
    if (!read_file("certificate.json", &actual) || !read_file("certificate.sha256", &hash))
        return 0;
    digest((const unsigned char *)actual.bytes, actual.len, &computed);
    return computed.len == hash.len && !memcmp(hash.bytes, computed.bytes, hash.len)
        && expected->len == actual.len && !memcmp(actual.bytes, expected->bytes, actual.len);
}

static void bench(int prime)
{
    clock_t start = clock(), now;
    uint64_t runs = 0;
    check(start != (clock_t)-1);
    do {
        if (prime) check(primes(NULL) == 24);
        else check(exhaustive().selected == 8008);
        ++runs;
        now = clock();
        check(now != (clock_t)-1 && now >= start);
    } while (now-start <= CLOCKS_PER_SEC/4);
    uint64_t scale = runs*(uint64_t)CLOCKS_PER_SEC;
    uint64_t elapsed = (uint64_t)(now-start);
    fprintf(stderr, "%s: %" PRIu64 " replays/sec",
            prime ? "24 primes" : "order 16", scale/elapsed);
    if (!prime) fprintf(stderr, ", %" PRIu64 " masks/sec", scale*65536/elapsed);
    fputc('\n', stderr);
}

int main(int argc, char **argv)
{
    int emit = argc == 2 && !strcmp(argv[1], "--emit");
    int measure = argc == 2 && !strcmp(argv[1], "--bench");
    if (argc != 1 && !emit && !measure) {
        fputs("usage: circulant_bh_cert [--emit|--bench]\n", stderr);
        return 2;
    }
    Buffer out = {0};
    int counts[8];
    Scan s = exhaustive();
    real_sections(&out, &s);
    cyclotomic(&out, &s);
    gaussian(&out, counts);
    int num = primes(&out);
    evens(&out);
    if (emit) return fwrite(out.bytes, 1, out.len, stdout) != out.len;
    if (!verify(&out)) {
        fputs("certificate mismatch\n", stderr);
        return 1;
    }
    printf("n=16 masks=65536 sum+4=%d min-peak=%d solutions=%d\n",
           s.selected, s.minimum, s.solutions);
    printf("BH4 counts=");
    for (int i = 0; i < 8; ++i) printf("%s%d", i ? "," : "", counts[i]);
    printf(" flat primes=%d even failures=5\n", num);
    if (measure) {
        bench(0);
        bench(1);
    }
    return 0;
}
