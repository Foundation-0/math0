/* Bit k is set when the sign at position k is negative. */

#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static void require_golay(int condition)
{
    if (!condition) {
        fputs("Inconsistent Golay or Butson witness\n", stderr);
        exit(EXIT_FAILURE);
    }
}

static int weight(uint32_t word)
{
    word -= (word >> 1) & UINT32_C(0x55555555);
    word = (word & UINT32_C(0x33333333)) + ((word >> 2) & UINT32_C(0x33333333));
    word = (word + (word >> 4)) & UINT32_C(0x0f0f0f0f);
    return (int)((word * UINT32_C(0x01010101)) >> 24);
}

/* At lag k, a disagreement changes a contribution from +1 to −1. */
static int sidelobe(uint32_t a, uint32_t b, int n, int k)
{
    uint32_t mask = (UINT32_C(1) << (n - k)) - 1;
    int da = weight((a ^ (a >> k)) & mask);
    int db = weight((b ^ (b >> k)) & mask);
    return 2 * (n - k - da - db);
}

int golay_energy(uint32_t a, uint32_t b)
{
    int energy = 0;
    for (int k = 1; k < 18; ++k) {
        int c = sidelobe(a, b, 18, k);
        energy += c * c;
    }
    return energy;
}

static void print_signs(uint32_t word)
{
    putchar('[');
    for (int i = 0; i < 8; ++i)
        printf("%s%d", i ? "," : "", ((word >> i) & 1u) ? -1 : 1);
    putchar(']');
}

static void print_alias(void)
{
    uint32_t a = 0x7e, b = 0xa6;
    int energy = 0, periodic = 1;
    printf("{\"a\":");
    print_signs(a);
    printf(",\"b\":");
    print_signs(b);
    printf(",\"lags\":[");
    for (int k = 1; k < 8; ++k) {
        int c = sidelobe(a, b, 8, k);
        printf("%s%d", k == 1 ? "" : ",", c);
        energy += c * c;
        periodic &= c + sidelobe(a, b, 8, 8 - k) == 0;
    }
    require_golay(energy > 0 && periodic);
    /* The periodic sums predict the unpadded transform test. */
    printf("],\"energy\":%d,\"fft_pass\":%s}", energy, periodic ? "true" : "false");
}

static int nontrivial_zeros(int p, int cross)
{
    int count = 0;
    for (int i = 1; i < p*p; ++i) {
        int x = i / p, y = i % p;
        count += (x*x + y*y + cross*x*y) % p == 0;
    }
    return count;
}

static void print_lengths(void)
{
    const int lengths[] = {6, 14, 18, 22, 24, 28, 30};
    putchar('[');
    for (size_t i = 0; i < sizeof lengths / sizeof lengths[0]; ++i) {
        int n = lengths[i], p = 3;
        while (p < 11 && n % p != 0)
            p += 4;
        int count = nontrivial_zeros(p, 0);
        require_golay(n % p == 0 && !count);
        printf("%s[%d,%d,[", i ? "," : "", n, p);
        int found = 0;
        for (int b = 0; b*b <= 2*n; ++b)
            for (int a = 0; a <= b; ++a)
                if (a*a + b*b == 2*n)
                    printf("%s[%d,%d]", found++ ? "," : "", a, b);
        printf("],%d]", count);
    }
    putchar(']');
}

static void print_gram(void)
{
    const uint64_t q = UINT64_C(1) << 56;
    const uint64_t degree = q / 2, exponent = degree + 1;
    /* Replace X^degree by −1. For the remainder 1 − X,
       the resultant is the value of X^degree + 1 at 1. */
    int coeff[2] = {1, 0};
    uint64_t offset = exponent - degree;
    require_golay(offset < 2);
    coeff[offset]--;
    require_golay(coeff[0] == 1 && coeff[1] == -1);
    int root_power = -coeff[0] / coeff[1];
    for (uint64_t d = degree; d > 1; d >>= 1)
        root_power *= root_power;
    int norm = root_power + 1;
    /* A step smaller than half an ulp above 1/2 disappears. */
    int rounds = (offset << 54) < q;
    require_golay(rounds);
    printf("{\"q\":%" PRIu64 ",\"exponent\":%" PRIu64
           ",\"remainder\":[%d,%d],\"norm\":%d,\"binary64_pass\":%s}",
           q, exponent, coeff[0], coeff[1], norm, rounds ? "true" : "false");
}

static void print_eisenstein(void)
{
    int64_t norm = 1;
    for (int i = 0; i < 15; ++i)
        norm *= 15;
    int count = nontrivial_zeros(5, -1), order = 0;
    for (int64_t t = norm; t % 5 == 0; t /= 5)
        ++order;
    require_golay(order % 2 == 1 && count == 0);
    printf("{\"n\":15,\"q\":3,\"norm\":%" PRId64 ",\"v5\":%d,\"isotropic\":%d}",
           norm, order, count);
}

void golay(void)
{
    printf("{\"lengths\":");
    print_lengths();
    printf(",\"alias\":");
    print_alias();
    printf(",\"gram\":");
    print_gram();
    printf(",\"eisenstein\":");
    print_eisenstein();
    puts("}");
}
