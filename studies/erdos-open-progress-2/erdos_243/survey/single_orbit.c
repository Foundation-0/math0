/* Follow one forced orbit c/d exactly; print per-step c, e, g, bits(d), least prime factor of a (<=10^5, else 0). */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  mpz_t c, d, r, t, e, a, num, den, g;
  mpz_inits(c, d, r, t, e, a, num, den, g, NULL);
  mpz_set_str(c, argv[1], 10); mpz_set_str(d, argv[2], 10); long cap = atol(argv[3]);
  for (long n = 0; n < cap && mpz_cmp_ui(c, 1) != 0; n++) {
    mpz_fdiv_r(r, d, c); mpz_mul_2exp(t, r, 1);
    if (mpz_cmp(t, c) > 0) mpz_sub(e, r, c); else mpz_set(e, r);
    mpz_sub(t, d, e); mpz_divexact(a, t, c); mpz_add_ui(a, a, 1);
    mpz_sub(num, c, e); mpz_mul(den, d, a); mpz_gcd(g, num, den);
    unsigned long p = 0; for (unsigned long f = 2; f <= 100000; f++) if (mpz_divisible_ui_p(a, f)) { p = f; break; }
    gmp_printf("n=%ld c=%Zd e=%Zd g=%Zd bits_a=%zu spf_a<=1e5:%lu\n", n, c, e, g, mpz_sizeinbase(a, 2), p);
    fflush(stdout);
    mpz_divexact(c, num, g); mpz_divexact(d, den, g);
  }
  gmp_printf("final c=%Zd terminated=%d\n", c, mpz_cmp_ui(c, 1) == 0);
  return 0;
}
