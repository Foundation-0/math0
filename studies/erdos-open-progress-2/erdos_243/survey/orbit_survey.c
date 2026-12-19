/* C/GMP version of orbit_survey.py (same step rule, exact integers).
   Usage: ./orbit_survey DMAX STEPCAP BITCAP */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
static unsigned long spf_ui(const mpz_t a, unsigned long bound) { /* 0 if none <= bound */
  for (unsigned long f = 2; f <= bound; f++) if (mpz_divisible_ui_p(a, f)) return f;
  return 0;
}
int main(int argc, char **argv) {
  long dmax = atol(argv[1]), cap = atol(argv[2]), bitcap = atol(argv[3]);
  long total = 0, term = 0, unterm = 0, longest = 0, lc = 0, ld = 0, lrun = 0, rc = 0, rd = 0, neg = 0, viol = 0, unchecked = 0;
  mpz_t c, d, r, t, e, a, num, den, g, run_a;
  mpz_inits(c, d, r, t, e, a, num, den, g, run_a, NULL);
  for (long D = 2; D <= dmax; D++) for (long C = 1; C < D; C++) {
    mpz_set_si(c, C); mpz_set_si(d, D); mpz_gcd(g, c, d);
    if (mpz_cmp_ui(g, 1) != 0) continue;
    total++;
    long n = 0, run = 0;
    while (mpz_cmp_ui(c, 1) != 0 && n < cap && (long)mpz_sizeinbase(d, 2) <= bitcap) {
      mpz_fdiv_r(r, d, c); mpz_mul_2exp(t, r, 1);
      if (mpz_cmp(t, c) > 0) mpz_sub(e, r, c); else mpz_set(e, r);
      mpz_sub(t, d, e); mpz_divexact(a, t, c); mpz_add_ui(a, a, 1);
      mpz_sub(num, c, e); mpz_mul(den, d, a); mpz_gcd(g, num, den);
      if (mpz_sgn(e) < 0) neg++;
      if (mpz_cmp_si(e, -1) == 0 && mpz_cmp_ui(g, 1) == 0) {
        if (run == 0) mpz_set(run_a, a);
        run++;
        if (run > lrun) { lrun = run; rc = C; rd = D; }
        unsigned long p = spf_ui(run_a, (unsigned long)run);   /* any prime factor <= run violates Lemma 3 */
        if (p) viol++;
      } else run = 0;
      mpz_divexact(c, num, g); mpz_divexact(d, den, g); n++;
    }
    if (mpz_cmp_ui(c, 1) == 0) { term++; if (n > longest) { longest = n; lc = C; ld = D; } }
    else { unterm++; if (unterm <= 20) printf("unterminated_within_cap %ld/%ld steps=%ld bits=%zu\n", C, D, n, mpz_sizeinbase(d, 2)); }
  }
  (void)unchecked;
  printf("DMAX=%ld STEPCAP=%ld BITCAP=%ld\n", dmax, cap, bitcap);
  printf("orbits=%ld terminated=%ld unterminated_within_cap=%ld\n", total, term, unterm);
  printf("longest_transient=%ld start=%ld/%ld\n", longest, lc, ld);
  printf("longest_plus1_run=%ld start=%ld/%ld\n", lrun, rc, rd);
  printf("negative_e_steps=%ld\nlemma3_violations=%ld\n", neg, viol);
  return 0;
}
