/* Brute force for Erdős #461: F(t) = min over n of the number of distinct
   s_t(n+1), ..., s_t(n+t), where s_t(m) is the product of p^{v_p(m)} over primes p < t.
   f(n,t) depends only on n modulo L = prod p^{K_p} (K_p least with p^{K_p} > t),
   so n = 0, ..., L-1 covers every case.  s_t is computed by full trial division,
   without the capped-valuation model used by fmin.c.  Run for 2 <= t <= 13. */
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    int lo = argc > 1 ? atoi(argv[1]) : 2, hi = argc > 2 ? atoi(argv[2]) : 13;
    for (int t = lo; t <= hi; t++) {
        int pr[16], np = 0; long L = 1;
        for (int p = 2; p < t; p++) { int ok = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) ok = 0;
            if (ok) { pr[np++] = p; long q = 1; while (q <= t) q *= p; L *= q; } }
        long ring[16]; int best = t + 1; long arg = -1, count = 0;
        for (long m = 1; m <= L + t - 1; m++) {
            long s = 1, u = m;
            for (int i = 0; i < np; i++) while (u % pr[i] == 0) { u /= pr[i]; s *= pr[i]; }
            ring[(m - 1) % t] = s;
            if (m >= t) {
                int d = 0;
                for (int a = 0; a < t; a++) { int seen = 0; for (int b = 0; b < a; b++) if (ring[b] == ring[a]) { seen = 1; break; } if (!seen) d++; }
                long n = m - t;
                if (d < best) { best = d; arg = n; count = 1; } else if (d == best) count++;
            }
        }
        printf("t=%d F=%d period=%ld first_minimiser=%ld minimisers=%ld\n", t, best, L, arg, count);
        fflush(stdout);
    }
    return 0;
}
