/* Second checker for the Erdos #243 records.  Exact GMP integers, no floating point, no assert().
 * Independent of orbit_reduced.py: works in UNREDUCED Cook coordinates
 *   C_{n+1} = a_n C_n - D_n,  D_{n+1} = a_n D_n,  E_n = C_n - C_{n+1},
 * and recovers reduced quantities through G_n = gcd(C_n, D_n):
 *   reduced error e_n = E_n / G_n, "no reduction" <=> G_{n+1} == G_n,
 *   termination (reduced numerator 1) <=> C_n == G_n.
 * Build: gcc -O2 -o orbit_cook orbit_cook.c -lgmp
 * Usage: ./orbit_cook data.txt
 */
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CAP 64
#define MAXTOK 512
#define MODULUS "1000000007"

typedef struct {
    long n;            /* steps recorded */
    int terminated;    /* reduced numerator reached 1 */
    mpz_t e[CAP + 2];  /* reduced errors */
    int plus1[CAP + 2];
    mpz_t a[CAP + 2];
    mpz_t dred;        /* final reduced denominator */
} orbit_t;

static int parse_int(mpz_t out, const char *s) {
    const char *p = s;
    if (*p == '-') p++;
    if (*p == 0) return 0;
    for (const char *q = p; *q; q++)
        if (*q < '0' || *q > '9') return 0;
    return mpz_set_str(out, s, 10) == 0;
}

static void orbit_init(orbit_t *o) {
    for (int i = 0; i < CAP + 2; i++) { mpz_init(o->e[i]); mpz_init(o->a[i]); o->plus1[i] = 0; }
    mpz_init(o->dred);
    o->n = 0; o->terminated = 0;
}

static void orbit_clear(orbit_t *o) {
    for (int i = 0; i < CAP + 2; i++) { mpz_clear(o->e[i]); mpz_clear(o->a[i]); }
    mpz_clear(o->dred);
}

/* run up to maxsteps steps from reduced c/d */
static void run_orbit(orbit_t *o, const mpz_t c0, const mpz_t d0, long maxsteps) {
    mpz_t C, D, G, G2, r, E, a, Cn, Dn, t;
    mpz_inits(C, D, G, G2, r, E, a, Cn, Dn, t, NULL);
    mpz_set(C, c0); mpz_set(D, d0);
    mpz_gcd(G, C, D);
    while (o->n < maxsteps) {
        if (mpz_cmp(C, G) == 0) break;
        mpz_fdiv_r(r, D, C);
        mpz_mul_2exp(t, r, 1);
        if (mpz_cmp(t, C) > 0) mpz_sub(E, r, C); else mpz_set(E, r);
        mpz_sub(t, D, E);
        mpz_divexact(a, t, C);
        mpz_add_ui(a, a, 1);
        mpz_mul(Cn, a, C); mpz_sub(Cn, Cn, D);
        mpz_mul(Dn, a, D);
        mpz_gcd(G2, Cn, Dn);
        mpz_divexact(o->e[o->n], E, G);
        mpz_set(o->a[o->n], a);
        mpz_neg(t, G);
        o->plus1[o->n] = (mpz_cmp(E, t) == 0) && (mpz_cmp(G2, G) == 0);
        o->n++;
        mpz_swap(C, Cn); mpz_swap(D, Dn); mpz_swap(G, G2);
    }
    o->terminated = (mpz_cmp(C, G) == 0);
    mpz_divexact(o->dred, D, G);
    mpz_clears(C, D, G, G2, r, E, a, Cn, Dn, t, NULL);
}

static int start_ok(const mpz_t c, const mpz_t d) {
    mpz_t g; int ok;
    if (mpz_sgn(c) <= 0 || mpz_sgn(d) <= 0) return 0;
    if (mpz_cmp(c, d) >= 0) return 0;
    mpz_init(g); mpz_gcd(g, c, d); ok = mpz_cmp_ui(g, 1) == 0; mpz_clear(g);
    return ok;
}

static int check_orb(char **f, int nf) {
    int ok = 0; long k; orbit_t o;
    mpz_t c, d, K, x, m, dig;
    if (nf != 5) return 0;
    mpz_inits(c, d, K, x, m, dig, NULL);
    orbit_init(&o);
    if (!parse_int(c, f[0]) || !parse_int(d, f[1]) || !parse_int(K, f[2]) || !parse_int(dig, f[4])) goto done;
    if (!start_ok(c, d)) goto done;
    if (mpz_sgn(K) < 0 || mpz_cmp_ui(K, CAP) > 0) goto done;
    k = mpz_get_si(K);
    run_orbit(&o, c, d, CAP);
    if (!o.terminated || o.n != k) goto done;
    {
        char buf[MAXTOK * 16]; long cnt = 0;
        if (strcmp(f[3], "-") == 0) { if (k != 0) goto done; }
        else {
            strncpy(buf, f[3], sizeof buf - 1); buf[sizeof buf - 1] = 0;
            for (char *tok = strtok(buf, ","); tok; tok = strtok(NULL, ",")) {
                if (cnt >= k || !parse_int(x, tok)) goto done;
                if (mpz_cmp(x, o.e[cnt]) != 0) goto done;
                cnt++;
            }
            if (cnt != k) goto done;
        }
    }
    mpz_set_str(m, MODULUS, 10);
    mpz_fdiv_r(x, o.dred, m);
    if (mpz_cmp(x, dig) != 0) goto done;
    ok = 1;
done:
    orbit_clear(&o);
    mpz_clears(c, d, K, x, m, dig, NULL);
    return ok;
}

static int check_run(char **f, int nf) {
    int ok = 0; long n0, ln; orbit_t o;
    mpz_t c, d, N, L, ell, t;
    if (nf != 5) return 0;
    mpz_inits(c, d, N, L, ell, t, NULL);
    orbit_init(&o);
    if (!parse_int(c, f[0]) || !parse_int(d, f[1]) || !parse_int(N, f[2]) || !parse_int(L, f[3]) || !parse_int(ell, f[4])) goto done;
    if (!start_ok(c, d)) goto done;
    if (mpz_sgn(N) < 0 || mpz_sgn(L) <= 0 || mpz_cmp_ui(N, CAP) > 0 || mpz_cmp_ui(L, CAP) > 0) goto done;
    n0 = mpz_get_si(N); ln = mpz_get_si(L);
    if (n0 + ln + 1 > CAP) goto done;
    run_orbit(&o, c, d, n0 + ln + 1);
    if (o.n < n0 + ln + 1) goto done;
    for (long i = n0; i < n0 + ln; i++) if (!o.plus1[i]) goto done;
    if (o.plus1[n0 + ln]) goto done;
    if (n0 > 0 && o.plus1[n0 - 1]) goto done;
    if (mpz_cmp_ui(ell, 2) < 0 || mpz_probab_prime_p(ell, 40) == 0) goto done;
    if (!mpz_divisible_p(o.a[n0], ell)) goto done;
    if (mpz_cmp(L, ell) >= 0) goto done;
    ok = 1;
done:
    orbit_clear(&o);
    mpz_clears(c, d, N, L, ell, t, NULL);
    return ok;
}

static int check_syl(char **f, int nf) {
    int ok = 0; long k;
    mpz_t K, x, prev, P, Q, g;
    mpq_t s, term, claim;
    if (nf < 1) return 0;
    mpz_inits(K, x, prev, P, Q, g, NULL);
    mpq_inits(s, term, claim, NULL);
    if (!parse_int(K, f[0]) || mpz_cmp_ui(K, 1) < 0 || mpz_cmp_ui(K, MAXTOK) > 0) goto done;
    k = mpz_get_si(K);
    if (nf != k + 3) goto done;
    mpz_set_ui(prev, 0);
    for (long i = 0; i < k; i++) {
        if (!parse_int(x, f[1 + i])) goto done;
        if (mpz_cmp(x, prev) <= 0) goto done;   /* strictly increasing, and a_1 >= 1 */
        mpz_set(prev, x);
        if (i < k - 1) {
            mpq_set_z(term, x); mpq_inv(term, term); mpq_add(s, s, term);
        } else {
            if (mpz_cmp_ui(x, 2) < 0) goto done;
            mpz_sub_ui(x, x, 1);
            mpq_set_z(term, x); mpq_inv(term, term); mpq_add(s, s, term);
        }
    }
    if (!parse_int(P, f[k + 1]) || !parse_int(Q, f[k + 2])) goto done;
    if (mpz_sgn(P) <= 0 || mpz_sgn(Q) <= 0) goto done;
    mpz_gcd(g, P, Q);
    if (mpz_cmp_ui(g, 1) != 0) goto done;
    mpq_set_num(claim, P); mpq_set_den(claim, Q);
    if (!mpq_equal(s, claim)) goto done;
    ok = 1;
done:
    mpz_clears(K, x, prev, P, Q, g, NULL);
    mpq_clears(s, term, claim, NULL);
    return ok;
}

static int check_cex(char **f, int nf) {
    /* A finite computation can never certify non-termination: always REJECT.
       (If the orbit terminates within CAP the claim is refuted outright.) */
    (void)f; (void)nf;
    return 0;
}

int main(int argc, char **argv) {
    FILE *fp; char line[1 << 16];
    long total = 0, agree = 0, neg = 0, negrej = 0;
    if (argc != 2 || !(fp = fopen(argv[1], "r"))) { fprintf(stderr, "usage: orbit_cook data.txt\n"); return 2; }
    while (fgets(line, sizeof line, fp)) {
        char *hash = strchr(line, '#'); if (hash) *hash = 0;
        char *tok[MAXTOK]; int nt = 0;
        for (char *t = strtok(line, " \t\r\n"); t && nt < MAXTOK; t = strtok(NULL, " \t\r\n")) tok[nt++] = t;
        if (nt == 0) continue;
        if (nt < 3) { printf("%s REJECT\n", tok[0]); total++; continue; }
        int ok;
        if (strcmp(tok[2], "ORB") == 0) ok = check_orb(tok + 3, nt - 3);
        else if (strcmp(tok[2], "RUN") == 0) ok = check_run(tok + 3, nt - 3);
        else if (strcmp(tok[2], "SYL") == 0) ok = check_syl(tok + 3, nt - 3);
        else if (strcmp(tok[2], "CEX") == 0) ok = check_cex(tok + 3, nt - 3);
        else ok = 0;
        const char *v = ok ? "ACCEPT" : "REJECT";
        printf("%s %s\n", tok[0], v);
        total++;
        if (strcmp(v, tok[1]) == 0) agree++;
        if (strcmp(tok[1], "REJECT") == 0) { neg++; if (!ok) negrej++; }
    }
    fclose(fp);
    printf("SUMMARY records=%ld agree=%ld/%ld negative_controls=%ld/%ld\n", total, agree, total, negrej, neg);
    return agree == total ? 0 : 1;
}
