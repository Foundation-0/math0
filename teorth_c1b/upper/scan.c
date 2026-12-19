// Compute every overlap with one GMP product in base 2^128.
#include <gmp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { N = 7012352 };
static const uint64_t D = UINT64_C(1) << 53;
typedef unsigned __int128 wide;
static uint64_t h[N];
static wide a[N], b[N], coeff[2*N];

static void print_wide(wide v) {
    if (v >= 10) print_wide(v / 10);
    putchar('0' + v % 10);
}

static void require(int ok, const char *reason) {
    if (!ok) {
        fprintf(stderr, "%s\n", reason);
        exit(EXIT_FAILURE);
    }
}

int main(int argc, char **argv) {
    require(argc == 2 || argc == 3, "usage: scan heights.bin [coeff.bin]");
    uint16_t one = 1;
    require(*(unsigned char *)&one == 1, "requires little endian");
    FILE *in = fopen(argv[1], "rb");
    require(in && fread(h, sizeof *h, N, in) == N && fgetc(in) == EOF
            && !ferror(in) && fclose(in) == 0, "wrong input length or I/O error");
    wide mass = 0;
    for (int i = 0; i < N; i++) {
        require(h[i] <= D, "height outside box");
        mass += h[i];
        a[N-1-i] = h[i];
        b[i] = D - h[i];
    }
    require(2*mass == (wide)N*D, "wrong mass");
    // Each coefficient <= mass*D = N*2^105 < 2^128.
    mpz_t p, q, r;
    mpz_inits(p, q, r, NULL);
    mpz_import(p, N, -1, sizeof(wide), 0, 0, a);
    mpz_import(q, N, -1, sizeof(wide), 0, 0, b);
    mpz_mul(r, p, q);
    require(mpz_sizeinbase(r, 2) <= (size_t)(2*N-1)*128, "degree");
    mpz_export(coeff, NULL, -1, sizeof(wide), 0, 0, r);
    mpz_clears(p, q, r, NULL);

    int k = 0, count = 0;
    wide best = 0, second = 0;
    for (int j = 0; j < 2*N-1; j++) {
        wide x = coeff[j];
        require(x <= mass*D, "coefficient bound");
        if (x > best) {
            second = best;
            best = x;
            count = 1;
            k = j - (N-1);
        } else if (x == best) {
            count++;
        } else if (x > second) second = x;
    }
    wide direct = 0;
    for (int i = k < 0 ? -k : 0; i < N && i+k < N; i++)
        direct += (wide)h[i]*(D-h[i+k]);
    require(best == direct && count == 1, "peak mismatch or tie");
    print_wide(best);
    printf(" %d %d ", k, count);
    print_wide(second);
    putchar('\n');
    if (argc == 3) {
        FILE *out = fopen(argv[2], "wb");
        require(out && fwrite(coeff, sizeof *coeff, 2*N-1, out) == 2*N-1
                && fclose(out) == 0, "write failed");
    }
}
