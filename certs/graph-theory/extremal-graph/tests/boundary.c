/* Exercise the same parser, hash and overflow guards used by the C verifier. */
#include "../c/reader.h"

int main(int argc, char **argv) {
    require(argc == 2, "boundary mode");
    const char *mode = argv[1];
    const i128 half = (i128)1 << 126;
    const i128 high = add(half - 1, half);
    const i128 low = sub(-half, half);
    if (!strcmp(mode, "hash")) {
        uint8_t data[37];
        Sha256 ctx = sha_init();
        size_t n;
        while ((n = fread(data, 1, sizeof data, stdin))) sha_update(&ctx, data, n);
        require(!ferror(stdin), "hash test read error");
        char hex[65];
        sha_finish(&ctx, hex);
        puts(hex);
    } else if (!strcmp(mode, "token")) {
        input = stdin;
        digest = sha_init();
        start("token");
        (void)read_decimal();
        finish();
        complete();
    } else if (!strcmp(mode, "limits")) {
        input = stdin;
        digest = sha_init();
        start("limits");
        field(low);
        field(high);
        field(0);
        finish();
        require(mul(-half, 2) == low && neg(high) == add(low, 1), "valid endpoints");
        require(gcd128(-42, 70) == 14 && gcd128(0, 0) == 0, "gcd");
        complete();
    } else if (!strcmp(mode, "add")) (void)add(high, 1);
    else if (!strcmp(mode, "sub")) (void)sub(low, 1);
    else if (!strcmp(mode, "mul")) (void)mul(half, 2);
    else if (!strcmp(mode, "neg")) (void)neg(low);
    else if (!strcmp(mode, "gcd")) (void)gcd128(low, 1);
    else require(false, "unknown boundary mode");
    return EXIT_SUCCESS;
}
