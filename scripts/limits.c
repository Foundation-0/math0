/* Check the arithmetic primitives at signed extrema, including rejection. */
#include "../c/common.h"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    W high = (((W)1 << 126) - 1) * 2 + 1;
    W low = -high - 1;
    if (strcmp(argv[1], "valid") == 0) {
        check(add(low, high) == -1 && sub(-1, high) == low);
        check(mul(-1, high) == low + 1);
        check(narrow(LLONG_MIN) == LLONG_MIN && narrow(LLONG_MAX) == LLONG_MAX);
        check(mod(low, 3) == 1 && gcdll(60, -14) == 2);
        check(vp(LLONG_MIN, 2) == 63 && prime((1LL << 61)-1));
        return 0;
    }
    if (strcmp(argv[1], "sum") == 0) (void)add(high, 1);
    else if (strcmp(argv[1], "difference") == 0) (void)sub(low, 1);
    else if (strcmp(argv[1], "product") == 0) (void)mul(low, -1);
    else if (strcmp(argv[1], "positive") == 0) (void)narrow(add(LLONG_MAX, 1));
    else if (strcmp(argv[1], "negative") == 0) (void)narrow(sub(LLONG_MIN, 1));
    else return 2;
    return 0;
}
