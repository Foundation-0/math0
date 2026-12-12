/* Exercise the full signed range, independently of the small input fields. */
#include "check.h"

_Noreturn void fail(const char *reason) {
    fprintf(stderr, "reject: %s\n", reason);
    exit(EXIT_FAILURE);
}

int main(int argc, char **argv) {
    check(argc == 2, "missing case");
    Z half = (Z)1 << 126;
    Z high = add(half, sub(half, 1));
    Z low = sub(-half, half);
    if (!strcmp(argv[1], "edges")) {
        check(mul(-2, half) == low && mul(high, 1) == high, "valid multiply");
        check(sub(low, low) == 0 && add(high, low) == -1, "valid add/subtract");
        check(narrow(INT32_MIN) == INT32_MIN && narrow(INT32_MAX) == INT32_MAX,
              "valid narrowing");
        return 0;
    }
    if (!strcmp(argv[1], "add")) (void)add(high, 1);
    else if (!strcmp(argv[1], "sub")) (void)sub(low, 1);
    else if (!strcmp(argv[1], "neg")) (void)mul(low, -1);
    else if (!strcmp(argv[1], "mul")) (void)mul(half, 2);
    else if (!strcmp(argv[1], "lo")) (void)narrow(sub(INT32_MIN, 1));
    else if (!strcmp(argv[1], "hi")) (void)narrow(add(INT32_MAX, 1));
    else return 2;
    return 0;
}
