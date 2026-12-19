/* Exercise actual overflow paths under ASan and UBSan, independently of parsing. */
#include "exact.h"

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    I half = (I)1 << 126;
    I cap = iadd(half, half-1);
    Q a=q(cap,cap-1), b=q(cap-1,cap);
    switch (argv[1][0]) {
        case '0':
            CHECK(eq(mul(a,b),z(1)));
            CHECK(eq(add(q(1,cap),q(cap-1,cap)),z(1)));
            CHECK(eq(neg(z(-cap)),z(cap)));
            CHECK(eq(power(z(2),126),z(half)));
            CHECK(eq(q(0,-cap),z(0)));
            return 0;
        case '1': (void)iadd(cap,1); break;
        case '2': (void)iadd(-cap,-2); break;
        case '3': (void)iadd(-cap,-1); break; /* exclude INT128_MIN */
        case '4': (void)imul(-cap,2); break;
        case '5': (void)power(z(2),127); break;
        case '6': (void)divq(a,z(0)); break;
        case '7': (void)q(1,0); break;
        case '8': (void)cmp(a,b); break;
        case '9': (void)add(q(1,cap),q(1,cap-1)); break;
    }
    return 2;
}
