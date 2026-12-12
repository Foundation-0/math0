/* Test adapter. Inputs from logs.py have at most 18 decimal digits. */
#include "bounds.h"

static void endpoint(Q x) {
    CHECK(x.n >= LLONG_MIN && x.n <= LLONG_MAX && x.d > 0 && x.d <= LLONG_MAX);
    printf("%lld/%lld ",(long long)x.n,(long long)x.d);
}

int main(void) {
    char line[80];
    while (fgets(line,sizeof(line),stdin)) {
        ++line_no;
        long long n, d;
        char extra;
        CHECK(sscanf(line,"%18lld %18lld %c",&n,&d,&extra) == 2);
        CHECK(n > 0 && d > 0);
        Q x = q(n,d), low, high;
        log_bounds(x,&low,&high);
        endpoint(low);
        endpoint(high);
        if (cmp(x,z(1)) >= 0 && cmp(x,z(2)) <= 0) {
            I a,b;
            ln_fixed(x,&a,&b);
            endpoint(q(a,(I)1 << 48));
            endpoint(q(b,(I)1 << 48));
        }
        putchar('\n');
    }
    CHECK(!ferror(stdin) && fflush(stdout) == 0);
    return 0;
}
