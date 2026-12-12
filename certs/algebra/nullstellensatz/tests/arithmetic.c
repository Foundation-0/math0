/* Exercise the standalone arithmetic and parser without a certificate. */
#include "../c/core.h"

#include <stdio.h>
#include <stdlib.h>

void check(int condition, const char *message) {
    if (!condition) {
        fprintf(stderr, "arithmetic check failed: %s\n", message);
        exit(EXIT_FAILURE);
    }
}

static const Int limit = (((Int)1 << 126) - 1) * 2 + 1;

static void valid(void) {
    Rat huge = rational("170141183460469231731687303715884105727/1");
    check(huge.num == limit && huge.den == 1, "maximum coefficient");
    check(req(radd(huge, rat(-limit, 1)), rat(0, 1)), "numerator cancellation");
    Rat p = rat(limit, limit - 1);
    Rat q = rat(limit - 1, limit);
    check(req(rmul(p, q), rat(1, 1)), "cross-cancellation");
    check(req(rdiv(p, p), rat(1, 1)), "self quotient");
    check(req(radd(rat(1, limit), rat(2, limit)), rat(3, limit)), "large denominator");
    check(req(rsub(rat(-2, 3), rat(5, -6)), rat(1, 6)), "fraction subtraction");

    Poly *x = var(0), *y = var(1), *z = var(2);
    Poly *a = add(x, power(z, 2));
    check(lt(a, 0)->e[0] == 1 && lt(a, 1)->e[2] == 2, "monomial orders");
    Poly *b = sub(mul(x, z), mul(y, y));
    check(lt(b, 0)->c.num == 1 && lt(b, 1)->c.num == -1, "grevlex tie");
    Poly *f = add(scale(a, rat(3, 4)), scale(b, rat(-2, 5)));
    check(eq(f, poly("-2/5:1,0,1;3/4:1,0,0;2/5:0,2,0;3/4:0,0,2")), "sparse polynomial");
    check(eq(exact_div(mul(f, b), b), f), "dividing an exact product");
    check(degree(sub(f, f)) == -1 && eq(power(zero(), 0), one()), "zero conventions");
    check(eq(power(x, 65535), poly("1/1:65535,0,0")), "exponent limit");
    void *pos = mark();
    (void)alloc(1024 * 1024);
    (void)power(f, 5);
    release(pos);
    check(eq(x, var(0)), "checkpoint lifetime");
    reset_arena();

    prime = 65521;
    check(req(rat(-1, 1), rational("65520/1")), "field reduction");
    check(req(rdiv(rat(1, 1), rat(2, 1)), rat(32761, 1)), "field inverse");
    check(req(rmul(rat(65520, 1), rat(65520, 1)), rat(1, 1)), "field product");
    x = var(0);
    y = var(1);
    check(eq(mul(add(x, y), sub(x, y)), poly("1/1:2,0,0;65520/1:0,2,0")), "field cancellation");
    reset_arena();
    prime = 2;
    x = var(0);
    check(eq(power(add(x, one()), 4), add(power(x, 4), one())), "Frobenius");
    reset_arena();
}

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    const char *mode = argv[1];
    n = 3;
    prime = 0;
    if (!strcmp(mode, "valid")) {
        valid();
        return 0;
    }
    if (!strcmp(mode, "sum")) radd(rat(limit, 1), rat(1, 1));
    else if (!strcmp(mode, "product")) rmul(rat(limit, 1), rat(2, 1));
    else if (!strcmp(mode, "negative")) rsub(rat(-limit, 1), rat(1, 1));
    else if (!strcmp(mode, "denominator")) rmul(rat(1, limit), rat(1, 2));
    else if (!strcmp(mode, "exponent")) mul(poly("1/1:0,0,65535"), var(2));
    else if (!strcmp(mode, "division")) exact_div(add(var(0), one()), var(0));
    else if (!strcmp(mode, "integer")) rational("170141183460469231731687303715884105728/1");
    else if (!strcmp(mode, "fieldzero")) {
        prime = 65521;
        rat(1, 65521);
    }
    return 2;
}
