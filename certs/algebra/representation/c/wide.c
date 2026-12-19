#include "verify.h"

wide add(wide a, wide b)
{
    wide result;
    check(!__builtin_add_overflow(a, b, &result), "addition overflow");
    return result;
}

wide sub(wide a, wide b)
{
    wide result;
    check(!__builtin_sub_overflow(a, b, &result), "subtraction overflow");
    return result;
}

wide mul(wide a, wide b)
{
    wide result;
    check(!__builtin_mul_overflow(a, b, &result), "multiplication overflow");
    return result;
}

wide exact(wide a, wide b)
{
    const wide minimum = -((wide)1 << 126) - ((wide)1 << 126);
    check(b != 0, "division by zero");
    check(b != -1 || a != minimum, "division overflow");
    check(a % b == 0, "nonintegral quotient");
    return a / b;
}
