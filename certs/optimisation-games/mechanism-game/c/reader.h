/* Destructive tokenization of one previously validated printable ASCII line. */
#ifndef READER_H
#define READER_H

static char *cursor;

static char *field(void) {
    check(*cursor != '\0' && *cursor != ' ', "missing field");
    char *start = cursor;
    while (*cursor && *cursor != ' ') ++cursor;
    if (*cursor) {
        *cursor++ = '\0';
        check(*cursor != '\0', "trailing space");
    }
    return start;
}

static int lower_letter(char c) {
    return c >= 'a' && c <= 'z';
}

static char *label(void) {
    char *s = field();
    check(lower_letter(s[0]) && strlen(s) <= 63, "invalid label");
    for (char *p = s+1; *p; ++p)
        check(lower_letter(*p) || (*p >= '0' && *p <= '9') || *p == '-', "invalid label");
    return s;
}

static I128 decimal(char **p) {
    char *s = *p;
    check(*s >= '0' && *s <= '9', "missing digits");
    I128 n = 0;
    while (**p >= '0' && **p <= '9') {
        n = checked_sum(checked_product(n, 10), **p - '0');
        ++*p;
    }
    check(*s != '0' || *p == s+1, "leading zero");
    return n;
}

static Q q(void) {
    char *p = field();
    int neg = *p == '-';
    p += neg;
    I128 n = decimal(&p), d = 1;
    check(!neg || n != 0, "negative zero");
    if (*p == '/') {
        ++p;
        d = decimal(&p);
        check(d > 1 && gcd128(n,d) == 1, "noncanonical fraction");
    }
    check(!*p, "invalid rational");
    return (Q){neg ? -n : n, d};
}

static int integer(int lo, int hi) {
    Q v = q();
    check(v.d == 1 && lo <= v.n && v.n <= hi, "integer out of range");
    return (int)v.n;
}
#endif
