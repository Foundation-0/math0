/* Keep the symmetric interval [-MAX, MAX]. In particular absolute value,
 * sign changes and Euclidean remainders are always representable. */
typedef __int128 I;
typedef struct { I n, d; } Q;
static const I MAX_I = (I)(((unsigned __int128)1 << 127) - 1);

static I checked_add(I a, I b)
{
    I sum;
    require(!__builtin_add_overflow(a, b, &sum) && sum >= -MAX_I, "addition overflow");
    return sum;
}

static I checked_mul(I a, I b)
{
    I product;
    require(!__builtin_mul_overflow(a, b, &product) && product >= -MAX_I,
            "multiplication overflow");
    return product;
}

static I gcd_i(I a, I b)
{
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        I rem = a % b;
        a = b;
        b = rem;
    }
    return a;
}

static Q qi(int n) { return (Q){n, 1}; }

static Q qadd(Q a, Q b)
{
    I g = gcd_i(a.d, b.d);
    I n = checked_add(checked_mul(a.n, b.d / g), checked_mul(b.n, a.d / g));
    I f = gcd_i(n, g);
    return (Q){n / f, checked_mul(a.d / g, b.d / f)};
}

static Q qsub(Q a, Q b)
{
    return qadd(a, (Q){-b.n, b.d});
}

static Q qmul(Q a, Q b)
{
    I f = gcd_i(a.n, b.d), g = gcd_i(a.d, b.n);
    return (Q){checked_mul(a.n / f, b.n / g), checked_mul(a.d / g, b.d / f)};
}

static Q qdiv(Q a, Q b)
{
    require(b.n != 0, "division by zero");
    Q reciprocal = b.n > 0 ? (Q){b.d, b.n} : (Q){-b.d, -b.n};
    return qmul(a, reciprocal);
}

static bool qeq(Q a, Q b) { return a.n == b.n && a.d == b.d; }

/* Compare continued fractions so large values need no cross products. */
static int qcmp(Q a, Q b)
{
    if (a.n < 0 && b.n >= 0) return -1;
    if (b.n < 0 && a.n >= 0) return 1;
    int sign = 1;
    if (a.n < 0) {
        a.n = -a.n;
        b.n = -b.n;
        sign = -1;
    }
    for (;;) {
        I left = a.n / a.d, right = b.n / b.d;
        if (left != right) return left > right ? sign : -sign;
        I x = a.n % a.d, y = b.n % b.d;
        if (!x || !y) return sign * ((x != 0) - (y != 0));
        a = (Q){a.d, x};
        b = (Q){b.d, y};
        sign = -sign;
    }
}

typedef struct { char *next; } Reader;

static const char *take(Reader *r)
{
    char *s = r->next;
    require(s && *s && *s != ' ', "empty or missing token");
    char *end = strchr(s, ' ');
    if (end) *end++ = '\0';
    r->next = end;
    return s;
}

static I decimal(const char **cursor)
{
    const char *s = *cursor;
    require(*s >= '0' && *s <= '9', "missing decimal");
    I value = 0;
    const char *start = s;
    while (*s >= '0' && *s <= '9') {
        int digit = *s++ - '0';
        require(value <= (MAX_I - digit) / 10, "decimal overflow");
        value = value * 10 + digit;
    }
    require(s - start == 1 || *start != '0', "leading zero");
    *cursor = s;
    return value;
}

static int number(Reader *r, int limit)
{
    const char *s = take(r);
    I n = decimal(&s);
    require(!*s && n <= limit, "number outside range");
    return (int)n;
}

static Q rat(Reader *r)
{
    const char *s = take(r);
    bool negative = *s == '-';
    if (negative) ++s;
    I n = decimal(&s), d = 1;
    require(n || !negative, "negative zero");
    if (*s == '/') {
        ++s;
        d = decimal(&s);
        require(d > 1 && gcd_i(n, d) == 1, "noncanonical fraction");
    }
    require(!*s, "invalid rational");
    return (Q){negative ? -n : n, d};
}
