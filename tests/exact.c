/* A line-oriented driver for the arithmetic and parsers used in the verifier. */
#define main corpus_main
#include "../c/verify.c"
#undef main

static void emit_integer(I value)
{
    char digits[40];
    size_t used = 0;
    require(value >= -MAX_I, "output outside symmetric range");
    if (value < 0) {
        putchar('-');
        value = -value;
    }
    do {
        digits[used++] = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    while (used) putchar(digits[--used]);
}

static Q evaluate(Reader *r)
{
    const char *op = take(r);
    if (!strcmp(op, "size")) return qi(number(r, INT_MAX));
    Q a = rat(r);
    if (!strcmp(op, "parse")) return a;
    Q b = rat(r);
    if (!strcmp(op, "add")) return qadd(a, b);
    if (!strcmp(op, "sub")) return qsub(a, b);
    if (!strcmp(op, "mul")) return qmul(a, b);
    if (!strcmp(op, "div")) return qdiv(a, b);
    if (!strcmp(op, "cmp")) return qi(qcmp(a, b));
    require(!strcmp(op, "eq"), "unknown operation");
    return qi(qeq(a, b));
}

int main(void)
{
    current = "arithmetic";
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        char *end = strchr(line, '\n');
        require(end != NULL, "incomplete test line");
        *end = '\0';
        Reader r = {line};
        Q result = evaluate(&r);
        require(r.next == NULL, "extra operand");
        emit_integer(result.n);
        if (result.d != 1) {
            putchar('/');
            emit_integer(result.d);
        }
        putchar('\n');
    }
    return ferror(stdin) || ferror(stdout);
}
