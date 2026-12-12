#include "check.h"

void sha256(const uint8_t *p, size_t len);

static uint8_t data[256 * 1024 + 1];
static size_t length, pos;
static int line = 1, theorems;

_Noreturn void fail(const char *reason) {
    fprintf(stderr, "reject: record %d (%s)\n", line, reason);
    exit(EXIT_FAILURE);
}

static int peek(void) {
    return pos < length ? data[pos] : EOF;
}

static void consume(int expected) {
    check(peek() == expected, "unexpected byte");
    ++pos;
}

void token(const char *expected) {
    if (pos && data[pos-1] != '\n') {
        consume(' ');
    } else {
        static const char *const heads[] = {
            "TYPE", "SYSTEM", "TRIALITY", "KISSING", "BRAID",
            "DIM", "TABLE", "TENSOR", "PAIR"
        };
        for (size_t i = 0; i < sizeof heads / sizeof *heads; ++i)
            if (!strcmp(expected, heads[i])) ++theorems;
    }
    while (*expected) consume(*expected++);
}

static Z number(void) {
    consume(' ');
    bool negative = peek() == '-';
    if (negative) ++pos;
    check(peek() >= '0' && peek() <= '9', "expected decimal");
    if (peek() == '0') {
        check(!negative, "negative zero");
        ++pos;
        return 0;  /* The next call requires a delimiter. */
    }
    /* Accumulate negatively so that the minimum signed integer is representable. */
    Z z = 0;
    while (peek() >= '0' && peek() <= '9') {
        z = sub(mul(z, 10), peek() - '0');
        ++pos;
    }
    return negative ? z : sub(0, z);
}

int take(int lo, int hi) {
    Z n = number();
    check(n >= lo && n <= hi, "field range");
    return narrow(n);
}

void want(Z expected) {
    check(number() == expected, "wrong integer");
}

void endline(void) {
    consume('\n');
    ++line;
}

/* For a symmetric pair with off-diagonal x+y phi, phi^2=phi+1,
   s_1 s_2 has determinant one and trace (x+y phi)^2-2.
   Use Cayley-Hamilton to write its powers as u M + v I. */
typedef struct { Z a, b; } Golden;

static void pair(int order) {
    token("PAIR");
    want(order);
    int x = take(-1, 0), y = take(-1, 0);
    check(x + y == -1, "dihedral entry");
    Golden tr = {x*x + y*y - 2, 2*x*y + y*y};
    Golden u = {0, 0}, v = {1, 0};
    for (int i = 1; i <= order; ++i) {
        Golden next = {
            add(v.a, add(mul(tr.a, u.a), mul(tr.b, u.b))),
            add(v.b, add(mul(tr.b, u.a), mul(add(tr.a, tr.b), u.b)))
        };
        v = (Golden){sub(0, u.a), sub(0, u.b)};
        u = next;
        bool identity = !u.a && !u.b && v.a == 1 && !v.b;
        check(identity == (i == order), "dihedral order");
    }
    want(y == 0);
    endline();
}

static void verify(void) {
    static const struct { const char *name; int rank; bool full; } plan[] = {
        {"A1",1,false}, {"A2",2,false}, {"A3",3,false}, {"A4",4,true},
        {"A5",5,false}, {"A6",6,false}, {"A7",7,false}, {"A8",8,false},
        {"B2",2,false}, {"B3",3,true}, {"B4",4,false}, {"B5",5,false}, {"B6",6,false},
        {"C2",2,false}, {"C3",3,true}, {"C4",4,false}, {"C5",5,false}, {"C6",6,false},
        {"D4",4,true}, {"D5",5,false}, {"D6",6,false}, {"D7",7,false}, {"D8",8,false},
        {"G2",2,true}, {"F4",4,true}, {"E6",6,true}, {"E7",7,true}, {"E8",8,true},
        {"AffA2",3,false}, {"AffE8",9,false}, {"E10",10,false}
    };
    token("LIE");
    want(1);
    endline();
    pair(3);
    pair(5);
    for (size_t i = 0; i < sizeof plan / sizeof *plan; ++i) {
        System s = {.name = plan[i].name, .n = plan[i].rank};
        classification(&s);
        if (plan[i].full) {
            geometry(&s);
            representations(&s);
        }
    }
    token("END");
    want(theorems);
    want(line);
    endline();
    check(pos == length, "trailing data");
}

int main(int argc, char **argv) {
    check(argc == 2, "usage: verify FILE");
    FILE *stream = fopen(argv[1], "rb");
    check(stream != NULL, "cannot open input");
    length = fread(data, 1, sizeof data, stream);
    check(length < sizeof data && feof(stream) && !ferror(stream), "oversize or unreadable");
    check(fclose(stream) == 0, "input close");
    verify();
    sha256(data, length);
    return 0;
}
