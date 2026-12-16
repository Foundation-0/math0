#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

__extension__ typedef unsigned __int128 U128;
typedef uint64_t U64;
typedef struct { U64 lo, mid, hi; } Wide;
typedef struct { int x, y, z; } Point;

static const int orders[] = {2, 3, 4, 5, 7, 17};
enum { MAX_V = 307, LARGE_Q = 134217729 };

static void check(int ok, const char *message) {
    if (!ok) {
        fprintf(stderr, "%s\n", message);
        exit(EXIT_FAILURE);
    }
}

/* Schoolbook product of two values below 2^83. */
static Wide multiply(U128 a, U128 b) {
    check(!(a >> 83) && !(b >> 83), "operand too large");
    U128 x = (U64)a, y = (U64)b, s = a >> 64, t = b >> 64;
    U128 low = x*y;
    U128 middle = x*t + y*s + (low >> 64);
    U128 high = s*t + (middle >> 64);
    return (Wide){(U64)low, (U64)middle, (U64)high};
}

static Wide add_cube(Wide a, U128 cube) {
    U128 low = (U128)a.lo + (U64)cube;
    U128 middle = (U128)a.mid + (cube >> 64) + (low >> 64);
    check(a.hi != UINT64_MAX, "addition overflow");
    return (Wide){(U64)low, (U64)middle, a.hi + (U64)(middle >> 64)};
}

static void decimal(Wide w) {
    char buf[60];
    size_t n = 0;
    do {
        U128 b = (U128)(w.hi % 10) << 64 | w.mid;
        U128 c = (b % 10) << 64 | w.lo;
        buf[n++] = (char)('0' + c % 10);
        w = (Wide){(U64)(c/10), (U64)(b/10), w.hi/10};
    } while (w.hi || w.mid || w.lo);
    while (n) putchar(buf[--n]);
}

static void number(U128 x) {
    decimal((Wide){(U64)x, (U64)(x >> 64), 0});
}

static U64 geometric(int q, int n) {
    U64 a = 0;
    for (int j = 0; j < n; ++j) a = a*(U64)q + 1;
    return a;
}

static void spectral(int q, int n) {
    check(q >= 1 && q <= 17 && n >= 3 && n <= 6, "spectral bounds");
    U64 v = geometric(q, n), k = geometric(q, n-1), l = geometric(q, n-2);
    U64 d = k-l, s = k*k;
    check(s > d && s-d == l*v && v*k == s+(v-1)*d, "design");
    U128 moment = (U128)v*(s+(v-1)*l*l);
    check(moment == (U128)s*s + (U128)(v-1)*d*d, "moment");
    U64 x = d, y = s;
    while (y) {
        U64 r = x % y;
        x = y;
        y = r;
    }
    printf("[%d,%d,%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
           ",%" PRIu64 ",%" PRIu64 ",", q, n, v, k, l, d, s-d, v*k);
    number(moment);
    printf(",%" PRIu64 ",%" PRIu64 "]", d/x, s/x);
}

static int gf4(int a, int b) {
    int c = (a & 1 ? b : 0) ^ (a & 2 ? b << 1 : 0);
    return c & 4 ? c ^ 7 : c;
}

static Point point(int i, int q) {
    if (i < q*q) return (Point){1, i/q, i%q};
    if (i < q*q+q) return (Point){0, 1, i-q*q};
    return (Point){0, 0, 1};
}

static unsigned char incidence[MAX_V][MAX_V];

static void construct(int q) {
    int v = q*q+q+1;
    check(v <= MAX_V, "matrix capacity");
    for (int i = 0; i < v; ++i) {
        Point a = point(i, q);
        int degree = 0;
        for (int j = 0; j < v; ++j) {
            Point b = point(j, q);
            int dot = q == 4 ? gf4(a.x,b.x) ^ gf4(a.y,b.y) ^ gf4(a.z,b.z)
                             : (a.x*b.x + a.y*b.y + a.z*b.z) % q;
            incidence[i][j] = dot == 0;
            degree += incidence[i][j];
        }
        check(degree == q+1, "degree");
    }
}

static U64 gram(int q) {
    int v = q*q+q+1;
    U64 digest = 0;
    for (int i = 0; i < v; ++i) {
        for (int j = i; j < v; ++j) {
            int dot = 0;
            for (int r = 0; r < v; ++r)
                dot += incidence[r][i]*incidence[r][j];
            check(dot == 1 + (i == j)*q, "Gram entry");
            digest += (U64)(i+1)*(j+1)*dot;
        }
    }
    return digest;
}

static void plane(int q) {
    int v = q*q+q+1, k = q+1;
    construct(q);
    gram(q);
    U64 checksum = 0;
    for (int i = 0; i < v; ++i)
        for (int j = 0; j < v; ++j)
            checksum += (U64)(i+1)*(j+1)*incidence[i][j];
    printf("[%d,%d,%d,%d,%" PRIu64, q, v, k, k*v, checksum);
    for (int t = 0; t < 4; ++t) {
        int a = 0, b = 0, edges = 0;
        for (int i = 0; i < v; ++i) {
            b += (2*i+t)%7 <= t;
            if ((i+t)%5 > t) continue;
            ++a;
            for (int j = 0; j < v; ++j)
                if ((2*j+t)%7 <= t) edges += incidence[i][j];
        }
        int64_t diff = v*edges-k*a*b;
        U64 lhs = (U64)(diff*diff), rhs = (U64)q*a*(v-a)*b*(v-b);
        check(lhs <= rhs, "mixing");
        printf(",%d,%d,%d,%" PRIu64 ",%" PRIu64, a, b, edges, lhs, rhs);
    }
    putchar(']');
}

/* These determinants have entries bounded by 400 on the fixed inputs. */
static int det(Point a, Point b, Point c) {
    return a.x*b.y*c.z + b.x*c.y*a.z + c.x*a.y*b.z
         - a.z*b.y*c.x - b.z*c.y*a.x - c.z*a.y*b.x;
}

static void matroid(int p) {
    Point a[] = {{1,0,0},{0,1,0},{0,0,1},{1,1,0},{1,0,1},{0,1,1},{1,1,1}};
    int lines = 0;
    printf("[%d", p);
    for (int i = 0; i < 7; ++i)
        for (int j = i+1; j < 7; ++j)
            for (int k = j+1; k < 7; ++k) {
                int d = det(a[i],a[j],a[k]);
                if (i == 3 && j == 4 && k == 5) check(d == -2, "exceptional minor");
                else check(abs(d) <= 1, "ordinary minor");
                lines += d%p == 0;
                printf(",%d", (d%p + p)%p);
            }
    check(lines == 6 + (p == 2), "dependent triples");
    putchar(']');
}

/* Lines from (a,0) to (v,1) and from (u,1) to (b,0). */
static Point intersect(int a, int v, int u, int b) {
    Point p = {a*u-b*v, a-b, a+u-b-v};
    Point A = {a,0,1}, V = {v,1,1}, U = {u,1,1}, B = {b,0,1};
    check(!det(A,V,p) && !det(U,B,p) && det(A,V,B) && det(A,U,B), "join");
    return p;
}

static void pappus(int t) {
    int a = t, b = t+2, c = t+5, u = 0, v = 3, w = t+9;
    Point p = intersect(a,v,u,b), q = intersect(a,w,u,c), r = intersect(b,w,v,c);
    int d = det(p,q,r);
    check(!d, "Pappus");
    printf("[%d,%d,%d,%d,%d,%d,%d,%d,%d,%d,%d]",
           t,p.x,p.y,p.z,q.x,q.y,q.z,r.x,r.y,r.z,d);
}

static U64 round_integer(U64 x) {
    U64 step = 1;
    while (x/step >= (UINT64_C(1) << 53)) step *= 2;
    U64 retained = x/step, twice = 2*(x%step);
    return (retained + (twice > step || (twice == step && (retained & 1))))*step;
}

static Wide rounded_poly(Wide x) {
    if (!x.hi && !x.mid) return (Wide){round_integer(x.lo),0,0};
    /* A 163-bit input discards 110 bits. */
    check((x.hi >> 34) == 1, "unexpected precision");
    U64 half = UINT64_C(1) << 45;
    U64 rem = x.mid & (2*half-1);
    U64 sig = (x.hi << 18) | (x.mid >> 46);
    sig += rem > half || (rem == half && (x.lo || (sig & 1)));
    return (Wide){0, sig << 46, sig >> 18};
}

static void rounding(U64 q) {
    check(q <= LARGE_Q, "order bound");
    U64 gap = (q+1)*(q+1)-q;
    U64 lhs = round_integer(round_integer((q+1)*(q+1))-q);
    U64 rhs = round_integer(round_integer(round_integer(q*q)+q)+1);
    U128 cube = (U128)q*q*q;
    Wide poly = multiply(cube, cube+1);
    Wide sum = add_cube(multiply(cube,cube), cube);
    Wide rounded = rounded_poly(poly);
    check(gap == q*q+q+1 && sum.lo == poly.lo && sum.mid == poly.mid &&
          sum.hi == poly.hi, "integer residual");
    check(lhs == round_integer(gap) && (q <= 17 ? lhs == rhs && rounded.lo == poly.lo
          : lhs == rhs+4 && (poly.lo & 3) == 2 && !rounded.lo), "rounding");
    printf("[%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64 ",%" PRIu64
           ",%" PRIu64 ",", q,gap,lhs,rhs,lhs-rhs,lhs-round_integer(gap));
    decimal(poly);
    putchar(',');
    decimal(rounded);
    putchar(']');
}

static void emit(void) {
    printf("{\n\"spectral\":[");
    for (int i = -1; i < 6; ++i)
        for (int n = 3; n <= 6; ++n) {
            if (i != -1 || n != 3) putchar(',');
            spectral(i == -1 ? 1 : orders[i], n);
        }
    printf("],\n\"incidence\":[");
    for (int i = 0; i < 6; ++i) {
        if (i) putchar(',');
        plane(orders[i]);
    }
    printf("],\n\"fano\":[");
    matroid(2);
    printf("],\n\"non_fano\":[");
    for (int i = 1; i < 6; ++i) {
        if (i == 2) continue;
        if (i != 1) putchar(',');
        matroid(orders[i]);
    }
    printf("],\n\"pappus\":[");
    for (int i = 1; i <= 12; ++i) {
        if (i > 1) putchar(',');
        pappus(i);
    }
    printf("],\n\"rounding\":[");
    for (int i = 0; i < 6; ++i) {
        rounding(orders[i]);
        putchar(',');
    }
    rounding(LARGE_Q);
    puts("]\n}");
}

static void bench(void) {
    struct timespec start, stop;
    U64 (*volatile run)(int) = gram;
    volatile U64 sink = 0;
    enum { TRIALS = 40 };
    construct(17);
    check(timespec_get(&start, TIME_UTC) == TIME_UTC, "start clock");
    for (int i = 0; i < TRIALS; ++i) sink += run(17);
    check(timespec_get(&stop, TIME_UTC) == TIME_UTC, "stop clock");
    int64_t ns = (stop.tv_sec-start.tv_sec)*INT64_C(1000000000)
                 + stop.tv_nsec-start.tv_nsec;
    check(ns > 0 && sink == TRIALS*gram(17), "timing control");
    printf("%" PRIu64 " complete order-17 Gram checks/s, digest %" PRIu64 "\n",
           UINT64_C(1000000000)*TRIALS/(U64)ns, sink);
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "--bench")) bench();
    else if (argc == 1) emit();
    else return EXIT_FAILURE;
    return fflush(stdout) || ferror(stdout) ? EXIT_FAILURE : EXIT_SUCCESS;
}
