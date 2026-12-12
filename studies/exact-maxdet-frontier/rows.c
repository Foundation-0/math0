/* Check inverse identities and all normalized sign rows by Gray code. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { CAP = 23 };
static void need(int ok) {
    if (!ok) {
        fputs("invalid row proof\n",stderr);
        exit(EXIT_FAILURE);
    }
}

/* Read canonical signed base-10 integers with an exact separator. */
static int number(int c, int end) {
    int negative = c == '-';
    if (negative) c = getchar();
    need('0' <= c && c <= '9');
    int x = c - '0';
    c = getchar();
    if (x == 0) need(!negative && c == end);
    while ('0' <= c && c <= '9') {
        need(x < 100000000);
        x = 10*x + c-'0';
        c = getchar();
    }
    need(c == end);
    return negative ? -x : x;
}

static void check(int n) {
    int g[CAP][CAP], e[CAP][CAP], u[CAP], w[CAP], x[CAP];
    int64_t y[CAP] = {0}, q = 0;
    int d = number(getchar(),' ');
    need((n == 19 || n == 23) && d > 0);
    for (int i=0; i<n; ++i)
        for (int j=0; j<n; ++j) {
            int z = number(getchar(),' ');
            need(i == j ? z == n : (z == 3 || z == -1));
            g[i][j] = z;
        }
    for (int i=0; i<n; ++i)
        for (int j=0; j<n; ++j)
            e[i][j] = number(getchar(),' ');
    for (int i=0; i<n; ++i) {
        u[i] = number(getchar(),' ');
        need(abs(u[i]) <= 1);
    }
    for (int i=0; i<n; ++i) {
        w[i] = number(getchar(), i+1==n ? '\n' : ' ');
        need(abs(w[i]) <= 1);
    }
    int target = 0;
    for (int i=0; i<n; ++i) {
        x[i] = 1;
        for (int j=0; j<n; ++j) {
            need(g[i][j] == g[j][i] && e[i][j] == e[j][i]);
            int64_t a = (int64_t)d*g[i][j];
            for (int k=0; k<n; ++k)
                a += (int64_t)g[i][k]*e[k][j];
            need(a == (int64_t)(i==j)*d*(n-3));
            target += u[i]*g[i][j]*w[j];
            y[i] += e[i][j];
        }
        q += y[i];
    }
    /* q=x'Ex and y=Ex. Global sign does not change any tested pair.
       The input bound |E_ij|<10^9 gives |q|<529*10^9. */
    int lo = 1, hi = -1;
    for (unsigned t=0; t<(1u<<(n-1)); ++t) {
        if (t) {
            int j = __builtin_ctz(t);
            x[j] = -x[j];
            q += 4*(x[j]*y[j]+e[j][j]);
            for (int i=0; i<n; ++i) y[i] += 2*x[j]*e[j][i];
        }
        if (q != -3*(int64_t)d) continue;
        int a = 0, b = 0;
        for (int i=0; i<n; ++i) {
            a += x[i]*u[i];
            b += x[i]*w[i];
        }
        int value = n*a*b;
        if (lo > hi) lo = hi = value;
        if (lo > value) lo = value;
        if (hi < value) hi = value;
    }
    need(lo > target || hi < target);
    printf("%d %d %d %d %d\n", n,d,lo,hi,target);
}

int main(void) {
    int c, any = 0;
    while ((c = getchar()) != EOF) {
        check(number(c,' '));
        any = 1;
    }
    need(any && !ferror(stdin));
    return 0;
}
