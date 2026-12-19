/* Positive rescalings of Schur complements in Z[sqrt(2),sqrt(3),sqrt(5)].
   Mask multiplication uses sqrt(a)*sqrt(b) = gcd(a,b)*sqrt(a xor b)
   where xor acts on the prime masks. No rational divisions by field elements. */
#ifndef HC_FIELD_H
#define HC_FIELD_H
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

typedef __int128 wide;
typedef struct { wide c[8]; } radical;
static const int radicands[8] = {1,2,3,6,5,10,15,30};
static bool arithmetic_fault;

static wide plus128(wide a, wide b) {
    wide t;
    if (!__builtin_add_overflow(a,b,&t)) return t;
    arithmetic_fault = true;
    return 0;
}

static wide times128(wide a, wide b) {
    wide t;
    if (!__builtin_mul_overflow(a,b,&t)) return t;
    arithmetic_fault = true;
    return 0;
}

static radical scale_rad(radical a, wide k) {
    for (int i=0;i<8;++i) a.c[i] = times128(a.c[i], k);
    return a;
}

static radical subtract_rad(radical a, radical b) {
    for (int i=0;i<8;++i) a.c[i] = plus128(a.c[i],times128(-1,b.c[i]));
    return a;
}

static __attribute__((noinline)) radical product(radical a, radical b) {
    radical c = {{0}};
    for (int i=0;i<8;++i) if (a.c[i])
        for (int j=0;j<8;++j) if (b.c[j]) {
            wide t = times128(a.c[i],b.c[j]);
            c.c[i^j] = plus128(c.c[i^j], times128(t, radicands[i&j]));
        }
    return c;
}

static bool rad_zero(radical a) {
    for (int i=0;i<8;++i) if (a.c[i]) return false;
    return true;
}

/* The order is the embedding with all three radicals positive. */
static __attribute__((noinline)) int rad_sign(radical a, int len) {
    if (len == 1) return (a.c[0]>0) - (a.c[0]<0);
    int m = len/2;
    radical b = {{0}};
    for (int i=0;i<m;++i) {
        b.c[i] = a.c[m+i];
        a.c[m+i] = 0;
    }
    int x = rad_sign(a,m), y = rad_sign(b,m);
    if (!x || !y || x==y) return x ? x : y;
    radical delta = subtract_rad(product(a,a),scale_rad(product(b,b),radicands[m]));
    return x * rad_sign(delta,m);
}

/* 4G, including diagonal label 1. */
static radical gram4(int label) {
    radical a = {{0}};
    switch (label) {
        case 1: a.c[0]=4; break;
        case 2: break;
        case 3: a.c[0]=-2; break;
        case 4: a.c[1]=-2; break;
        case 5: a.c[0]=-1; a.c[4]=-1; break;
        case 6: a.c[2]=-2; break;
        case 0: a.c[0]=-4; break;
        default: arithmetic_fault = true;
    }
    return a;
}

static wide content_gcd(wide a, wide b) {
    if (b<0) b = times128(-1,b);
    while (b) {
        wide t = a%b;
        a = b;
        b = t;
    }
    return a;
}

static void pivot_swap(radical a[12][12], int n, int p) {
    for (int j=0;j<n;++j) {
        radical t = a[p][j];
        a[p][j] = a[n-1][j];
        a[n-1][j] = t;
    }
    for (int i=0;i<n;++i) {
        radical t = a[i][p];
        a[i][p] = a[i][n-1];
        a[i][n-1] = t;
    }
}

/* Symmetric block LDL^T, eliminating from the end. A wholly isotropic
   diagonal uses the block [0 b; b 0] with one sign of each kind. */
static bool inertia(int n, int g[12][12], int sig[3]) {
    radical a[12][12];
    if (n<1 || n>12) return false;
    arithmetic_fault = false;
    sig[0]=sig[1]=sig[2]=0;
    for (int i=0;i<n;++i)
        for (int j=0;j<n;++j) {
            if (i!=j && (g[i][j]==1 || g[i][j]!=g[j][i])) return false;
            a[i][j] = gram4(i==j ? 1 : g[i][j]);
        }
    while (n>0 && !arithmetic_fault) {
        int p = n-1;
        while (p>=0 && rad_zero(a[p][p])) --p;
        bool block = p<0;
        if (block) {
            int q=-1;
            for (int i=1;i<n && p<0;++i)
                for (int j=0;j<i;++j)
                    if (!rad_zero(a[i][j])) { p=i; q=j; break; }
            if (p<0) { sig[2]+=n; break; }
            pivot_swap(a,n,p);
            pivot_swap(a,n-1,q);
            /* The second swap must also permute the column at n-1. */
            radical t=a[n-1][q];
            a[n-1][q]=a[q][n-1]=a[n-1][n-2];
            a[n-1][n-2]=a[n-2][n-1]=t;
        } else {
            pivot_swap(a,n,p);
        }
        int u=n-1, v=block ? n-2 : n-1;
        radical b = a[u][v];
        int sign = rad_sign(b,8);
        if (!sign || arithmetic_fault) return false;
        ++sig[sign<0];
        if (block) ++sig[sign>0];
        n=v;
        wide gcd=0;
        for (int i=0;i<n;++i) for (int j=0;j<=i;++j) {
            radical t = subtract_rad(product(b,a[i][j]), product(a[i][u],a[v][j]));
            if (block) t = subtract_rad(t,product(a[i][v],a[u][j]));
            if (sign<0) t = scale_rad(t,-1);
            for (int k=0;k<8;++k) gcd = content_gcd(gcd,t.c[k]);
            a[i][j]=a[j][i]=t;
        }
        if (gcd>1)
            for (int i=0;i<n;++i) for (int j=0;j<n;++j)
                for (int k=0;k<8;++k) a[i][j].c[k]/=gcd;
    }
    return !arithmetic_fault;
}
#endif
