/* Independent C11 certificate checker. Compile this translation unit alone. */
#include <stdio.h>
#include <stdlib.h>
#include "field.h"
#include "characteristic.h"
#include "census.h"
#include "vinberg.h"
#include "ideal.h"

enum { LINE_LIMIT = 4096, MAX_ARGS = 192 };
typedef struct { char tag; int count; int64_t a[MAX_ARGS]; } record;

/* No locale, implicit whitespace, plus signs, negative zero or truncation. */
static bool decode(const char *buf, int size, record *out) {
    if (size<4 || buf[size-1]!='\n') return false;
    out->tag=buf[0];
    out->count=0;
    int i=1;
    while (i<size-1) {
        if (buf[i++]!=' ' || out->count==MAX_ARGS) return false;
        bool negative = buf[i]=='-';
        if (negative) ++i;
        int start=i;
        uint64_t magnitude=0, limit=(uint64_t)INT64_MAX+negative;
        while (i<size-1 && buf[i]>='0' && buf[i]<='9') {
            unsigned digit=(unsigned)(buf[i++]-'0');
            if (magnitude>(limit-digit)/10) return false;
            magnitude=10*magnitude+digit;
        }
        if (i==start || (buf[start]=='0' && (negative || i-start>1))) return false;
        int64_t value=negative ? -(int64_t)(magnitude-1)-1 : (int64_t)magnitude;
        out->a[out->count++]=value;
    }
    return out->count>0;
}

/* Restricted product on the invariant span. Off that span a finite pair
   fixes its common orthogonal complement pointwise. Keep denominator 4^k. */
static bool pair_order(int label) {
    arithmetic_fault=false;
    radical four={{4}}, x=scale_rad(gram4(label),-1);
    radical m[2][2] = {
        {subtract_rad(product(x,x),four), scale_rad(x,-2)},
        {scale_rad(x,2), scale_rad(four,-1)}
    };
    radical p[2][2] = {{{{1}},{{0}}},{{{0}},{{1}}}};
    if (!label) {
        radical delta[2][2];
        memcpy(delta,m,sizeof(m));
        for (int i=0;i<2;++i) delta[i][i]=subtract_rad(m[i][i],four);
        if (rad_zero(delta[0][1])) return false;
        for (int i=0;i<2;++i) for (int j=0;j<2;++j)
            if (!rad_zero(subtract_rad(product(delta[i][0],delta[0][j]),
                         scale_rad(product(delta[i][1],delta[1][j]),-1)))) return false;
    } else {
        for (int k=1;k<=label;++k) {
            bool identity=true;
            for (int i=0;i<2;++i) {
                radical a=p[i][0], b=p[i][1];
                for (int j=0;j<2;++j) {
                    p[i][j] = subtract_rad(product(a,m[0][j]),
                                           scale_rad(product(b,m[1][j]),-1));
                    radical expected={{i==j ? 1 << (2*k) : 0}};
                    if (!rad_zero(subtract_rad(p[i][j],expected))) identity=false;
                }
            }
            if (identity != (k==label)) return false;
        }
    }
    return !arithmetic_fault;
}

static bool link_connected(int n, int h[12][12]) {
    unsigned seen=1;
    for (int k=1;k<n;++k)
        for (int i=0;i<n;++i) if (seen & (1u<<i))
            for (int j=0;j<n;++j) if (h[i][j]!=2) seen|=1u<<j;
    return seen==(1u<<n)-1;
}

static bool matrix_record(const record *rec, bool catalog) {
    const int64_t *a=rec->a;
    bool simplex=rec->tag=='S';
    if (a[0]<(simplex ? 3 : 2) || a[0]>11) return false;
    int r=(int)a[0], pos=simplex ? 6 : 4, g[12][12], sig[3];
    if (rec->count!=pos+r*(r-1)/2) return false;
    for (int i=0;i<r;++i) {
        g[i][i]=1;
        for (int j=i+1;j<r;++j) {
            int64_t m=a[pos++];
            if (m<0 || m==1 || m>6) return false;
            g[i][j]=g[j][i]=(int)m;
        }
    }
    if (!inertia(r,g,sig) && (simplex || !characteristic(r,g,sig))) return false;
    for (int k=0;k<3;++k) if (sig[k]!=a[k+1]) return false;
    if (!simplex) return !catalog;
    if (sig[0]!=r-1 || sig[1]!=1 || !link_connected(r,g)) return false;
    int mask=0;
    for (int i=0;i<r;++i) {
        int h[12][12];
        for (int j=0;j<r-1;++j)
            for (int k=0;k<r-1;++k)
                h[j][k]=g[j+(j>=i)][k+(k>=i)];
        if (!inertia(r-1,h,sig) || sig[1] || sig[2]>1) return false;
        if (sig[2]) {
            if (!link_connected(r-1,h)) return false;
            mask |= 1<<i;
        }
        for (int j=0;j<i;++j) if (!pair_order(g[i][j])) return false;
    }
    int kind=mask ? 2 : 1;
    return a[4]==kind && a[5]==mask && (!catalog || consume(r,g,kind));
}

static bool quadratic(const record *rec) {
    if (rec->count!=4) return false;
    const int64_t *p=rec->a;
    int slot = p[0]==2 ? 1 : p[0]==3 ? 2 : p[0]==5 ? 4 : 0;
    if (!slot) return false;
    arithmetic_fault=false;
    radical a={{p[1]}};
    a.c[slot]=p[2];
    (void)times128(p[0],times128(p[2],p[2]));
    int sign=rad_sign(a,8);
    return !arithmetic_fault && p[3]==sign;
}

static bool triangle_record(const record *rec) {
    if (rec->count!=4) return false;
    wide denominator=1, sum=0;
    bool cusp=false;
    for (int i=0;i<3;++i) {
        int64_t x=rec->a[i];
        if (x<0 || x==1 || x>1000000000) return false;
        if (!x) cusp=true;
        else denominator*=x;
    }
    for (int i=0;i<3;++i) if (rec->a[i]) sum+=denominator/rec->a[i];
    return rec->a[3]==(sum>=denominator ? 0 : cusp ? 2 : 1);
}

static bool seen_v[10][2], seen_f;
static int totals[12][3];

static bool verify(const record *rec, bool catalog) {
    const int64_t *a=rec->a;
    switch (rec->tag) {
        case 'G': return !catalog && matrix_record(rec,false);
        case 'S':
            if (!matrix_record(rec,catalog)) return false;
            if (catalog) ++totals[a[0]][a[4]];
            return true;
        case 'T': return !catalog && triangle_record(rec);
        case 'Q': return !catalog && quadratic(rec);
        case 'V':
            if (!check_vinberg(a,rec->count)) return false;
            if (catalog) {
                bool *slot=&seen_v[a[0]][a[1]-a[0]];
                if (*slot) return false;
                *slot=true;
            }
            return true;
        case 'F':
            if (!check_ideal(a,rec->count) || (catalog && seen_f)) return false;
            seen_f=true;
            return true;
        default: return false;
    }
}

int main(int argc, char **argv) {
    bool catalog = argc==1 || (argc==2 && !strcmp(argv[1],"--catalog"));
    if (!catalog && !(argc==2 && !strcmp(argv[1],"--batch"))) return 2;
    if (catalog && !enumerate()) return 2;
    char line[LINE_LIMIT];
    unsigned long number=0;
    bool failed=false;
    for (;;) {
        int ch, n=0;
        bool overflow=false;
        while ((ch=getchar())!=EOF) {
            if (n<LINE_LIMIT) line[n++]=(char)ch;
            else overflow=true;
            if (ch=='\n') break;
        }
        if (!n) break;
        ++number;
        record rec;
        bool ok = !overflow && decode(line,n,&rec) && verify(&rec,catalog);
        if (!catalog) puts(ok ? "1" : "0");
        if (!ok) {
            if (catalog) {
                fprintf(stderr,"invalid record %lu\n",number);
                return 1;
            }
            failed=true;
        }
    }
    if (ferror(stdin) || failed || !number) return 1;
    if (catalog) {
        if (!complete() || !seen_f) return 1;
        for (int n=2;n<=9;++n) if (!seen_v[n][0] || !seen_v[n][1]) return 1;
        for (int r=3;r<=11;++r)
            printf("H%d compact=%d cusped=%d\n",r-1,totals[r][1],totals[r][2]);
        puts("Vinberg closed=8 punctured=8\nfigure-eight complete=1");
        printf("PSD ranks 2..11");
        for (int r=2;r<=11;++r) {
            int spherical=0, affine=0;
            for (int i=0;i<census_size[r];++i) {
                spherical+=census_row[r][i].kind==-1;
                affine+=census_row[r][i].kind==0;
            }
            printf(" %d+%d",spherical,affine);
        }
        putchar('\n');
    }
    return ferror(stdout) ? 2 : 0;
}
