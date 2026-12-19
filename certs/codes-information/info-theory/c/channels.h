#ifndef ITC_CHANNELS_H
#define ITC_CHANNELS_H
#include "bounds.h"

static void ch_probability(const Q *a, int n, bool positive) {
    Q sum = z(0);
    for (int i=0; i<n; ++i) {
        CHECK(positive ? a[i].n > 0 : a[i].n >= 0);
        sum = add(sum,a[i]);
    }
    CHECK(eq(sum,z(1)));
}

static Q ch_divergence_power(const Q *row, const Q *base, int n, int b) {
    Q r = z(1);
    for (int i=0; i<n; i++) {
        int count = integer(mul(row[i],z(b)),0,b);
        if (count) r = mul(r,power(divq(row[i],base[i]),count));
    }
    return r;
}

static void ch_dmc(const Q *v, int n) {
    CHECK(n >= 3);
    int mode = integer(v[0],0,3), m = integer(v[1],2,3), b = integer(v[2],1,32);
    CHECK(n == 9+3*m);
    const Q *p=v+3, *a=p+2, *c=a+m, *out=c+m, *powers=out+m;
    ch_probability(p,2,true);
    ch_probability(a,m,false);
    ch_probability(c,m,false);
    if (mode <= 1) {
        CHECK(m == mode+2);
        if (mode == 1) CHECK(a[2].n == 0);
        for (int j=0; j<m; ++j) CHECK(eq(a[j],c[m-1-j]));
    } else {
        CHECK(m == 2 && eq(a[0],z(1)) && c[0].n && c[1].n);
    }
    ch_probability(out,m,true);
    for (int j=0; j<m; ++j) {
        CHECK(eq(out[j], add(mul(p[0],a[j]),mul(p[1],c[j]))));
    }
    Q lower=z(0), upper=z(0);
    for (int i=0; i<2; ++i) {
        Q r = ch_divergence_power(i ? c : a,out,m,b);
        CHECK(eq(powers[i],r));
        Q l,h;
        log_bounds(r,&l,&h);
        lower = add(lower,mul(p[i],l));
        if (cmp(h,upper)>0) upper=h;
    }
    if (mode != 3) CHECK(eq(powers[0],powers[1]));
    lower=divq(lower,z(b));
    upper=divq(upper,z(b));
    CHECK(eq(lower,powers[2]) && eq(upper,powers[3]));
    CHECK(cmp(upper,lower)>=0 && cmp(sub(upper,lower),q(1,1000000000))<0);
}

static void ch_fano(const Q *v, int n) {
    CHECK(n >= 1);
    int m=integer(v[0],2,5);
    CHECK(n == 1+m*m+m+5);
    const Q *counts=v+1, *decoder=counts+m*m, *proof=decoder+m;
    int total=0, hits=0;
    Q cond=z(1);
    for (int j=0; j<m; ++j) {
        int d=integer(decoder[j],0,m-1);
        int best=integer(counts[d*m+j],1,32), s=0;
        for (int i=0; i<m; ++i) s+=integer(counts[i*m+j],0,best);
        total+=s;
        hits+=best;
        CHECK(total<=32);
        for (int i=0; i<m; ++i) {
            int k=(int)counts[i*m+j].n;
            if (k) cond=mul(cond,power(q(s,k),k));
        }
    }
    int e=total-hits;
    CHECK(e>0 && eq(proof[0],q(e,total)));
    Q bound=mul(power(q(total,hits),hits),power(q(total*(m-1),e),e));
    CHECK(eq(proof[1],cond) && eq(proof[2],bound));
    CHECK(cmp(cond,bound)<=0);
    Q lo,hi,tmp;
    log_bounds(cond,&lo,&tmp);
    log_bounds(bound,&tmp,&hi);
    CHECK(eq(proof[3],divq(lo,z(total))) && eq(proof[4],divq(hi,z(total))));
}

static Q ch_abs(Q a) { return a.n < 0 ? neg(a) : a; }

static void ch_pinsker(const Q *v, int n) {
    CHECK(n >= 2);
    int m=integer(v[0],2,8), b=integer(v[1],1,64);
    CHECK(n == 2*m+8);
    const Q *p=v+2, *ref=p+m, *proof=ref+m;
    ch_probability(p,m,false);
    ch_probability(ref,m,true);
    Q r=ch_divergence_power(p,ref,m,b);
    Q l1=z(0),lo,hi;
    for (int i=0; i<m; ++i) l1=add(l1,ch_abs(sub(p[i],ref[i])));
    CHECK(eq(r,proof[0]) && eq(l1,proof[1]));
    log_bounds(r,&lo,&hi);
    CHECK(eq(proof[2],divq(lo,z(b))) && eq(proof[3],divq(hi,z(b))));
    I a,h;
    ln_fixed(z(2),&a,&h);
    CHECK(eq(q(a,(I)1<<48),proof[4]) && eq(q(h,(I)1<<48),proof[5]));
    CHECK(cmp(mul(proof[2],proof[4]),mul(q(1,2),mul(l1,l1)))>=0);
}

/* u contains positive square roots of the likelihood ratios. */
static void ch_metrics(const Q *p, const Q *ref, const Q *u, int n) {
    ch_probability(p,n,true);
    ch_probability(ref,n,true);
    Q l1=z(0), chi=z(0), affinity=z(0);
    for (int i=0; i<n; ++i) {
        CHECK(u[i].n > 0 && eq(mul(u[i],u[i]),divq(p[i],ref[i])));
        Q diff=sub(p[i],ref[i]);
        l1=add(l1,ch_abs(diff));
        chi=add(chi,divq(mul(diff,diff),ref[i]));
        affinity=add(affinity,mul(u[i],ref[i]));
    }
    CHECK(eq(u[n],divq(l1,z(2))) && eq(u[n+1],chi) && eq(u[n+2],sub(z(1),affinity)));
}

static void ch_dpi(const Q *v, int n) {
    CHECK(n >= 3);
    int x=integer(v[0],1,8), y=integer(v[1],1,8), r=integer(v[2],1,8);
    CHECK(n == 3+2*x+x*y+y*r+x+3+3*(y+r)+12);
    const Q *p=v+3, *ref=p+x, *w=ref+x, *u=w+x*y+y*r;
    ch_metrics(p,ref,u,x);
    for (int stage=0; stage<2; ++stage) {
        const Q *next=u+x+3+(stage ? 3 : 0), *base=next+y, *root=base+y;
        ch_metrics(next,base,root,y);
        for (int i=0; i<x; ++i) ch_probability(w+i*y,y,false);
        Q loss[3]={z(0),z(0),z(0)};
        for (int j=0; j<y; ++j) {
            Q s=z(0), t=z(0), pos=z(0), negs=z(0);
            for (int i=0; i<x; ++i) {
                Q moved=mul(w[i*y+j],p[i]), prior=mul(w[i*y+j],ref[i]);
                s=add(s,moved);
                t=add(t,prior);
                Q d=sub(moved,prior);
                if (d.n>0) pos=add(pos,d);
                else negs=sub(negs,d);
                Q rate=sub(divq(p[i],ref[i]),divq(next[j],base[j]));
                Q gap=sub(u[i],root[j]);
                loss[1]=add(loss[1],mul(prior,mul(rate,rate)));
                loss[2]=add(loss[2],divq(mul(prior,mul(gap,gap)),mul(z(2),root[j])));
            }
            CHECK(eq(s,next[j]) && eq(t,base[j]));
            loss[0]=add(loss[0],cmp(pos,negs)<0 ? pos : negs);
        }
        for (int d=0; d<3; ++d) {
            CHECK(loss[d].n>=0 && eq(loss[d],root[y+3+d]));
            CHECK(eq(u[x+d],add(root[y+d],loss[d])));
        }
        p=next; ref=base; u=root;
        w+=x*y; x=y; y=r;
    }
}

static bool channels(const char *kind, const Q *v, int n) {
    if (!strcmp(kind,"dmc")) ch_dmc(v,n);
    else if (!strcmp(kind,"fano")) ch_fano(v,n);
    else if (!strcmp(kind,"pinsker")) ch_pinsker(v,n);
    else if (!strcmp(kind,"dpi")) ch_dpi(v,n);
    else return false;
    return true;
}
#endif
