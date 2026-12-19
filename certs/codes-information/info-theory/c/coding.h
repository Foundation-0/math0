#ifndef ITC_CODING_H
#define ITC_CODING_H
#include "bounds.h"

/* A prefix of length k is obtained by dropping the last len-k digits.
   The caller bounds every width by 2^120 before entry. */
static void code_prefix(int base, int count, const int *len, const Q *word) {
    for (int i = 0; i < count; ++i) {
        CHECK(word[i].d == 1 && word[i].n >= 0 && word[i].n < power(z(base),len[i]).n);
        for (int j = 0; j < count; ++j) {
            if (i == j || len[j] < len[i]) continue;
            I scale = power(z(base),len[j] - len[i]).n;
            CHECK(word[j].n / scale != word[i].n);
        }
    }
}

static void code_kraft(const Q *v, int n) {
    CHECK(n >= 5);
    int base = integer(v[0],2,16), count = integer(v[1],1,64);
    int feasible = integer(v[4],0,1);
    CHECK(n == 5 + count * (1 + feasible));
    int len[64], depth = 0, bits = 0;
    for (int t = base - 1; t; t >>= 1) ++bits;
    for (int i = 0; i < count; ++i) {
        len[i] = integer(v[5+i],1,60);
        if (len[i] > depth) depth = len[i];
    }
    CHECK(depth * bits <= 120);
    Q capacity = power(z(base),depth), used = z(0);
    for (int i = 0; i < count; ++i)
        used = add(used,power(z(base),depth - len[i]));
    CHECK(eq(v[2],used) && eq(v[3],capacity));
    CHECK(feasible == (cmp(used,capacity) <= 0));
    if (feasible) code_prefix(base,count,len,v + 5 + count);
}

/* Every count is <= 64. Keep integer prime valuations of
   product_i (scale / count_i)^count_i so no large powers are needed. */
static void code_factor(int x, int exponent, int *val) {
    for (int d = 2; d <= x; ++d) {
        while (x % d == 0) {
            val[d] += exponent;
            x /= d;
        }
    }
}

static void code_gap(const Q *p, int count, int scale, Q cost, Q low, Q high) {
    CHECK(low.n >= 0 && cmp(low,high) <= 0 && cmp(high,z(1)) < 0);
    if (scale) {
        int val[65] = {0};
        code_factor(scale,scale,val);
        for (int i = 0; i < count; ++i) {
            int num = integer(mul(z(scale),p[i]),1,scale);
            code_factor(num,-num,val);
        }
        for (int i = 3; i <= scale; ++i) CHECK(val[i] == 0);
        CHECK(eq(low,high) && eq(sub(cost,low),q(val[2],scale)));
    } else {
        Q lower = z(0), upper = z(0);
        for (int i = 0; i < count; ++i) {
            Q a,b;
            log_bounds(p[i],&a,&b);
            lower = sub(lower,mul(p[i],b));
            upper = sub(upper,mul(p[i],a));
        }
        CHECK(low.n > 0 && eq(low,sub(cost,upper)) && eq(high,sub(cost,lower)));
    }
}

static void code_huffman(const Q *v, int n) {
    CHECK(n >= 5);
    int count = integer(v[0],2,16), scale = integer(v[1],0,64);
    CHECK(n == 5 + 3*count + 2*(count-1));
    const Q *p = v+5, *words = p+2*count, *trace = words+count;
    Q total = z(0), cost = z(0), merges = z(0), weights[31];
    int len[31], labels[31];
    bool active[31] = {false}, dyadic = true;
    for (int i = 0; i < count; ++i) {
        CHECK(p[i].n > 0);
        total = add(total,p[i]);
        weights[i] = p[i];
        active[i] = true;
        len[i] = integer(p[count+i],1,count-1);
        labels[i] = integer(words[i],0,(1 << len[i])-1);
        cost = add(cost,mul(p[i],z(len[i])));
        if (!eq(p[i],q(1,1 << len[i]))) dyadic = false;
    }
    CHECK(eq(total,z(1)) && eq(cost,v[2]));
    code_prefix(2,count,len,words);
    /* Replay successive minimum removals and fold two leaves of the
       current tree into their common parent, preserving leading zeros. */
    for (int parent = count; parent <= 2*count - 2; ++parent) {
        int pair[2];
        for (int step = 0; step < 2; ++step) {
            int child = integer(*trace++,0,parent-1);
            CHECK(active[child]);
            for (int i = 0; i < parent; ++i)
                if (active[i]) CHECK(cmp(weights[child],weights[i]) <= 0);
            active[child] = false;
            pair[step] = child;
        }
        int a = pair[0], b = pair[1];
        CHECK(len[a] > 0 && len[a] == len[b]);
        CHECK(labels[a] % 2 == 0 && labels[b] == labels[a] + 1);
        len[parent] = len[a] - 1;
        labels[parent] = labels[a] / 2;
        active[parent] = true;
        weights[parent] = add(weights[a],weights[b]);
        merges = add(merges,weights[parent]);
    }
    int root = 2 * count - 2;
    CHECK(len[root] == 0 && labels[root] == 0 && eq(weights[root],z(1)));
    CHECK(eq(merges,cost));
    code_gap(p,count,scale,cost,v[3],v[4]);
    CHECK(dyadic == (v[3].n == 0 && v[4].n == 0));
}

static void code_fourfun(const Q *v, int n) {
    CHECK(n >= 3);
    int size = 1 << integer(v[0],1,5);
    CHECK(n == 3 + 4 * size);
    const Q *a = v+3, *b = a+size, *g = b+size, *d = g+size;
    Q sums[4];
    for (int f = 0; f < 4; ++f) {
        sums[f] = z(0);
        for (int s = 0; s < size; ++s) {
            Q x = a[f*size+s];
            CHECK(x.n >= 0);
            sums[f] = add(sums[f],x);
        }
    }
    for (int s = 0; s < size; ++s)
        for (int t = 0; t < size; ++t)
            CHECK(cmp(mul(a[s],b[t]),mul(g[s|t],d[s&t])) <= 0);
    CHECK(eq(v[1],mul(sums[0],sums[1])) && eq(v[2],mul(sums[2],sums[3])));
    CHECK(cmp(v[1],v[2]) <= 0);
}

static bool coding(const char *kind, const char *name, const Q *v, int n) {
    (void)name;
    if (strcmp(kind,"kraft") == 0) code_kraft(v,n);
    else if (strcmp(kind,"huffman") == 0) code_huffman(v,n);
    else if (strcmp(kind,"fourfun") == 0) code_fourfun(v,n);
    else return false;
    return true;
}
#endif
