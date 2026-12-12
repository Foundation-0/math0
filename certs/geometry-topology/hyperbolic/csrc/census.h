/* Exhaustive connected diagrams. Labels 2 and 0 denote orthogonality and
   parallelism. The catalog has no tabulated examples or target counts. */
#ifndef HC_CENSUS_H
#define HC_CENSUS_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

enum { CENSUS_MAX_RANK = 11, CENSUS_CAPACITY = 128 };
typedef struct {
    int g[12][12];
    uint32_t color[12];
    int kind;   /* -1 spherical, 0 affine, 1 compact, 2 cusped */
    bool used;
} census_entry;

static census_entry census_row[CENSUS_MAX_RANK+1][CENSUS_CAPACITY];
static int census_size[CENSUS_MAX_RANK+1];

/* Each four-bit counter records the multiplicity of one incident label.
   These colors prune the search. Only a bijection of all labels can match. */
static uint32_t census_color(int n, int g[12][12], int v) {
    uint32_t c = 0;
    for (int i=0; i<n; ++i) if (i != v) {
        int m = g[v][i];
        if (m < 0 || m > 6 || m == 1) return 0;
        c += UINT32_C(1) << (4*m);
    }
    return c;
}

static bool census_isomorphic(const census_entry *a, int n, int g[12][12],
                              const uint32_t color[12], int to[12],
                              int i, unsigned seen) {
    if (i == n) return true;
    for (int v=0; v<n; ++v) {
        if ((seen & (1u<<v)) || color[v] != a->color[i]) continue;
        int j=0;
        while (j<i && a->g[i][j] == g[v][to[j]]) ++j;
        if (j != i) continue;
        to[i]=v;
        if (census_isomorphic(a,n,g,color,to,i+1,seen | (1u<<v))) return true;
    }
    return false;
}

static census_entry *census_find(int n, int g[12][12]) {
    uint32_t color[12];
    int to[12];
    for (int i=0; i<n; ++i) color[i]=census_color(n,g,i);
    for (int i=0; i<census_size[n]; ++i) {
        census_entry *a = &census_row[n][i];
        if (census_isomorphic(a,n,g,color,to,0,0)) return a;
    }
    return NULL;
}

/* Each deletion splits into orthogonal connected blocks. The exact inertia
   of every eligible block was computed at an earlier rank. A singular block
   must span the deletion: otherwise adjoining just one neighbor already
   makes a proper submatrix indefinite (positive kernel vector). */
static bool census_links(int n, int g[12][12], bool *ideal) {
    *ideal=false;
    for (int removed=0; removed<n; ++removed) {
        unsigned pending=((1u<<n)-1) & ~(1u<<removed);
        while (pending) {
            int ids[12], count=1, first=0;
            while (!(pending & (1u<<first))) ++first;
            ids[0]=first;
            pending &= ~(1u<<first);
            for (int i=0; i<count; ++i) {
                for (int v=0; v<n; ++v) {
                    if ((pending & (1u<<v)) && g[ids[i]][v] != 2) {
                        ids[count++]=v;
                        pending &= ~(1u<<v);
                    }
                }
            }
            if (count == 1) continue;
            int h[12][12];
            for (int i=0; i<count; ++i) for (int j=0; j<count; ++j)
                h[i][j]=g[ids[i]][ids[j]];
            const census_entry *block = census_find(count,h);
            if (!block || block->kind > 0) return false;
            if (block->kind == 0) {
                if (count != n-1) return false;
                *ideal=true;
            }
        }
    }
    return true;
}

static bool census_add(int n, int g[12][12]) {
    bool ideal;
    if (!census_links(n,g,&ideal) || census_find(n,g)) return true;
    int sig[3], kind;
    if (!inertia(n,g,sig)) return false;
    if (sig[0]==n && !sig[1] && !sig[2]) kind=-1;
    else if (sig[0]==n-1 && !sig[1] && sig[2]==1) kind=0;
    else if (sig[0]==n-1 && sig[1]==1 && !sig[2]) kind=ideal ? 2 : 1;
    else return false;
    if (ideal && kind<=0) return false;
    if (census_size[n] >= CENSUS_CAPACITY) return false;
    census_entry *a = &census_row[n][census_size[n]++];
    a->kind=kind;
    a->used=false;
    for (int i=0; i<n; ++i) {
        a->color[i]=census_color(n,g,i);
        for (int j=0; j<n; ++j) a->g[i][j]=g[i][j];
    }
    return true;
}

static bool census_extend(int n, int g[12][12], int first, int budget) {
    const int labels[] = {3,4,5,6,0};
    for (int i=first; i<n-1; ++i) {
        for (size_t j=0; j<sizeof(labels)/sizeof(labels[0]); ++j) {
            g[i][n-1]=g[n-1][i]=labels[j];
            if (!census_add(n,g)) return false;
            if (budget>1 && !census_extend(n,g,i+1,budget-1)) return false;
        }
        g[i][n-1]=g[n-1][i]=2;
    }
    return true;
}

/* Delete the first vertex of a longest path. All its neighbors lie on
   that path, hence the remainder stays connected. For n>=5 no cycle of
   length <=n-2 is possible: the all-ones vector gives a nonpositive
   quadratic form, contradicting strict positivity on that many vertices.
   Three neighbors at positions 1<i<j would force i>=n-2, j=n-1, hence
   a forbidden triangle. Thus two new edges suffice from rank five on. */
static bool enumerate(void) {
    int g[12][12] = {{1}};
    for (int n=1; n<=CENSUS_MAX_RANK; ++n) census_size[n]=0;
    if (!census_add(1,g)) return false;
    for (int n=2; n<=CENSUS_MAX_RANK; ++n) {
        for (int i=0; i<n-1; ++i) g[i][n-1]=g[n-1][i]=2;
        g[n-1][n-1]=1;
        for (int k=0; k<census_size[n-1]; ++k) {
            const census_entry *a = &census_row[n-1][k];
            if (a->kind>0) continue;
            for (int i=0; i<n-1; ++i) for (int j=0; j<n-1; ++j)
                g[i][j]=a->g[i][j];
            if (!census_extend(n,g,0,n<5 ? n-1 : 2)) return false;
        }
    }
    return true;
}

static bool consume(int n, int g[12][12], int kind) {
    if (n<3 || n>CENSUS_MAX_RANK || (kind!=1 && kind!=2)) return false;
    census_entry *a = census_find(n,g);
    if (!a || a->kind!=kind || a->used) return false;
    a->used=true;
    return true;
}

static bool complete(void) {
    for (int n=3; n<=CENSUS_MAX_RANK; ++n)
        for (int i=0; i<census_size[n]; ++i) {
            const census_entry *a = &census_row[n][i];
            if (a->kind>0 && !a->used) return false;
        }
    return true;
}
#endif
