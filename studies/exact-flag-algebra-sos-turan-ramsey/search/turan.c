/*
 * Deterministic C11 search for ordinary ex(n,H), 6 <= n <= 65.
 * Compile with gcc -std=c11 -O3 -march=native search/turan.c -o /tmp/turan
 * Input per line: H n steps seed followed by n binary rows. Output: one
 * line per best graph, including the exact forbidden count. No IO of JSON.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct { uint64_t lo,hi; } Set;
typedef struct { Set a[65]; int m; } Graph;
enum { C4, C6, K23, K33 };
static const char *names[]={"C4","C6","K23","K33"};
static int n,kind;
static uint64_t seed;
static uint64_t rnd(uint64_t bound) {
    seed^=seed<<13; seed^=seed>>7; seed^=seed<<17;
    return seed%bound;
}

static inline Set bit(int i) { return (Set){i==64?0:UINT64_C(1)<<(i&63),i==64}; }
static inline Set both(Set x,Set y) {return (Set){x.lo&y.lo,x.hi&y.hi};}
static inline Set diff(Set x,Set y) {return (Set){x.lo&~y.lo,x.hi&~y.hi};}
static inline Set either(Set x,Set y) {return (Set){x.lo|y.lo,x.hi|y.hi};}
static inline int size(Set x) {return __builtin_popcountll(x.lo)+(int)x.hi;}
static inline int any(Set x) {return (x.lo|x.hi)!=0;}
static inline int has(Set x,int i) {return i==64?(int)x.hi:(int)((x.lo>>i)&1);}
static inline int pop(Set *x) {
    if(x->lo) {
        int u=__builtin_ctzll(x->lo);
        x->lo&=x->lo-1;
        return u;
    }
    x->hi=0;
    return 64;
}
static inline void add(Graph *g,int u,int v) {
    g->a[u]=either(g->a[u],bit(v));g->a[v]=either(g->a[v],bit(u));g->m++;
}
static inline void del(Graph *g,int u,int v) {
    g->a[u]=diff(g->a[u],bit(v));g->a[v]=diff(g->a[v],bit(u));g->m--;
}
static int choose2(int k) {return k*(k-1)/2;}
static int choose3(int k) {return k*(k-1)*(k-2)/6;}

/* Injective walks of length five from u to v, early stopping for search. */
static int paths5(const Set *a,int u,int v,int stop) {
    Set ends=either(bit(u),bit(v)), i=diff(a[u],ends);
    int total=0;
    while(any(i)){
        int x=pop(&i);
        Set left=either(ends,bit(x)),j=diff(a[x],left);
        while(any(j)){
            int y=pop(&j);
            Set used=either(left,bit(y)),k=diff(a[v],used);
            while(any(k)){
                int z=pop(&k);
                total+=size(diff(both(a[y],a[z]),used));
                if(stop && total)return 1;
            }
        }
    }
    return total;
}

/* Pairs of opposite vertices count a C4 twice. For K33 either side is a
 * triple. Each edge of a C6 is paired with its complementary length-5 path. */
static int64_t count(const Graph *g) {
    const Set *a=g->a;
    int64_t ans=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        Set s=both(a[i],a[j]);
        if(kind==C6) {
            if(has(a[i],j))ans+=paths5(a,i,j,0);
        } else if(kind==K33) {
            for(int k=j+1;k<n;k++)ans+=choose3(size(both(s,a[k])));
        } else if(kind==K23)ans+=choose3(size(s));
        else ans+=choose2(size(s));
    }
    return ans/(kind==C6?6:kind==K23?1:2);
}

/* Test only new subgraphs incident with proposed edge uv. */
static int legal(const Set *a,int u,int v) {
    if(kind==C6)return !paths5(a,u,v,1);
    Set s=a[u];
    while(any(s)) {
        int i=pop(&s);
        Set t=both(a[i],a[v]);
        if(kind==K33) {
            Set p=s;
            while(any(p))if(size(both(t,a[pop(&p)]))>=2)return 0;
        } else if(size(t)>=(kind==C4?1:2))return 0;
    }
    if(kind==K23) {
        s=a[v];
        while(any(s))if(size(both(a[pop(&s)],a[u]))>=2)return 0;
    }
    return 1;
}

/* For C4 and C6 an entire star at an isolated vertex is feasible
 * exactly when its endpoints form a clique in the compatibility graph.
 * In the C6 case forbid a simple 4-edge path between the endpoints.
 * For K23 additionally keep codegrees with the star center below three. */
static int compatible(const Set *a,int u,int v) {
    if(kind!=C6)return size(both(a[u],a[v]))<(kind==C4?1:2);
    Set ends=either(bit(u),bit(v)), x=diff(a[u],ends);
    while(any(x)){
        int i=pop(&x);
        Set y=diff(a[v],either(ends,bit(i)));
        while(any(y))if(any(diff(both(a[i],a[pop(&y)]),ends)))return 0;
    }
    return 1;
}
static Set adj[65],opt;
static int score;
static uint64_t ties;
static void clique(Set chosen,int d,Set avail,const Set *a,Set seen,Set twice){
    if(!any(avail)){
        if(d>score){score=d;opt=chosen;ties=1;}
        else if(d==score && rnd(++ties)==0)opt=chosen;
    }
    while(any(avail)&&d+size(avail)>=score){
        int i=pop(&avail);
        if(kind==K23 && any(both(twice,a[i]))){
            if(!any(avail))clique(chosen,d,avail,a,seen,twice);
            continue;
        }
        clique(either(chosen,bit(i)),d+1,both(avail,adj[i]),a,
               either(seen,a[i]),either(twice,both(seen,a[i])));
    }
}
static void star(Graph *g,int u){
    Set x=g->a[u],c={0,0};
    while(any(x))del(g,u,pop(&x));
    for(int i=0;i<n;i++)if(i!=u){
        c=either(c,bit(i));
        adj[i]=(Set){0,0};
        for(int j=0;j<i;j++)if(j!=u&&compatible(g->a,i,j)){
            adj[i]=either(adj[i],bit(j));adj[j]=either(adj[j],bit(i));
        }
    }
    score=-1;
    clique((Set){0,0},0,c,g->a,(Set){0,0},(Set){0,0});
    while(any(opt))add(g,u,pop(&opt));
}

typedef struct {int u,v;} Edge;
static void fill(Graph *g) {
    Edge edges[2080];
    int m=0;
    for(int u=0;u<n;u++)for(int v=u+1;v<n;v++)
        if(!has(g->a[u],v))edges[m++]=(Edge){u,v};
    while(m) {
        int i=(int)rnd(m);
        Edge e=edges[i];edges[i]=edges[--m];
        if(legal(g->a,e.u,e.v))add(g,e.u,e.v);
    }
}

static Graph search(Graph start,int steps) {
    if(kind!=K33)for(int i=0;i<n;i++)if(!any(start.a[i]))star(&start,i);
    fill(&start);
    Graph g=start,best=start;
    int last[65]={0};
    for(int t=1;t<=steps;t++){
        if(t%151==0)g=best;
        Graph next=g;
        int pivot=(int)rnd(n);
        for(int k=0;k<10 && t<=last[pivot];k++)pivot=(int)rnd(n);
        last[pivot]=t+5;
        int remove=(int)rnd(6);
        for(int i=0;i<remove && next.m;i++){
            int u=(i==0?pivot:(int)rnd(n));
            Set r=next.a[u];
            if(!any(r))continue;
            int j=(int)rnd(size(r));
            while(j-->0)pop(&r);
            del(&next,u,pop(&r));
        }
        if(kind!=K33)star(&next,pivot);
        fill(&next);
        if(next.m>best.m)best=next;
        if(next.m>=g.m || (next.m+4>=best.m && rnd(7)==0))g=next;
    }
    return best;
}
int main(void){
    char h[16],row[66];
    int steps;
    while(scanf("%15s",h)==1){
        if(scanf("%d%d%"SCNu64,&n,&steps,&seed)!=3||n<6||n>65||!seed||steps<0)return 2;
        for(kind=0;kind<4&&strcmp(names[kind],h);kind++){}
        if(kind==4)return 2;
        Graph g={0};
        for(int i=0;i<n;i++){
            if(scanf("%65s",row)!=1||(int)strlen(row)!=n)return 2;
            for(int j=0;j<n;j++){
                if(row[j]!='0'&&row[j]!='1')return 2;
                if(j==i&&row[j]!='0')return 2;
                if(j<i&&has(g.a[i],j)!=(row[j]=='1'))return 2;
                if(j>i&&row[j]=='1')add(&g,i,j);
            }
        }
        int64_t bad=count(&g);
        if(!bad){g=search(g,steps);bad=count(&g);}
        printf("%s %d %d %"PRId64,h,n,g.m,bad);
        for(int i=0;i<n;i++){
            putchar(' ');
            for(int j=0;j<n;j++)putchar('0'+has(g.a[i],j));
        }
        puts("");fflush(stdout);
    }
    return ferror(stdin)||ferror(stdout)?1:0;
}
