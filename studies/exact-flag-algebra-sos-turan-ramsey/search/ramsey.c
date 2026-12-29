/* C11 single-threaded Ramsey search. Build with gcc -O3 -mpopcnt -std=c11.
 * See ramsey.md for the CLI, conventions and exact vs heuristic modes.
 */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <errno.h>

#define V 63
#define E ((V*(V-1))/2)
#define C 4
#define BIT(i) (UINT64_C(1) << (i))
typedef uint64_t Set;
typedef struct { int a,b; } Edge;
typedef struct {
    int len, col, tabu, avoid;
    Edge arcs[V];
} Orbit;
static Set adj[C][V], all;
static Orbit orb[E];
static int id[V][V], n, m, k[C], colors, count, bestcol[E];
static uint64_t rng, nodes, leaves;
static int64_t best = INT64_MAX;
static int stop, split, canonical, bi;
static int mul[V][V], stabilizer[V], stab_count;
static char input[V][V+1];

static void die(const char *s) { fprintf(stderr, "%s\n",s); exit(2); }
static int integer(const char *s, int lo, int hi) {
    char *t;
    errno=0; long v=strtol(s,&t,10);
    if (errno || !*s || *t || v<lo || v>hi) die("bad integer argument");
    return (int)v;
}
static unsigned int uniform(unsigned int mod) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return (unsigned int)((rng>>32) % mod);
}
static inline int pop(Set s) { return __builtin_popcountll(s); }
static inline int first(Set s) { return __builtin_ctzll(s); }

/* Count cliques of a given size on S. A finite limit saturates the count.
 * Successive branches select the least remaining vertex in the clique. */
static int64_t cliques(const Set *a, Set s, int need, int64_t limit) {
    if (need==1) {
        int z=pop(s);
        return z<limit ? z : limit;
    }
    int64_t total=0;
    if (need==2) {
        while (s) {
            int v=first(s); s &= s-1;
            total+=pop(a[v]&s);
            if (total>=limit) return limit;
        }
    } else {
        while (pop(s)>=need) {
            int v=first(s); s &= s-1;
            total+=cliques(a,a[v]&s,need-1,limit-total);
            if (total>=limit) return limit;
        }
    }
    return total;
}
static inline int64_t atedge(int c, Edge e, int64_t lim) {
    return cliques(adj[c],adj[c][e.a]&adj[c][e.b],k[c]-2,lim);
}
static int64_t exact(void) {
    int64_t z=0;
    for (int c=0;c<colors;c++) z+=cliques(adj[c],all,k[c],INT64_MAX);
    return z;
}
static void save(int64_t z) {
    if (z>=best) return;
    best=z;
    for (int i=0;i<m;i++) bestcol[i]=orb[i].col;
}
static inline void toggle(int c, Edge e) {
    adj[c][e.a]^=BIT(e.b); adj[c][e.b]^=BIT(e.a);
}
static void setcol(int i, int c) {
    Orbit *o=&orb[i];
    for (int j=0;j<o->len;j++) {
        if (o->col>=0) toggle(o->col,o->arcs[j]);
        if (c>=0) toggle(c,o->arcs[j]);
    }
    o->col=c;
}
/* Build edge orbits under translations. For the dihedral action,
 * (b,x) -> (b,x+1) and (b,x) -> (1-b,-x) generate the regular action.
 * A block size of 1 is the unrestricted edge mode. */
static void init(int block, int product, int dihedral) {
    if (n%block) die("block size must divide n");
    if (dihedral && n!=2*block) die("dihedral requires even n and block n/2");
    for (int a=0;a<n;a++) for (int b=0;b<n;b++) id[a][b]=-1;
    count=n/block;
    for (int a=0;a<n;a++) for (int b=a+1;b<n;b++) if (id[a][b]<0) {
        Orbit *o=&orb[m]; o->col=-1;
        for (int u=0;u<(product||dihedral?count:1);u++) for (int v=0;v<block;v++) {
            int s=(dihedral && u)?-1:1;
            int x=((a/block+u)%count)*block+(block+s*(a%block)+v)%block;
            int y=((b/block+u)%count)*block+(block+s*(b%block)+v)%block;
            if (id[x][y]<0) {
                id[x][y]=id[y][x]=m;
                o->arcs[o->len++]=(Edge){x,y};
            } else if (id[x][y]!=m) die("orbit collision");
        }
        m++;
    }
}

/* Read a Cayley table with identity 0. Act by simultaneous left translation
 * on floor(n/h) regular copies and fix the n mod h remaining vertices.
 * Assign all internal orbits and all edges to fixed points before the
 * usually more numerous orbits between two regular copies. */
static void group_orbits(int h) {
    int t=n-n%h;
    for (int a=0;a<h;a++) {
        Set row=0;
        for (int b=0;b<h;b++) {
            int g;
            if (scanf("%d",&g)!=1 || g<0 || g>=h || (row&BIT(g))) die("bad group row");
            if ((!a && g!=b)||(!b && g!=a)) die("identity must be 0");
            if (canonical && g!=(a+b)%h) die("canonical mode requires cyclic order");
            mul[a][b]=g; row|=BIT(g);
        }
    }
    for (int a=0;a<h;a++) for (int b=0;b<h;b++) for (int c=0;c<h;c++)
        if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) die("non-associative table");
    for (int a=0;a<n;a++) for (int b=0;b<n;b++) id[a][b]=-1;
    for (int pass=0;pass<=1;pass++) for (int a=0;a<n;a++) for (int b=a+1;b<n;b++) {
        if (id[a][b]>=0 || (b<t && a/h!=b/h)!=pass) continue;
        Orbit *o=&orb[m]; o->col=-1;
        for (int u=0;u<h;u++) {
            int x=a<t ? a-a%h+mul[u][a%h] : a;
            int y=b<t ? b-b%h+mul[u][b%h] : b;
            if (id[x][y]<0) {
                id[x][y]=id[y][x]=m;
                o->arcs[o->len++]=(Edge){x,y};
            } else if (id[x][y]!=m) die("group orbit collision");
        }
        m++;
    }
}

static int gcd(int a,int b) { while (b) { int t=a%b; a=b; b=t; } return a; }

/* For two regular copies, a right translation in either layer commutes
 * with all simultaneous left translations. Normalize the two internal
 * words separately, put the smaller first, and use the stabilizer of
 * the second word on the cross edges. */
static int bi_form(int i) {
    int h=n/2, start=m-h, half=start/2;
    if (i==half || i==start) {
        int offset=i-half;
        if (offset) {
            for (int j=0;j<half;j++) {
                int d=orb[j].col-orb[half+j].col;
                if (d>0) return 0;
                if (d<0) break;
            }
            stab_count=0;
        }
        for (int u=1;u<h;u++) {
            int d=0;
            for (int j=0;j<half && !d;j++) {
                Edge e=orb[j].arcs[0];
                int z=id[mul[e.a][u]][mul[e.b][u]];
                d=orb[offset+j].col-orb[offset+z].col;
            }
            if (d>0) return 0;
            if (!d && offset) stabilizer[stab_count++]=u;
        }
    } else if (i>start) {
        for (int j=0;j<stab_count;j++) {
            for (int v=0;v<i-start;v++) {
                int index=start+mul[v][stabilizer[j]];
                if (index>=i) break;
                int d=orb[start+v].col-orb[index].col;
                if (d>0) return 0;
                if (d<0) break;
            }
        }
    }
    return 1;
}

/* Split cyclic case only. Normalize the pair of intra-layer color words
 * by simultaneous multiplication by units. Then normalize the cross word
 * by an independent translation of the second layer. */
static int normal_form(int i) {
    int h=n/2, start=m-h;
    if (i<start) return 1;
    if (i==start) {
        for (int u=2;u<h;u++) if (gcd(u,h)==1) {
            int d=0;
            for (int a=0;a<=h && !d;a+=h) for (int b=1;b<=h/2 && !d;b++) {
                d=orb[id[a][a+b]].col-orb[id[a][a+(b*u)%h]].col;
            }
            if (d>0) return 0;
        }
    } else {
        /* At every prefix, none of its suffixes may beat the prefix of
         * the same length. This only removes non-minimal rotations. */
        for (int j=start+1;j<i;j++) {
            int p=0;
            while (j+p<i && orb[start+p].col==orb[j+p].col) p++;
            if (j+p<i && orb[start+p].col>orb[j+p].col) return 0;
        }
    }
    return 1;
}

/* Backtrack on edge orbits. A new monochromatic clique must use a newly
 * colored edge. The action is transitive on those edges, so test just one. */
static void exhaust(int i) {
    nodes++;
    if (canonical && !normal_form(i)) return;
    if (bi && !bi_form(i)) return;
    if (i==m) { save(0); leaves++; return; }
    for (int c=0;c<colors && (!stop || !leaves);c++) {
        if (split && orb[i].arcs[0].b==n-1 && c!=(orb[i].arcs[0].a>=n/2)) continue;
        setcol(i,c);
        if (!atedge(c,orb[i].arcs[0],1)) exhaust(i+1);
    }
    setcol(i,-1);
}

static void readmatrix(int t) {
    for (int a=0;a<t;a++) {
        if (scanf("%63s",input[a])!=1 || (int)strlen(input[a])!=t || input[a][a]!='-')
            die("expected a square digit matrix with '-' diagonal");
        for (int b=0;b<a;b++) {
            int c=input[a][b]-'0';
            if (c<0 || c>=colors || input[a][b]!=input[b][a]) die("bad edge");
            setcol(id[a][b],c);
        }
    }
    if (exact() && t<n) die("invalid starting graph");
}
static void start(int extend) {
    if (extend) {
        int v=(int)uniform(n-1);
        for (int a=0;a<n-1;a++) {
            for (int b=0;b<a;b++) setcol(id[a][b],input[a][b]-'0');
            setcol(id[a][n-1],a==v ? (int)uniform(colors) : input[a][v]-'0');
        }
    } else {
        int sum=0;
        for (int c=0;c<colors;c++) sum+=k[c];
        for (int i=0;i<m;i++) {
            int c=0, r=(int)uniform(sum);
            while (r>=k[c]) { r-=k[c]; c++; }
            setcol(i,c);
        }
    }
    for (int i=0;i<m;i++) orb[i].tabu=-1;
}
/* Find a conflicting clique, only as a guide to choosing a move. */
static Set findclique(const Set *a, Set s, int need) {
    if (need==1) return s&-s;
    while (pop(s)>=need) {
        int v=first(s); s&=s-1;
        Set z=findclique(a,a[v]&s,need-1);
        if (z) return z|BIT(v);
    }
    return 0;
}
static int pick(Set s) {
    if (!s) die("empty choice");
    unsigned int skip=uniform(pop(s));
    while (skip--) s&=s-1;
    return first(s);
}
static Set conflict(void) {
    int startc=(int)uniform(colors);
    for (int j=0;j<colors;j++) {
        int c=(startc+j)%colors;
        Set z=findclique(adj[c],all,k[c]);
        if (z) return z;
    }
    die("inconsistent conflict count");
    return 0;
}

/* Exact orbit deltas, including cliques touching several orbit edges.
 * Remove edges one by one before inserting the new edges. */
static int64_t change(int i, int c) {
    Orbit *o=&orb[i]; int64_t d=0;
    for (int j=0;j<o->len;j++) {
        Edge e=o->arcs[j];
        d-=atedge(o->col,e,INT64_MAX);
        toggle(o->col,e);
        d+=atedge(c,e,INT64_MAX);
        toggle(c,e);
    }
    o->col=c;
    return d;
}
static void search(int steps, int extend) {
    int idle=0;
    start(extend);
    int64_t score=exact(), local=score;
    save(score);
    for (int it=0; it<steps && best; it++) {
        if (idle>=200+2*m) {
            start(extend);
            local=score=exact(); save(score); idle=0;
            if (!best) break;
        }
        /* Bias sampled tabu moves towards edges of a current violation.
         * Integer geometric acceptance with a periodic reheating schedule. */
        Set z=uniform(5) ? conflict() : 0;
        int idx=-1, color=-1, ties=0;
        int64_t delta=INT64_MAX;
        for (int j=0;j<9;j++) {
            int i;
            if (z && j<6) {
                int x=pick(z), y=pick(z^BIT(x)); i=id[x][y];
            } else if (extend && j<8) i=id[n-1][uniform(n-1)];
            else i=(int)uniform(m);
            int old=orb[i].col;
            int c=(old+1+(int)uniform(colors-1))%colors;
            int64_t d;
            if (orb[i].len==1) {
                Edge e=orb[i].arcs[0];
                int64_t dec=atedge(old,e,INT64_MAX);
                int64_t cap=delta==INT64_MAX?INT64_MAX:dec+delta+1;
                if (cap<=0) continue;
                d=atedge(c,e,cap)-dec;
            } else {
                d=change(i,c); setcol(i,old);
            }
            if (orb[i].tabu>it && orb[i].avoid==c && score+d>=best) continue;
            if (d<delta) ties=0;
            if (d<=delta && !uniform(++ties)) { idx=i; color=c; delta=d; }
        }
        idle++;
        if (idx<0) continue;
        if (delta>0) {
            int64_t unit=1+score/(5*m+1);
            if (orb[idx].len>1) unit+=orb[idx].len/4;
            int64_t temp=(it%128<20?3:1)*unit;
            int64_t allowed=0;
            while (allowed<delta && uniform(3)==0) allowed+=temp;
            if (allowed<delta) continue;
        }
        orb[idx].avoid=orb[idx].col;
        orb[idx].tabu=it+3+(int)uniform(5);
        setcol(idx,color); score+=delta;
        if (score<local) { idle=0; local=score; }
        save(score);
        if (it%512==0 && exact()!=score) die("bad score delta");
    }
}

static void output(void) {
    for (int i=0;i<m;i++) setcol(i,bestcol[i]);
    if (exact()!=best) die("full recount differs from best score");
    fprintf(stderr,"n=%d orbits=%d best=%" PRId64 " per_color=",n,m,best);
    for (int c=0;c<colors;c++)
        fprintf(stderr,"%s%" PRId64,c?",":"",cliques(adj[c],all,k[c],INT64_MAX));
    fprintf(stderr,"\n");
    if (best) return;
    printf("{\n  \"kind\": \"ramsey\",\n  \"sizes\": [");
    for (int c=0;c<colors;c++) printf("%s%d",c?", ":"",k[c]);
    printf("],\n  \"n\": %d,\n  \"matrix\": [\n",n);
    for (int a=0;a<n;a++) {
        printf("    \"");
        for (int b=0;b<n;b++) putchar(a==b?'-':'0'+orb[id[a][b]].col);
        printf("\"%s\n",a==n-1?"":",");
    }
    printf("  ]\n}\n");
}
int main(int argc,char **argv) {
    if (argc<8 || argc>6+C)
        die("usage: ramsey MODE N BLOCK STEPS SEED K1 K2 [K3 [K4]]");
    const char *mode=argv[1];
    n=integer(argv[2],3,V);
    int block=integer(argv[3],1,n),steps=integer(argv[4],0,1000000000);
    rng=(uint64_t)integer(argv[5],1,INT_MAX);
    colors=argc-6;
    for (int c=0;c<colors;c++) k[c]=integer(argv[c+6],3,12);
    all=BIT(n)-1;
    int product=!strcmp(mode,"product"),dihedral=!strcmp(mode,"dihedral");
    int extend=!strcmp(mode,"extend"),check=!strcmp(mode,"count");
    int group=!strcmp(mode,"group"), orbit=!strcmp(mode,"orbit");
    canonical=!strcmp(mode,"normalized");
    bi=!strcmp(mode,"bi");
    if (bi && n!=2*block) die("bi requires two regular copies");
    split=canonical||!strcmp(mode,"split");
    if (split && (n!=2*block+1 || colors!=2 || block<2)) die("split requires two blocks and one fixed point");
    int full=!strcmp(mode,"all")||group||split||bi;
    stop=!strcmp(mode,"first");
    if (extend||check||!strcmp(mode,"free")) {
        if (block!=1) die("free, count and extend require block 1");
    } else if (!stop&&!full&&!orbit&&!product&&!dihedral&&strcmp(mode,"block"))
        die("unknown mode");
    if (group||orbit||split||bi) group_orbits(block);
    else init(block,product,dihedral);
    if (stop || full) {
        if (m>(colors==2?63:30)) die("too many orbits for backtrack");
        exhaust(0);
        fprintf(stderr,"orbits=%d nodes=%" PRIu64 " solutions=%" PRIu64 "\n",m,nodes,leaves);
        if (!leaves) return 1;
    } else if (check) {
        readmatrix(n); save(exact());
    } else {
        if (extend) readmatrix(n-1);
        search(steps,extend);
    }
    output();
    return best ? 1 : 0;
}
