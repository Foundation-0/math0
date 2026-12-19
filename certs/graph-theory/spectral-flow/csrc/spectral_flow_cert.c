/* Standalone verifier for the bounded certificate format. */
#include "core.h"
#include "hodge.h"
#include "bochner.h"
#include "transport.h"
#include "spectrum.h"

static void print_integer(I x) {
    if (x < 0) {
        putchar('-');
        x = -x;
    }
    if (x >= 10) print_integer(x/10);
    putchar((int)(x%10) + '0');
}

static void print_q(Q x) {
    putchar(' ');
    print_integer(x.n);
    if (x.d != 1) {
        putchar('/');
        print_integer(x.d);
    }
}

static void read_graph(Graph *g, int nf, int faces[][3], int closed) {
    int n = g->n;
    require(n >= 2 && n <= MAXV && g->m >= n-1 && g->m <= n*(n-1)/2, "graph dimensions");
    require(nf >= 0 && nf <= n*(n-1)*(n-2)/6, "triangle count");
    int prior = -1;
    for (int i = 0; i < g->m; ++i) {
        int u = read_int();
        int v = read_int();
        require(u >= 0 && u < v && v < n && u*n+v > prior, "edge order");
        g->adj[u][v] = g->adj[v][u] = 1;
        ++g->deg[u];
        ++g->deg[v];
        prior = u*n+v;
    }
    int covered[MAXV][MAXV] = {{0}};
    prior = -1;
    for (int i = 0; i < nf; ++i) {
        int a = faces[i][0] = read_int();
        int b = faces[i][1] = read_int();
        int c = faces[i][2] = read_int();
        require(a >= 0 && a < b && b < c && c < n && (a*n+b)*n+c > prior, "face order");
        require(g->adj[a][b] && g->adj[a][c] && g->adj[b][c], "triangle boundary");
        covered[a][b] = covered[a][c] = covered[b][c] = 1;
        prior = (a*n+b)*n+c;
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            if (closed && i < j) require(covered[i][j] == g->adj[i][j], "surface skeleton");
            g->dist[i][j] = i == j ? 0 : g->adj[i][j] ? 1 : MAXV;
        }
    for (int k = 0; k < n; ++k)
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j) {
                int via = g->dist[i][k] + g->dist[k][j];
                if (via < g->dist[i][j]) g->dist[i][j] = via;
            }
    for (int i = 0; i < n; ++i) require(g->dist[0][i] < n, "disconnected graph");
}

static void verify_stream(FILE *f) {
    start_input(f);
    int type = read_int();
    int n = read_int();
    int m = read_int();
    int nf = read_int();
    if (type == 3) {
        verify_bochner(n, m, nf);
        finish_input();
        printf("cells %d %d %d\n", n, m, nf);
        return;
    }
    require(type == 1 || type == 2, "certificate type");
    Graph g = {.n=n, .m=m};
    int faces[MAXV*(MAXV-1)*(MAXV-2)/6][3], betti[6];
    read_graph(&g, nf, faces, type == 2);
    Curvature curvature = verify_transport(&g, nf, faces);
    Gap gap = verify_spectrum(&g, curvature.scaled);
    if (type == 2) verify_hodge(n, nf, faces, betti);
    finish_input();
    printf("%s %d %d %d %d", type == 2 ? "surface" : "graph", n, m, nf, curvature.forman);
    print_q(curvature.ordinary);
    print_q(curvature.scaled);
    print_q(gap.h);
    print_q(gap.lo);
    print_q(gap.hi);
    if (type == 2) {
        printf(" %d", n-m+nf);
        for (int i = 0; i < 6; ++i) printf(" %d", betti[i]);
    }
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fputs("usage: spectral_flow_cert FILE... (or - for stdin)\n", stderr);
        return 2;
    }
    for (int i = 1; i < argc; ++i) {
        FILE *f = strcmp(argv[i], "-") == 0 ? stdin : fopen(argv[i], "rb");
        if (!f) { perror(argv[i]); return 2; }
        verify_stream(f);
        if (f != stdin && fclose(f)) { perror(argv[i]); return 2; }
    }
    return fflush(stdout) == 0 ? 0 : 2;
}
