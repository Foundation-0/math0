// Independent CSR-like adjacency and full all-pairs distance oracle.
// Input n, number of edge records, directed flag, then one record per edge.
// Output a line of statistics followed by n*n native uint16_t distances.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>

static void require(int ok) {
    if (!ok) { fputs("invalid graph or I/O failure\n", stderr); exit(2); }
}
static void *alloc(size_t count, size_t size) {
    void *p = calloc(count, size);
    require(p != NULL);
    return p;
}
int main(void) {
    int n,m,dir;
    require(scanf("%d%d%d",&n,&m,&dir) == 3);
    require(n>1 && n<=16000 && m>0 && m<=n*(n-1) && (dir==0 || dir==1));
    unsigned char *seen = alloc((size_t)n*n,1);
    int *out = alloc(n,sizeof(int)), *in = alloc(n,sizeof(int));
    int *head = alloc(n,sizeof(int)), *to = alloc(2*m+1,sizeof(int));
    int *next = alloc(2*m+1,sizeof(int));
    int c=0;
    for(int i=0;i<m;i++) {
        int u,v;
        require(scanf("%d%d",&u,&v)==2);
        require(u>=0 && v>=0 && u<n && v<n && u!=v);
        for(int j=0;j<2-dir;j++) {
            require(!seen[u*n+v]);
            seen[u*n+v]=1;
            ++in[v]; ++out[u]; to[++c]=v; next[c]=head[u]; head[u]=c;
            int w=u;u=v;v=w;
        }
    }
    char more;
    require(scanf(" %c",&more)==EOF);
    int dmin=n,dmax=0,imin=n,imax=0,diam=0,girth=INT_MAX;
    int *parent=alloc(n,sizeof(int)), *q=alloc(n,sizeof(int));
    uint16_t *all=alloc((size_t)n*n,sizeof(uint16_t));
    for (int s=0;s<n;s++) {
        if (out[s]<dmin) dmin=out[s];
        if (out[s]>dmax) dmax=out[s];
        if (in[s]<imin) imin=in[s];
        if (in[s]>imax) imax=in[s];
        uint16_t *dist=all+s*n;
        for(int i=0;i<n;i++) dist[i]=UINT16_MAX;
        dist[s]=0; parent[s]=-1; q[0]=s;
        int len=1;
        for(int k=0;k<len;k++) {
            int u=q[k];
            for(int e=head[u];e;e=next[e]) {
                int v=to[e];
                if(dist[v]==UINT16_MAX) {
                    parent[v]=u; dist[v]=dist[u]+1; q[len++]=v;
                    if (dist[v]>diam) diam=dist[v];
                } else if (dir ? v==s : parent[u]!=v && parent[v]!=u) {
                    int g=dist[v]+dist[u]+1;
                    if(g<girth) girth=g;
                }
            }
        }
        require(len==n);
    }
    printf("%d %d %d %d %d %d\n",dmin,dmax,imin,imax,diam,girth==INT_MAX?0:girth);
    require(fwrite(all,sizeof(uint16_t),(size_t)n*n,stdout)==(size_t)n*n);
    free(seen);free(out);free(in);free(head);free(to);free(next);
    free(parent);free(q);free(all);
    return 0;
}
