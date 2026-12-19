#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  int J=atoi(argv[1]); unsigned seed=atoi(argv[2]); long iters=atol(argv[3]);
  int n; if(scanf("%d",&n)!=1) return 1; int w[256]; long pr[256];
  for(int i=0;i<n;i++) scanf("%d",&w[i]); for(int i=0;i<n;i++) scanf("%ld",&pr[i]);
  srand(seed);
  int *cov=calloc(J,sizeof(int)); int c[256];
  for(int i=0;i<n;i++){c[i]=rand()%w[i]; for(int y=c[i];y<J;y+=w[i]) cov[y]++;}
  int unc=0; for(int y=0;y<J;y++) if(!cov[y]) unc++;
  int best=unc; double T=2.0;
  for(long it=0;it<iters && unc>0;it++){
    int i=rand()%n; int nc=rand()%w[i]; if(nc==c[i]) continue;
    int d=0;
    for(int y=c[i];y<J;y+=w[i]) if(cov[y]==1) d++;
    for(int y=nc;y<J;y+=w[i]) if(cov[y]==0) d--;
    if(d<=0 || exp(-d/T) > (double)rand()/RAND_MAX){
      for(int y=c[i];y<J;y+=w[i]) cov[y]--; for(int y=nc;y<J;y+=w[i]) cov[y]++;
      c[i]=nc; unc+=d; if(unc<best){best=unc;}
    }
    T*=0.9999995; if(T<0.05) T=0.05;
  }
  printf("uncovered %d best %d\n",unc,best);
  if(unc==0){ for(int i=0;i<n;i++) printf("%ld %d %d\n",pr[i],w[i],c[i]); }
  return 0;
}
