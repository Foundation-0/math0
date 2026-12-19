/* Local(m,h) search: P,Q subsets of [0,h], |P|=|Q|=m+1, 0 in both, Sidon, disjoint positive differences,
   and (mixed=1) for all i in 0..h+1: |P∩[0,i-1]| + |Q∩[0,h-i]| >= m+1.
   mixed=0 drops the split constraints (forum g-type bound). Prints min feasible h and a witness. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXH 200
static int m,h,mixed; static int P[16],Q[16]; static char dP[MAXH+1],dQ[MAXH+1];
static int need[MAXH+2]; /* need[y]: required |Q∩[0,y]| */
static long long nodes;
static int qdfs(int k){ /* Q has k elements (Q[0..k-1]), next candidate > Q[k-1] */
  nodes++;
  if(k==m+1) return 1;
  int last=Q[k-1];
  /* first y>=last with need[y]>k: next element must be <= that y */
  int lim=h;
  for(int y=last;y<=h;y++) if(need[y]>k){lim=y;break;}
  for(int x=last+1;x<=lim;x++){
    int ok=1;
    for(int j=0;j<k;j++){int d=x-Q[j]; if(dP[d]||dQ[d]){ok=0;break;}}
    if(!ok) continue;
    /* check no repeated difference among new ones (they are distinct since Q[j] distinct) */
    for(int j=0;j<k;j++) dQ[x-Q[j]]=1;
    Q[k]=x;
    if(qdfs(k+1)) return 1;
    for(int j=0;j<k;j++) dQ[x-Q[j]]=0;
  }
  return 0;
}
static int tryQ(void){
  /* a(x)=|P∩[0,x]|, need[y] = m+1 - a(h-y-1) for y in 0..h ; y=-1 needs |P|>=m+1 (true) */
  for(int y=0;y<=h;y++){
    int x=h-y-1,a=0;
    for(int j=0;j<=m;j++) if(P[j]<=x) a++;
    need[y]= mixed ? (m+1-a) : (y==h? m+1:0);
  }
  if(need[0]>1) return 0;
  memset(dQ,0,sizeof dQ); Q[0]=0;
  return qdfs(1);
}
static int pdfs(int k){
  if(k==m+1) return tryQ();
  for(int x=P[k-1]+1;x<=h;x++){
    /* room for remaining elements: need m-k more after x, Sidon so not a strict bound; skip */
    int ok=1;
    for(int j=0;j<k;j++) if(dP[x-P[j]]){ok=0;break;}
    if(!ok) continue;
    for(int j=0;j<k;j++) dP[x-P[j]]=1;
    P[k]=x;
    if(pdfs(k+1)) return 1;
    for(int j=0;j<k;j++) dP[x-P[j]]=0;
  }
  return 0;
}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: m mixed [hstart]\n");return 2;}
  m=atoi(argv[1]); mixed=atoi(argv[2]); int h0=argc>3?atoi(argv[3]):1;
  for(h=h0;h<=MAXH;h++){
    memset(dP,0,sizeof dP); P[0]=0; nodes=0;
    if(pdfs(1)){
      printf("m=%d mixed=%d min_h=%d P=",m,mixed,h);
      for(int j=0;j<=m;j++) printf("%d%c",P[j],j==m?' ':',');
      printf("Q=");
      for(int j=0;j<=m;j++) printf("%d%c",Q[j],j==m?'\n':',');
      return 0;
    }
    fprintf(stderr,"m=%d mixed=%d h=%d infeasible\n",m,mixed,h);
  }
  return 1;
}
