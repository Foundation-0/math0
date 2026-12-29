// C7 voltage component. A machine byte represents seven simultaneous walks.
// C7 commutes with the simple factor. Residues label the four generators.
#define main projective_main
#include "projective.cpp"
#undef main
alignas(64) unsigned char reach[2][65000];
int voltage(int *a,int *b){
 U *r[4];for(int k=0;k<4;k++)r[k]=column(a[k]);
 fill_n(reach[0],n,0);reach[0][0]=1;
 for(int step=1;step<=D;step++){
  auto u=reach[1-(step&1)],v=reach[step&1];
  for(int k=0;k<4;k++){
   int s=b[k];auto p=r[k];
   if(!k)for(int i=0;i<n;i++)v[p[i]]=((u[i]<<s)&127)|(u[i]>>(7-s));
   else for(int i=0;i<n;i++)v[p[i]]|=((u[i]<<s)&127)|(u[i]>>(7-s));
  }
  v[0]|=1;
 }
 int y=0;for(int i=0;i<n;i++)y+=__builtin_popcount(reach[D&1][i]);
 return n*7-y;
}
int main(int argc,char**argv){
 q=23;D=9;d=4;group(false);int mode=atoi(argv[1]),limit=atoi(argv[2]);
 mt19937 rg(12313+mode);
 int h=1;
 if(mode)while(norm(mul(P[h],P[h]))!=key(G[0])||((indexOf[key(P[h])]!=-1)!=(mode%2==1)))h++;
 int a[4],b[4];best=n*7;
 for(int i=0;i<limit;i++){
  for(int j=0;j<4;j++){a[j]=1+rg()%(n-1);b[j]=rg()%7;}
  if(mode){
   for(int j=0;j<2;j++){
    int z=conj(h,a[j]);auto x=G[z];
    a[j+2]=mode<=2?z:indexOf[norm({x.e,q-x.b,q-x.c,x.a})];b[j+2]=(7-b[j])%7;
   }
  }else if(i%3){b[0]=0;b[1]=1;b[2]=2;b[3]=i%2?4:5;}
  int v=voltage(a,b);
  if(v<best){
   best=v;printf("trial %d missing %d",i+1,best);
   for(int k=0;k<4;k++)printf(" %d %d",key(G[a[k]]),b[k]);
   puts("");fflush(stdout);
   if(!best)break;
  }
 }
}
