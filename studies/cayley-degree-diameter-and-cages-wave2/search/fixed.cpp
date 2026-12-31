#define main projective_main
#include "projective.cpp"
#undef main
int main(int argc,char**argv){
 if(argc!=4)return 2;
 q=31;d=4;D=8;group(false);best=n;
 int type=atoi(argv[1]),limit=atoi(argv[2]),h=1;
 while(norm(mul(P[h],P[h]))!=key(G[0])||((indexOf[key(P[h])]!=-1)!=(type==1)))h++;
 vector<int> fx;
 for(int a=1;a<n;a++){
  Mat v=G[a];int i=indexOf[norm({v.e,q-v.b,q-v.c,v.a})];
  if(i==conj(h,a))fx.push_back(a);
 }
 mt19937 eng(atoi(argv[3]));
 vector<int>s(4);
 while(trials<limit&&best){
  for(int i=0;i<4;i++)s[i]=fx[eng()%fx.size()];
  for(int j=0;j<16&&best;j++){
   int val=n;auto nxt=s;
   for(int k=0;k<45;k++){
    int a=fx[eng()%fx.size()];if(find(s.begin(),s.end(),a)!=s.end())continue;
    auto w=s;w[eng()%4]=a;int v=score(w);if(!v)return 0;
    if(v<val){nxt=w;val=v;}
   }
   s=nxt;
  }
 }
 printf("done %d %lld %d\n",n,trials,best);
}
