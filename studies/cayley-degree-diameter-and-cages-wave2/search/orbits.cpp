// Distance-invariant generator sets under order two and four symmetries.
#define main projective_main
#include "projective.cpp"
#undef main
int main(int argc,char **argv){
 if(argc<5)return 1;
 q=atoi(argv[1]);d=atoi(argv[2]);D=atoi(argv[3]);group(false);best=n;
 int limit=atoi(argv[4]);mt19937 rand1(43);
 vector<int> ii(n);
 for(int a=1;a<n;a++){
  Mat x=G[a];ii[a]=indexOf[norm({x.e,q-x.b,q-x.c,x.a})];
 }
 for(int m:{4,2}){
  vector<int> cl;
  for(int j=0;j<(int)P.size();j++){
   auto x=P[j],w=x;int e=1;
   while(norm(w)!=key(G[0])&&e<=m){w=mul(w,x);e++;}
   if(e==m){
    bool inside=indexOf[key(x)]>0;
    if(!cl.empty()&&(indexOf[key(P[cl.front()])]>0)==inside)continue;
    cl.push_back(j);if(cl.size()==2)break;
   }
  }
  for(int j:cl)for(int neg=0;neg<2;neg++){
   vector<int> t(n),fixed;
   for(int a=1;a<n;a++){
    t[a]=conj(j,neg?ii[a]:a);if(t[a]==a)fixed.push_back(a);
   }
   for(int k=1;k<=(m==4?n-1:limit);k++){
    int a=m==4?k:1+rand1()%(n-1);
    if(a==t[a])continue;
    vector<int> s{a,t[a]};
    if(m==4){
     if(t[t[a]]==a)continue;
     s.push_back(t[t[a]]);s.push_back(t[t[t[a]]]);
    }else if(k%5==0&&fixed.size()>1){
     int b=fixed[rand1()%fixed.size()],c=fixed[rand1()%fixed.size()];
     if(b==c)continue;
     s.push_back(b);s.push_back(c);
    }else{
     int b=1+rand1()%(n-1);if(b==a||b==t[a]||b==t[b])continue;
     s.push_back(b);s.push_back(t[b]);
    }
    if(!score(s))return 0;
   }
  }
 }
 printf("done %d %lld %d\n",n,trials,best);
}
