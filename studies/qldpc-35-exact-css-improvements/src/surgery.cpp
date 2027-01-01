#include "cut.hpp"

int main(int argc,char**argv){
 if(argc!=3)return 1;
 int tries=stoi(argv[1]),maxD=stoi(argv[2]);
 mt19937 rng(781);
 string name;
 int lengths[]={1,2,3,4,6,8,10,12};
 while(cin>>name){
   int w,k,d,best[3][8]; Code c=readCode(cin,w);
   cin>>k>>d;
   for(auto& b:best)for(auto& i:b)cin>>i;
   if(d>maxD)continue;
   if(k!=dimension(c))throw runtime_error(name);
   int n=c.n;
   vector<int> a[2]; int r[2];
   for(int t:{0,1}){
    r[t]=Span(c.h[t]).rank;
    for(int j=0;j<n;j++)if(Span(omit(c.h[t],{j})).rank==r[t]-1)a[t].push_back(j);
   }
   cout<<"test "<<name<<" w "<<w<<" free "<<a[0].size()<<" "<<a[1].size()<<endl;
   vector<int> order(n);iota(order.begin(),order.end(),0);
   for(int loss=0;loss<=2;loss++){
    int floor=d-loss;
    if(floor<5)continue;
    int high=0;
    for(int ix=0;ix<8;ix++){
     int L=lengths[ix],prior=best[loss][ix];
     if(L>2 && (a[0].empty() || a[1].empty()))continue;
     if(L>2 && k<=prior)continue;
     if(L>2 && floor>10 && loss==0)continue;
     if(L<=2 && prior>=k+2*L)continue;
     if(L<=2 && prior>=k && a[0].size()==size_t(n)&&a[1].size()==size_t(n))continue;
     for(int it=0;it<tries;it++){
      Set cut[2];
      int side=rng()%2;
      if(L>2){
       for(int t:{0,1}){
        shuffle(a[t].begin(),a[t].end(),rng);
        for(int q:a[t]){
         if(t && contains(cut[0],q))continue;
         cut[t].push_back(q);
         if(Span(omit(c.h[t],cut[t])).rank!=r[t]-int(cut[t].size()))cut[t].pop_back();
         if(int(cut[t].size())==(L+(t==side))/2)break;
        }
       }
       if(int(cut[0].size()+cut[1].size())!=L)continue;
      }else{
       shuffle(order.begin(),order.end(),rng);
       for(int t=0;t<L;t++)cut[(t+side)%2].push_back(order[t]);
      }
      Code p=shorten(c,cut[0],cut[1]);
      int K=dimension(p);
      if(K<=prior||K<=high)continue;
      if(!passes(p,floor,1,rng,4))continue;
      p.check(w,false);
      cout<<"hit "<<name<<" n "<<p.n<<" k "<<K<<" d>= "<<floor<<" prior "<<prior;
      for(auto& a:cut){cout<<" |";for(int u:a)cout<<" "<<u;}
      cout<<endl;
      high=K;break;
     }
     high=0;
    }
   }
 }
}
