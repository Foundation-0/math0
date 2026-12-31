// x-rows with per-five functional counts. binary shorts: r k pairs Z7 N7 X7 then 6 fives x (A0 A2 B1 B2 C0 C1)x7
#include <bits/stdc++.h>
using namespace std;
int main(int c,char**v){set<vector<short>> out;
 for(int k=0;k<=6;k++){vector<pair<int,int>>E;for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)E.push_back({i,j});
  set<int> seen;vector<int> p(k);
  for(int m=0;m<(1<<E.size());m++){ if(seen.count(m))continue; vector<int>a(k,0);for(size_t e=0;e<E.size();e++)if(m>>e&1){a[E[e].first]|=1<<E[e].second;a[E[e].second]|=1<<E[e].first;}
   iota(p.begin(),p.end(),0);do{int q=0;for(size_t e=0;e<E.size();e++)if(a[p[E[e].first]]>>p[E[e].second]&1)q|=1<<e;seen.insert(q);}while(next_permutation(p.begin(),p.end()));
   int tot=1;for(int i=0;i<k;i++)tot*=3;
   for(int col=0;col<tot;col++){int t=col,cl[6],ext=0,five=0,r=0;for(int i=0;i<k;i++){cl[i]=t%3;t/=3;if(cl[i]==1)ext|=1<<i;if(cl[i]==2){five|=1<<i;r++;}}
    int lim=ext|five,pairs=0;vector<short> B(21,0);vector<vector<short>> F(k,vector<short>(42,0));
    for(int s=0;s<(1<<k);s++){int e=0;bool ok=true;int one=0;for(int j=0;j<k;j++)if(s>>j&1){int d=__builtin_popcount(a[j]&s);e+=d;if(d>2||(d==2&&(lim>>j&1)))ok=false;if(d)one|=1<<j;}
      if(!ok)continue;e/=2;int hits=__builtin_popcount(s&ext),sz=__builtin_popcount(s);
      if(hits>=2){if(sz==2&&!e)pairs++;continue;}
      int d=e+hits;++B[d];
      for(int j=0;j<k;j++)if(cl[j]==2&&!(a[j]&s))++F[j][((s>>j&1)?0:7)+d];
      if(sz<=2&&!(one&lim)){++B[d+sz];++B[14+d+sz];if(sz)B[7+d+sz-1]+=sz;
         for(int j=0;j<k;j++)if(cl[j]==2){ if(s>>j&1)++F[j][7*(1+sz)+d+sz-1]; else if(!(a[j]&s)&&sz<2)++F[j][7*(4+sz)+d+sz];}}
    }
    vector<vector<short>> G;for(int j=0;j<k;j++)if(cl[j]==2)G.push_back(F[j]);sort(G.begin(),G.end());
    vector<short> R={(short)r,(short)k,(short)pairs};R.insert(R.end(),B.begin(),B.end());for(auto&g:G)R.insert(R.end(),g.begin(),g.end());R.resize(24+252,0);out.insert(R);}
  }}
 for(auto&R:out)fwrite(R.data(),2,R.size(),stdout);fprintf(stderr,"%zu\n",out.size());
}
