// A common automorphism on all four blocks, with one border at phase order 6.
#include <array>
#include <map>
#include <vector>
#include <iostream>
#include <set>
#include <algorithm>
using namespace std;
constexpr int X=128, z[6]={1,X,X-1,-1,-X,1-X};
using Word=array<int,30>;
using Key=array<int,10>;
using I=long long;
void search(int m,int g,int a){
    int b=-1-a;
    int add[30][30]{},next[30]{};
    for(int i=0;i<m;i++){
        if(g>0){
            next[i]=i*g%m;
            for(int j=0;j<m;j++)add[i][j]=(i+j)%m;
        }else{
            // F3^2 x C2 with three invertible linear maps, fixing C2.
            int x=i%3,y=i/3%3;
            int v=g==-4?x:g==-6?((2*y)%3):(x+y)%3;
            int u=g==-6?(2*x+y)%3:(g==-8?y:(2*y)%3);
            next[i]=u+3*v+9*(i/9);
            for(int j=0;j<m;j++)
                add[i][j]=(x+j%3)%3+3*((y+j/3%3)%3)+9*((i/9+j/9)%2);
        }
    }
    if(set<int>(next,next+m).size()!=size_t(m))throw 1;
    vector<vector<int>> orbits;
    bool seen[30]{};
    for(int i=0;i<m;i++)if(!seen[i]){
        orbits.emplace_back();
        for(int j=i;!seen[j];j=next[j])seen[j]=true,orbits.back().push_back(j);
    }
    int k=int(orbits.size());
    if(k>11)throw 2;
    auto corr=[&](const Word& w,const Word& v,int h){
        int t=0;
        for(int i=0;i<m;i++)t+=z[(w[i]+6-v[add[h][i]])%6];
        return t;
    };
    set<int> sums[12];
    sums[k].insert(0);
    for(int j=k-1;j>=0;j--)for(int v:sums[j+1])for(int t:z)sums[j].insert(v+t*int(orbits[j].size()));
    map<Key,vector<Word>> left,right;
    I na=0,nb=0;
    Word w{};
    auto enumerate=[&](auto&& rec,int j,int rem,bool first)->void{
        if(j==k){
            Key key{};
            for(int h=1;h<k;h++){
                int t=corr(w,w,orbits[h][0]);
                key[h-1]=first?t:-1-t;
            }
            (first?left:right)[key].push_back(w);
            (first?na:nb)++;
            return;
        }
        for(int t=0;t<6;t++){
            int v=rem-z[t]*int(orbits[j].size());
            if(!sums[j+1].count(v))continue;
            for(int i:orbits[j])w[i]=t;
            rec(rec,j+1,v,first);
        }
    };
    enumerate(enumerate,0,a,true);enumerate(enumerate,0,b,false);
    I top=0,tested=0,hits=0;
    for(auto &[key,As]:left){
        auto it=right.find(key);
        if(it==right.end())continue;
        auto &Bs=it->second;
        top+=As.size()*Bs.size();
        for(auto &A:As)for(auto&B:Bs)for(auto&C:Bs)for(auto&D:As){
            ++tested;
            bool good=true;
            for(auto &part:orbits)if(corr(A,C,part[0])+corr(B,D,part[0])!=-1){good=false;break;}
            if(good&&++hits==1){
                for(const auto &u:{A,B,C,D}){
                    for(int i=0;i<m;i++)cerr<<u[i];
                    cerr<<" ";
                }
                cerr<<endl;
            }
        }
    }
    cout<<2*m+1<<","<<g<<","<<k<<","<<a<<","<<b<<","<<na<<","<<nb<<","<<top<<","<<tested<<","<<hits<<endl;
}
int main(){
    cout<<"n,g,orbits,alpha,beta,wordsA,wordsB,top_pairs,cross_tests,hits"<<endl;
    for(int g:{5,7,17,-4,-6,-8})search(18,g,-4+2*X);
    for(int g:{2,4,5,10,20})search(21,g,-4+3*X);
    search(30,17,-5+2*X);
}
