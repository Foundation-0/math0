// Tenth-root periodic complementary pairs, invariant under a multiplier.
// Filter sign pairs first. Index signed fifth-root PAFs exactly.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <cstdint>
#include <set>
#include <numeric>
using namespace std;
using W=array<int,32>;
using Key=array<int64_t,10>;
constexpr int64_t P=128, Q=P*P, T=P*Q, z[5]={1,P,Q,T,-1-P-Q-T};
void run(int m,int g){
    vector<int> reps;
    W pos{};pos.fill(-1);pos[0]=0;
    for(int i=1;i<m;i++)if(pos[i]<0){
        reps.push_back(i);
        for(int j=i;pos[j]<0;j=j*g%m)pos[j]=reps.size();
    }
    int k=reps.size();
    auto decode=[&](int mask,int code){
        W x{},w{};
        for(int i=1;i<=k;i++,mask>>=1,code/=5)x[i]=((mask&1)?5:0)+code%5;
        for(int i=0;i<m;i++)w[i]=x[pos[i]];
        return w;
    };
    auto paf=[&](const W &w,int sign){
        Key a{};
        for(int i=0;i<k;i++){
            int h=reps[i];
            for(int j=0;j<m;j++){
                int v=w[j],u=w[(j+h)%m];
                a[i]+=sign*(v/5==u/5?1:-1)*z[(v+10-u)%5];
            }
        }
        return a;
    };
    int patterns=0;
    vector<int> size(k);
    for(int i=1;i<m;i++)size[pos[i]-1]++;
    auto scale=[&](int mask,int u){
        int v=0;
        for(int i=0;i<k;i++)v|=((mask>>(pos[u*reps[i]%m]-1))&1)<<i;
        return v;
    };
    auto ordered=[](int a,int b){return make_pair(min(a,b),max(a,b));};
    auto reduced=[&](int i,int j){
        for(int u=1;u<m;u++)if(gcd(u,m)==1){
            int a=scale(i,u);
            if(ordered(a,scale(j,u))<ordered(i,j)||ordered(a,scale(j,m-u))<ordered(i,j))return false;
        }
        return true;
    };
    using Hist=array<int,5>;
    auto norm=[](const Hist &h){
        int a=0,b=0,c=0;
        for(int i=0;i<5;i++){
            a+=h[i]*h[i];b+=h[i]*h[(i+1)%5];c+=h[i]*h[(i+2)%5];
        }
        return (a-c)*4096+(b-c);
    };
    auto norms=[&](int mask){
        set<Hist> S{{1,0,0,0,0}};
        for(int i=0;i<k;i++){
            set<Hist> next;
            int t=(mask>>i&1)?-size[i]:size[i];
            for(Hist h:S)for(int e=0;e<5;e++)h[e]+=t,next.insert(h),h[e]-=t;
            S.swap(next);
        }
        set<int> out;
        for(const Hist &h:S)out.insert(norm(h));
        return out;
    };
    long long total=0;
    bool found=false;
    vector<Key> f;
    for(int i=0;i<(1<<k);i++)f.push_back(paf(decode(i,0),1));
    for(int i=0;i<(1<<k)&&!found;i++)for(int j=i;j<(1<<k)&&!found;j++){
        bool ok=true;
        for(int v=0;v<k;v++)if((f[i][v]+f[j][v])%5){ok=false;break;}
        if(!ok||!reduced(i,j))continue;
        ++patterns;
        set<int> S=norms(i),T0=norms(j),comp;
        for(int x:S)if(T0.count(2*m*4096-x))comp.insert(x);
        if(comp.empty())continue;
        vector<pair<Key,int>> table;
        for(bool second:{false,true}){
            int mask=second?j:i;
            Hist hist{1,0,0,0,0};
            auto enumerate=[&](auto&& rec,int t,int code)->void{
                if(t<0){
                    int value=norm(hist);
                    if(!comp.count(second?2*m*4096-value:value))return;
                    ++total;
                    if(!second){table.emplace_back(paf(decode(i,code),1),code);return;}
                    W B=decode(j,code);
                    Key val=paf(B,-1);
                    auto it=lower_bound(table.begin(),table.end(),make_pair(val,-1));
                    if(it!=table.end()&&it->first==val){
                        auto A=decode(i,it->second);
                        for(auto w:{A,B}){
                            for(int x=0;x<m;x++)cerr<<(2*w[x]+5*(w[x]/5))%10;
                            cerr<<" ";
                        }
                        cerr<<endl;found=true;
                    }
                    return;
                }
                int d=(mask>>t&1)?-size[t]:size[t];
                for(int e=0;e<((!second&&!code)?2:5)&&!found;e++){
                    hist[e]+=d;rec(rec,t-1,code*5+e);hist[e]-=d;
                }
            };
            enumerate(enumerate,k-1,0);
            if(!second)sort(table.begin(),table.end());
        }
    }
    cout<<2*m<<","<<g<<","<<k<<","<<patterns<<","<<total<<","<<found<<endl;
}
int main(){
    cout<<"n,g,nonzero_orbits,sign_pairs_seen,PAF_evaluations,found"<<endl;
    for(auto [m,g]:vector<pair<int,int>>{{17,4},{19,7},{19,18},{21,4},{21,5},{21,20},{21,2},{21,10},{23,2},{25,6},{25,7},{27,4},{27,8},{29,7},{29,12},{31,2},{31,6},{31,5}})run(m,g);
}
