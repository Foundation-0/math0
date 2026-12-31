// Prime-phase 3 by 3 circulant blocks. All words fixed by one common multiplier.
#include <algorithm>
#include <array>
#include <map>
#include <vector>
#include <iostream>
#include <cstdint>
#include <unordered_map>
using namespace std;
using Word=array<int,21>;
using Key=array<int64_t,11>;
using Row=array<Word,3>;
using I=int64_t;
using U=uint64_t;
void search(int m,int q,int g){
    Word orbit{};
    vector<int> reps{0};
    for(int i=1;i<m;i++)if(!orbit[i]){
        for(int t=i;!orbit[t];t=t*g%m)orbit[t]=reps.size();
        reps.push_back(i);
    }
    int k=int(reps.size()),bound=1;
    for(int i=1;i<k;i++)bound*=q;
    I z[7]{};
    for(int i=0;i<q-1;i++)z[i]=I(1)<<(7*i),z[q-1]-=z[i];
    auto corr=[&](const Word &u,const Word &v,int h){
        I s=0;
        for(int i=0;i<m;i++)s+=z[(u[i]+q-v[(i+h)%m])%q];
        return s;
    };
    auto compatible=[&](const Row &r,const Row &s){
        for(int h:reps)
            if(corr(r[0],s[0],h)+corr(r[1],s[1],h)+corr(r[2],s[2],h))return false;
        return true;
    };
    vector<Key> keys;
    vector<vector<Word>> words;
    map<Key,int> ids;
    for(int i=0;i<bound;i++){
        Word t{},w{};
        int a=i;
        for(int j=1;j<k;j++)t[j]=a%q,a/=q;
        for(int j=0;j<m;j++)w[j]=t[orbit[j]];
        Key y{};
        for(int j=1;j<k;j++)y[j]=corr(w,w,reps[j]);
        if(!ids.count(y))ids[y]=keys.size(),keys.push_back(y),words.emplace_back();
        words[ids[y]].push_back(w);
    }
    int n=keys.size();
    vector<map<int,int>> adj(n);
    vector<U> sig;
    unordered_map<U,vector<int>> index;
    for(int i=0;i<n;i++){
        U v=0;
        for(I d:keys[i])v=v*0x9e3779b97f4a7c15ULL+U(d);
        sig.push_back(v);index[v].push_back(i);
    }
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        auto it=index.find(-sig[i]-sig[j]);
        if(it==index.end())continue;
        for(int t:it->second){
            bool good=true;
            for(int v=1;v<k;v++)if(keys[i][v]+keys[j][v]+keys[t][v])good=false;
            if(good)adj[i][j]=adj[j][i]=t;
        }
    }
    auto add=[&](Word w,int x){for(int i=0;i<m;i++)w[i]=(w[i]+x)%q;return w;};
    I tops=0,second=0,joined=0,last=0,hits=0;
    for(int i=0;i<n;i++)for(auto [j,k0]:adj[i])if(i<=j&&j<=k0)
        for(auto&a:words[i])for(auto&b:words[j])for(auto&c:words[k0]){
            Row r{a,b,c};
            ++tops;
            map<array<int,3>,vector<Row>> good;
            for(auto [x,v]:adj[i])for(auto [y,w]:adj[j]){
                auto it=adj[x].find(y);
                if(it==adj[x].end()||!adj[k0].count(it->second))continue;
                int t=it->second;
                for(auto&d:words[x])for(auto&e:words[y])for(auto&f:words[t])
                    for(int u=0;u<q;u++)for(int h=0;h<q;h++){
                        ++second;
                        Row s{d,add(e,u),add(f,h)};
                        if(compatible(r,s))good[{x,y,t}].push_back(s),++joined;
                    }
            }
            for(auto &[t,rows]:good){
                auto it=good.find({adj[i].at(t[0]),adj[j].at(t[1]),adj[k0].at(t[2])});
                if(it==good.end())continue;
                for(auto &s:rows)for(auto &u:it->second){
                    ++last;
                    if(compatible(s,u)&&++hits==1)for(auto row:{r,s,u}){
                        for(auto w:row){
                            for(int h=0;h<m;h++)cerr<<w[h];
                            cerr<<" ";
                        }
                        cerr<<endl;
                    }
                }
            }
        }
    cout<<3*m<<","<<q<<","<<g<<","<<bound<<","<<n<<","<<tops<<","<<second<<","<<joined<<","<<last<<","<<hits<<endl;
}
int main(){
    cout<<"n,q,g,words,keys,top,second_tests,joined,final_tests,hits"<<endl;
    for(auto [m,q,g]:vector<array<int,3>>{{10,5,3},{10,5,9},{13,3,3},{13,3,4},{13,3,5},{13,3,12},{14,3,3},{14,3,9},{14,3,13},{14,7,3},{14,7,9},{19,3,7},{19,3,8},{19,3,18},{20,3,3},{20,3,13},{20,5,3}})search(m,q,g);
}
