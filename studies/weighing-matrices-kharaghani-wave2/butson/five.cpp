// Three by three arrays of circulants of order 5 at phase order 12.
#include <algorithm>
#include <array>
#include <iostream>
#include <vector>
#include <map>
#include <set>
#include <cstdint>
using namespace std;
using Word=array<int,5>;
using I=int64_t;
using Paf=array<I,5>;
using Row=array<Word,3>;
using Key=array<int,3>;
constexpr I X=128,Y=X*X,Z=Y*X,z[12]={1,X,Y,Z,Y-1,Z-X,-1,-X,-Y,-Z,1-Y,X-Z};
Word transform(Word w,int u,int v,int h,int a){
    Word t{};
    for(int j=0;j<5;j++)t[j]=(v*w[(u*j+h)%5]+a+144)%12;
    return t;
}
Word canonical(Word w){
    Word best=w;
    for(int j=0;j<5;j++)best=min(best,transform(w,1,1,j,-w[j]));
    return best;
}
bool reduced(const Row &r){
    if(!is_sorted(r.begin(),r.end()))return false;
    for(int u:{1,2,3,4})for(int v:{1,5,7,11}){
        Row s{};
        for(int i=0;i<3;i++)s[i]=canonical(transform(r[i],u,v,0,0));
        sort(s.begin(),s.end());
        if(s<r)return false;
    }
    return true;
}
Paf cross(Word w,Word t){
    Paf a{};
    for(int i=0;i<5;i++)for(int j=0;j<5;j++)
        a[i]+=z[(w[j]+12-t[(i+j)%5])%12];
    return a;
}
Paf need(const Paf &x,const Paf &y){
    Paf a{};
    for(int i=0;i<5;i++)a[i]=-x[i]-y[i];
    return a;
}
bool compatible(const Row &r,const Row &s){
    return need(cross(r[0],s[0]),cross(r[1],s[1]))==cross(r[2],s[2]);
}
int main(){
    vector<Word> words;
    vector<int> label;
    map<Paf,int> ids;
    vector<Paf> keys;
    vector<vector<int>> bykey;
    for(int i=0;i<20736;i++){
        Word w{};int t=i;
        for(int j=1;j<5;j++)w[j]=t%12,t/=12;
        if(w!=canonical(w))continue;
        Paf p=cross(w,w);p[0]=0;
        if(!ids.count(p)){
            ids[p]=keys.size();keys.push_back(p);bykey.emplace_back();
        }
        int k=ids[p];
        bykey[k].push_back(words.size());words.push_back(w);label.push_back(k);
    }
    int n=keys.size();
    vector<vector<int>> mate(n,vector<int>(n,-1)),adj(n);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        auto it=ids.find(need(keys[i],keys[j]));
        if(it!=ids.end())mate[i][j]=it->second,adj[i].push_back(j);
    }
    I triples=0,reps=0,options=0,aligned=0,finished=0;
    for(int i=0;i<n;i++)for(int j:adj[i]){
        int k=mate[i][j];
        for(int a:bykey[i])for(int b:bykey[j])for(int c:bykey[k]){
            ++triples;
            Row r{words[a],words[b],words[c]};
            if(!reduced(r))continue;
            ++reps;
            map<Key,vector<Row>> good;
            for(int x:adj[i])for(int y:adj[j]){
                int l=mate[x][y];
                if(l<0||mate[k][l]<0)continue;
                for(int aa:bykey[x])for(int bb:bykey[y])for(int cc:bykey[l]){
                    ++options;
                    Paf left=cross(r[0],words[aa]);
                    map<Paf,vector<Word>> wants;
                    for(int h=0;h<5;h++)for(int f=0;f<12;f++){
                        Word B=transform(words[bb],1,1,h,f);
                        wants[need(left,cross(r[1],B))].push_back(B);
                    }
                    for(int h=0;h<5;h++)for(int f=0;f<12;f++){
                        Word C=transform(words[cc],1,1,h,f);
                        auto it=wants.find(cross(r[2],C));
                        if(it==wants.end())continue;
                        for(Word B:it->second){
                            ++aligned;good[{x,y,l}].push_back({words[aa],B,C});
                        }
                    }
                }
            }
            for(auto &[t,entries]:good){
                Key q{mate[i][t[0]],mate[j][t[1]],mate[k][t[2]]};
                auto it=good.find(q);
                if(it==good.end())continue;
                for(auto &s:entries)for(auto &u:it->second)if(compatible(s,u)){
                    if(++finished==1)for(auto &row:{r,s,u}){
                        for(auto &w:row){for(int v:w)cerr<<hex<<v;cerr<<" ";}
                        cerr<<dec<<endl;
                    }
                }
            }
        }
    }
    cout<<"words,keys,triples,representatives,options,aligned,successes"<<endl;
    cout<<words.size()<<","<<keys.size()<<","<<triples<<","<<reps<<","<<options<<","<<aligned<<","<<finished<<endl;
}
