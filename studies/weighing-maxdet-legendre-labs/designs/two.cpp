// Compare periodic correlations of ternary orbit words with their negatives.
// Applies to single and double circulants. All n in this run are odd.
#include <bits/stdc++.h>
using namespace std;
using Key=array<signed char,50>;
int main(){
    for(int m=13;m<=99;m+=2){
        set<int> found;
        for(int g=2;g<m;g++){
            if(gcd(g,m)!=1)continue;
            vector<vector<int>> orb;vector<int> seen(m);
            for(int i=0;i<m;i++) if(!seen[i]){
                orb.emplace_back();
                for(int j=i;!seen[j];j=g*j%m)seen[j]=1,orb.back().push_back(j);
            }
            if(orb.size()>10)continue;
            map<Key,map<int,string>> store;
            for(int sign:{1,-1}){
                vector<int> s(m);
                auto rec=[&](auto&& self,int t,bool empty)->void{
                    if(t==(int)orb.size()){
                        if(empty)return;
                        int sum=accumulate(s.begin(),s.end(),0);
                        if(sum*sum>2*m)return;
                        Key h{},neg{};
                        int w=0; string v;
                        for(int i:s) v+="-0+"[1+i],w+=i*i;
                        for(int k=1;k<=m/2;k++){
                            for(int j=0;j<m;j++) h[k]+=s[j]*s[(j+k)%m];
                            neg[k]=-h[k];
                        }
                        if(h==Key{}&&w>m/2&&found.insert(-w).second)
                            cout<<m<<' '<<w<<' '<<v<<'\n';
                        if(store.count(neg))for(auto& [w2,v2]:store[neg]){
                            if(w+w2>m&&found.insert(w+w2).second)
                                cout<<2*m<<' '<<w+w2<<' '<<v<<' '<<v2<<'\n';
                        }
                        store[h][w]=v;
                        return;
                    }
                    for(int x=empty?0:-1;x<=1;x++){
                        if(x&&sign<0&&orb[t].size()%2)continue;
                        int y=x;for(int i:orb[t])s[i]=y,y*=sign;
                        self(self,t+1,empty&&x==0);
                    }
                };
                rec(rec,0,true);
            }
        }
    }
}
