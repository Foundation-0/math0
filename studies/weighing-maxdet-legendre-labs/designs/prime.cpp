// Orbit matching on (Z/p)^2 x Z/r. Allow both signs under the generator.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int p,r,m,plus_table[120][120];
using Vec=array<int8_t,120>;
struct Row { Vec s{},corr{}; U hash=0; };
struct Pair { int i,j,next; };
int campaign;
void match(int a,int b,int c,int d,int e,set<int>& need,int cap,int minweight){
    mt19937_64 rng(664455+campaign);
    U coeff[120]={};
    for(int i=1;i<m;i++)coeff[i]=rng();
    vector<vector<int>> orb;
    vector<int> done(m);
    for(int i=0;i<m;i++) if(!done[i]){
        orb.emplace_back();
        for(int j=i; !done[j];){
            done[j]=1; orb.back().push_back(j);
            
            j=e*j%r;
        }
    }
    if(orb.size()>17)return;
    vector<Row> v;
    set<Vec> seen;
    Row t;
    for(int sign:{1,-1}){
        auto rec=[&](auto&& self,int j,bool zero,int zeros)->void{
            if(zeros>m-minweight)return;
            if(j==(int)orb.size()){
                int sum=accumulate(t.s.begin(),t.s.end(),0);
                if(sum*sum>4*m)return;
                t.hash=0;
                for(auto& o:orb){
                    int h=0; for(int k=0;k<m;k++)h+=t.s[k]*t.s[plus_table[o[0]][k]];
                    for(int i:o)t.corr[i]=h,t.hash+=coeff[i]*U(h);
                }
                if(seen.insert(t.corr).second)v.push_back(t);
                return;
            }
            for(int x=zero?0:-1;x<=1;x++){
                if(x && sign<0 && (orb[j].size()&1)) continue;
                int y=x;
                for(int k:orb[j]) t.s[k]=y,y*=sign;
                self(self,j+1,zero&&!x,zeros+(x?0:orb[j].size()));
            }
        };
        rec(rec,0,true,0);
    }
    cerr<<4*m<<' '<<a<<b<<c<<d<<e<<" orbits "<<orb.size()<<" distinct "<<v.size()<<endl;
    shuffle(v.begin(),v.end(),rng);
    int n=min((int)v.size(),cap);
    constexpr int S=1<<22;
    vector<int> head(S,-1);
    vector<Pair> cache; cache.reserve(S);
    // Store a strip of the triangular sums table. Hash only for lookup.
    for(int start=0;start<n && !need.empty();){
        int end=min(n,start+S/n);
        fill(head.begin(),head.end(),-1);
        cache.clear();
        for(int i=start;i<end;i++)for(int j=i;j<n;j++){
            int pos=(v[i].hash+v[j].hash)&(S-1);
            cache.push_back({i,j,head[pos]}); head[pos]=int(cache.size())-1;
        }
        for(int k=start;k<n;k++)for(int l=k;l<n;l++){
            U z=0-v[k].hash-v[l].hash;
            for(int u=head[z&(S-1)];u>=0;u=cache[u].next){
                auto [i,j,next]=cache[u];
                if(j>k || v[i].hash+v[j].hash!=z)continue;
                int w=v[i].corr[0]+v[j].corr[0]+v[k].corr[0]+v[l].corr[0];
                if(!need.count(w))continue;
                bool ok=true;
                for(int h=1;h<m;h++)
                    if(v[i].corr[h]+v[j].corr[h]+v[k].corr[h]+v[l].corr[h])ok=false;
                if(!ok)continue;
                need.erase(w);
                cout<<1<<" "<<r<<" "<<w;
                for(int s:{i,j,k,l}){
                    cout<<" ";for(int h=0;h<m;h++)cout<<"-0+"[1+v[s].s[h]];
                }
                cout<<endl;
            }
        }
        start=end;
    }
}

int main(){
    for(int len:{41,43,53,61,67,73,79,89,97,101,103,109,113}){
        r=m=len; p=1;
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)plus_table[i][j]=(i+j)%m;
        set<int> need;
        if(m==41)need={135,140,145,149,155,156,157,158,159,160};
        else if(m==43)need={167,168};
        else for(int w=2*m+1;w<4*m-2;w++){
            bool prime=true;
            for(int d=2;d*d<=w;d++)if(w%d==0)prime=false;
            if(prime&&w%4==3)need.insert(w);
        }
        for(int ord=m-1;ord>=3;ord--)if((m-1)%ord==0&&(m-1)/ord<=14){
            int g=2;
            for(;g<m;g++){
                int s=1,i=0;
                do{s=(s*g)%m;i++;}while(s!=1);
                if(i==ord)break;
            }
            if((m-1)/ord<3)continue;
            if(m==43&&ord==3)continue;
            match(0,0,0,0,g,need,5100,(m-1)/ord>11?m/2:0);
        }
    }
}
