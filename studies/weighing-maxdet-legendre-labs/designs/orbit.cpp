// Orbit matching on (Z/p)^2 x Z/r. Allow both signs under the generator.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
int p,r,m,plus_table[50][50];
using Vec=array<int8_t,50>;
struct Row { Vec s{},corr{}; U hash=0; };
struct Pair { int i,j,next; };
int campaign;
void match(int a,int b,int c,int d,int e,set<int>& need,int cap,int minweight){
    mt19937_64 rng(664455+campaign);
    U coeff[50]={};
    for(int i=1;i<m;i++)coeff[i]=rng();
    vector<vector<int>> orb;
    vector<int> done(m);
    for(int i=0;i<m;i++) if(!done[i]){
        orb.emplace_back();
        for(int j=i; !done[j];){
            done[j]=1; orb.back().push_back(j);
            int x=j%p,y=j/p%p,z=j/(p*p);
            j=(a*x+b*y)%p+p*((c*x+d*y)%p+p*((e*z)%r));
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
                cout<<p<<" "<<r<<" "<<w;
                for(int s:{i,j,k,l}){
                    cout<<" ";for(int h=0;h<m;h++)cout<<"-0+"[1+v[s].s[h]];
                }
                cout<<endl;
            }
        }
        start=end;
    }
}
int main(int argc,char**){
    bool dense=argc>1;
    campaign=argc>3?1:0;
    if(dense){ifstream old("hits.txt"); if(!old)return 1;}
    map<int,set<int>> open;
    ifstream f("frontier.txt");string line;
    while(getline(f,line)){
        istringstream in(line);int n,w;in>>n;while(in>>w)open[n].insert(w);
    }
    vector<array<int,7>> params={
        {3,5,1,2,1,1,2},{3,5,1,2,1,1,4},{5,2,0,4,1,1,1},
        {7,1,3,0,0,3,1},{7,1,3,0,0,2,1},{7,1,3,0,0,5,1},
        {3,5,0,2,1,0,2},{3,5,0,2,1,0,4},{3,5,1,1,0,1,2},
        {5,2,0,2,1,0,1},{5,2,2,0,0,3,1},{7,1,3,0,0,4,1}
    };
    if(dense){
        ifstream old("hits.txt");
        while(getline(old,line)){
            istringstream in(line);int x,y,w;in>>x>>y>>w;open[4*x*x*y].erase(w);
        }
        params={{7,1,2,0,0,2,1},{7,1,2,0,0,4,1},{7,1,3,0,0,5,1},
                {7,1,3,0,0,2,1},{7,1,3,0,0,4,1},{7,1,3,0,0,6,1},
                {3,5,0,2,1,0,2},{3,5,0,2,1,0,4},{3,5,2,1,0,2,2},
                {3,5,1,2,1,1,1},{3,5,1,1,0,1,2},{3,5,2,1,0,2,4},
                {5,2,2,0,0,3,1},{5,2,2,0,0,2,1},{5,2,0,4,1,1,1}};
    }
    if(argc>2){
        params={{7,1,0,6,1,0,1},{7,1,3,0,0,1,1},{7,1,3,0,0,6,1},
                {7,1,6,1,0,6,1},{7,1,2,1,0,2,1},{7,1,1,1,0,1,1}};
        open[196]={176,192};
    }
    if(campaign){
        params={{3,5,0,2,1,0,4},{3,5,2,1,0,2,4},{3,5,0,2,1,0,2},{3,5,1,1,0,2,2},{3,5,2,1,0,2,1},{3,5,1,0,0,2,3},{3,5,1,2,1,1,3},{3,5,1,2,1,1,1}};
        for(string name:{"dense.txt","extra.txt"}){ifstream old(name);while(getline(old,line)){istringstream in(line);int x,y,w;in>>x>>y>>w;open[4*x*x*y].erase(w);}}
    }
    for(auto [P,R,A,B,C,D,E]:params){
        p=P;r=R;m=p*p*r;
        for(int a=0;a<m;a++)for(int b=0;b<m;b++)
            plus_table[a][b]=(a%p+b%p)%p+p*((a/p%p+b/p%p)%p+p*((a/(p*p)+b/(p*p))%r));
        if(campaign)match(A,B,C,D,E,open[4*m],8100,25);
        else if(argc>2)match(A,B,C,D,E,open[196],7200,A==0?48:44);
        else match(A,B,C,D,E,open[4*m],dense?7600:6400,dense?(p==7?(A==2?48:41):p==5?34:32):0);
    }
}
