// Exact quotient joins followed by orbit swaps preserving the two marginals.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using V=vector<int>;
using P=array<V,2>;
using Groups=vector<V>;
constexpr int M=200, K=100;
uint64_t state=286116375;
unsigned pick(unsigned m){
    state^=state<<7;state^=state>>9;
    return unsigned(state%m);
}
Groups orbits(int n,int g,bool signed_action){
    V seen(n);
    Groups u;
    for(int i=0;i<n;i++)if(!seen[i]){
        V b;
        int j=i;
        while(!seen[j]){
            seen[j]=1;b.push_back(j);
            if(signed_action && !seen[(n-j)%n]){
                seen[(n-j)%n]=1;b.push_back((n-j)%n);
            }
            j=j*g%n;
        }
        u.push_back(b);
    }
    return u;
}
V paf(const V& row){
    int d=int(row.size());
    V out(d/2+1);
    for(int i=0;i<=d/2;i++)for(int j=0;j<d;j++)out[i]+=row[j]*row[(i+j)%d];
    return out;
}
struct Context {
    int n,d,g,q,k,m,steps,reps,limit;
    Groups blocks,classes;
    vector<P> seeds;
    long long leaves=0,nodes=0,hits=0,walks=0,eval=0;
    int best=100000000;
    P chosen,record;
    // q on the quotient may impose extra symmetry on the seed only.
    void generate(){
        classes=orbits(d,q,false);
        blocks=orbits(n,g,false);
        V vals(d),bc;
        map<V,V> table;
        int target=m*(k-1),ceiling=target+k+1-k*k/d;
        auto dfs=[&](auto& rec,int j,int sum,int energy,int left)->void{
            if(++nodes>120000000 || int(seeds.size())>=limit || leaves>=3000000)return;
            if(left==0){
                if(sum)return;
                ++leaves;
                V a=paf(vals),b=a;
                for(int& x:b)x=target-x;
                b[0]+=k+1;
                table[a]=vals;
                auto pos=table.find(b);
                if(pos!=table.end()){
                    ++hits;
                    seeds.push_back({vals,pos->second});
                }
                return;
            }
            const V& group=classes[j];
            int h=int(group.size());
            for(int t=0;t<=m;t++){
                int u=sum-h*t,v=energy+h*t*t;
                if(u<0 || u>(left-h)*m || v>ceiling || (ceiling-v)*(left-h)<u*u)continue;
                for(int i:group) vals[i]=t;
                rec(rec,j+1,u,v,left-h);
            }
        };
        dfs(dfs,0,k,0,d);
    }
    bool populate(const P& seed,int X[2][M],Groups& pools){
        map<V,V> types;
        for(int i=0;i<int(blocks.size());i++){
            V shape(d);
            for(int j:blocks[i])shape[j%d]++;
            types[shape].push_back(i);
        }
        for(int r=0;r<2;r++){
            V left=seed[r];
            // Each bin is a set of same-sized orbits with identical projection.
            // For this run all nonsingleton bins have disjoint projection
            // except possibly with the center. A subset-sum DP handles ties.
            set<int> seen;
            for(const auto& [shape,pool]:types){
                int u=int(find_if(shape.begin(),shape.end(),[](int t){return t>0;})-shape.begin());
                if(!seen.insert(u).second)continue;
                V candidates;
                for(const auto& [v,b]:types)if(v[u])candidates.insert(candidates.end(),b.begin(),b.end());
                for(int i=int(candidates.size());i>1;i--)swap(candidates[i-1],candidates[pick(i)]);
                int count=left[u];
                V prev(count+1,-1),idx(count+1,-1);
                prev[0]=0;
                for(int i:candidates){
                    int step=count_if(blocks[i].begin(),blocks[i].end(),[&](int x){return x%d==u;});
                    for(int z=count;z>=step;z--)if(prev[z-step]>=0 && prev[z]<0){
                        prev[z]=z-step;idx[z]=i;
                    }
                }
                if(prev[count]<0)return false;
                while(count){
                    for(int j:blocks[idx[count]]){
                        X[r][j]=1;
                        --left[j%d];
                    }
                    count=prev[count];
                }
            }
            if(any_of(left.begin(),left.end(),[](int v){return v!=0;}))return false;
        }
        for(const auto& [shape,pool]:types)if(pool.size()>1)pools.push_back(pool);
        return !pools.empty();
    }
    void walk(P seed){
        int X[2][M]={},till[2][M]={};
        Groups pools;
        if(!populate(seed,X,pools))return;
        ++walks;
        auto lags=orbits(n,g,true);
        int h=int(lags.size())-1;
        int val[K]={},dist[M]={},lag[K]={};
        for(int j=1;j<=h;j++){
            int s=lag[j]=lags[j][0];
            dist[s]=dist[n-s]=j; // Only count a pair at the scored representative.
            val[j]=1-k;
            for(auto& row:X)for(int b=0;b<n;b++)val[j]+=row[b]*row[(b+s)%n];
        }
        auto capture=[&](int c){
            if(c<best){
                best=c;chosen=seed;
                for(int r=0;r<2;r++)record[r]=V(X[r],X[r]+n);
            }
        };
        int cost=0;
        for(int j=1;j<=h;j++)cost+=val[j]*val[j];
        capture(cost);
        for(int step=1;step<=steps&&best;step++){
            int u=-1,v=-1,side=0,score=10000000;
            int after[K];
            for(int sample=0;sample<96;sample++){
                int r=pick(2);auto& pool=pools[pick(pools.size())];
                int a=pool[pick(pool.size())],b=pool[pick(pool.size())];
                if(X[r][blocks[a][0]]==X[r][blocks[b][0]])continue;
                if(!X[r][blocks[a][0]])swap(a,b);
                int test[K];
                memcpy(test,val,sizeof(val));
                for(int sign:{-1,1}){
                    for(int x:blocks[sign<0?a:b]){
                        for(int j=1;j<=h;j++){
                            int y=x+lag[j],z=x-lag[j];
                            test[j]+=sign*(X[r][y<n?y:y-n]+X[r][z<0?z+n:z]);
                        }
                    }
                }
                for(int i:{a,b})for(int x:blocks[i])for(int y:blocks[i])
                    if(x<y)++test[dist[y-x]];
                for(int x:blocks[a])for(int y:blocks[b])--test[dist[abs(y-x)]];
                int c=0;
                for(int j=1;j<=h;j++)c+=test[j]*test[j];
                ++eval;
                if((till[r][a]>step||till[r][b]>step)&&c>=best)continue;
                if(c<score || (c==score&&!pick(4))){
                    score=c;u=a;v=b;side=r;
                    memcpy(after,test,sizeof(test));
                }
            }
            if(u<0)continue;
            for(int j:blocks[u])X[side][j]=0;
            for(int j:blocks[v])X[side][j]=1;
            till[side][u]=step+3+pick(6);
            till[side][v]=step+3+pick(6);
            memcpy(val,after,sizeof(val));capture(score);
        }
    }
    void run(){
        if(n%d || gcd(g,n)!=1 || gcd(q,d)!=1 || n>M)throw invalid_argument("job");
        k=n/2;m=n/d;generate();
        for(int i=0;i<reps&&best&&!seeds.empty();i++)walk(seeds[pick(seeds.size())]);
        cout<<n<<' '<<d<<' '<<g<<' '<<q<<' '<<leaves<<' '<<hits<<' '<<walks<<' '<<eval<<' ';
        if(!walks){cout<<"empty"<<endl;return;}
        cout<<best;
        for(int r=0;r<2;r++){
            cout<<' ';
            for(int x:record[r])cout<<"+-"[x];
        }
        cout<<endl;
    }
};
int main(){
    while(true){
        Context c;
        if(!(cin>>c.n>>c.d>>c.g>>c.q>>c.limit>>c.reps>>c.steps))break;
        c.run();
    }
}
