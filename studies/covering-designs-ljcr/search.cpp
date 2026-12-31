#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
#include <omp.h>
using namespace std;
using Mask=uint64_t;
using Perm=vector<int>;
using Clock=chrono::steady_clock;
using VI=vector<int>;
template<class F> void subsets(Mask m,int n,F f,Mask a=0){
    if(!n){f(a);return;}
    while(__builtin_popcountll(m)>=n){
        Mask b=m&-m; m-=b;
        subsets(m,n-1,f,a|b);
    }
}
Mask act(Mask m,const Perm& p){
    Mask r=0;
    for(;m;m&=m-1) r|=Mask(1)<<p[__builtin_ctzll(m)];
    return r;
}
struct Bag{
    VI a,pos;
    explicit Bag(int n):pos(n,-1){}
    void add(int i){pos[i]=a.size();a.push_back(i);}
    void del(int i){int j=a.back();pos[j]=pos[i];a[pos[i]]=j;a.pop_back();pos[i]=-1;}
};
struct Search{
    int v,k,t,n,mul,mode,seed,steps;
    mt19937 rng;
    int pick(int n0){return rng()%n0;}
    vector<Perm> gens;
    vector<vector<Mask>> orbits;
    vector<VI> hit,choices;
    VI size;
    Search(int a,int b,int c,int d,int e,int g,int s,int h):
      v(a),k(b),t(c),n(d),mul(e),mode(g),seed(s),steps(h),rng(s){}
    void group(){
        // Modes 0, 2 and 3 use modular translations and multipliers.
        // Mode 1 adds bit rotation to binary translations, mode 4 uses
        // field multiplication, and higher modes generate a linear map.
        int copies=v/n;
        Perm p(v); iota(p.begin(),p.end(),0);
        if(mode>=5){
            for(int i=1;i<n;i*=2){
                for(int j=0;j<copies*n;j++)p[j]=j^i;
                gens.push_back(p);
            }
            mt19937 gen(mul);
            int dim=__builtin_ctz(n);
            iota(p.begin(),p.end(),0);
            for(int b=0;b<35;b++){
                int x=gen()%dim,y=gen()%dim;
                if(x!=y)for(int j=0;j<copies*n;j++)if((p[j]>>x)&1)p[j]^=1<<y;
            }
            int r=mode-5;
            for(int j=0;j<r;j++)p[n*copies+j]=n*copies+(j+1)%r;
            if(copies>1&&(mul&1))for(int j=0;j<copies*n;j++)p[j]=(p[j]+n)%(copies*n);
            gens.push_back(p);
            return;
        }
        if(mode==1||mode==4){
            for(int i=1;i<n;i*=2){
                for(int j=0;j<copies*n;j++) p[j]=j^i;
                gens.push_back(p);
            }
            if(mul>1){
                for(int j=0;j<copies*n;j++){
                    int x=j%n; p[j]=j-x+(x*2%n+x/(n/2));
                    if(mode==4){
                        int y=0;
                        for(int a=0;a<5;a++){
                            if((mul>>a)&1)y^=x;
                            x=(x*2%n) ^ ((x>=n/2)?(n==32?5:3):0);
                        }
                        p[j]=j-j%n+y;
                    }
                }
                gens.push_back(p);
            }
            return;
        }
        for(int j=0;j<copies*n;j++) p[j]=j-j%n+(j+1)%n;
        if(n>1) gens.push_back(p);
        if(mul>1){
            for(int j=0;j<copies*n;j++)
                p[j]=((j/n+(mode==2))%copies)*n+(j%n)*mul%n;
            if(mode==3) for(int j=copies*n;j<v;j++) p[j]=copies*n+(j-copies*n+1)%(v-copies*n);
            gens.push_back(p);
        }
    }
    template<class F> void partition(int d,F use){
        Mask limit=Mask(1)<<v;
        int c[65][14]={};
        for(int i=0;i<=v;i++){
            c[i][0]=1;
            for(int j=1;j<=min(i,d);j++)c[i][j]=c[i-1][j-1]+c[i-1][j];
        }
        vector<bool> seen(v<=24?limit:c[v][d]);
        
        auto fresh=[&](Mask x){
            if(v>24){
                int a=0,b=1;
                for(;x;x&=x-1)a+=c[__builtin_ctzll(x)][b++];
                x=a;
            }
            if(seen[x])return false;
            seen[x]=true;return true;
        };
        subsets(limit-1,d,[&](Mask x){
            if(!fresh(x))return;
            vector<Mask> a{x};
            for(size_t i=0;i<a.size();i++)for(auto& p:gens){
                Mask y=act(a[i],p);
                if(fresh(y))a.push_back(y);
            }
            use(a);
        });
    }
    // A column is a full block orbit. The rows of a representative
    // suffice because the group acts transitively on each row orbit.
    void setup(){
        group();
        unordered_map<Mask,int> id;
        partition(t,[&](auto& a){
            for(Mask x:a)id[x]=size.size();
            size.push_back(a.size());
        });
        choices.resize(size.size());
        VI last(size.size(),-1);
        partition(k,[&](auto& a){
            int j=hit.size();hit.emplace_back();
            subsets(a[0],t,[&](Mask x){
                int r=id.at(x);
                if(last[r]!=j){
                    last[r]=j;hit.back().push_back(r);choices[r].push_back(j);
                }
            });
            orbits.push_back(move(a));
        });
    }
    vector<Mask> solve(Clock::time_point deadline,int bound){
        setup();
        // Inverse incidence for insertions, direct incidence for deletions.
        // Increase the cost of holes that persist through several moves.
        int rows=size.size(),cols=hit.size(),cost=0;
        Bag uncovered(rows),used(cols);
        VI count(rows),weight(rows,32),tabu(cols),back(cols);
        for(int i=0;i<rows;i++)uncovered.add(i);
        vector<Mask> best;
        int cap=100000000,stall=0;
        for(int it=1;it<=steps;it++){
            if((it%32==1)&&Clock::now()>=deadline)return {};
            if(uncovered.a.empty()){
                if(cost<bound){
                    best.clear();
                    for(int j:used.a)best.insert(best.end(),orbits[j].begin(),orbits[j].end());
                    bound=cost;
                }
                cap=cost-1;stall=0;
            }
            if(cost>cap||uncovered.a.empty()){
                int drop=-1;double low=1e30;
                for(int j:used.a){
                    long long loss=0;
                    for(int r:hit[j]) if(count[r]==1)loss+=weight[r]*size[r];
                    double q=double(loss)*(1000+pick(40))/orbits[j].size();
                    if(loss&&tabu[j]>it)q+=1e10;
                    if(q<low){low=q;drop=j;}
                }
                used.del(drop);cost-=orbits[drop].size();back[drop]=it+2+pick(5);
                for(int r:hit[drop])if(!--count[r])uncovered.add(r);
                continue;
            }
            if(++stall>15000){cap+=max(1,n/2);stall=0;}
            int r=uncovered.a[pick(uncovered.a.size())];
            int add=-1;double high=-1e30;
            for(int j:choices[r]){
                long long gain=0;
                for(int z:hit[j])if(!count[z])gain+=weight[z]*size[z];
                double q=double(gain)*(1000+pick(65))/orbits[j].size();
                if(back[j]>it)q-=1e10;
                if(q>high){high=q;add=j;}
            }
            if(it%2==0)for(int z:uncovered.a)weight[z]+=2;
            if(it%1024==0)for(int& w:weight)w=32+(w-32)*8/10;
            used.add(add);cost+=orbits[add].size();tabu[add]=it+2+pick(4+used.a.size()/8);
            for(int z:hit[add])if(!count[z]++)uncovered.del(z);
        }
        return best;
    }
    string render(vector<Mask> a){
        sort(a.begin(),a.end());
        if(adjacent_find(a.begin(),a.end())!=a.end()) throw runtime_error("duplicate");
        unordered_map<Mask,bool> covered;
        ostringstream out;
        for(Mask x:a){
            if(x>>v||__builtin_popcountll(x)!=k)throw runtime_error("invalid block");
            subsets(x,t,[&](Mask z){covered[z]=true;});
            for(int i=0;i<v;i++)if((x>>i)&1)out<<i<<(x>>(i+1)?' ':'\n');
        }
        subsets((Mask(1)<<v)-1,t,[&](Mask x){if(!covered.count(x))throw runtime_error("hole");});
        return out.str();
    }
};
// The core on 38 points comes from a group search on 44 points.
vector<Mask> construct(int v) {
    Search root(44,5,3,38,29,3,37035,4000);
    auto a=root.solve(Clock::time_point::max(),1000000);
    vector<Mask> result;
    for(Mask x:a)if(__builtin_popcountll(x>>38)<=1){
        if(v==43&&(x>>43)){
            x^=Mask(1)<<43;
            x|=(~x)&(x+1);
        }
        result.push_back(x);
    }
    // Each row has two decompositions of the same set of pairs.
    const vector<vector<VI>> families={
      {{0,11,16,17},{0,15,23,37},{0,15,18},{0,11,17},{0,14,37},{0,22,27}},
      {{0,12,26,36},{0,10,25,31},{0,12,33},{0,10,34},{0,25,31},{0,26,36}},
      {{0,29,30,32},{0,20,28,35},{19,30,37},{0,28,30},{0,29,32},{0,20,35}}};
    int m=v-44,h=v-38;
    for(int i=0;i<3;i++)for(const VI& shape:families[i]){
        Mask extra=0;
        if(m==1&&shape.size()==4)extra=1;
        if(m==2&&shape.size()==3)extra=3;
        if(m==3)extra=shape.size()==4?(1<<i):(7^(1<<i));
        if(!extra)continue;
        for(int s=0;s<19;s++){
            Mask x=extra<<44;
            for(int j:shape)x|=Mask(1)<<(19*(j/19)+(j+s)%19);
            result.push_back(x);
        }
    }
    vector<VI> triples;
    if(h==5)triples={{0,1,2},{0,3,4},{1,3,4},{2,3,4}};
    if(h==6)triples={{0,2,3},{0,1,4},{1,3,4},{1,2,5},{0,3,5},{2,4,5}};
    if(h==7)for(int i=0;i<7;i++)triples.push_back({i,(i+1)%7,(i+3)%7});
    if(h==8){
        triples={{0,2,4},{0,3,5},{1,2,5},{1,3,4}};
        for(int j:{6,7})for(int i=0;i<6;i+=2)triples.push_back({i,i+1,j});
    }
    if(h==9){
        triples={{0,1,2},{3,4,5}};
        for(int j=0;j<3;j++)for(int i=0;i<3;i++)triples.push_back({i,3+(i+j)%3,6+j});
    }
    bool covered[512]={};
    auto push=[&](Mask x){
        result.push_back(x);
        subsets(x>>38,3,[&](Mask y){covered[y]=true;});
    };
    if(h==8)for(int j:{0,3})push(Mask(192+(7<<j))<<38);
    if(h==9)for(int j:{0,2,4})push(Mask(448+(3<<j))<<38);
    for(int s=0;s<19;s++){
        VI p(h),best; iota(p.begin(),p.end(),0);
        int high=-1;
        do{
            VI part;
            int score=0;
            for(auto z:triples){
                int mask=0;
                for(int j:z)mask|=1<<p[j];
                part.push_back(mask); score+=!covered[mask];
            }
            if(score>high){high=score;best=move(part);}
        }while(next_permutation(p.begin(),p.begin()+(h>=8?6:h)));
        for(int mask:best)push((Mask(mask)<<38)|(Mask(1)<<s)|(Mask(1)<<(s+19)));
    }
    return result;
}
vector<Mask> small(int v,int k){
    if(k==7&&v==20){
        Search s(20,7,5,16,2,1,37111,20000);
        return s.solve(Clock::time_point::max(),1000000);
    }
    Search s(20,8,6,16,13012,6,37012,6500);
    auto a=s.solve(Clock::time_point::max(),1000000);
    if(v==19){
        vector<Mask> link;
        for(auto x:a)if(x&1)link.push_back(x>>1);
        return link;
    }
    if(v==21)for(auto x:small(20,7))a.push_back(x|(Mask(1)<<20));
    return a;
}
// Break the orbit constraint. Store each block's row list once and
// change multiplicities only on rows touched by the proposed exchange.
vector<Mask> anneal(int v,int t,vector<Mask> a,unsigned seed,int steps,Clock::time_point end){
    mt19937 rng(seed);
    vector<Mask> rows;
    unordered_map<Mask,int> id;
    subsets((Mask(1)<<v)-1,t,[&](Mask x){id[x]=rows.size();rows.push_back(x);});
    vector<VI> inc;
    VI count(rows.size());
    Bag holes(rows.size());
    for(int i=0;i<int(rows.size());i++)holes.add(i);
    auto list=[&](Mask x){
        VI r; subsets(x,t,[&](Mask y){r.push_back(id.at(y));}); return r;
    };
    auto insert=[&](const VI& r){for(int j:r)if(!count[j]++)holes.del(j);};
    auto remove=[&](const VI& r){for(int j:r)if(!--count[j])holes.add(j);};
    for(auto x:a){inc.push_back(list(x));insert(inc.back());}
    auto best=a;
    int near=0;
    for(int i=0;i<steps;i++){
        if((i&255)==0&&Clock::now()>=end)break;
        if(holes.a.empty()){
            best=a;
            int d=-1,lo=10000000;
            for(int j=0;j<int(a.size());j++){
                int z=0;
                for(int r:inc[j])z+=count[r]==1;
                int s=z*1024+rng()%1024;
                if(s<lo){lo=s;d=j;}
            }
            remove(inc[d]);inc[d]=move(inc.back());inc.pop_back();
            a[d]=a.back();a.pop_back();near=0;
            continue;
        }
        int h=holes.a.size();
        if(h<=3&&near++==0)steps+=steps/4;
        Mask y=rows[holes.a[rng()%h]];
        int j=rng()%a.size();
        for(size_t q=0;q<a.size()&&__builtin_popcountll(y&~a[j])!=1;q++)j=(j+1)%a.size();
        Mask rest=a[j]&~y;
        int skip=rng()%__builtin_popcountll(rest);
        while(skip--)rest&=rest-1;
        Mask candidate=(a[j]^(rest&-rest))|(y&~a[j]);
        if(__builtin_popcountll(candidate)!=__builtin_popcountll(a[j]))continue;
        remove(inc[j]); auto next=list(candidate);insert(next);
        int delta=int(holes.a.size())-h;
        double temp=(h<=3?0.55:1.6)*(1.0-0.92*(i%20000)/20000.0);
        if(delta<=0||rng()<4294967296.0*exp(-delta/temp)){
            a[j]=candidate;inc[j]=move(next);
        }else{remove(next);insert(inc[j]);}
    }
    return best;
}

int main(int argc,char** argv){
    if(argc!=1&&argc!=4&&argc!=7&&argc!=10)return 2;
    if(argc==7&&string(argv[1])=="anneal"){
        int v=atoi(argv[2]),k=atoi(argv[3]),t=atoi(argv[4]);
        if(!((v>=43&&v<=47&&k==5&&t==3)||
             ((v==19||v==20)&&k==7&&t==5)||
             ((v==20||v==21)&&k==8&&t==6)))return 2;
        int seconds=atoi(argv[5]),steps=atoi(argv[6]);
        auto until=Clock::now()+chrono::seconds(seconds);
        Search s(v,k,t,1,1,0,1,1);
        auto a=v>=43?construct(v):small(v,k);
        vector<Mask> trials[2];
        #pragma omp parallel for num_threads(2)
        for(int i=0;i<2;i++)trials[i]=anneal(v,t,a,907+i,steps,until);
        for(auto& x:trials)if(x.size()<a.size())a=x;
        cout<<s.render(a);return 0;
    }
    if(argc==7)return 2;
    if(argc==4){
        // Fixed iteration counts make replay independent of elapsed time.

        int v=atoi(argv[1]),k=atoi(argv[2]),t=atoi(argv[3]);
        if(!((v>=43&&v<=47&&k==5&&t==3)||
             ((v==19||v==20)&&k==7&&t==5)||
             ((v==20||v==21)&&k==8&&t==6)))return 2;
        Search s(v,k,t,1,1,0,1,1);
        auto a=v>=43?construct(v):small(v,k);
        if(v==21)a=anneal(v,t,a,907,240000,Clock::time_point::max());
        cout<<s.render(a);
        return 0;
    }
    if(argc==10){
        Search s(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),atoi(argv[5]),
                 atoi(argv[6]),atoi(argv[7]),atoi(argv[8]));
        cout<<s.render(s.solve(Clock::time_point::max(),atoi(argv[9])));
        return 0;
    }
    int v,k,t,limit,sec,steps;
    while(cin>>v>>k>>t>>limit>>sec>>steps){
        if(v>63||k>=v||t>=k||t<1||k>12||sec==0||steps<1)return 2;
        auto until=Clock::now()+chrono::seconds(sec);
        vector<VI> jobs;
        for(int n=3;n<=v;n++){
            if(v%n>6)continue;
            if(!(n&(n-1)))for(int m:{1,2})jobs.push_back({n,m,1});
            for(int m=1;m<n;m++)if(gcd(m,n)==1){
                int a=m,ord=1;while(a!=1){a=a*m%n;ord++;}
                if(n*ord<limit/26||n*ord>limit*2)continue;
                jobs.push_back({n,m,0});
                if(m>1&&v/n>=2)jobs.push_back({n,m,2});
                if(m>1&&v%n>1)jobs.push_back({n,m,3});
            }
        }
        if(v>=32&&v<=38)for(int i:{3,5,7,9,11,13,15,17,19,21,23,25,27,29,31})
            jobs.push_back({32,i,4});
        if(v>=16&&v<24)for(int i:{3,5,7,9,11,13,15})
            jobs.push_back({16,i,4});
        if(sec<0){
            if(v<16)return 2;
            jobs.clear();
            int n=v>=32?32:16;
            for(int i=0;i<400;i++){
                int m=(i%5==0?n/2:n);
                int r=(i/2)%(v%m+1);
                jobs.push_back({m,13000+i,5+r});
            }
            until=Clock::now()+chrono::seconds(-sec);
        }else shuffle(jobs.begin(),jobs.end(),mt19937(789));
        int best=1000000;
        #pragma omp parallel for num_threads(2) schedule(dynamic,1)
        for(int i=0;i<(int)jobs.size()*2;i++){
            if(Clock::now()>=until)continue;
            auto p=jobs[i%jobs.size()];
            int seed=37000+i;
            Search s(v,k,t,p[0],p[1],p[2],seed,steps);
            auto a=s.solve(until,1000000);
            if(a.empty())continue;
            #pragma omp critical
            if((int)a.size()<best){
                best=a.size();
                cerr<<v<<' '<<k<<' '<<t<<" best "<<best<<" goal < "<<limit<<" job "<<i<<endl;
                if(best<limit){
                    string name=to_string(v)+"_"+to_string(k)+"_"+to_string(t)+"_"+to_string(best);
                    ofstream(name+".txt")<<s.render(a);
                    ofstream(name+".seed")<<v<<" "<<k<<" "<<t<<" "<<p[0]<<" "<<p[1]<<" "<<p[2]<<" "<<seed<<" "<<steps<<" 1000000\n";
                }
            }
        }
    }
}
