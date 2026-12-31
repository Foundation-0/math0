// Blind one-site parity descent with short tabu memory, CPU only.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using P=array<int,3>;
P sub(P a,P b){for(int i=0;i<3;i++)a[i]-=b[i];return a;}
P normal(P d){
    int g=gcd(gcd(d[0],d[1]),d[2]);
    if(d<P{})g=-g;
    for(int &x:d)x/=g;
    return d;
}
P cross(P a,P b){
    return {a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]};
}
struct Search{
    vector<P> p;
    int n,score=0,stamp=0;
    vector<int> dir,selected,on,bad,seen,expires;
    mt19937 rng;
    explicit Search(vector<P> v):p(move(v)),n(p.size()),dir(n*n),on(n),expires(n),rng(20261227){
        map<P,int> dict;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++){
            if(p[i]==p[j])throw runtime_error("duplicate");
            auto it=dict.emplace(normal(sub(p[i],p[j])),int(dict.size()));
            dir[i*n+j]=dir[j*n+i]=it.first->second;
        }
        bad.resize(dict.size());seen.resize(dict.size());
    }
    bool spans()const{
        P a{},b{},base=p[selected.front()];
        for(int i:selected){
            auto v=sub(p[i],base);
            if(v==P{})continue;
            if(a==P{})a=v;
            else if(b==P{})b=cross(a,v);
            else if(inner_product(b.begin(),b.end(),v.begin(),0)!=0)return true;
        }
        return false;
    }
    // The loss toggles once per distinct direction from the changed site.
    template<bool apply>int delta(int i){
        int d=0;
        ++stamp;
        for(int j:selected)if(j!=i){
            int k=dir[i*n+j];
            if(seen[k]==stamp)continue;
            seen[k]=stamp;
            d+=1-2*bad[k];
            if constexpr(apply)bad[k]^=1;
        }
        return d;
    }
    void flip(int i){
        score+=delta<true>(i);
        if(on[i])selected.erase(find(selected.begin(),selected.end(),i));
        else selected.push_back(i);
        on[i]^=1;
    }
    void run(const string& name,int runs,int steps,bool control){
        map<int,int> best;
        uint64_t evaluated=0;
        vector<int> pool(n);
        iota(pool.begin(),pool.end(),0);
        int starts=0;
        for(int r=0;r<runs;r++){
            fill(expires.begin(),expires.end(),0);
            int target=control?32:12+2*(r%11);
            if(control){
                while(!selected.empty())flip(selected.back());
                int i=0,j=r;
                while(j>=33-i){j-=33-i;i++;}
                for(int k=0;k<34;k++)if(k!=i && k!=i+j+1)flip(k);
            }else{
                do{
                    while(!selected.empty())flip(selected.back());
                    int seed=4+2*((r/11)%2);
                    for(int i=0;i<seed;i++){
                        swap(pool[i],pool[i+rng()%(n-i)]);
                        flip(pool[i]);
                    }
                }while(!spans());
            }
            starts++;
            for(int t=0;t<=steps;t++){
                int size=selected.size();
                if(size>=12 && size<=32 && size%2==0 &&
                    (!best.count(size) || score<best[size]) && spans()){
                    best[size]=score;
                    if(score>0 && score<=3){
                        cout<<"NEAR "<<name<<" "<<size<<" "<<score<<"\n";
                        for(int i:selected)cout<<p[i][0]<<" "<<p[i][1]<<" "<<p[i][2]<<"\n";
                        cout<<"END\n";
                    }
                    if(score==0){
                        cout<<"WITNESS "<<size<<"\n";
                        for(int i:selected)cout<<p[i][0]<<" "<<p[i][1]<<" "<<p[i][2]<<"\n";
                        cout<<"END\n"<<flush;
                        exit(10);
                    }
                }
                if(t==steps)break;
                bool add=size<target || (size==target && size<32 && (rng()%2));
                int win=-1,mincost=1000,ties=0;
                for(int i=0;i<n;i++)if((on[i]==0)==add && expires[i]<=t){
                    evaluated++;
                    int cost=delta<false>(i);
                    if(cost<mincost){mincost=cost;ties=1;win=i;}
                    else if(cost==mincost && rng()%++ties==0)win=i;
                }
                if(win<0)throw runtime_error("no move");
                flip(win);
                expires[win]=t+3+int(rng()%7);
            }
        }
        cout<<name<<" sites="<<n<<" restarts="<<starts<<" steps="<<steps
            <<" moves_scored="<<evaluated<<" best_odd_losses";
        for(auto [size,s]:best)cout<<" "<<size<<"="<<s;
        cout<<"\n"<<flush;
    }
};
int main(int argc,char**argv){
    if(argc!=2)return 2;
    for(int mode=0;mode<8;mode++){
        vector<P> v;
        string name;
        if(mode<=2){
            int L=4+mode;
            name="cube"+to_string(L);
            for(int x=0;x<=L;x++)for(int y=0;y<=L;y++)for(int z=0;z<=L;z++)v.push_back({x,y,z});
        }else if(mode==3 || mode==4){
            name=(mode==3?"FCC_D3":"BCC");
            for(int x=-4;x<=4;x++)for(int y=-4;y<=4;y++)for(int z=-4;z<=4;z++){
                bool ok=mode==3?((x+y+z)%2==0):((x-y)%2==0 && (y-z)%2==0);
                if(ok && x*x+y*y+z*z<=20)v.push_back({x,y,z});
            }
        }else if(mode==5){
            name="hex_prism";
            for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)if(abs(x+y)<=3)
                for(int z=-2;z<=2;z++)v.push_back({x,y,z});
        }else if(mode==6){
            name="four_gap";
            for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int z:{-2,-1,1,2})v.push_back({x,y,z});
        }else{
            name="delete_two";
            ifstream in(argv[1]);P p;
            while(in>>p[0]>>p[1]>>p[2])v.push_back(p);
            if(v.size()!=34)return 2;
            for(int x=-2;x<=8;x++)for(int y=-1;y<=5;y++)for(int z=-1;z<=3;z++){
                P q{x,y,z};if(find(v.begin(),v.end(),q)==v.end())v.push_back(q);
            }
        }
        Search(move(v)).run(name,mode==7?561:440,240,mode==7);
    }
}
