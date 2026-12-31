// Cyclic controller with arbitrary offsets and a cyclic voltage group.
// (i,x)(j,y)=(i+j,x+r^i*y). Generator number i*m+x.
#include <bits/stdc++.h>
using namespace std;
using Row=vector<int>;
using U=uint16_t;
int b,m,r,d,n;
vector<U> R,inv;
Row singles,pairs;
mt19937 rng;
int pick(int t){return (uint64_t(rng())*t)>>32;}
void setup(){
    n=b*m;
    R.resize(n*n);inv.resize(n);singles.clear();pairs.clear();
    int a=1;
    for(int i=0;i<b;i++){
        for(int x=0;x<m;x++)for(int j=0;j<b;j++)for(int y=0;y<m;y++){
            int u=i*m+x,v=j*m+y,w=((i+j)%b)*m+(x+a*y)%m;
            R[v*n+u]=w;if(!w)inv[u]=v;
        }
        a=a*r%m;
    }
    if(a!=1)throw runtime_error("action");
    for(int i=1;i<n;i++){
        if(inv[i]==i)singles.push_back(i);
        if(i<inv[i])pairs.push_back(i);
    }
}
using Set=array<int,14>;
alignas(64) unsigned char seen[1280];
int score(const Set&s){
    int t=0,xy[211];xy[t++]=0;
    memset(seen,0,sizeof(seen));
    for(int i=0;i<d;i++){
        xy[t++]=s[i];auto p=R.data()+s[i]*n;
        for(int j=0;j<d;j++)xy[t++]=p[s[j]];
    }
    for(int j=0;j<t;j++)seen[xy[j]]=1;
    for(int i=0;i<d;i++){
        auto p=R.data()+s[i]*n;
        for(int j=1;j<t;j++)seen[p[xy[j]]]=1;
    }
    return n-accumulate(seen,seen+((n+63)&~63),0);
}
void walk(int limit){
    setup();rng.seed(10000*d+97*b+1117*m+31*r);
    int best=n,trials=0;
    Set sol{};
    while(trials<limit&&best){
        int h=d%2;
        if((int)singles.size()<h)break;
        if((int)singles.size()>=h+2&&pick(4)==0)h+=2;
        int k=(d+h)/2;
        Set s{},tenure{};
        auto replace=[&](Set& a,int j){
            auto& pool=(j<h?singles:pairs);
            if(j<h&&(int)singles.size()<=h&&a[j])return false;
            for(int u=0;u<40;u++){
                int g=pool[pick(pool.size())];
                if(find(a.begin(),a.begin()+d,g)!=a.begin()+d)continue;
                a[j]=g;if(j>=h)a[j+k-h]=inv[g];return true;
            }
            return false;
        };
        for(int j=0;j<k;j++)if(!replace(s,j))throw runtime_error("selection");
        for(int it=0;it<90&&trials<limit&&best;it++){
            int cost=n+1,pos=-1;Set next{};
            for(int t=0;t<52&&trials<limit&&best;t++){
                int j=pick(k);
                if(tenure[j]>it)continue;
                Set a=s;
                if(!replace(a,j))continue;
                int z=score(a);trials++;
                if(z<cost){cost=z;next=a;pos=j;}
                if(z<best){best=z;sol=a;}
            }
            if(pos>=0){tenure[pos]=it+1+pick(3);s=next;}
        }
    }
    cout<<d<<','<<b<<','<<m<<','<<r<<','<<trials<<','<<best;
    for(int j=0;j<d;j++)cout<<','<<sol[j];
    cout<<endl;
}
int main(int argc,char**argv){
    if(argc!=2&&argc!=3&&argc!=4)return 2;
    cout<<"degree,b,m,r,trials,missing,labels..."<<endl;
    if(argc==4){
        while(cin>>d>>b>>m>>r){
            if(d<8||d>14||b*m<250||b*m>1200||(d%2&&b*m%2)||m<3||r<2||r>=m)return 3;
            walk(atoi(argv[1]));
        }
        return 0;
    }
    int floors[]={0,0,0,0,0,0,108,168,253,294,406,486,654,702,1053};
    for(int deg: (argc==2?Row{10,11}:Row{9,8,13,12})){
        d=deg;
        for(b=4;b<=24;b++)for(m=floors[d]/b+1;m*b<=floors[d]*1.085;m++){
            if(d%2&&m*b%2)continue;
            for(r=2;r<m;r++){
                int k=1,a=r;bool least=true;
                while(k<b&&a!=1){
                    k++;a=a*r%m;
                    if(gcd(k,b)==1&&a<r)least=false;
                }
                if(a!=1||b%k||k<3||!least)continue;
                walk(atoi(argv[1]));
            }
        }
    }
}
