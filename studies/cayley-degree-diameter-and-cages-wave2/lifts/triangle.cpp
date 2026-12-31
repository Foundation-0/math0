// K3 with k parallel edges between each pair of vertices. The deck is C_m.
// Edge labels on the three forward links are A, r A and r^2 A.
// If requested, the central involution adds a matching in each fiber.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
using namespace std;
using Label = array<int,7>;
mt19937 rng(133731);
int pick(int n) {return (uint64_t(rng())*n)>>32;}
int m,r;
int reduce(int a){return a>=m?a-m:a;}
int neg(int a){return a==0?0:m-a;}
template<int K,bool odd> int score(const Label &a){
    alignas(64) unsigned char z[384]={},y[384]={};
    Label b,c;
    for (int j=0;j<K;j++){b[j]=a[j]*r%m;c[j]=b[j]*r%m;}
    for (int i=0;i<K;i++) {
        if(odd)y[reduce(a[i]+m/2)]=1;
        for(int j=0;j<K;j++){
            int u=reduce(a[i]+m-a[j]),v=reduce(b[i]+m-b[j]),w=reduce(c[i]+m-c[j]);
            int t=neg(reduce(c[i]+b[j])),h=reduce(a[i]+b[j]);
            z[u]=z[w]=y[t]=1;
            if(odd){z[reduce(u+m/2)]=z[reduce(w+m/2)]=y[reduce(t+m/2)]=1;}
            for(int k=0;k<K;k++){
                int e=reduce(h+c[k]);z[e]=z[neg(e)]=1;
                y[reduce(a[k]+v)]=y[reduce(a[k]+w)]=1;
                if(k>=i)y[reduce(a[k]+u)]=1;
            }
        }
    }
    int nz=accumulate(z,z+384,0),ny=accumulate(y,y+384,0);
    return (m-nz)+2*(m-ny);
}
template<int K,bool odd> void hunt(int trials) {
    constexpr int d=K*2+odd;
    int best=m*3,used=0;
    Label sol{};
    while(used<trials&&best){
        Label a{};
        for(int i=0;i<K;i++){
            do{a[i]=pick(m);}while(find(a.begin(),a.begin()+i,a[i])!=a.begin()+i);
        }
        int rec=3*m;
        for(int it=0;it<140&&used<trials&&best;it++){
            int j=pick(K),v=3*m,alt=a[j];
            for(int n=0;n<48&&used<trials;n++){
                int b=pick(m);
                if(find(a.begin(),a.begin()+K,b)!=a.begin()+K) continue;
                a[j]=b;
                int w=score<K,odd>(a);used++;
                if(w<v){v=w;alt=b;}
                if(w<best){best=w;sol=a;}
                if(!w)break;
            }
            a[j]=alt;rec=min(rec,v);
        }
    }
    cout<<d<<','<<m<<','<<r<<','<<used<<','<<best;
    for(int i=0;i<K;i++)cout<<','<<sol[i];
    cout<<endl;
}
int main(int argc,char**argv){
    if(argc!=2)return 1;
    int trials=atoi(argv[1]);
    cout<<"degree,m,r,trials,missing,labels..."<<endl;
    for(int d:{14,12,10,8,13,11,9,7,6}){
        int t[]={0,0,0,0,0,0,108,168,253,294,406,486,605,680,873};
        for(m=t[d]/3+1;m*3<=t[d]*1.205&&m<=384;m++){
            if(d%2&&m%2)continue;
            for(r=2;r<m;r++){
                if((r*r*r)%m!=1||r*r%m<r)continue;
                rng.seed(d*1000000+m*1000+r);
                switch(d){
                    case 6:hunt<3,false>(trials);break;
                    case 7:hunt<3,true>(trials);break;
                    case 8:hunt<4,false>(trials);break;
                    case 9:hunt<4,true>(trials);break;
                    case 10:hunt<5,false>(trials);break;
                    case 11:hunt<5,true>(trials);break;
                    case 12:hunt<6,false>(trials);break;
                    case 13:hunt<6,true>(trials);break;
                    case 14:hunt<7,false>(trials);break;
                }
            }
        }
    }
    return 0;
}
