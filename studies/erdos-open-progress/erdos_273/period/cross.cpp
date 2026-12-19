#include <bits/stdc++.h>
using namespace std;
using Z=__int128_t;
using U=int64_t;
constexpr U cap=100000000000000LL;
constexpr int sieve=16000000;
static bool composite[sieve+1];
static vector<int> primes;
static constexpr int wheel=3*5*7*11*13*17;
static bool blocked[wheel];
bool admit(U m) {
    if(m<4 || (m&1))return false;
    if(m<sieve)return !composite[m+1];
    if(blocked[(m+1)%wheel])return false;
    for(int i=7;primes[i]<160;i++)if((m+1)%primes[i]==0)return false;
    return true;
}
struct Cell { U d, mass; };
struct Box {
    U volume=1, scale=1, sum=0, square=1;
    vector<Cell> table{{1,1}};
    vector<int> shape;
    bool safe(int start) const {
        const U prec=1000000000;
        U budget=(Z(scale-sum)*prec-1)/scale;
        U moment=(Z(square)*prec+scale-1)/scale;
        U size=volume;
        for(int k=start;;k++){
            U l=primes.at(k);
            if(size>cap/l)return true;
            size*=l;
            U sq=(l-1)*(l-1);
            U den=sq*(l*l-1);
            U cost=(Z(moment)*l*l+den-1)/den;
            if(cost>budget)return false;
            budget-=cost;
            U h=sq*(l+1);
            moment+=(Z(moment)*l*(6*l-2)+h-1)/h;
        }
    }
    U score(U prime,U power, U threshold) const {
        vector<U> coefficients;
        coefficients.reserve(table.size());
        for(Cell x:table){
            U b=0;
            if(prime==2 || !(x.d&1))
              for(U z=power;z>1;z/=prime)
                if(admit(x.d*z))b+=power/z;
            coefficients.push_back(b);
        }
        U stride=1;
        for(int len:shape){
            size_t i=0;
            while(i<coefficients.size()){
                i+=stride;
                size_t stop=i+(len-1)*stride;
                for(;i<stop;i++)coefficients[i]+=coefficients[i-stride];
            }
            stride*=len;
        }
        U cost=0;
        for(size_t j=0;j<coefficients.size();j++)
            if(coefficients[j]>threshold)
                cost+=(coefficients[j]-threshold)*table[j].mass;
        return cost;
    }
};
static U hits=0,largest=0,at=0;
void traverse(const Box& u, int index){
    for(int k=index;k<(int)primes.size();k++){
        U p=primes[k];
        if(p>cap/u.volume || (!index&&k))return;
        if(p>3 && u.safe(k))return;
        if(p>12000)throw 1;
        U t=(p<=3?0:(p-1)/2);
        int width=1;
        for(U z=p;z<=cap/u.volume;z*=p){
            width++;
            U d=z-t*(z/p);
            Box v;
            v.volume=u.volume*z;
            v.scale=u.scale*d;
            v.sum=d*u.sum+u.score(p,z,z-d);
            if(v.sum>=v.scale){
                cerr<<"insufficient at "<<v.volume<<"\n";
                throw 2;
            }
            hits++;
            U b=Z(v.sum)*10000000000000LL/v.scale;
            if(b>largest){largest=b;at=v.volume;}
            if(v.volume>cap/primes.at(k+1))continue;
            v.shape=u.shape;
            v.shape.insert(v.shape.begin(),width);
            v.table.clear();
            v.table.reserve(u.table.size()*width);
            U factor=0;
            for(Cell c:u.table){
                U tail=d;
                U h=0;
                for(U r=1;r<=z;r*=p){
                    U next=z/r/p;
                    v.table.push_back({c.d*r,c.mass*(tail-next)});
                    U choices=h+(p!=2);
                    if(c.d==1)factor+=choices*choices*(tail-next);
                    ++h;
                    tail=next;
                }
            }
            v.square=u.square*factor;
            traverse(v,k+1);
        }
    }
    throw 3;
}
int main(){
    for(int i=2;i<=sieve;i++)if(!composite[i]){
        if(i<=13000)primes.push_back(i);
        for(U j=U(i)*i;j<=sieve;j+=i)composite[j]=true;
    }
    for(int i=0;i<wheel;i++)for(int q:{3,5,7,11,13,17})
      if(i%q==0)blocked[i]=true;
    traverse(Box(),0);
    cout<<"Confirmed up to "<<cap<<" nonroot prefixes "<<hits<<" peak "<<at<<" floor in 10^-13 units "<<largest<<"\n";
}
