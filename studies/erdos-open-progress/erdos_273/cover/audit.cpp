// Independent audit of big.rows using project.dat as the supplied projection.
// Run from this directory. All probabilities are rounded down in units of 10^-24.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>
using namespace std;
using Int = unsigned long;
using Wide = unsigned __int128;
constexpr int D=4680;
constexpr Int H=1000000000000UL;
constexpr Wide SCALE=Wide(H)*H;
void require(bool ok, const string& msg){
    if(!ok) throw runtime_error(msg);
}
Int power(Int a, Int e, Int m){
    Int t=1;
    for(;e;e/=2){
        if(e%2)t=Wide(t)*a%m;
        a=Wide(a)*a%m;
    }
    return t;
}
bool successor(Int p, Int d){
    // If a^(pd)=1 and gcd(a^d-1,n)=1 then every prime factor
    // of n=pd+1 is 1 mod p, since p is prime. Two such factors
    // are impossible as d<p.
    Int n=p*d+1;
    for(Int a=2;a<32;a++){
        Int b=power(a,d,n);
        if(power(b,p,n)!=1)return false;
        if(gcd(b+n-1,n)==1)return true;
    }
    // Rare fallback.
    for(Int k=2;k<=n/k;k++)if(n%k==0)return false;
    return true;
}
void verify(){
    ifstream input("project.dat"), old("../construction/best.txt"), ext("big.rows");
    require(input && old && ext,"open");
    vector<unsigned char> prime(10000001,1);
    prime[0]=prime[1]=0;
    for(Int i=2;i*i<prime.size();i++)if(prime[i])
        for(Int j=i*i;j<prime.size();j+=i)prime[j]=0;
    array<bool,56> misses;misses.fill(true);
    set<Int> used;
    mpz_class lcm=1;
    Int m,a;
    while(old>>m){
        require(bool(old>>a),"old file");
        require(m>=4 && m<=100000000 && a<m && used.insert(m).second,"old row");
        for(Int k=2;k*k<=m+1;k++)require((m+1)%k!=0,"old composite");
        mpz_lcm_ui(lcm.get_mpz_t(),lcm.get_mpz_t(),m);
        for(Int x=0;x<misses.size();x++)if(x%m==a)misses[x]=false;
    }
    require(old.eof() && used.size()==35443 && misses[32] && misses[55],"old checks");
    mpz_class L, holes=0, scale=mpz_class(H)*H;
    require(bool(input>>L) && L==lcm && L%D==0,"old period");
    array<Wide,D> mass{};
    Int error=0;
    for(int y=0;y<D;y++){
        mpz_class k;
        require(bool(input>>k) && k>=0 && k*D<=L,"projection");
        holes+=k;
        mpz_class t=k*scale/L;
        mass[y]=Wide(mpz_class(t/H).get_ui())*H + mpz_class(t%H).get_ui();
        error++;
    }
    string extra;
    require(!(input>>extra),"extra projection input");
    ifstream orig("../construction/best.count");
    string header, nline;
    getline(orig,header);getline(orig,nline);
    require(nline=="N="+holes.get_str(),"old count");
    Int rows=0, blocks=0, p=0, r, d, j=0, max_size=0, hit32=0;
    array<unsigned char,D> count{};
    array<bool,D+1> seen{};
    vector<int> touched;
    auto finish=[&]{
        for(int y:touched){
            // floor(mass*(p-count)/p) = mass-ceil(mass*count/p).
            mass[y]-=(mass[y]*count[y]+p-1)/p;
            error++;
            count[y]=0;
        }
        max_size=max(j,max_size);
        touched.clear();
        seen.fill(false);
        j=0;
    };
    while(ext>>r){
        require(bool(ext>>d>>a),"short extra row");
        if(r!=p){
            finish();
            require(r>p && r>4999 && r<prime.size() && prime[r],"prime order");
            require(!mpz_divisible_ui_p(L.get_mpz_t(),r),"prime divides base");
            p=r;
            blocks++;
        }
        require(2<=d && d<=D && !(d%2) && D%d==0 && !seen[d] && a<d,"divisor or duplicate");
        seen[d]=true;
        require(j<64 && successor(p,d),"row shape or successor");
        for(Int y=a;y<D;y+=d)if(mass[y] && !count[y]++)touched.push_back(y);
        if(32+j<misses.size() && (32+j)%d==a){
            if(!j && !hit32)hit32=p;
            misses[32+j]=false;
        }
        rows++;j++;
    }
    finish();
    require(ext.eof() && rows==3243591 && hit32!=0 && misses[55],"final checks");
    Wide total=0;
    for(Wide w:mass)total+=w;
    // Every factor lies in [0,1], so previously accumulated error never grows.
    Int floor12=total/H;
    require((total+error)/H==floor12,"interval spans two bins");
    cout<<"old_rows "<<used.size()<<" additional "<<rows<<" total "<<rows+used.size()<<"\n"
        <<"nonempty_primes "<<blocks<<" max_per_prime "<<max_size<<"\n"
        <<"32 covered at p="<<hit32<<" first_miss "<<distance(misses.begin(),find(misses.begin(),misses.end(),true))<<" missed_55 "<<misses[55]<<"\n"
        <<"interval denominator 10^24 lower "<<floor12;
    string rest=to_string(Int(total%H));
    cout<<string(12-rest.size(),'0')<<rest<<" width "<<error<<"\n"
        <<"floor_12 "<<floor12<<"\n";
}
int main(){
    try{verify();return 0;}
    catch(const exception& e){cerr<<"REJECT "<<e.what()<<"\n";return 1;}
}
