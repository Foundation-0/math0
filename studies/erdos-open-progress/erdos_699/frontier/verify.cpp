// Cubic case. One GNU factor line per row in valuation order.
#include <gmpxx.h>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>
#include <string>
using Z = mpz_class;
using namespace std;
const Z limit("1000000000000000000000000");
const Z cutoff("3317044064679887385961981");
unsigned long columns[81]={}, hits[81]={};
vector<bool> small(2000000,true);
void require(bool ok, const char* why) {
    if (!ok) throw runtime_error(why);
}
// Sorenson--Webster, all 13 bases, strict upper cutoff.
bool prime(const Z& p) {
    if (p<2 || p>=cutoff) return false;
    if (p<small.size()) return small[p.get_ui()];
    if (mpz_even_p(p.get_mpz_t())) return false;
    const Z m=p-1;
    const unsigned t=mpz_scan1(m.get_mpz_t(),0);
    const Z d=m>>t;
    for (int a : {2,3,5,7,11,13,17,19,23,29,31,37,41}) {
        Z y=a;
        mpz_powm(y.get_mpz_t(),y.get_mpz_t(),d.get_mpz_t(),p.get_mpz_t());
        if (y==1 || y==m) continue;
        for(unsigned k=1;k<t && y!=m;++k) y=(y*y)%p;
        if(y!=m) return false;
    }
    return true;
}
vector<Z> read_factors(const Z& N) {
    string line;
    require(bool(getline(cin,line)),"missing row");
    istringstream ss(line);
    string token;
    require(bool(ss>>token) && token==N.get_str()+":","row mismatch");
    Z prod=1, last=0;
    vector<Z> pp;
    while(ss>>token) {
        require(token.size()<=25 && token.find_first_not_of("0123456789")==string::npos,"syntax");
        Z p(token,10);
        require(p>=last && p>=3 && prod<=N,"invalid order or range");
        if(p!=last) {
            require(prime(p),"bad prime");
            pp.push_back(p);
        } else pp.back()*=p;
        prod*=p;
        last=p;
    }
    require(prod==N,"wrong product");
    return pp;
}
void row(int h,unsigned long u,const Z& n) {
    vector<Z> pp=read_factors(n-1);
    if(n<8) return;
    Z D=n-1;
    if (pp.front()==3) {D/=3; pp.erase(pp.begin());}
    vector<Z> roots{0};
    for(const Z& q:pp) {
        Z a=D/q, b;
        require(mpz_invert(b.get_mpz_t(),a.get_mpz_t(),q.get_mpz_t())!=0,"inverse");
        Z step=a*b;
        const size_t size=roots.size();
        for(size_t t=0;t<size;++t) {
            Z z=roots[t]+step;
            if(z>=D) z-=D;
            roots.push_back(z);
        }
    }
    unsigned long v=(u%3==0 && u%9!=0)?u/3:u;
    Z stop=n/2;
    for(Z j:roots) for(;j<=stop;j+=D) {
        if(j<4) continue;
        ++columns[h];
        if(mpz_divisible_ui_p(j.get_mpz_t(),v)==0) continue;
        ++hits[h];
        if (j*(j-1)*(j-2) % (u*(n-1)*(n-2))==0) {
            cerr << "residue survivor n="<<n<<" j="<<j<<endl;
            throw runtime_error("requires further carry testing");
        }
    }
}
int main() try {
    small[0]=small[1]=false;
    for(unsigned long p=2;p*p<small.size();++p)
        if(small[p]) for(unsigned long x=p*p;x<small.size();x+=p) small[x]=false;
    for (Z c : {Z(49),Z("318665857834031151167461"),cutoff,Z("3825123056546413051")})
        require(!prime(c),"primality control");
    unsigned long total=0, all=0, narrowed=0;
    cout<<"h rows j_before_u j_after_u\n";
    for(int h=2;h<=60 || (Z(1)<<h)<=limit;++h) {
        unsigned long count=0;
        for(unsigned long u=1;;u+=2) {
            Z n=Z(u)<<h;
            if((h>60 && n>limit) || 3*Z(u)*u*u>=(Z(1)<<h)) break;
            ++count;
            row(h,u,n);
        }
        total+=count; all+=columns[h]; narrowed+=hits[h];
        cout<<h<<" "<<count<<" "<<columns[h]<<" "<<hits[h]<<endl;
    }
    require(cin.peek()==EOF && !cin.bad(),"extra records or read error");
    cout<<"TOTAL "<<total<<" "<<all<<" "<<narrowed<<" survivors=0\n";
} catch(const exception& e) { cerr<<e.what()<<endl; return 1; }
