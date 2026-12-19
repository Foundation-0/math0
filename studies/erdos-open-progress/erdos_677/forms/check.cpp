// Independent verification of the quadratic-form certificates.
// g++ -std=c++20 -O3 -Wall -Wextra check.cpp -lgmpxx -lgmp -o check
// Run ./check in this directory, or ./check k to restrict to one k.
#include <algorithm>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>

namespace {
using Z = mpz_class;
using U = unsigned long;
using Ratio = std::pair<U,U>;
void require(bool ok, const std::string& reason) {
    if(!ok) throw std::runtime_error(reason);
}
U decimal(const std::string& token) {
    require(!token.empty() && token.size()<=9, "bad decimal length");
    U x=0;
    for(char c : token) {
        require('0'<=c && c<='9', "invalid decimal");
        x=10*x+(c-'0');
    }
    return x;
}
Z hex_integer(const std::string& s) {
    require(!s.empty(), "missing coefficient");
    auto first=(s[0]=='-')?1u:0u;
    require(s.size()>first && s.find_first_not_of("0123456789abcdefABCDEF",first)==std::string::npos,
            "invalid hexadecimal coefficient");
    return Z(s,16);
}
Z power(const Z& x,U n) {
    Z out;
    mpz_pow_ui(out.get_mpz_t(),x.get_mpz_t(),n);
    return out;
}

// For each p, v_p(product/LCM) is the sum of (count-1) for powers q<k.
// Enumerate the possible levels directly over the complete p-power period.
std::set<Ratio> required_ratios(U k) {
    std::set<Ratio> partial{{1,1}};
    for(U p=2;p<k;p++) {
        bool prime=true;
        for(U a=2;a*a<=p;a++) if(p%a==0) prime=false;
        if(!prime) continue;
        U period=p;
        while(period*p<k) period*=p;
        std::set<long> levels;
        for(U n=0;n<period;n++) {
            long level=0;
            for(U q=p;q<=period;q*=p) level+=(n+k)/q-n/q-1;
            levels.insert(level);
        }
        std::set<Ratio> next;
        for(long x:levels) for(long y:levels) {
            U scale=1;
            for(long j=std::min(x,y);j<std::max(x,y);j++) scale*=p;
            require(scale<=period,"defect out of range");
            for(auto [u,v]:partial) next.emplace(u*(x>y?scale:1),v*(x<y?scale:1));
        }
        partial.swap(next);
    }
    std::set<Ratio> ratios;
    for(auto [u,v]:partial) if(u>v) ratios.emplace(u,v);
    return ratios;
}

U precision(U t) { return 3*t+90; }
Z scaled_root(U k,U u,U v,U T) {
    U bits=precision(T);
    Z numerator=Z(u)<<(bits*k), target=numerator/v, r;
    mpz_root(r.get_mpz_t(),target.get_mpz_t(),k);
    require(r>=(Z(1)<<bits) && power(r,k)*v<=numerator && numerator<power(r+1,k)*v,
            "root brackets failed");
    return r;
}

// D=2^P, R=floor(D alpha). Truncating the largest scaled root is exact.
// For alpha>=R/D>=1, f(x)=x+1/x has slope in [0,1]. Thus
// R+floor(D^2/R) approximates D f(alpha) to within 2.
// The distance to a lattice is 1-Lipschitz. All bounds below have scale 2D.
void verify_interval(U k,U s,U t,U T,const Z& root,const Z& a,const Z& b,const Z& d) {
    U P=precision(t);
    Z D=Z(1)<<P, R=root>>(precision(T)-P);
    Z B=abs(b), E=abs(d), weight=(k*k-1)*B;
    Z f=R+(Z(1)<<(2*P))/R;
    Z modulus=2*D, r=(weight*f)%modulus, other=modulus-r;
    Z left=std::min(r,other)-2*weight;

    // 0 <= D alpha^2 - floor(R^2/D) < 1+(2R+1)/D.
    Z sq=(R*R)>>P;
    Z sq_slack=1+((2*R+D)>>P); // one plus ceil((2R+1)/D)
    Z form=abs((a<<P)+b*R+d*sq)+B+E*sq_slack;
    Z rhs=(6*form<<(2*t))+(12*power(Z(k),6)*(B+E)<<(P-2*s));
    require(left>rhs,"strict separation failed");
}

void check_file(U k,U T) {
    std::ifstream file("cert/"+std::to_string(k)+".hex");
    require(file.is_open(),"certificate missing");
    auto expected=required_ratios(k);
    U count=expected.size(), line_number=0, previous=T;
    Ratio pair{0,0};
    Z root;
    std::string line;
    while(std::getline(file,line)) {
        line_number++;
        try {
            std::istringstream row(line);
            std::string w[9],extra;
            for(auto& token:w) require(bool(row>>token),"short record");
            require(!(row>>extra),"extra fields");
            require(decimal(w[0])==k,"wrong length");
            U u=decimal(w[1]),v=decimal(w[2]),s=decimal(w[3]),t=decimal(w[4]);
            require(s>=64 && s<t && t<=T,"bad exponent interval");
            require(decimal(w[5])==3*t+74,"unexpected generator precision field");
            Ratio here{u,v};
            if(here!=pair) {
                require(previous==T,"incomplete previous ratio");
                require(expected.erase(here)==1,"unexpected or repeated ratio");
                pair=here;
                previous=64;
                root=scaled_root(k,u,v,T);
            }
            require(previous==s,"gap or overlap");
            verify_interval(k,s,t,T,root,hex_integer(w[6]),hex_integer(w[7]),hex_integer(w[8]));
            previous=t;
        } catch(const std::exception& ex) {
            throw std::runtime_error("k="+std::to_string(k)+" line="+std::to_string(line_number)+" "+ex.what());
        }
    }
    require(file.eof() && !file.bad() && expected.empty() && previous==T,"missing ratio or interval");
    std::cout<<"k="<<k<<" ratios="<<count<<" records="<<line_number
             <<" centered_exponents=[64,"<<T<<"] PASS"<<std::endl;
}
}

int main(int argc,char** argv) {
    try {
        require(argc<=2,"usage: ./check [k]");
        U only=argc==2?decimal(argv[1]):0;
        require(argc==1 || (8<=only && only<=22),"length out of bounds");
        std::ifstream bounds("bounds");
        require(bounds.is_open(),"bounds missing");
        std::string sk,sT;
        for(U k=8;k<=22;k++) {
            require(bool(bounds>>sk>>sT) && decimal(sk)==k,"missing or out-of-order bound");
            U T=decimal(sT);
            require(T>64 && T<=3000000,"out-of-range bound");
            if(!only || only==k) check_file(k,T);
        }
        require(!(bounds>>sk) && bounds.eof() && !bounds.bad(),"trailing bounds");
        return 0;
    } catch(const std::exception& ex) {
        std::cerr<<"FAIL "<<ex.what()<<std::endl;
        return 1;
    }
}
