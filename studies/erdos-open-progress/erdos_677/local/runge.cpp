// Exhaustive finite part of the power-ratio theorem in README.md.
// g++ -O3 -std=c++17 -Wall -Wextra runge.cpp -lgmpxx -lgmp -o runge
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using Z=mpz_class;
using U=unsigned long;
using std::vector;
static Z power(const Z& x,U n) { Z y; mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),n); return y; }
static Z floor_div(const Z& x,const Z& y) {Z z; mpz_fdiv_q(z.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t()); return z; }
static Z ceil_div(const Z& x,const Z& y) {Z z; mpz_cdiv_q(z.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t()); return z; }
static U bits(const Z& x) { return mpz_sizeinbase(x.get_mpz_t(),2); }
static void require(bool ok,const char* msg) { if (!ok) throw std::runtime_error(msg); }
static bool prime(U p) {for (U z=2; z*z<=p; ++z) if(p%z==0) return false; return p>=2;}
static U max_exp(U k,U p) {
    U e=0;
    for (U z=k;z>=p;z/=p) ++e;
    for (U z=k;z%p==0;z/=p) --e;
    return e;
}
static vector<std::pair<Z,Z>> ratios(U k, U d) {
    vector<std::pair<Z,Z>> v={{1,1}};
    for(U p=2;p<k;++p) if(prime(p)) {
        const U n=v.size(); Z w=1;
        for (U e=1;e<=max_exp(k,p)/d;++e) {
            w*=p;
            for(U i=0;i<n;++i) {
                auto [a,b]=v[i];
                v.emplace_back(a*w,b);
                v.emplace_back(a,b*w);
            }
        }
    }
    v.erase(std::remove_if(v.begin(),v.end(),[](const auto& r) {return r.first>=r.second;}),v.end());
    return v;
}
// First omitted nonzero coefficient of Q^(1/d). Use H_j=d^(2j) h_j.
static U index_l(U k,U d) {
    vector<Z> f(k/2+1); f[0]=1;
    for (U a=k-1;a>=1;a=(a>2?a-2:0)) {
        for (U j=k/2;j>=1;--j) f[j]-=a*a*d*d*f[j-1];
    }
    vector<Z> H={1};
    for (U j=1;j<=k/2;++j) {
        Z w=0;
        for (U i=1;i<=j;++i) w+=(long(i)-long(d*(j-i)))*f[i]*H[j-i];
        require(w%(d*j)==0,"coefficient integrality failed");
        H.push_back(w/(d*j));
        if(j>k/(2*d) && w!=0) return j;
    }
    throw std::runtime_error("root polynomial unexpectedly perfect power");
}
struct Counts {U bands=0, tested=0, modular=0, exact=0, special=0;};
constexpr U MOD=65537;
static U residue(const Z& a) {return mpz_fdiv_ui(a.get_mpz_t(),MOD);}
static vector<U> make_table(U k) {
    vector<U> table(MOD);
    for(U z=0;z<MOD;++z) {
        U w=1;
        for(U i=1;i<=k;++i) w=w*(z+MOD+2*i-1-k)%MOD;
        table[z]=w;
    }
    return table;
}
static Z blockLCM(const Z& x,U k) {
    Z L=1;
    for(U i=1;i<=k;++i) {
        Z factor=(x+2*i-1-k)/2;
        mpz_lcm(L.get_mpz_t(),L.get_mpz_t(),factor.get_mpz_t());
    }
    return L;
}
static Z F(const Z& x,U k) {
    Z r=1;
    for(U i=1;i<=k;++i) r*=x+2*i-1-k;
    return r;
}
struct Search {
    U k,d,t,l,h;
    Z a,b,ad,bd;
    const vector<U>& table;
    Counts& count;
    U ra,rb;
    Search(U k,U d,U l,Z a,Z b,const vector<U>& table,Counts& count):
        k(k),d(d),t(k/d),l(l),h(k-1),a(a),b(b),ad(power(a,d)),bd(power(b,d)),
        table(table),count(count),ra(residue(ad)),rb(residue(bd)) {}
    // On q*y-p*x=v, try every x between L and R in the correct residue class.
    void line(const Z& p,const Z& q,const Z& u,const Z& w,long v,const Z& L,const Z& R) {
        if(L>R) return;
        // q*w - p*u=1.
        Z c=ceil_div(L-v*u,q);
        Z x=v*u+c*q;
        if(x>R) return;
        Z y=v*w+c*p;
        U n=floor_div(R-x,q).get_ui();
        U rx=residue(x),ry=residue(y),dx=residue(q),dy=residue(p);
        U parityX=mpz_tstbit(x.get_mpz_t(),0),parityY=mpz_tstbit(y.get_mpz_t(),0);
        U flipX=mpz_tstbit(q.get_mpz_t(),0),flipY=mpz_tstbit(p.get_mpz_t(),0);
        count.tested+=n+1;
        for(U i=0;i<=n;++i) {
            if(parityX==(h&1) && parityY==(h&1) &&
               ra*table[ry]%MOD==rb*table[rx]%MOD) {
                ++count.modular;
                Z xx=x+i*q,yy=y+i*p;
                require(q*yy-p*xx==v && xx>=L && xx<=R,"line enumeration failure");
                if(xx>=k+1 && yy>=xx+2*k && ad*F(yy,k)==bd*F(xx,k)) {
                    ++count.exact;
                    if(blockLCM(xx,k)==blockLCM(yy,k)) {
                        std::cerr<<"LCM COLLISION "<<k<<" "<<d<<" "<<a<<" "<<b<<" "<<xx<<" "<<yy<<"\n";
                        throw std::runtime_error("inspect collision");
                    }
                }
            }
            parityX^=flipX;parityY^=flipY;
            rx+=dx;if(rx>=MOD) rx-=MOD;
            ry+=dy;if(ry>=MOD) ry-=MOD;
        }
    }
    U run(U H_limit) {
        // Without H_limit, all x>=2^H excluded analytically.
        U H=H_limit?H_limit:bits((Z(1)<<(t+4))*(k+1)*b*power(Z(2)*d*d*h*h,l));
        U precision=2*H+bits(b)+32;
        Z M=Z(1)<<precision;
        Z N=(b<<(precision*t))/a;
        Z P; mpz_root(P.get_mpz_t(),N.get_mpz_t(),t);
        require(P>M && power(P,t)<=N && N<power(P+1,t),"root bracket");
        Z lowN=(P*P-M*M)*(k*k-1),lowD=6*P*M;
        Z highN=((P+1)*(P+1)-M*M)*(k*k-1),highD=6*(P+1)*M;
        require(lowN*M>lowD*(Z(1)<<(2*H)),"root precision insufficient");
        U C=ceil_div(h*h*(P+1-M),M).get_ui();
        require(C>=1 && C<=k*k*k,"unexpected width");
        U B=1;
        while((B+1)*(B+1)<=C) ++B;
        // Continued fractions of P/M, maintaining a convergent and its successor.
        Z s=P,r=M,pp=0,qq=1,p=1,q=0;
        auto step=[&]() {
            require(r>0,"continued fraction exhausted");
            Z z=s/r,rem=s%r;
            s=r;r=rem;pp+=z*p;qq+=z*q;std::swap(p,pp);std::swap(q,qq);
        };
        step();
        for (Z Q=1;Q<(Z(1)<<H);Q*=2) {
            if(2*Q<=k+1) continue;
            ++count.bands;
            Z cap=ceil_div(Q,B);
            while(q<=cap) step();
            // pp/qq has denominator <=cap and p/q has denominator >cap.
            Z e=P*qq-M*pp,sig=qq*p-pp*q;
            require(qq>=1 && qq<=cap && abs(e)*cap<=M && abs(sig)==1,"bad convergent");
            Z u=sig*q,w=sig*p;
            long v_min=floor_div(e*Q*(e<0?2:1),M).get_si()-ceil_div(C*qq,Q).get_si();
            long v_max=ceil_div(e*Q*(e<0?1:2),M).get_si();
            Z L=Q,R=2*Q-1;
            bool sparse=(Q>4*C*qq && Q>=2*h);
            for(long v=v_min;v<=v_max;++v) {
                if(!sparse) {line(pp,qq,u,w,v,L,R); continue;}
                ++count.special;
                Z left=L,right=R;
                if(v==0) {
                    if(e<=0) continue;
                    // x^2 in [delta_low M qq/(e+qq), delta_high M qq/e + 4h^2].
                    Z zlo=floor_div(lowN*M*qq,lowD*(e+qq));
                    Z zhi=floor_div(highN*M*qq,highD*e)+4*h*h;
                    Z a0=sqrt(zlo),a1=sqrt(zhi);
                    if(a0>left) left=a0;
                    if(a1<right) right=a1;
                } else {
                    if(e==0) continue;
                    // |e*x - v*M| <= C*M*qq/Q + 2*Q*qq.
                    Z eps=ceil_div(C*M*qq,Q)+2*Q*qq;
                    Z z=(e<0?-v:v)*M;
                    Z a0=ceil_div(z-eps,abs(e)),a1=floor_div(z+eps,abs(e));
                    if(a0>left) left=a0;
                    if(a1<right) right=a1;
                }
                if(left<=right) {
                    require((right-left)/qq < (Z(1)<<32),"line too long");
                    line(pp,qq,u,w,v,left,right);
                }
            }
        }
        return H;
    }
};
int main(int argc,char** argv) {
    require(argc==3 || argc==4,"usage: runge K_min K_max [base_H]");
    U limit=argc==4 ? std::stoul(argv[3]):0;
    require(!limit || (limit>=8 && limit<=4096),"base_H range");
    U lo=std::stoul(argv[1]),hi=std::stoul(argv[2]);
    require(8<=lo && lo<=hi && hi<=500 && sizeof(U)>=8,"range");
    require(!limit || hi<=30,"base length range");
    std::cout<<"k,d,l,ratios,max_H,bands,lattice_points,mod_hits,product_solutions,sparse_lines\n";
    for(U k=lo;k<=hi;++k) {
        vector<U> table;
        for(U d=limit?1:2;d<(limit?2:k);++d) if(limit || (k%d==0 && prime(d))) {
            auto v=ratios(k,d);
            if(v.empty()) continue;
            if(table.empty()) table=make_table(k);
            U l=limit?0:index_l(k,d),max_H=0;
            Counts count;
            for(auto [a,b]:v) max_H=std::max(max_H,Search(k,d,l,a,b,table,count).run(limit));
            std::cout<<k<<","<<d<<","<<l<<","<<v.size()<<","<<max_H<<","<<count.bands<<","<<count.tested<<","<<count.modular<<","<<count.exact<<","<<count.special<<std::endl;
            require(limit || count.exact==0,"inspect product solutions");
        }
    }
}
