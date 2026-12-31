// Exact two-circulant search for tenth roots. Each entry is a sign times a fifth root.
// This program uses a deterministic fingerprint only for indexing. Any hit must
// also satisfy every coefficient equation in the cyclotomic ring.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using U=uint64_t;
template<int p> struct Search {
    static constexpr int d=p/2;
    using Word=array<int,p>;
    using Record=array<array<int,5>,d>;
    unsigned negA,negB;
    U coef[d][5]{};
    vector<unsigned> index;
    U mask=0,target=0, tested[2]{},probes=0;
    unsigned total=1;
    bool found=false;
    Search(unsigned a,unsigned b):negA(a),negB(b){
        U v=73824491;
        for(auto &row:coef)for(auto &c:row){
            v^=v<<13;v^=v>>7;v^=v<<17;
            c=v;target+=2*c;
        }
        for(int i=1;i<p;i++)total*=5;
        U len=1;
        while(len<total*3ULL/4)len*=2;
        index.resize(len);mask=len-1;
    }
    Word decode(unsigned code) const{
        Word w{};for(int i=1;i<p;++i)w[i]=code%5,code/=5;
        return w;
    }
    template<int side> U fingerprint(const Word& w)const{
        unsigned neg=side?negB:negA;
        U v=0;
        for(int h=1;h<=d;h++)for(int j=0;j<p;j++){
            int k=(j+h)%p;
            int e=(w[j]+5-w[k])%5;
            U c=coef[h-1][e];
            v+=(((neg>>j)^(neg>>k))&1)?-c:c;
        }
        return v;
    }
    bool check(const Word& a,const Word& b)const{
        for(int h=1;h<=d;h++){
            int count[5]{};
            for(int j=0;j<p;j++){
                int k=(j+h)%p;
                count[(a[j]+5-a[k])%5]+=(((negA>>j)^(negA>>k))&1)?-1:1;
                count[(b[j]+5-b[k])%5]+=(((negB>>j)^(negB>>k))&1)?-1:1;
            }
            for(int c:count)if(c!=2)return false;
        }
        return true;
    }
    template<int side> void pass(){
        for(unsigned i=0;i<total;i++){
            if(!side && i%5>1)continue;
            auto w=decode(i);
            // One common exponent automorphism makes the first nonzero A digit 1.
            if(!side&&i){
                unsigned j=i;while(j%5==0)j/=5;
                if(j%5!=1)continue;
            }
            ++tested[side];
            U v=fingerprint<side>(w);
            if(side)v=target-v;
            U slot=(v^(v>>32))&mask;
            while(index[slot]){
                if(side){
                    unsigned k=index[slot]-1;
                    ++probes;
                    if(check(decode(k),w)){
                        for(int j=0;j<p;j++)cerr<<(2*decode(k)[j]+5*((negA>>j)&1))%10;
                        cerr<<" ";
                        for(int j=0;j<p;j++)cerr<<(2*w[j]+5*((negB>>j)&1))%10;
                        cerr<<endl;
                        found=true;return;
                    }
                }
                slot=(slot+1)&mask;
            }
            if(!side)index[slot]=i+1;
        }
    }
    void run(){
        pass<0>();pass<1>();
        cout<<p*2<<","<<negA<<","<<negB<<","<<tested[0]<<","<<tested[1]<<","<<probes<<","<<found<<endl;
    }
};
int main(){
    cout<<"n,signA,signB,examinedA,examinedB,exact_tests,found"<<endl;
    Search<7>(0,1).run();
    Search<11>(0,570).run();
    Search<13>(1,523).run();
}
