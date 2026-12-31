// Independent order-17 enumeration by solving the two fixed-row equations
// directly in each of the 16 phase classes. No residue or free-norm screen.
#include <array>
#include <map>
#include <vector>
#include <iostream>
#include <algorithm>
using namespace std;
using I=long long;
using Word=array<int,5>;
using Key=array<I,2>;
using Triple=array<Word,3>;
using Sig=array<Key,3>;
constexpr I X=128,Y=X*X,Z=Y*X,z[12]={1,X,Y,Z,Y-1,Z-X,-1,-X,-Y,-Z,1-Y,X-Z};
I sum(const Word& w,int shift){
    I a=0;
    for(int i:w)a+=z[(i+shift)%12];
    return a;
}
I cross(const Word &a,const Word &b,int h){
    I x=0;
    for(int i=0;i<5;i++)x+=z[(a[i]+12-b[(i+h)%5])%12];
    return x;
}
Key need(Key a,Key b){
    return {-2-a[0]-b[0],-2-a[1]-b[1]};
}
int main(){
    map<I,map<Key,vector<Word>>> bank;
    map<I,I> weighted;
    for(int i=0;i<248832;i++){
        Word w{};
        int t=i;
        for(auto &e:w)e=t%12,t/=12;
        Word v=w;
        bool ok=true;
        for(int j=0;j<4;j++)rotate(v.begin(),v.begin()+1,v.end()),ok&=w<=v;
        if(!ok)continue;
        I a=sum(w,0);
        bank[a][{cross(w,w,1),cross(w,w,2)}].push_back(w);
        weighted[sum(w,8)-sum(w,4)]=a;
    }
    cout<<"t,s,first,second,third,pairs,alignments"<<endl;
    for(int t=0;t<4;t++)for(int s=0;s<4;s++){
        map<Sig,vector<Triple>> rows[3];
        I size[3]{},pairs=0,hits=0;
        for(int r=0;r<3;r++){
            int e=s+4*r;
            I u=-1-z[e];
            // b*(omega^2-omega)=V-a-omega*(U-a).
            I vu=z[(e+t)%12]-z[t]+z[4]+z[(e+4)%12];
            for(auto &[a,A]:bank){
                I rhs=vu-a+sum(A.begin()->second[0],4);
                if(!weighted.count(rhs))continue;
                I b=weighted.at(rhs),c=u-a-b;
                if(!bank.count(c))continue;
                auto &B=bank.at(b),&C=bank.at(c);
                for(auto &[x,as]:A)for(auto &[y,bs]:B){
                    Key k=need(x,y);
                    if(!C.count(k))continue;
                    auto &dest=rows[r][{x,y,k}];
                    for(auto &f:as)for(auto &g:bs)for(auto &h:C.at(k))
                        dest.push_back({f,g,h}),++size[r];
                }
            }
        }
        for(auto &[a,L]:rows[0])for(auto &[b,M]:rows[1]){
            Sig c{};
            for(int i=0;i<3;i++)c[i]=need(a[i],b[i]);
            if(!rows[2].count(c))continue;
            for(auto &l:L)for(auto &m:M){
                ++pairs;
                for(int i=0;i<5;i++)for(int j=0;j<5;j++){
                    bool match=true;
                    for(int h=0;h<5;h++){
                        I v=1+z[8]+cross(l[0],m[0],h)+cross(l[1],m[1],h+i)+cross(l[2],m[2],h+j);
                        if(v){match=false;break;}
                    }
                    if(match)++hits;
                }
            }
        }
        cout<<t<<","<<s<<","<<size[0]<<","<<size[1]<<","<<size[2]<<","<<pairs<<","<<hits<<endl;
    }
}
