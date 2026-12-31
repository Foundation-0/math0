// Dephased one-border arrays with four group-developed blocks.
// Z[x]/(x^4-x^2+1) coefficients at 1, 128, 128^2, 128^3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>
using namespace std;
using I = int64_t;
using Word = array<int, 8>;
using Paf = array<I, 8>;
constexpr I X = 128, Y = X*X, Z = Y*X;
constexpr I z[12]={1,X,Y,Z,Y-1,Z-X,-1,-X,-Y,-Z,1-Y,X-Z};
struct Group{
    int m, plus[8][8]{};
    Group(int a,int b,int c): m(a<0 ? 8 : a*b*c){
        if(a<0){
            // r^4=1, s r s^-1 = r^-1.  s^2=1 for D8 and s^2=r^2 for Q8.
            int twist=(a==-1?0:2);
            for(int i=0;i<8;i++)for(int j=0;j<8;j++)
                plus[i][j]=(i%4+(i/4?4-j%4:j%4)+twist*(i/4)*(j/4))%4+4*((i/4)^(j/4));
            return;
        }
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)
            plus[i][j]=(i%a+j%a)%a+a*((i/a%b+j/a%b)%b+b*((i/a/b+j/a/b)%c));
    }
    I corr(const Word &a,const Word &b,int k) const{
        I t=0;
        for(int i=0;i<m;i++)t+=z[(a[i]+12-b[plus[k][i]])%12];
        return t;
    }
    bool canonical(const Word &w) const{
        for(int i=1;i<m;i++)for(int j=0;j<m;j++){
            if(w[j]<w[plus[j][i]])break;
            if(w[j]>w[plus[j][i]])return false;
        }
        return true;
    }
};
void run(int a,int b,int c,I target){
    Group g(a,b,c);
    int m=g.m;
    I mate=-1-target;
    map<Paf,vector<Word>> left,right;
    map<I,I> sums[9];
    sums[0][0]=1;
    for(int i=1;i<=m;i++)
        for(auto [sum,count]:sums[i-1])for(I root:z)sums[i][sum+root]+=count;
    Word w{};
    int na=0,nb=0;
    auto enumerate=[&](auto &&rec,int t,I rem,bool first)->void{
        if(!t){
            if(!g.canonical(w))return;
            (first?na:nb)++;
            Paf p{};
            for(int i=1;i<m;i++){
                p[i]=g.corr(w,w,i);
                if(!first)p[i]=-1-p[i];
            }
            (first?left:right)[p].push_back(w);
            return;
        }
        for(int j=0;j<12;j++)if(sums[t-1].count(rem-z[j])){
            w[m-t]=j;rec(rec,t-1,rem-z[j],first);
        }
    };
    enumerate(enumerate,m,target,true);
    enumerate(enumerate,m,mate,false);
    I joined=0,tested=0,hits=0;
    vector<pair<Word,Word>> pairs;
    for(auto &[p,As]:left){
        auto it=right.find(p);
        if(it==right.end())continue;
        ++joined;
        for(auto &A:As)for(auto &B:it->second)pairs.emplace_back(A,B);
    }
    I top=pairs.size();
    // Right translation of the argument preserves all left correlations.
    // Fix both column orbits using the top two blocks. The bottom pair
    // has the two sums exchanged. Include every pair of right translations.
    auto translate=[&](Word w,int i){
        Word t{};
        for(int j=0;j<m;j++)t[j]=w[g.plus[j][i]];
        return t;
    };
    for(auto &[D,C]:pairs)for(int cshift=0;cshift<m;cshift++)for(int dshift=0;dshift<m;dshift++){
        Word U=translate(C,cshift),V=translate(D,dshift);
        for(auto &[A,B]:pairs){
            ++tested;
            bool good=true;
            for(int k=0;k<m;k++)if(g.corr(A,U,k)+g.corr(B,V,k)!=-1){good=false;break;}
            if(good)++hits;
        }
    }
    string name=a<0?(a==-1?"D8":"Q8"):to_string(a)+"x"+to_string(b)+"x"+to_string(c);
    cout<<2*m+1<<","<<name<<","<<target<<","<<mate<<","
        <<sums[m][target]<<","<<sums[m][mate]<<","<<na<<","<<nb<<","
        <<left.size()<<","<<right.size()<<","<<joined<<","<<top<<","<<tested<<","<<hits<<endl;
}
int main(){
    cout<<"n,group,alpha,beta,wordsA,wordsB,orbitsA,orbitsB,keysA,keysB,intersect,top_pairs,cross_tests,hits"<<endl;
    run(7,1,1,-1+2*X+Y-Z);
    run(8,1,1,2*Z);
    run(4,2,1,2*Z);
    run(2,2,2,2*Z);
    run(-1,0,0,2*Z);
    run(-2,0,0,2*Z);
}
