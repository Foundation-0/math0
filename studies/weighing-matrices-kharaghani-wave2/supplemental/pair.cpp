// Complementary ternary pairs on C3 x C3 x C5 and C45 with a common automorphism.
#include <algorithm>
#include <cstdint>
#include <array>
#include <cstdio>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using Word=array<int8_t,45>;
using V=vector<int>;
int addt[45][45];
struct Job {
    int w,r,s;
    Word a{};
    vector<V> orbs;
    V diffs;
    long long leaves=0;
    unordered_map<uint64_t,Word> store;
    int lag(const Word &x,int h){
        int sum=0;
        for(int i=0;i<45;i++)sum+=x[i]*x[addt[h][i]];
        return sum;
    }
    bool leaf(int zeros,int sum){
        if(sum!=r && sum!=s)return false;
        ++leaves;
        uint64_t hash=sum==r?45-zeros:w-45+zeros;
        for(int h:diffs){
            int q=lag(a,h);
            hash=hash*131+uint64_t(45+(sum==r?q:-q));
        }
        if(sum==r)store.emplace(hash,a);
        else {
            auto it=store.find(hash);
            if(it==store.end())return false;
            const Word& b=it->second;
            for(int h=0;h<45;h++)if(lag(a,h)+lag(b,h)!=(h==0?w:0))return false;
            cout<<w;
            for(const auto& x:{b,a}){
                cout<<" ";
                for(int i:x)cout<<"-0+"[i+1];
            }
            cout<<endl;
            return true;
        }
        return false;
    }
    bool rec(int j,int left,int zeros,int sum,int need){
        if(zeros>90-w || abs(sum-need)>left)return false;
        if(!left)return leaf(zeros,sum);
        int count=int(orbs[j].size());
        for(int x=1;x>=-1;x--){
            if(!x&&zeros+count>90-w)continue;
            for(int i:orbs[j])a[i]=x;
            if(rec(j+1,left-count,zeros+(x?0:count),sum+x*count,need))return true;
        }
        return false;
    }
    bool trial(V aut,int tag,int wt,int maxorb){
        w=wt;r=w==74?5:1;s=w==74?7:9;
        vector<bool> seen(45);
        for(int x=0;x<45;x++)if(!seen[x]){
            V b;
            for(int i=x;!seen[i];i=aut[i])seen[i]=true,b.push_back(i);
            orbs.push_back(b);
        }
        // Skip two repeated 18-orbit patterns.
        if(int(orbs.size())>maxorb || (int(orbs.size())==18&&(tag==10013||tag==37)))return false;
        fill(seen.begin(),seen.end(),false);seen[0]=true;
        for(int x=1;x<45;x++)if(!seen[x]){
            diffs.push_back(x);
            for(int i=x;!seen[i];i=aut[i]){
                seen[i]=true;
                for(int j=1;j<45;j++)if(!addt[i][j])seen[j]=true;
            }
        }
        sort(orbs.begin(),orbs.end(),[](const V& a,const V& b){return a.size()>b.size();});
        rec(0,45,0,0,r);
        bool found=!store.empty() && rec(0,45,0,0,s);
        cerr<<w<<" "<<tag<<" "<<orbs.size()<<" "<<diffs.size()<<" "<<leaves<<" "<<store.size()<<" "<<found<<endl;
        return found;
    }
};
int main(int argc,char**argv){
    int maxorb=argc>1?atoi(argv[1]):17;
    for(int w:{74,82}){
        bool found=false;
        for(int m=0;m<2&&!found;m++){
            for(int x=0;x<45;x++)for(int y=0;y<45;y++)
                addt[x][y]=m==0?(x+y)%45:(x+y)%3+3*((x/3+y/3)%3)+9*((x/9+y/9)%5);
            vector<V> tags;
            if(!m)for(int g=2;g<45;g++){
                if(gcd(g,45)==1)tags.push_back({g});
            }
            else for(int t:{0,1,2})for(int v:{1,2})for(int u=1;u<5;u++){
                tags.push_back({0,3-v,1,t,u}); // Companion matrices
                if(!t)tags.push_back({v,0,0,v,u});
            }
            for(const auto& f:tags){
                V aut(45);int tag=0;
                for(int v:f)tag=10*tag+v;
                for(int i=0;i<45;i++){
                    int x=i%3,y=i/3%3,z=i/9;
                    aut[i]=!m?i*f[0]%45:(x*f[0]+y*f[1])%3+3*((x*f[2]+y*f[3])%3)+9*((z*f[4])%5);
                }
                if(Job().trial(aut,tag,w,maxorb)){found=true;break;}
            }
        }
    }
}
