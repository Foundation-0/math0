// One pair exchanged by a square root of -1 in F_41 and two single rows
// transforming by signs. Zeros in the paired row occur in opposite positions.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
using Row=array<int8_t,41>;
using Key=array<int8_t,10>;
int reps[10],pos[41];
vector<Row> rows;
vector<Key> keys;
vector<int> weight;
U coeff[10];
U hashKey(const Key& key){
    U h=0;
    for(int j=0;j<10;j++)h+=U(key[j])*coeff[j];
    return h;
}
Key corr(const Row& a){
    Key v{};
    for(int i=0;i<10;i++)for(int j=0;j<41;j++)v[i]+=a[j]*a[(j+reps[i])%41];
    return v;
}
int main(){
    mt19937_64 rng(4343);
    int num=0;
    for(int i=1;i<=20;i++)if(!pos[i]){
        reps[num]=i;coeff[num]=rng();
        for(int a=i,j=0;j<4;j++,a=a*9%41)pos[a]=num+1;
        num++;
    }
    set<int> target={155,156,157,158,159,160};
    set<pair<Key,int>> done;
    for(int sign:{1,-1}){
        Row a{};
        auto next=[&](auto&& self,int i,int zeros)->void{
            if(zeros>9)return;
            if(i==10){
                int s=accumulate(a.begin(),a.end(),0);
                if(s*s>160)return;
                auto h=corr(a);
                if(!done.emplace(h,zeros).second)return;
                rows.push_back(a);keys.push_back(h);weight.push_back(41-zeros);return;
            }
            for(int u:{0,-1,1}){
                int k=reps[i],v=u;
                for(int j=0;j<4;j++,k=k*9%41,v*=sign)a[k]=v;
                self(self,i+1,zeros+4*(!u));
            }
        };
        for(int v=0;v<=(sign>0);v++){a[0]=v;next(next,0,!v);}
    }
    int n=rows.size();
    cerr<<"rows "<<n<<endl;
    vector<U> hv;
    for(auto& k:keys)hv.push_back(hashKey(k));
    for(int z:{0,1,2,3,4}){
        int total=82-2*z;
        struct Node{U h;int i,j;};
        vector<Node> v;
        for(int i=0;i<n;i++)for(int j=0;j<=i;j++){
            int w=total+weight[i]+weight[j];
            if(target.count(w))v.push_back({0-hv[i]-hv[j],i,j});
        }
        cerr<<"zeros "<<z<<" pairs "<<v.size()<<endl;
        if(v.empty())continue;
        sort(v.begin(),v.end(),[](Node a,Node b){return a.h<b.h;});
        constexpr int B=1<<21;
        vector<int> bucket(B+1);
        for(auto nd:v)bucket[(nd.h>>(64-21))+1]++;
        partial_sum(bucket.begin(),bucket.end(),bucket.begin());
        for(int sign:{1,-1}){
            if(!(z%2)&&sign<0)continue;
            Row a{};a[0]=!(z%2);
            auto next=[&](auto&& self,int i,int left,int s,U neg,U supp)->void{
                if(left>21-i||left<0)return;
                if(i<21){
                    for(int u:{1,-1,0}){
                        if(!u&&left==0)continue;
                        if(i==1+(z/2-left)&&a[0]==0&&u==-1)continue;
                        a[i]=u;a[41-i]=sign*u;
                        self(self,i+1,left-(!u),s+u*(1+sign),
                            neg|(U(u<0)<<i)|(U(sign*u<0)<<(41-i)),
                            supp|(U(u!=0)<<i)|(U(u!=0)<<(41-i)));
                    }
                    return;
                }
                if(s*s*2>160)return;
                auto ac=[&](int k){
                    U c=supp&((supp>>k) | (supp<<(41-k)));
                    U d=neg^((neg>>k)|(neg<<(41-k)));
                    return __builtin_popcountll(c)-2*__builtin_popcountll(c&d);
                };
                Key key;
                for(int j=0;j<10;j++)key[j]=ac(reps[j])+ac(reps[j]*9%41);
                U h=hashKey(key);int b=h>>(64-21);
                for(int id=bucket[b];id<bucket[b+1];id++)if(v[id].h==h){
                    int u=v[id].i,t=v[id].j,w=total+weight[u]+weight[t];
                    if(!target.count(w))continue;
                    bool ok=true;
                    for(int l=0;l<10;l++)if(key[l]+keys[u][l]+keys[t][l])ok=false;
                    if(!ok)continue;
                    target.erase(w);
                    Row other{};
                    for(int l=0;l<41;l++)other[l]=a[l*9%41];
                    cout<<"1 41 "<<w;
                    for(auto& r:{a,other,rows[u],rows[t]}){
                        cout<<" ";for(auto x:r)cout<<"-0+"[x+1];
                    }
                    cout<<endl;
                }
            };
            next(next,1,z/2,a[0],0,a[0]);
        }
    }
}
