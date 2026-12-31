// Cyclic Goethals-Seidel search. A start fixes both weight and individual
// row sums. Each swap updates the half-PAF at all lags in linear time.
#include <bits/stdc++.h>
using namespace std;
mt19937 gen;
int choose(int m){return (uint64_t(gen())*m)>>32;}
int p[4][150],h[32],m,t;
void setcell(int r,int i,int v){p[r][i]=p[r][i+m]=p[r][i+2*m]=v;}
void exchange_pos(int r,int i,int j){
    int *a=p[r]+m;
    int d=a[j]-a[i];
    for(int k=1;k<=t;k++)h[k]+=d*(a[i-k]+a[i+k]-a[j-k]-a[j+k]);
    h[min(abs(i-j),m-abs(i-j))]-=d*d;
    int u=a[i];
    setcell(r,i,a[j]);setcell(r,j,u);
}
int cost(){int s=0;for(int k=1;k<=t;k++)s+=h[k]*h[k];return s;}
using Profile=array<int,4>;
void solve(int w,int trials,int steps){
    gen.seed(8675309+4*m*1000+w);
    vector<Profile> reps;
    for(int a=0;a*a<=w;a++)for(int b=a;a*a+b*b<=w;b++)
    for(int c=b;a*a+b*b+c*c<=w;c++){
        int rem=w-a*a-b*b-c*c,d=int(sqrt(rem));
        if(d*d!=rem||d<c)continue;
        if(4*m-(a%2==0)-(b%2==0)-(c%2==0)-(d%2==0)>=w)reps.push_back({a,b,c,d});
    }
    int best=INT_MAX;
    long long tried=0;
    for(int rep=0;rep<trials&&!reps.empty();rep++){
        auto sums=reps[choose(reps.size())],cnt=sums;
        for(int left=w-accumulate(cnt.begin(),cnt.end(),0);left;){
            int r=choose(4);
            if(cnt[r]+2<=m)cnt[r]+=2,left-=2;
        }
        for(int r=0;r<4;r++){
            vector<int> row(m);
            for(int j=0;j<cnt[r];j++)row[j]=j<(cnt[r]+sums[r])/2?1:-1;
            shuffle(row.begin(),row.end(),gen);
            for(int j=0;j<m;j++)setcell(r,j,row[j]);
        }
        fill(h,h+t+1,0);
        for(auto&row:p)for(int i=0;i<m;i++)for(int k=1;k<=t;k++)h[k]+=row[i]*row[i+k];
        int old=cost();
        for(int step=0;step<steps;step++){
            int r=choose(4),i=choose(m),j=choose(m);
            if(p[r][i]==p[r][j])continue;
            tried++;
            exchange_pos(r,i,j);
            int cur=cost(),delta=cur-old;
            int heat=3+((90000-step%90000)*w)/360000;
            if(delta<=0||(delta<=10*heat&&choose(1<<min(21,delta*2/heat))==0))old=cur;
            else exchange_pos(r,i,j);
            best=min(best,old);
            if(!old){
                cout<<4*m<<" "<<w;
                for(auto&row:p){cout<<" ";for(int j=0;j<m;j++)cout<<"-0+"[row[j]+1];}
                cout<<endl;break;
            }
        }
        if(!best)break;
    }
    cerr<<4*m<<","<<w<<","<<reps.size()<<","<<tried<<","<<best<<endl;
}
int main(int argc,char** argv){
    if(argc!=4)return 1;
    m=atoi(argv[1]);t=m/2;
    if(m<17||m>49||!(m&1))return 2;
    int w;
    while(cin>>w)solve(w,atoi(argv[2]),atoi(argv[3]));
}
