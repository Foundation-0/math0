// Find unrestricted integer compressed rows via unit transfers.
#include <array>
#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <numeric>
using namespace std;
using V=vector<int>;
uint64_t s=129497449;
unsigned pick(unsigned n){
    s^=s<<7;s^=s>>9;return unsigned(s%n);
}
int main(){
    int n,d,restarts,steps;
    while(cin>>n>>d>>restarts>>steps){
        int k=n/2,m=n/d,h=d/2,low=100000000;
        bool done=false;
        for(int r=0;r<restarts&&!done;r++){
            V row[2]={V(d),V(d)},tabu[2]={V(d),V(d)};
            for(auto& a:row)for(int j=0;j<k;){
                int t=pick(d);
                if(a[t]<m){a[t]++;j++;}
            }
            V err(h+1,-m*(k-1));err[0]-=k+1;
            for(auto& a:row)for(int t=0;t<=h;t++)
                for(int i=0;i<d;i++)err[t]+=a[i]*a[(i+t)%d];
            int score=inner_product(err.begin(),err.end(),err.begin(),0);
            for(int j=1;j<=steps;j++){
                low=min(low,score);
                if(!score){
                    cout<<n<<' '<<d<<' '<<r<<' '<<j;
                    for(auto& a:row)for(int x:a)cout<<' '<<x;
                    cout<<endl;done=true;break;
                }
                int best=100000000,side=-1,x=0,y=0;
                V temp(h+1),next;
                for(int t=0;t<64;t++){
                    int u=pick(2),a=pick(d),b=pick(d);
                    auto& v=row[u];
                    if(a==b||!v[a]||v[b]==m)continue;
                    int delta=abs(a-b);delta=min(delta,d-delta);
                    temp[0]=err[0]+2*(1+v[b]-v[a]);
                    for(int z=1;z<=h;z++)
                        temp[z]=err[z]+v[(b+z)%d]+v[(b+d-z)%d]
                             -v[(a+z)%d]-v[(a+d-z)%d]-(z==delta);
                    int e=inner_product(temp.begin(),temp.end(),temp.begin(),0);
                    if((tabu[u][a]>j||tabu[u][b]>j)&&e>=low)continue;
                    if(e<best || (e==best&&pick(3)==0)){
                        best=e;next=temp;side=u;x=a;y=b;
                    }
                }
                if(side<0)continue;
                row[side][x]--;row[side][y]++;
                tabu[side][x]=j+1+pick(5);tabu[side][y]=j+1+pick(5);
                err=next;score=best;
            }
        }
        if(!done)cout<<n<<' '<<d<<" miss "<<low<<endl;
    }
}
