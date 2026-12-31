// Exact one-border searches. Pack coefficients into a signed base-256 value.
// All coefficient differences have absolute value <= 35 < 256, so zero is exact.
#include <bits/stdc++.h>
using namespace std;
using I=int64_t;
int main(){
    for(auto [n,q,g]:vector<array<int,3>>{{15,12,13},{17,12,15},{31,6,7},{23,10,3},{29,10,3},
          {29,12,3},{35,12,3},{24,3,22},{24,9,2},{30,3,12},{30,5,12},{30,9,12},{30,10,12}}){
        int m=n-1;
        vector<I> z(q);
        z[0]=1;z[1]=256;
        if(q==3) z[2]=-z[0]-z[1];
        else if(q==5){z[2]=65536;z[3]=16777216;z[4]=-z[0]-z[1]-z[2]-z[3];}
        else if(q==9){
            for(int i=2;i<6;i++)z[i]=256*z[i-1];
            for(int i=6;i<9;i++)z[i]=-z[i-3]-z[i-6];
        }else{
            if(q==6)z[2]=z[1]-1;
            else{
                z[2]=65536;z[3]=16777216;
                if(q==10)z[4]=z[3]-z[2]+z[1]-1;
                else z[4]=z[2]-1,z[5]=z[3]-z[1];
            }
            for(int i=q/2;i<q;i++)z[i]=-z[i-q/2];
        }
        vector<vector<int>> orbs;vector<int> seen(m),x(m);
        for(int i=0;i<m;i++)if(!seen[i]){
            orbs.emplace_back();
            for(int j=i;!seen[j];j=j*g%m)orbs.back().push_back(j),seen[j]=1;
        }
        I count=0,unit=0,hits=0;
        auto visit=[&](auto&& self,int t,I sum)->void{
            if(t==(int)orbs.size()){
                ++count;
                if(find(z.begin(),z.end(),-sum)==z.end())return;
                ++unit;
                for(int k=1;k<=m/2;k++){
                    I h=1;
                    for(int j=0;j<m;j++)h+=z[(x[j]+q-x[(j+k)%m])%q];
                    if(h)return;
                }
                ++hits;
                if(hits==1){for(int a:x)cerr<<hex<<a;cerr<<dec<<endl;}
                return;
            }
            for(int a=0;a<(t?q:1);a++){
                for(int j:orbs[t])x[j]=a;
                self(self,t+1,sum+I(orbs[t].size())*z[a]);
            }
        };
        if(orbs.size()>(q<=6?12:9))return 2;
        visit(visit,0,0);
        cout<<n<<" "<<q<<" "<<g<<" "<<orbs.size()<<" "<<count<<" "<<unit<<" "<<hits<<endl;
    }
}
