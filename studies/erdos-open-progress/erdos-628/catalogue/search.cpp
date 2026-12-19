// Untrusted certificate producer. A node limit can only change which witness we try.
#include <bits/stdc++.h>
using namespace std;
using U = uint64_t;
U adj[50], classes[7];
int n, budget;
U four(U left, int k=4){
    if(!k) return 0;
    while(popcount(left)>=k){
        int i=countr_zero(left);
        left &= left-1;
        U s=four(left&adj[i],k-1);
        if(s!=~U(0))return s|(U(1)<<i);
    }
    return ~U(0);
}
bool paint(U left,int k,int used=0){
    if(!left)return true;
    if(--budget<0)return false;
    int v=-1,best=-1;
    for(U z=left;z;z&=z-1){
        int i=countr_zero(z),score=popcount(adj[i]&left);
        for(int j=0;j<used;j++)score+=64*bool(adj[i]&classes[j]);
        if(score>best)best=score,v=i;
    }
    U b=U(1)<<v;
    for(int j=0;j<min(used+1,k);j++){
        if(adj[v]&classes[j])continue;
        classes[j]|=b;
        if(paint(left^b,k,max(used,j+1)))return true;
        classes[j]^=b;
        if(budget<0)return false;
    }
    return false;
}
bool can(U vs,int k,int lim){
    fill(classes,classes+7,0);
    budget=lim;
    return paint(vs,k);
}
bool hard(U vs){return !can(vs,3,50000)&&budget>=0;}
void printC(){
    cout<<"C";
    for(int i=0;i<n;i++)for(int j=0;j<6;j++)if(classes[j]>>i&1)cout<<j;
    cout<<"\n";
}
int main(){
    string s;
    mt19937_64 rng(628);
    int row=0;
    while(getline(cin,s)){
        ++row;
        n=s[0]-63;
        fill(adj,adj+n,0);
        int p=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++,p++)
            if((s[1+p/6]-63)>>(5-p%6)&1)adj[i]|=U(1)<<j,adj[j]|=U(1)<<i;
        U all=(U(1)<<n)-1, rest=all-1;
        U a=four(rest);
        if(a!=~U(0)){
            U b=four(rest^a);
            if(b!=~U(0)){cout<<"W"<<a<<" "<<b<<"\n";continue;}
        }
        if(can(all,6,150)){printC();continue;}
        bool done=false;
        for(int i=0;i<256;i++){
            U x=rng()&rest,y=rest^x;
            if(hard(x)&&hard(y)){
                cout<<"W"<<x<<" "<<y<<"\n";done=true;break;
            }
        }
        if(done)continue;
        if(can(all,6,5000000)){printC();continue;}
        cerr<<"uncovered "<<n<<" "<<row<<" "<<s<<"\n";return 1;
    }
    return 0;
}
