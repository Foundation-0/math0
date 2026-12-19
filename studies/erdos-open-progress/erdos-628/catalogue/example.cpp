#define main oldmain
#include "search.cpp"
#undef main
bool stable(U vs,int k){
    if(!k)return true;
    while(popcount(vs)>=k){
        int v=countr_zero(vs);
        vs&=vs-1;
        if(stable(vs&~adj[v],k-1))return true;
    }
    return false;
}
int main(){
    string s;
    int row=0,c=0;
    while(getline(cin,s)){
        row++;
        n=s[0]-63;
        fill(adj,adj+n,0);
        int p=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++,p++)
            if((s[1+p/6]-63)>>(5-p%6)&1)adj[i]|=U(1)<<j,adj[j]|=U(1)<<i;
        U all=(U(1)<<n)-1;
        if(four(adj[0],3)!=~U(0))continue;
        bool asym=false;
        for(int i=1;i<n;i++){
            map<int,int>d;
            for(int j=0;j<n;j++)if((adj[i]&adj[0])>>j&1)d[popcount(adj[j]&adj[i])]++,d[popcount(adj[j]&adj[0])]--;
            for(auto [_,x]:d)if(x)asym=true;
        }
        if(!asym)continue;
        ++c;
        if(stable((all-1)&~adj[0],(n-1)/6)) continue;
        if(can(all,7,50000)){
            cout<<n<<" "<<row<<" "<<s<<" ";
            for(int i=0;i<n;i++)for(int j=0;j<7;j++)if(classes[j]>>i&1)cout<<j;
            cout<<"\n";
            return 0;
        }
    }
    cerr<<c<<" candidates\n";
}
