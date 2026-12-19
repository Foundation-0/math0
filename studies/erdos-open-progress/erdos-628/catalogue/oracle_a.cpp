// A. Vertex colouring and bit-mask adjacency.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
void need(bool p){if(!p)throw invalid_argument("bad proof");}
U number(string s){
    U v=0;
    auto r=from_chars(s.data(),s.data()+s.size(),v);
    need(r.ec==errc{} && s==to_string(v));
    return v;
}
struct Graph {
    U adj[48]{},all;
    int n;
    Graph(string s,int order):n(order){
        need(n>0 && n<=47);
        all=(U(1)<<n)-1;
        need(s.size()==1u+(n*(n-1)/2+5)/6&&s[0]==n+63);
        int i=0,j=1;
        for(size_t p=1;p<s.size();p++){
            int x=s[p]-63;
            need(x>=0&&x<64);
            for(int bit=32;bit;bit>>=1){
                if(j>=n){need(!(x&bit));continue;}
                if(x&bit)adj[i]|=U(1)<<j,adj[j]|=U(1)<<i;
                if(++i==j)i=0,++j;
            }
        }
        for(int u=1;u<n;u++)need(popcount(adj[u])==popcount(adj[0]));
    }
    bool extend(U rest,U a=0,U b=0,U c=0) const{
        if(!rest)return true;
        int best=-1,v=0;
        for(U x=rest;x;x&=x-1){
            int i=countr_zero(x);
            U y=adj[i];
            int d=bool(y&a)+bool(y&b)+bool(y&c);
            if(d==3)return false;
            int score=64*d+popcount(y&rest);
            if(score>best)best=score,v=i;
        }
        U p=U(1)<<v,y=adj[v];
        if(!(y&a)&&extend(rest^p,a|p,b,c))return true;
        if(a&&!(y&b)&&extend(rest^p,a,b|p,c))return true;
        return b&&!(y&c)&&extend(rest^p,a,b,c|p);
    }
    void proper(string s,int k) const{
        need(s.size()==size_t(n));
        U part[7]{};
        for(int i=0;i<n;i++){
            int c=s[i]-48;
            need(c>=0&&c<k&&!(part[c]&adj[i]));
            part[c]|=U(1)<<i;
        }
    }
    char check(string s) const{
        need(!s.empty());
        if(s[0]=='C')proper(s.substr(1),6);
        else{
            size_t sp=s.find(' ');
            need(s[0]=='W'&&sp!=string::npos);
            U a=number(s.substr(1,sp-1)),b=number(s.substr(sp+1));
            need((a|b)<=all&&!(a&b)&&!((a|b)&1));
            need(!extend(a)&&!extend(b));
        }
        return s[0];
    }
    bool uniform(U x,int k,bool edge) const{
        if(!k)return true;
        while(popcount(x)>=k){
            U y=adj[countr_zero(x)];x&=x-1;
            if(uniform(x&(edge?y:~y),k-1,edge))return true;
        }
        return false;
    }
    void special(string s) const{
        need(n==39);
        proper(s,7);
        need(!uniform(all,7,false)&&uniform(all,6,false));
        need(!uniform(all,4,true)&&uniform(all,3,true));
        need((adj[0]&2)&&(adj[0]&adj[1])==(U(1)<<14));
        need(popcount(adj[0]&adj[14])==5&&popcount(adj[1]&adj[14])==4);
    }
};
int main(int argc,char**){
    string row,proof,order;
    if(argc==2){
        while(getline(cin,order)){
            need(bool(getline(cin,row))&&bool(getline(cin,proof)));
            try{
                U n=number(order);need(n<=47);
                Graph g(row,int(n));
                if(proof.starts_with("E"))g.special(proof.substr(1));
                else g.check(proof);
                cout<<"ACCEPT\n";
            }catch(const invalid_argument&){cout<<"REJECT\n";}
        }
        return 0;
    }
    try{
        for(auto [n,count]:{pair{21,240},{25,464},{27,1434},{33,6768},{35,11150},{39,48462},{45,399420},{47,364724}}){
            ifstream in(to_string(n)+".g6"),cert(to_string(n)+".cert");
            int c=0;
            for(int i=1;i<=count;i++){
                need(bool(getline(in,row))&&bool(getline(cert,proof)));
                Graph g(row,n);
                c+=g.check(proof)=='C';
                if(n==39&&i==6919)g.special("012212123365432415342003616054156403405");
            }
            need(!getline(in,row)&&!getline(cert,proof)&&in.eof()&&cert.eof());
            cout<<n<<" "<<count<<" "<<c<<" "<<count-c<<"\n";
        }
        cout<<"39/6919 chi=7 omega=3 alpha=6 asymmetric-edge=0,1\n";
    }catch(const exception &e){cerr<<e.what()<<"\n";return 1;}
}
