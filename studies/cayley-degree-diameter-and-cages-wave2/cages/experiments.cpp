/* Degree-preserving excision and regular lifts of small cages.
   Input contains the first graph6 entry of each base file. */
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Graph=vector<vector<int>>;
using Count=uint64_t;
mt19937 rng(815);
int pick(int n){return rng()%n;}
Graph decode(int k,int n,string text){
    int start=1;
    int size=text[0]-63;
    if(size==63){size=0;start=4;for(int i=1;i<4;i++)size=64*size+text[i]-63;}
    if(n!=size || int(text.size())!=start+(n*(n-1)+11)/12)throw runtime_error("size");
    Graph A(n);
    int p=0;
    for(int i=0;i<n;i++)for(int j=0;j<i;j++,p++)
        if((text[start+p/6]-63)>>(5-p%6)&1){
            A[i].push_back(j);A[j].push_back(i);
        }
    for(auto &nb:A)if(int(nb.size())!=k)throw runtime_error("degree");
    return A;
}
int depth[2048],queueB[2048];
void distances(const Graph &A,int x,int upperBound,int a,int b){
    fill_n(depth,A.size(),-1);
    queueB[0]=x;
    depth[x]=0;
    int end=1;
    for(int i=0;i<end;i++){
        int v=queueB[i];
        if(depth[v]>=upperBound)break;
        for(int w:A[v])if(w!=a && w!=b){
            if(depth[w]<0){depth[w]=1+depth[v];queueB[end++]=w;}
        }
    }
}
struct Removal {
    int k,g,n,a,b;
    Graph A;
    vector<int> deficit;
    Count limit,nodes,hits;
    bool search(int count){
        nodes++;
        if(!count)return true;
        int x=deficit[count-1];
        distances(A,x,g-2,a,b);
        bool available[40];
        for(int i=0;i<count-1;i++)available[i]=depth[deficit[i]]<0;
        for(int i=0;i<count-1;i++){
            int y=deficit[i];
            if(x==y || !available[i])continue;
            A[x].push_back(y);A[y].push_back(x);
            swap(deficit[i],deficit[count-2]);
            bool ok=search(count-2);
            swap(deficit[i],deficit[count-2]);
            A[x].pop_back();A[y].pop_back();
            if(ok)return true;
        }
        return false;
    }
    void test(){
        deficit.clear();
        for(int v:A[a])if(v!=b)deficit.push_back(v);
        if(b>=0)for(int v:A[b])if(v!=a)deficit.push_back(v);
        if((deficit.size()&1)==0 && search(deficit.size())){
            cout<<"candidate removed "<<a<<" "<<b<<endl;
            hits++;
        }
    }
    void run(){
        nodes=hits=limit=0;
        for(a=0;a<n;a++){b=-1;test();limit++;}
        Count singles=nodes;
        for(a=0;a<n;a++)for(b=a+1;b<n;b++){
            test();limit++;
        }
        cout<<"excision "<<k<<" "<<g<<" "<<n<<" "<<limit<<" "<<singles<<" "<<nodes<<" "<<hits<<endl;
    }
};
struct Deck {
    int n,prod[32][32],inv[32];
    vector<vector<int>> edge,slot;
    vector<array<int,6>> assign;
    int mark[2048],stamp=0;
    void setup(int m,int b,int r,const Graph&A){
        n=m*b;
        for(int x=0;x<n;x++){
            int s=1;
            for(int i=0;i<x/m;i++)s=s*r%m;
            for(int y=0;y<n;y++){
                int z=(x+s*(y%m))%m+((x/m+y/m)%b)*m;
                prod[x][y]=z;
                if(!z)inv[x]=y;
            }
        }
        edge=A;slot=A;
        assign.clear();
        for(int u=0;u<int(A.size());u++)for(int i=0;i<int(A[u].size());i++){
            int v=A[u][i];
            if(u<v){
                int j=lower_bound(A[v].begin(),A[v].end(),u)-A[v].begin();
                assign.push_back({u,i,v,j,0,0});
            }
        }
        fill_n(mark,2048,0);
    }
    void voltage(int i,int w){
        auto &[u,a,v,b,x,t]=assign[i];
        x=w;
        slot[u][a]=w;slot[v][b]=inv[w];
    }
    int bad(int start,int g){
        int end=1;queueB[0]=start*n;depth[0]=0;int back[2048];
        back[0]=-1;mark[queueB[0]]=++stamp;
        for(int j=0;j<end && depth[j]<g/2;j++){
            int v=queueB[j]/n,x=queueB[j]%n;
            for(int i=0;i<int(edge[v].size());i++){
                int u=edge[v][i]*n+prod[x][slot[v][i]];
                if(u==back[j])continue;
                if(mark[u]==stamp)return 1;
                mark[u]=stamp;
                queueB[end]=u;depth[end]=depth[j]+1;back[end++]=queueB[j];
            }
        }
        return 0;
    }
    bool run(int k,int g,int ceiling,int m,int b,int r,const Graph &A,int tests){
        setup(m,b,r,A);
        if(n*A.size()>=unsigned(ceiling) || g%2!=1)throw runtime_error("lift");
        int best=0;
        for(int step=0;step<tests;step++){
            for(int i=0;i<int(assign.size());i++)voltage(i,pick(n));
            int i=0;
            while(i<int(A.size()) && !bad(i,g))i++;
            best=max(best,i);
            if(i==int(A.size())){
                cout<<"candidate";
                for(auto e:assign)cout<<" "<<e[4];
                cout<<endl;return true;
            }
        }
        cout<<"lift "<<k<<" "<<g<<" "<<A.size()<<" "<<m<<" "<<b<<" "<<r<<" "<<tests<<" "<<best<<endl;
        return false;
    }
};
/* Two base vertices. k cross edges and their inverses give a Haar graph.
   For girth five replace two cross edges by a loop on each side. */
void bilevel(int k,int g,int target){
    Count trials=0,passed=0,pres=0;
    int lower=g==6 ? k*k-k+1 : (k*k+2)/2;
    vector<vector<int>> M;
    vector<int> I,marks;
    int stamp=0;
    for(int n=lower;2*n<target;n++)for(int a=2;a<=n;a++)if(n%a==0)
    for(int r=(a==n?1:2);r<a;r++){
        int b=n/a,p=1;
        for(int i=0;i<b;i++)p=p*r%a;
        if(p!=1)continue;
        M.assign(n,vector<int>(n));I.resize(n);marks.assign(2*n,0);
        for(int x=0;x<n;x++){
            if(x && !(x%a))p=p*r%a;
            for(int y=0;y<n;y++){
                int z=(x+p*(y%a))%a+((x/a+y/a)%b)*a;
                if(!z)I[x]=y;
                M[x][y]=z;
            }
        }
        pres++;
        int lim=10000;
        for(int t=0;t<lim;t++){
            trials++;
            int w[2][22]={},s=1;
            if(g==5){
                int u=1+pick(n-1),v=1+pick(n-1);
                if(u==I[u] || v==I[v])continue;
                w[0][1]=u;w[0][2]=I[u];w[1][1]=v;w[1][2]=I[v];
                s=3;
            }
            w[0][0]=n;w[1][0]=n;
            marks[0]=++stamp;
            bool ok=true;
            for(int i=s;i<k;i++){
                int x=1+pick(n-1);
                if(marks[x]==stamp){ok=false;break;}
                marks[x]=stamp;w[0][i]=x+n;w[1][i]=I[x]+n;
            }
            if(!ok)continue;
            passed++;
            for(int side=0;side<(g==5?2:1) && ok;side++){
                marks[0]=++stamp;
                for(int i=0;i<k;i++)marks[w[side][i]]=stamp;
                for(int i=0;i<k && ok;i++){
                    int h=w[side][i]/n;
                    for(int j=0;j<k;j++){
                        int v=w[side^h][j];
                        int x=(h^(v/n))*n+M[w[side][i]%n][v%n];
                        if(!x)continue;
                        if(marks[x]==stamp){ok=false;break;}
                        marks[x]=stamp;
                    }
                }
            }
            if(ok){
                cout<<"candidate "<<k<<" "<<g<<" "<<a<<" "<<b<<" "<<r;
                for(auto &z:w)for(int i=0;i<k;i++)cout<<" "<<z[i];
                cout<<endl;return;
            }
        }
    }
    cout<<"bi "<<k<<" "<<g<<" "<<target<<" "<<pres<<" "<<trials<<" "<<passed<<endl;
}
int main(){
    map<pair<int,int>,Graph> graphs;
    int k,g,n;string s;
    while(cin>>k>>g>>n>>s){
        Graph A=decode(k,n,s);
        graphs[{k,g}]=A;
        if(g!=8 && (g!=6 || k==7 || k>10)){
            Removal e;
            e.k=k;e.g=g;e.n=n;e.A=A;e.run();
        }
    }
    for(auto &[p,A]:graphs){
        int d=p.first,h=p.second;
        if(h==7 || h==9 || h==11){
            Graph &B=graphs.at({d,h==11?8:6});
            int m=(A.size()-1)/B.size();
            Deck D;
            int tests=30000;
            D.run(d,h,A.size(),m,1,1,B,tests);
            for(int a=3;a<=m;a++)if(m%a==0)
            for(int r=2;r<a;r++){
                int pow=1;
                for(int i=0;i<m/a;i++)pow=pow*r%a;
                if(pow==1)D.run(d,h,A.size(),a,m/a,r,B,tests);
            }
        }
        if(h==5 || (h==6 && (d==7 || d>10)))bilevel(d,h,A.size());
    }
}
