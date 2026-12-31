// Two-sided regular actions and generalized lifted products over F2[G].
#include "css.hpp"
#include <sstream>
struct Group {
    string name;
    int n,op[200][200]{},inv[200]{};
    Group(string id,int m):name(id),n(m) {}
    void validate() {
        for (int i=0;i<n;i++) {
            if (op[0][i]!=i || op[i][0]!=i) throw runtime_error("unit");
            for (int j=0;j<n;j++) {
                if (!op[i][j] && !op[j][i]) inv[i]=j;
                for (int k=0;k<n;k++)
                    if (op[op[i][j]][k]!=op[i][op[j][k]]) throw runtime_error("assoc");
            }
            if (op[i][inv[i]]) throw runtime_error("inverse");
        }
    }
};
// y*x*y^-1=x^r, y^b=x^c. Row index i for x^(i mod a) y^(i/a).
Group meta(int a,int b,int r=1,int c=0) {
    Group g("M_"+to_string(a)+"_"+to_string(b)+"_"+to_string(r)+"_"+to_string(c),a*b);
    for (int i=0;i<g.n;i++) {
        int u=1;
        for (int j=0;j<i/a;j++) u=u*r%a;
        for (int j=0;j<g.n;j++)
            g.op[i][j]=(i%a+u*(j%a)+c*((i/a+j/a)/b))%a+a*((i/a+j/a)%b);
    }
    return g;
}
Group timesC(const Group& f,int m) {
    Group g(f.name+"_C"+to_string(m),f.n*m);
    for (int i=0;i<g.n;i++) for (int j=0;j<g.n;j++)
        g.op[i][j]=f.op[i%f.n][j%f.n]+f.n*((i/f.n+j/f.n)%m);
    return g;
}
Group perm4(bool alt) {
    vector<array<int,4>> el;
    array<int,4> a={0,1,2,3};
    do {
        int s=0;
        for (int i=0;i<4;i++) for (int j=0;j<i;j++) s+=a[i]<a[j];
        if (!alt || !(s%2)) el.push_back(a);
    } while (next_permutation(a.begin(),a.end()));
    Group g(alt?"A4":"S4",el.size());
    for (int i=0;i<g.n;i++) for (int j=0;j<g.n;j++) {
        for (int k=0;k<4;k++) a[k]=el[i][el[j][k]];
        g.op[i][j]=find(el.begin(),el.end(),a)-el.begin();
    }
    return g;
}
Group special() {
    using Mat=array<int,4>;
    vector<Mat> el{{1,0,0,1}};
    for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)
        if((a*d-b*c+9)%3==1 && Mat{a,b,c,d}!=el[0])el.push_back({a,b,c,d});
    if(el.size()!=24)throw runtime_error("SL2 order");
    Group g("SL2_3",24);
    for(int i=0;i<24;i++)for(int j=0;j<24;j++){
        Mat w{};
        for(int r=0;r<2;r++)for(int k=0;k<2;k++)for(int s=0;s<2;s++)
            w[r*2+s]=(w[r*2+s]+el[i][r*2+k]*el[j][k*2+s])%3;
        auto it=find(el.begin(),el.end(),w);
        if(it==el.end())throw runtime_error("closure");
        g.op[i][j]=it-el.begin();
    }
    return g;
}
vector<Group> groups(int m) {
    vector<Group> v;
    for (int b=1;b*b<=m;b++) if (!(m%b)) v.push_back(meta(m/b,b)); // GB and BB
    if (!(m%24)) v.push_back(timesC(special(),m/24));
    for(int u=2;u*u*u<=m;u++) if(m%u==0)
        for(int t=u;t*t<=m/u;t++) if(m%(t*u)==0)
            v.push_back(timesC(meta(m/u/t,t),u));
    if (!(m%2)) v.push_back(meta(m/2,2,m/2-1));
    if (!(m%4)) v.push_back(meta(m/2,2,m/2-1,m/4));
    if (!(m%6)) {
        v.push_back(timesC(meta(3,2,2),m/6));
        v.push_back(timesC(meta(m/6,2,m/6-1),3));
    }
    if (!(m%12)) v.push_back(timesC(perm4(true),m/12));
    if (!(m%24)) v.push_back(timesC(perm4(false),m/24));
    for (int b=3;b<=13;b++) if (!(m%b)) {
        int a=m/b;
        for (int r=2;r<a-1;r++) {
            int t=1;
            for (int j=1;j<=b;j++) t=t*r%a;
            if (t==1) { v.push_back(meta(a,b,r)); break; }
        }
    }
    for (auto& g:v) g.validate();
    return v;
}
using Polys=vector<vector<int>>;
// Lift an l by l matrix of left multipliers A and a single right
// multiplier B. l=1 is the 2BGA construction, l=2 is LP(A,B).
Code lift(const Group& g,const Polys& p,int l) {
    int m=g.n,s=l*m;
    Code c(2*s,s);
    for (int i=0;i<l;i++) for (int j=0;j<m;j++) {
        int u=i*m+j;
        for (int k=0;k<l;k++) for (int a:p[i*l+k]) {
            int v=k*m+g.op[a][j];
            c.h[0][u].push_back(v);
            c.h[1][v].push_back(s+u);
        }
        for (int b:p.back()) {
            int v=i*m+g.op[j][b];
            c.h[0][u].push_back(s+v);
            c.h[1][v].push_back(u);
        }
    }
    return c;
}
Polys draw(mt19937& rng,int m,int w,int l,int trial) {
    Polys p(l*l+1);
    auto sample=[&](int slot,int count,bool unit) {
        auto& a=p[slot];
        if (unit) a.push_back(0);
        while (int(a.size())<count) {
            int x=rng()%m;
            if (find(a.begin(),a.end(),x)==a.end()) a.push_back(x);
        }
    };
    int aw=w/2;
    if (trial%5==0 && aw>2 && w!=6) aw--;
    if (l==2 && trial%2) aw=w-aw;
    if (l==1) sample(0,aw,true);
    else {
        sample(0,aw-1,true); sample(1,1,true);
        sample(2,1,true); sample(3,aw-1,false);
    }
    sample(l*l,w-aw,true);
    return p;
}
struct Board {
    int best[9][401][17]{};
    explicit Board(string path) {
        ifstream file(path);
        string line;
        if (!getline(file,line)) throw runtime_error("no board");
        while (getline(file,line)) {
            replace(line.begin(),line.end(),',',' ');
            int n,k,d,w;
            if (!(istringstream(line)>>n>>k>>d>>w)) throw runtime_error("board row");
            for (int W=w;W<=8;W++) for (int N=n;N<=400;N++)
                for (int D=1;D<=min(d,16);D++) best[W][N][D]=max(best[W][N][D],k);
        }
    }
};
int main(int argc,char** argv) {
    if(argc!=2)return 2;
    Board b("data/board.csv");
    Board previous("data/prior.csv");
    mt19937 rng(165732);
    int samples=stoi(argv[1]);
    for(int m=36;m<=160;m++){
        auto gs=groups(m);
        for(auto& g:gs) {
            cout<<"table "<<g.name<<" size "<<m<<endl;
            for(int l:{1,2})for(int w:{6,5,7,8}) {
                int n=2*m*l,trials=w==6?samples:samples/4;
                if(n>(w==6?400:350))continue;
                int positive=0,screened=0,kept=0,maxk=0;
                for(int i=0;i<trials;i++){
                    auto p=draw(rng,m,w,l,i);
                    auto c=lift(g,p,l);
                    c.check(w);
                    int k=dimension(c);
                    if(!k)continue;
                    positive++;
                    maxk=max(k,maxk);
                    int d=8;
                    while(d<=16 && max(b.best[w][n][d],previous.best[w][n][d])>=k)d++;
                    if(d>(w==6?14:11))continue;
                    screened++;
                    if(!passes(c,d,1,rng,4))continue;
                    kept++;
                    cout<<"hit "<<n<<" "<<k<<" floor "<<d<<" w "<<w<<" "<<l<<" "<<g.name;
                    for(auto& row:p){cout<<" |";for(int j:row)cout<<" "<<j;}
                    cout<<endl;
                }
                cout<<"size "<<n<<" l "<<l<<" w "<<w<<" tries "<<trials<<" positive "<<positive
                    <<" max "<<maxk<<" tested "<<screened<<" passed "<<kept<<" "<<g.name<<endl;
            }
        }
    }
}
