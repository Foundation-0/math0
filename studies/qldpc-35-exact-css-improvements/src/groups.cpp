// Two-sided regular actions and generalized lifted products over F2[G].
#include "css.hpp"
#include <sstream>
struct Group {
    string name;
    int n,op[96][96]{},inv[96]{};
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
vector<Group> groups(int m) {
    vector<Group> v;
    for (int b=1;b*b<=m;b++) if (!(m%b)) v.push_back(meta(m/b,b)); // GB and BB
    if (!(m%2)) v.push_back(meta(m/2,2,m/2-1));
    if (!(m%4)) v.push_back(meta(m/2,2,m/2-1,m/4));
    if (!(m%6)) {
        v.push_back(timesC(meta(3,2,2),m/6));
        v.push_back(timesC(meta(m/6,2,m/6-1),3));
    }
    if (!(m%12)) v.push_back(timesC(perm4(true),m/12));
    if (!(m%24)) v.push_back(timesC(perm4(false),m/24));
    for (int b=3;b<=8;b++) if (!(m%b)) {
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
    if (trial%5==0 && aw>2) aw--;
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
    int best[9][193][15]{};
    explicit Board(string path) {
        ifstream file(path);
        string line;
        if (!getline(file,line)) throw runtime_error("no board");
        while (getline(file,line)) {
            replace(line.begin(),line.end(),',',' ');
            int n,k,d,w;
            if (!(istringstream(line)>>n>>k>>d>>w)) throw runtime_error("board row");
            for (int W=w;W<=8;W++) for (int N=n;N<=192;N++)
                for (int D=1;D<=min(d,14);D++) best[W][N][D]=max(best[W][N][D],k);
        }
    }
};
int main(int argc,char** argv) {
    if (argc!=4) { cerr<<"groups board.csv samples_per_cell seed\n"; return 2; }
    Board b(argv[1]);
    mt19937 rng(stoul(argv[3]));
    int trials=stoi(argv[2]);
    for (int m:{24,28,30,32,33,35,36,38,39,40,42,44,45,46,48,49,50,51,52,54,55,56,57,58,60,62,63,64,66,68,70,72,75,76,78,80,81,82,84,86,88,90,92,94,96})
        for (int l:{1,2}) if (m%l==0) {
            auto gs=groups(m/l);
            for (int w:{5,6,7,8}) {
                
                int positive=0,screened=0,kept=0,maxk=0;
                for (auto& g:gs) for (int i=0;i<trials;i++) {
                    auto p=draw(rng,g.n,w,l,i);
                    auto c=lift(g,p,l);
                    int k=dimension(c);
                    if (!k) continue;
                    positive++;
                    maxk=max(k,maxk);
                    int d=5;
                    while (d<=14 && b.best[w][2*m][d]>=k) d++;
                    if (d>14) continue;
                    screened++;
                    c.check(w);
                    if (!passes(c,d,1,rng,3)) continue;
                    kept++;
                    cout<<"hit "<<c.n<<" "<<k<<" floor "<<d<<" w "<<w<<" "<<l<<" "<<g.name;
                    for (auto& row:p) { cout<<" |"; for (int j:row) cout<<" "<<j; }
                    cout<<endl;
                }
                cout<<"summary n "<<2*m<<" l "<<l<<" w "<<w<<" groups "<<gs.size()
                    <<" total "<<gs.size()*trials<<" k>0 "<<positive<<" maxK "<<maxk
                    <<" screened "<<screened<<" passed "<<kept<<endl;
            }
        }
}
