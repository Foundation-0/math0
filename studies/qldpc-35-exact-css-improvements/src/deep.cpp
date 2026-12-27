#include "cut.hpp"

// For each side, extend a cut only while its columns destroy exactly
// one pivot each and no two lie in the same minimum opposite logical.
vector<Set> extend(const Code& c,int t,int d,int limit){
    const auto& a=c.h[t];
    const int rank=Span(a).rank;
    Sector sector(c,1-t);
    vector<Word> supports;
    sector.collect=&supports;
    sector.through(d);
    bool bad[320][320]{};
    for(auto& v:supports){
        Set supp;
        for(int i=0;i<c.n;i++)if(v.has(i))supp.push_back(i);
        for(int x:supp)for(int y:supp)bad[x][y]=true;
    }
    vector<Set> frontier(1);
    cout<<(t?" Z":" X")<<" supports "<<supports.size()<<" sets";
    for(int j=1;j<=limit;j++){
        vector<Set> next;
        for(auto& s:frontier)for(int q=s.empty()?0:s.back()+1;q<c.n;q++){
            if(any_of(s.begin(),s.end(),[&](int p){return bad[p][q];}))continue;
            auto r=s;r.push_back(q);
            if(Span(omit(a,r)).rank==rank-j)next.push_back(r);
        }
        cout<<" "<<next.size()<<flush;
        if(next.empty())break;
        frontier.swap(next);
    }
    return frontier;
}
int main(int argc,char** argv){
    if(argc!=2)return 1;
    string name;
    int w,d;
    mt19937 rng(3956);
    while(cin>>name){
        Code c=readCode(cin,w);cin>>d;
        int k=dimension(c);
        cout<<name<<flush;
        auto x=extend(c,0,d,stoi(argv[1]));
        auto z=extend(c,1,d,stoi(argv[1]));
        cout<<endl;
        for(int trial=0;trial<12;trial++){
            const auto &u=x[rng()%x.size()],&v=z[rng()%z.size()];
            if(any_of(u.begin(),u.end(),[&](int q){return contains(v,q);}))continue;
            Code child=shorten(c,u,v);
            if(dimension(child)!=k||!passes(child,d-1,1,rng,16))continue;
            cout<<"candidate "<<name<<" "<<child.n<<" "<<k<<" "<<d-1<<" "<<w;
            for(auto& a:{u,v}){cout<<" |";for(int i:a)cout<<" "<<i;}
            cout<<endl;break;
        }
    }
}
