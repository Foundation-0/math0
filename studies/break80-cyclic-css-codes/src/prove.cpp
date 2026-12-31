#include "linear.hpp"
int main(int argc,char **argv) {
    try {
        bool find=argc==2 && string(argv[1])=="find";
        check(argc==1 || find,"mode");
        Proof a;
        Bits v[2];
        if(!find) for(int t=0;t<2;++t) {
            v[t]=a.read(24);
            check(a.logical(v[t],t),"witness");
        }
        string extra;
        check(!(cin>>extra),"trailing input");
        cout<<a.n<<" "<<a.k<<" "<<a.w<<" "<<a.p<<" "<<a.d
            <<" "<<a.b[0].rank<<" "<<a.b[1].rank<<endl;
        for(int t=0;t<2;++t) {
            Search s(a,t);
            int d=find?a.d:(int)v[t].count();
            check(d>=a.d,"distance");
            check(!s.through(d-1),"shorter logical");
            if(find) {
                while(!s.through(d)) check(++d<=24,"witness not found");
                v[t]=s.found;
                check(a.logical(v[t],t) && (int)v[t].count()==d,"search");
            }
            cout<<"XZ"[t]<<" "<<d<<" "<<s.nodes<<" "<<s.leaves;
            for(int i=0;i<a.n;++i) if(v[t][i]) cout<<" "<<i;
            cout<<endl;
        }
        check(min(v[0].count(),v[1].count())==(size_t)a.d,"minimum");
    } catch (const exception &e) {
        cerr<<"Rejected: "<<e.what()<<endl;
        return 1;
    }
}
