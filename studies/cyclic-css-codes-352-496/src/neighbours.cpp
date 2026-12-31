// Produce upper witnesses only. Each row of output describes one logical.
#include "linear.hpp"
int main(){
    try {
        int count=get(1,10000);
        for(int i=0;i<count;++i) {
            Proof a;
            bool hit=false;
            for(int t=0;t<2 && !hit;++t) {
                Search s(a,t);
                for(int limit=6;limit<a.d && !hit;limit+=2) hit=s.through(limit);
                if(!hit)hit=s.through(a.d);
                if(hit){
                    check(a.logical(s.found,t),"logic");
                    cout<<t;
                    for(int q=0;q<a.n;++q)if(s.found[q]) cout<<' '<<q;
                    cout<<'\n';
                }
            }
            if(!hit)cout<<"-1\n";
        }
        return 0;
    }catch(const exception &e) {cerr<<e.what()<<endl;return 1;}
}
