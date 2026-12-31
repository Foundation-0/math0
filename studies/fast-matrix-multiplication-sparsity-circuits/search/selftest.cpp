#include "lift.hpp"
#include "walk.hpp"
int main() {
    Rng r{83};
    for(int rep=0;rep<3000;rep++) {
        Shape d{2,2,2};
        Scheme<B> s;
        int n=1+r.pick(4);
        for(int k=0;k<n;k++) s.push_back({B{1+r.draw()%3},B{1+r.draw()%3},B{1+r.draw()%3}});
        auto target=tensor(s,d,2);
        Lift l;
        auto ans=l.run(s,d,target);
        int vars=weight(s)-2*n;
        bool ok=false;
        for(int bits=0;bits<(1<<vars) && !ok;++bits){
            int at=0;
            Scheme<T> t(n);
            for(int k=0;k<n;k++) for(int a=0;a<3;a++) {
                Word todo=s[k][a].p;
                while(todo) {
                    Word least=todo&-todo;
                    bool neg=(a==2 || todo!=s[k][a].p) && ((bits>>at++)&1);
                    (neg?t[k][a].n:t[k][a].p)|=least;
                    todo-=least;
                }
            }
            ok=tensor(t,d,0)==target;
        }
        if(ok==ans.empty()) throw runtime_error("lift");
        if(count(target.begin(),target.end(),1)>0){
            Walk<B> w(s,{},r.draw());w.run(500);w.polish(2);
            if(tensor(w.best,d,2)!=target) throw runtime_error("walk2");
            if(ok){
                Walk<T> t(ans,{},r.draw());t.run(500);t.polish(2);
                if(tensor(t.best,d,3)!=target) throw runtime_error("walk3");
            }
        }
    }
    cout<<"3000 small support tests passed\n";
}
