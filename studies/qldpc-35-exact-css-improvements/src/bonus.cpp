// For the two suggested parents, test every individual cut and every
// assignment of two distinct columns to the two sets (including equal sides).
#include "cut.hpp"
#include <map>
int main(){
    string name;
    int w,d;
    while(cin>>name){
        Code parent=readCode(cin,w);
        cin>>d;
        for(int how=0;how<5;how++){
            map<pair<int,int>,int> hist;
            int tested=0;
            for(int i=0;i<parent.n;i++)for(int j=0;j<(how<2?1:parent.n);j++){
                if(how>=2 && (j==i || (how!=3 && j<i)))continue;
                Set cuts[2];
                cuts[how==1||how==4].push_back(i);
                if(how>=2)cuts[how>=3].push_back(j);
                auto c=shorten(parent,cuts[0],cuts[1]);
                c.check(w,false);
                Sector x(c,0),z(c,1);
                int k=c.n-x.stab.rank-z.stab.rank;
                int bound=1;
                while(bound<d&&!x.through(bound)&&!z.through(bound))bound++;
                if(bound>=d)cout<<"retained "<<name<<" "<<how<<" "<<i<<" "<<j<<endl;
                hist[{k,bound}]++;
                tested++;
            }
            const char* labels[]={"X","Z","XX","XZ","ZZ"};
            cout<<name<<" "<<labels[how]<<" tested "<<tested;
            for(const auto& [kd,count]:hist)
                cout<<" | k "<<kd.first<<" min(d,"<<d<<") "<<kd.second<<" count "<<count;
            cout<<endl;
        }
    }
}
