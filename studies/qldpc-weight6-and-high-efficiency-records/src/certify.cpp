// A block translation must take each check to the next in its own block.
#include "css.hpp"
int verify() {
    int period,w;
    if(!(cin>>period))return 2;
    Code c=readCode(cin,w);
    if (period<1 || c.n%period || dimension(c)<=0) return 3;
    for (const auto& mat:c.h) {
        if (mat.size()%period) return 4;
        for (int i=0;i<int(mat.size());i++) {
            auto shifted=mat[i];
            for(int& j:shifted) j=(j/period)*period+(j+1)%period;
            if(shifted!=mat[(i/period)*period+(i+1)%period])return 5;
        }
    }
    string extra;
    if(cin>>extra)return 6;
    cout<<"n "<<c.n<<" k "<<dimension(c)<<" w "<<w<<" rankX "<<Span(c.h[0]).rank
        <<" rankZ "<<Span(c.h[1]).rank<<" period "<<period<<endl;
    for (int t:{0,1}) {
        Sector sector(c,t);
        cout<<(t?"Z":"X")<<endl;
        for (int d=1;d<=c.n;d++) {
            sector.nodes=sector.zero=0;
            bool found=sector.through(d,period);
            cout<<"limit "<<d<<" visits "<<sector.nodes<<" zero "<<sector.zero;
            if (found) {
                if (sector.answer.size()!=d) return 7;
                cout<<" logical";
                for (int j=0;j<c.n;j++) if (sector.answer.has(j)) cout<<" "<<j;
                cout<<endl;
                break;
            }
            cout<<" excluded"<<endl;
            if (d==c.n) return 8;
        }
    }
    return 0;
}

int main() {
    try {return verify();}
    catch(const runtime_error& error) {
        cerr<<error.what()<<'\n';
        return 9;
    }
}
