#define REDUCE_TABLE
#include "search.cpp"
// Each transpose produces another set of free inputs and required linear forms.
Stage improve(Mat const& m,Stage cur,bool bin,int rounds){
    const Mat tr=transpose(m);
    int n=sz(m.front()),r=int(m.size());
    for(int pass=0;pass<rounds;pass++){
        bool rev=pass%2;
        if(rev&&(bin&&r>62))continue;
        Builder b(rev?tr:m,bin);
        Stage g=rev?reverseGraph(cur,n):cur;
        auto helpers=b.helpers(g);
        require(b.cover(helpers));
        g=b.refine(b.result(),80);
        if(rev)g=reverseGraph(g,r);
        if(g.g.size()<=cur.g.size())cur=g;
    }
    return cur;
}
int main(int argc,char**argv){
    require(argc>=4);
    for(int i=3;i<argc;i++){
        string name=argv[i];SLP z(name);
        gen.seed(331);
        Factors t=z.maps();verify(z,t);
        auto file=name.substr(name.rfind('/')+1);
        cout<<file<<" "<<cost(z)<<flush;
        for(int j=0;j<3;j++){
            Stage g=j==2?reverseGraph(z.stages[j],z.r):z.stages[j];
            g=improve(t[j],g,z.p,stoi(argv[2]));
            z.stages[j]=j==2?reverseGraph(g,z.c()):g;
            cout<<" "<<z.stages[j].g.size()<<flush;
        }
        require(z.maps()==t);
        if(z.p)for(auto& side:z.stages){
            for(auto& g:side.g){g.x=abs(g.x);g.y=abs(g.y);}
            for(int& x:side.taps)x=abs(x);
        }
        cout<<" "<<cost(z)<<endl;
        z.write(string(argv[1])+"/"+file);
    }
}
