#define REDUCE_TABLE
#include "search.cpp"
// Transfer a schedule to a neighbour, allowing the old targets as helpers.
int main(int argc,char** argv){
    require(argc>=4);
    for(int i=3;i<argc;i++){
        string name=argv[i];SLP base(name),z=base;
        gen.seed(8709);
        Factors t=z.maps();verify(z,t);
        auto path=string(argv[1])+"/"+name.substr(name.rfind('/')+1);
        cout<<path.substr(path.rfind('/')+1)<<" "<<cost(base)<<flush;
        for(int j=0;j<3;j++){
            Builder a(t[j],false);
            auto g=j==2?reverseGraph(z.stages[j],z.r):z.stages[j];
            auto h=a.helpers(g);require(a.cover(h));
            g=a.refine(a.result(),stoi(argv[2]));
            auto v=j==2?reverseGraph(g,z.c()):g;
            if(v.g.size()<z.stages[j].g.size())z.stages[j]=v;
        }
        require(z.maps()==t);
        cout<<" "<<cost(z);
        SLP best=z;
        for(int j=0;j<120;j++){
            auto p=t;
            if(!flip(p,false))break;
            if(peak(p)>1||int(p[0].size())!=z.r)continue;
            SLP cur=z;
            for(int a=0;a<3;a++)if(t[a]!=p[a]){
                auto g=a==2?reverseGraph(z.stages[a],z.r):z.stages[a];
                Builder b(p[a],false);auto e=b.helpers(g);
                require(b.cover(e));auto v=b.result();
                cur.stages[a]=a==2?reverseGraph(v,z.c()):v;
            }
            if(cost(cur)<cost(best)){require(cur.maps()==p);verify(cur,p);best=cur;}
        }
        cout<<" "<<cost(best)<<endl;
        if(cost(best)<cost(base))best.write(path);
    }
}
