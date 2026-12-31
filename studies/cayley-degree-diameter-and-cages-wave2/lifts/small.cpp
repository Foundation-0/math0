// Complete the K5 and Petersen searches at deck orders eight and nine.
#define AUXILIARY_DECKS
#include "dense.cpp"

int main(){
    cout<<"base,degree,D,deck,m,trials,success,min_missing_at_root"<<endl;
    for(const Base& v:bases()){
        if(v.name!="K5"&&v.name!="Petersen")continue;
        int D=(v.name=="K5"?3:5);
        for(string deck:{"C3xC3","C4xC2","C2xC2xC2","Q8"}){
            int m=deck=="C3xC3"?9:8;
            if(v.name=="K5"&&m==8)continue;
            Lift g(v,m,D,false);
            for(int a=0;a<m;a++)for(int b=0;b<m;b++){
                int z;
                if(deck=="C2xC2xC2")z=a^b;
                else if(deck=="Q8"){
                    // Elements i^x j^s. Moving j past i negates the exponent.
                    int s=a/4,t=b/4;
                    z=4*(s^t)+(a+8+(s?-b:b)+2*s*t)%4;
                }else{
                    int p=m==9?3:4;
                    z=(a+b)%p+p*((a/p+b/p)%(m/p));
                }
                g.right[b][a]=z;
                if(!z)g.inv[b]=a;
            }
            auto mul=[&](int x,int y){return g.right[y][x];};
            for(int i=0;i<m;i++){
                require(mul(i,0)==i&&mul(0,i)==i&&mul(i,g.inv[i])==0);
                for(int j=0;j<m;j++)for(int k=0;k<m;k++)require(mul(i,mul(j,k))==mul(mul(i,j),k));
            }
            Row id(m);iota(id.begin(),id.end(),0);
            g.autom.push_back(id);g.enumerate(0,Row{0});
            require(g.trials==m*m*m*m*m*m);
            cout<<v.name<<','<<v.d<<','<<D<<','<<deck<<','<<m<<','<<g.trials<<','<<g.success<<','<<g.best<<endl;
        }
    }
}
