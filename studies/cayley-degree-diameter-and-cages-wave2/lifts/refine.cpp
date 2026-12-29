// Additional targeted triangle searches on small deficits.
#define main triangle_main
#include "triangle.cpp"
#undef main
int main(){
    cout<<"degree,m,r,trials,missing,labels..."<<endl;
    int d,budget;
    while(cin>>d>>m>>r>>budget){
        if(!(0<m&&m<=384&&r>0&&r<m&&r*r*r%m==1&&(!(d%2)||!(m%2))))return 2;
        rng.seed(d*1000000+m*1000+r+412255);
        switch(d){
            case 10:hunt<5,false>(budget);break;
            case 12:hunt<6,false>(budget);break;
            case 13:hunt<6,true>(budget);break;
            case 14:hunt<7,false>(budget);break;
            default:return 3;
        }
    }
}
