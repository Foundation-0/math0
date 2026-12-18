// Select a test input only. Both independent checkers run from scratch.
#include <iostream>
#include <algorithm>
using namespace std;
int N, t, marks[64], dest[64], skips, cap;
bool occ[1024], used[1024];
bool blocked(int i, int h, int j, bool skipped) {
    if (i == t) return !skipped;
    if (!skipped && !blocked(i+1,h,j,true)) return false;
    for (int x : {marks[i],marks[i]+h}){
        int a=0;
        for(;a<j;a++){
            int d=abs(x-dest[a]);
            if(!d||d>=N||used[d])break;
            used[d]=true;
        }
        dest[j]=x;
        bool ok=a<j||blocked(i+1,h,j+1,skipped);
        while(a)used[abs(x-dest[--a])]=false;
        if(!ok)return false;
    }
    return true;
}
bool dfs(int i, int prev){
    if (i==t) {
        skips++;
        if (!blocked(0,3,0,false))return false;
        for(int h=1;h<=2*N+2;h++) if(!blocked(0,h,0,false)) return false;
        sort(marks,marks+t);
        cout<<'T'<<t<<' '<<N<<' ';
        for(int j=0;j<t;j++) cout<<(j?",":"")<<marks[j];
        cout<<endl;
        return true;
    }
    for(int x=prev+1;x<N-2;x++){
        int a=0;
        for(;a<i;a++){
            int d=abs(x-marks[a]);
            if(occ[d]) break;
            occ[d]=true;
        }
        marks[i]=x;
        if(a==i&&dfs(i+1,x))return true;
        while(a)occ[abs(x-marks[--a])]=false;
        if(skips>=cap)return false;
    }
    return false;
}
int main(){
    int w;
    while(cin>>t>>N>>w){
        if(t<6||t>20||N<12||N>450)return 1;
        cap=w;
        skips=0;
        fill(occ,occ+1024,false);
        marks[0]=1;marks[1]=N+3;marks[2]=2;marks[3]=N+1;
        for(int j=0;j<4;j++)for(int k=0;k<j;k++)occ[abs(marks[j]-marks[k])]=true;
        if(dfs(4,2))return 0;
        cerr<<t<<' '<<N<<' '<<skips<<endl;
    }
}
