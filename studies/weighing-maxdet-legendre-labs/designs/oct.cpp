// Eight commuting symmetric circulants in the octonion orthogonal design.
// The signs at 0 are singletons. At every other absolute index an even
// number of blocks have nonzero entries, forced by correlation mod 2.
#include <bits/stdc++.h>
using namespace std;
uint64_t state=185012345;
unsigned rd(unsigned n){
    state^=state<<7; state^=state>>9;
    return unsigned(state%n);
}
constexpr int L=23,T=11;
int a[8][T+1],h[T+1],dist[2*L];
struct Move { int r,c,v; };
void apply(Move &m){
    int* row=a[m.r],i=m.c;
    int d=m.v-row[i];
    if(!d)return;
    // One edge from each of +/-i both forward and backward.
    if(i){
        for(int k=1;k<=T;k++)h[k]+=2*d*(row[dist[L+i-k]]+row[dist[L+i+k]]);
        h[dist[2*i]]+=d*d;
    }else for(int k=1;k<=T;k++)h[k]+=2*d*row[k];
    swap(m.v,row[i]);
}
int cost(){
    int v=0;for(int i=1;i<=T;i++)v+=h[i]*h[i];
    return v;
}
int sample(int c,bool present){
    for(int j=0;j<14;j++){
        int r=rd(8);
        if((a[r][c]!=0)==present)return r;
    }
    return -1;
}
bool searchw(int w,int runs){
    int low=INT_MAX;
    for(int start=0;start<runs;start++){
        int c0=w%4;
        if(c0+4<=8&&(w-c0>176 || rd(2)))c0+=4;
        if(w-c0>176)continue;
        memset(a,0,sizeof(a));memset(h,0,sizeof(h));
        for(int r=0;r<c0;r++)a[r][0]=1;
        for(int t=0;t<(w-c0)/4;){
            int c=1+rd(T);
            int u=sample(c,false),v=sample(c,false);
            if(u<0||v<0||u==v)continue;
            a[u][c]=rd(2)?1:-1; a[v][c]=rd(2)?1:-1;t++;
        }
        for(int k=1;k<=T;k++)for(auto& row:a)for(int j=0;j<L;j++)
            h[k]+=row[dist[j]]*row[dist[j+k]];
        
        auto mod4=[](){int s=0;for(int i=1;i<=T;i++)s+=bool(h[i]%4);return s;};
        for(int t=0;t<30000&&mod4();t++){
            int c=1+rd(T),i=sample(c,true),j=sample(c,false);
            if(i<0||j<0)continue;
            Move u{i,c,0},v{j,c,rd(2)?1:-1};
            int x=mod4();
            apply(u);apply(v);
            if(mod4()>x&&rd(8)!=0){apply(v);apply(u);}
        }
        if(mod4())continue;
        int old=cost();
        
        for(int step=0;step<160000;step++){
            if(old<low)low=old;
            if(!old){
                cout<<"23 "<<w;
                for(auto& row:a){cout<<" ";for(int j=0;j<L;j++)cout<<"-0+"[1+row[dist[j]]];}
                cout<<endl;cerr<<"found "<<w<<" "<<start<<" "<<step<<endl;return true;
            }
            int c=1+rd(T),i=sample(c,true);
            if(i<0)continue;
            Move flip{i,c,-a[i][c]};
            apply(flip);
            int cur=cost(), delta=cur-old;
            // Threshold schedule, increasing acceptance early in each restart.
            int heat=10+((10000-step%10000)*88)/10000;
            if(delta<=0 || (delta<=6*heat && rd(1u<<min(21,delta*2/heat))==0))old=cur;
            else apply(flip);
        }
    }
    cerr<<"miss "<<w<<" ";if(low==INT_MAX)cerr<<"no support";else cerr<<low;cerr<<endl;return false;
}
int main(int argc,char** argv){
    for(int j=0;j<2*L;j++)dist[j]=min(j%L,L-j%L);
    int runs=argc>1?atoi(argv[1]):6;
    if(argc>2){
        state=660184;
        for(int w:{111,143,159,135,167,155,131,139,109,157,165})searchw(w,runs);
        return 0;
    }
    for(int w:{95,111,127,143,159,175,93,107,109,113,115,117,119,129,131,133,135,137,139,141,145,147,149,151,153,155,157,161,163,165,167,169,171,173,177,179,181})searchw(w,runs);
}
