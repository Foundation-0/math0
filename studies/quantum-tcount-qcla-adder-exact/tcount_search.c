#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef uint64_t U;
typedef struct {int r; U a[80];} Set;
#define B(i) (UINT64_C(1)<<(i))
static U seed=14;
static unsigned tests,steps,flats,escapes;
static U rng(void){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;return seed;}
static int wt(U x){return __builtin_popcountll(x);}
static void flip(Set *s,U x){
    if(!x)return;
    for(int i=0;i<s->r;i++)if(s->a[i]==x){
        s->a[i]=s->a[--s->r];return;
    }
    if(s->r==80)abort();
    s->a[s->r++]=x;
}
static void cube(Set *s,U y,U a,U b,U c){
    for(int i=0;i<8;i++)flip(s,y^((i&1)?a:0)^((i&2)?b:0)^((i&4)?c:0));
}
static U rows(Set s,U m){
    U r=0;
    for(int i=0;i<s.r;i++)if((s.a[i]&m)==m)r|=B(i);
    return r;
}
static void cert(Set a,Set b,int n){
    for(U m=1;m<B(n);m++)if(wt(m)<=3 && (wt(rows(a,m)^rows(b,m))&1))abort();
}
static int nullspace(Set s,int n,U z,U *v){
    U a[12]={0},b[12],p[64]={0};
    s.a[s.r++]=0;
    for(int i=0;i<n;i++){
        a[i]=rows(s,B(i));
        b[i]=a[i]^((z&B(i))?B(s.r)-1:0);
    }
    for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int k=0;k<=j;k++){
        U x=(a[i]&a[j]&a[k])^(b[i]&b[j]&b[k]);
        while(x){
            int t=__builtin_ctzll(x);
            if(!p[t]){p[t]=x;break;}
            x^=p[t];
        }
    }
    int h=0;
    for(int j=0;j<s.r;j++)if(!p[j]){
        U x=B(j);
        for(int i=j-1;i>=0;i--)if(wt(x&p[i])&1)x|=B(i);
        v[h++]=x;
    }
    /* Project off earlier support. Reduce two-row blocks over F2. */
    U used[65]={0};
    for(int i=0;i+1<h;){
        U mask=~used[i],x=v[i],y=v[i+1];
        int a=wt(x&mask),c=wt((x^y)&mask),b=wt(y&mask);
        if(!a||!b||!c)abort();
        if(b<a||c<a){
            v[i]=b<=c?y:x^y;v[i+1]=x;
            if(i)i--;
        }else{
            if(c<b)v[i+1]^=x;
            used[i+1]=used[i]|x;i++;
        }
    }
    return h;
}
static Set todd(Set s,int n){
    Set best=s;
    unsigned char seen[4096]={0};
    for(int i=0;i<s.r;i++)for(int j=0;j<=i;j++){
        U z=s.a[i]^(j==i?0:s.a[j]),v[64];
        if(seen[z])continue;
        seen[z]=1; tests++;
        int h=nullspace(s,n,z,v);
        for(int l=0;l<h;l++){
            U y=v[l];Set t={0};
            for(int k=0;k<=s.r;k++)
                flip(&t,(k==s.r?0:s.a[k])^((y&B(k))?z:0));
            if(t.r<best.r)best=t;
        }
    }
    return best;
}
static U hash(Set s){
    U h=0;
    for(int i=0;i<s.r;i++){
        U x=s.a[i]*UINT64_C(0x9e3779b97f4a7c15);
        h^=x^(x>>17)*x;
    }
    return h;
}
static void run(Set in,int n,int goal){
    if(n>12||in.r>62)abort();
    Set s=in,best=s;
    U tabu[32]={0};
    tests=steps=flats=escapes=0;
    for(int t=0;t<2048&&best.r>goal;t++){
        Set u=todd(s,n);
        steps++;
        if(u.r>=s.r){
            if(!s.r)break;
            U y=s.a[rng()%s.r],d[4];
            for(int k=0;k<4;k++)d[k]=y^s.a[rng()%s.r];
            cube(&u,y,d[0],d[1],d[2]);
            cube(&u,y^d[3],d[0],d[1],d[2]);
            flats++;
            if(u.r>62||u.r>best.r+9)continue;
            U h=hash(u);int hit=h==hash(s);
            for(int i=0;i<32;i++)hit|=tabu[i]==h;
            if(hit)continue;
            double T=2.5-2.2*(t%128)/128.;
            if(u.r>s.r && (rng()>>11)*0x1p-53>exp((s.r-u.r)/T))continue;
            escapes++;
        }
        tabu[t%32]=hash(s);s=u;
        if(s.r<best.r)best=s;
        if(t%128==127)s=best;
    }
    cert(in,best,n);
    printf("%d %d->%d steps=%u systems=%u flats=%u accepted=%u\n",
           n,in.r,best.r,steps,tests,flats,escapes);
    for(int i=0;i<best.r;i++)printf("%u ",(unsigned)best.a[i]);
    puts("");
}
/* Ancilla-assisted option: implement a product XOR via clean AND,
   copy, X measurement and a CZ for outcome 1. Check both branches. */
static void gadget(void){
    for(int a=0;a<2;a++)for(int b=0;b<2;b++)for(int m=0;m<2;m++){
        for(int z=0;z<2;z++){
            int p=z-(z^a)-(z^b)+(z^a^b);
            if((p+2*a*b-4*z*a*b)%8)abort();
        }
        int y=a*b;
        if((-2*a*b+2*y+4*m*y+4*m*a*b)%8)abort();
    }
    puts("AND-CZ 4T both branches OK");
}
int main(void){
    gadget();
    for(int k=1;k<=3;k++){
        Set s={0};
        for(int i=0;i<k;i++)cube(&s,0,B(2*i),B(2*i+1),B(2*k));
        run(s,2*k+1,4*k+3);
    }
    for(int m=4;m<=5;m++){
        Set s={0},w={0}; U y=0;
        for(int i=0;i<m;i++){
            U a=B(i),b=B((i+1)%m),c=B(i+m);
            cube(&s,0,a,b,c);
            cube(&w,B(1)^(i==m-1?0:y),a,b,c);
            y^=c;
        }
        cert(s,w,2*m);
        printf("cycle %d splice=%d\n",m,w.r);
        run(s,2*m,4*m+3);
    }
    return 0;
}
