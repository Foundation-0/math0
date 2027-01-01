#include <cstdio>
#include <cstdlib>
#include <cstdint>
int A[65536][12], cnt,num,match;
bool used[65536];
int adr(int* x){unsigned h=0;for(int j=0;j<12;j++)h=(h*107+x[j])&65535;
while(used[h]){int i=0;while(i<12&&x[i]==A[h][i])i++;if(i==12)return h;h=(h+1)&65535;}return h;}
int main(){
int P[23];P[0]=1;for(int j=1;j<23;j++)P[j]=2*P[j-1]%47;
for(int s=0;s<177147;s++){
 int C[23]={1},q=s,m=0;
 for(int j=1;j<=11;j++){C[j]=C[23-j]=4*(q%3)-3;q/=3;C[0]-=2*C[j];m+=2*C[j]*C[j];}
 if(abs(C[0])>5||m+C[0]*C[0]>199)continue;
 int x[12];for(int j=0;j<12;j++){
  int r=0;for(int i=0;i<23;i++)r+=P[(i*j)%23]*C[i]; x[j]=(r*r)%47;}
 int h=adr(x);if(!used[h]){used[h]=true;cnt++;for(int j=0;j<12;j++)A[h][j]=x[j];}
 num++;
}
for(int h=0;h<65536;h++)if(used[h]){int y[12];for(int j=0;j<12;j++)y[j]=((j?232:2)-A[h][j]+47)%47;if(used[adr(y)])match++;}
printf("mod 47 words %d profiles %d complementary %d\n",num,cnt,match);
}
