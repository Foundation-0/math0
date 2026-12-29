/* Scalar BFS from every destination and downstream aggregation. */
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <cstdint>
using namespace std;
constexpr int k=20;
using U=uint64_t;
int main(){
    int n;if(!(cin>>n) || n>=14232)return 2;
    vector<array<int,k>> A(n);
    for(auto &r:A)for(int &v:r)if(!(cin>>v)||v<0||v>=n)return 2;
    vector<int> queue(n),dist(n),flow(n);
    vector<array<U,k>> load(n);
    vector<U> hist(n);
    int girth=n,diam=0;
    for(int root=0;root<n;root++){
        fill(dist.begin(),dist.end(),-1);fill(flow.begin(),flow.end(),1);
        queue[0]=root;dist[root]=0;
        int count=1;
        for(int j=0;j<count;j++){
            int x=queue[j];
            hist[dist[x]]++;
            for(int y:A[x])if(dist[y]<0){
                dist[y]=dist[x]+1;queue[count++]=y;
            }
        }
        if(n!=count)throw runtime_error("disconnected");
        diam=max(diam,dist[queue.back()]);
        for(int i=n-1;i>0;i--){
            int x=queue[i],p=-1;
            for(int j=0;j<k;j++){
                int y=A[x][j];
                if(dist[y]<dist[x]){
                    if(p!=-1)girth=min(girth,dist[x]*2);
                    else p=j;
                }else if(dist[y]==dist[x])girth=min(girth,dist[x]*2+1);
            }
            if(p<0)return 2;
            flow[A[x][p]]+=flow[x];load[x][p]+=flow[x];
        }
    }
    cout<<n<<" "<<k<<" "<<diam<<" "<<girth<<"\n";
    for(int h=0;h<=diam;h++)cout<<hist[h]<<" ";
    cout<<"\n";
    for(auto &row:load){
        for(U x:row)cout<<x<<" ";
        cout<<"\n";
    }
}
