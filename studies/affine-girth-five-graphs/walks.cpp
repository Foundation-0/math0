// Compute A^2, reject closed walks witnessing a triangle or quadrangle,
// then evaluate trace(A^2 A A^2)/10 to count pentagons.
#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
static void require(bool b) {if(!b) throw runtime_error("invalid graph");}
static void verify(const string& name) {
    ifstream in(name,ios::binary);
    int n,m;
    require(bool(in>>n>>m));
    require(5<=n && n<256 && m>0 && m<=n*(n-1)/2);
    vector<vector<int>> A(n,vector<int>(n)),B=A;
    vector<int> degree(n);
    string canonical=to_string(n)+" "+to_string(m)+"\n";
    int last=-1;
    for(int t=0;t<m;t++) {
        int u,v;
        require(bool(in>>u>>v));
        require(0<=u && u<v && v<n && !A[u][v] && last<n*u+v);
        last=n*u+v;
        canonical+=to_string(u)+" "+to_string(v)+"\n";
        A[u][v]=A[v][u]=1;
        degree[u]++; degree[v]++;
    }
    in.clear();in.seekg(0);
    require(string(istreambuf_iterator<char>(in),{})==canonical);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(A[i][j])
        for(int k=0;k<n;k++) B[i][k]+=A[j][k];
    long long halfTrace=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) {
        require(B[i][j]<2);
        if(A[i][j]) {
            require(B[i][j]==0);
            for(int k=0;k<n;k++) halfTrace+=B[i][k]*B[j][k];
        }
    }
    require(halfTrace>0 && halfTrace%5==0);
    cout<<n<<" "<<m<<" 5 "<<*min_element(degree.begin(),degree.end())<<" "
        <<*max_element(degree.begin(),degree.end())<<" "<<halfTrace/5<<"\n";
}
int main(int argc,char** argv) {
    if(argc<2) return 2;
    bool failed=false;
    for(int i=1;i<argc;i++) {
        try {verify(argv[i]);}
        catch(const exception&) {cout<<"REJECT\n";failed=true;}
    }
    return failed ? 1 : 0;
}
