// Read the packaged edges afresh. Count closed walks of lengths three and four.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;
void require(bool ok) {
    if (!ok) throw runtime_error("certificate rejected");
}

int main(int argc, char** argv) try {
    require(argc<=2);
    ifstream expected("data/claims.txt"), input(argc==2 ? argv[1] : "data/edges.txt");
    require(expected.good() && input.good());
    int total=0, graphs=0;
    for (int order=137;order<=171;++order) {
        if (order==145 || (order>=161 && order<=163)) continue;
        int n,m,ref,before,now;
        require(bool(expected>>ref>>before>>now) && bool(input>>n>>m));
        require(n==order && n==ref && m==now && before<m && m<=n*(n-1)/2);
        vector<vector<int>> A(n,vector<int>(n)), B=A;
        int last=-1;
        for (int i=0;i<m;++i) {
            int x,y;
            require(bool(input>>x>>y) && 0<=x && x<y && y<n);
            require(x*n+y>last);
            last=x*n+y;
            A[x][y]=A[y][x]=1;
        }
        for (int i=0;i<n;++i)
            for (int k=0;k<n;++k) if (A[i][k])
                for (int j=0;j<n;++j) B[i][j]+=A[k][j];
        int64_t degrees=0, squares=0, tr3=0, tr4=0;
        for (int i=0;i<n;++i) {
            degrees+=B[i][i];
            squares+=B[i][i]*B[i][i];
            for (int j=0;j<n;++j) {
                tr3+=int64_t(A[i][j])*B[j][i];
                tr4+=int64_t(B[i][j])*B[j][i];
            }
        }
        require(degrees==2*m && tr3==0 && tr4==2*squares-degrees);
        total+=m;
        ++graphs;
    }
    require((input>>ws).eof() && (expected>>ws).eof() && total==26571);
    cout<<graphs<<" graphs, "<<total<<" edges, no triangles or quadrilaterals.\n";
    return 0;
} catch (const exception& err) {
    cerr<<err.what()<<'\n';
    return 1;
}
