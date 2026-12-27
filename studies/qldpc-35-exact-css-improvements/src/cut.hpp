#pragma once
// Disjoint deletion sets remove rows on one side before projecting both matrices.
#include "css.hpp"

using Set = vector<int>;
bool contains(const Set& s, int x) { return find(s.begin(),s.end(),x)!=s.end(); }

Matrix omit(const Matrix& mat,const Set& cut) {
    Matrix keep;
    for (auto& row:mat)
        if (none_of(row.begin(),row.end(),[&](int j){return contains(cut,j);}))
            keep.push_back(row);
    return keep;
}

Code shorten(const Code& c,const Set& x,const Set& z) {
    vector<int> index(c.n,-1);
    int n=0;
    for (int j=0;j<c.n;j++) if (!contains(x,j) && !contains(z,j)) index[j]=n++;
    if (n+int(x.size()+z.size())!=c.n) throw runtime_error("invalid sets");
    Code out(n,1);
    out.h[0]=omit(c.h[0],x);
    out.h[1]=omit(c.h[1],z);
    for (auto& m:out.h) for (auto& row:m) {
        Set newrow;
        for (int q:row) if (index[q]>=0) newrow.push_back(index[q]);
        row.swap(newrow);
    }
    return out;
}

