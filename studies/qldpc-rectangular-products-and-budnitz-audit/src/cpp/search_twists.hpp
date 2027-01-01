#pragma once
#include "search_model.hpp"
#include <array>
#include <string>

struct Twist {
  string swaps;                  // One entry per nonzero block of A in row order.
  vector<int> u,v;               // Coefficients of the signed shifts.
};
const vector<Twist> T6={
  {"000000000000001000010100000010001000001000000000",
   {-1,1,1,-1,-1,0,0,-2,-1,-1,-2,0,-2,-2,-2,-2,0,0,0,1,0,0,2,0,1,1,1,1,0,0,0,2,2,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0},
   {1,1,1,3,3,0,0,2,1,1,2,0,0,2,0,2,0,0,0,-1,0,0,0,0,1,1,1,1,2,0,0,-2,0,0,0,0,2,2,0,0,0,0,0,0,0,0,0,0}},
  {"000000000011000000101100000100011011000000011000",
   {1,1,1,1,1,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
   {-1,0,0,0,0,0,0,0,1,1,0,0,0,-1,0,-1,0,0,0,-1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0}},
  {"000001010111000000000000000111000100000000000000",
   {0,0,0,0,0,0,0,0,0,0,0,0,1,2,1,2,1,0,-1,-1,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0},
   {0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0}},
};
const vector<Twist> T8={
  {"000000110110000000101110",
   {0,0,0,0,0,0,0,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0},
   {0,-1,0,-2,-1,-1,-1,0,1,2,0,1,1,1,0,0,2,0,0,0,0,0,0,0}},
  {"000000000001101100110110",
   {1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0},
   {1,1,1,2,0,1,0,0,0,-2,-1,-1,0,-1,-1,0,2,0,0,0,0,0,0,0}},
};

// A base edge i,j sends (r,t) to (r+a_ij+(-1)^t b_ij,t xor s_ij).
// The qubit involution flips j to pi(j) and r to -r, preserving t.
// The first member of each column pair absorbs the original h.
inline Lift double_cover(int w,int p,int which,const vector<int>& a) {
  if((w!=6&&w!=8)||int(a.size())!=w||p<=0) throw invalid_argument("parameters");
  const Twist& T=(w==6?T6:T8).at(which);
  Lift B=w==6?six(p,a[0],a[1],a[2],a[3]):eight(p,a[0],a[1],a[2],a[3],a[4],a[5]);
  Lift M{p,vector<vector<pair<int,int>>>(B.A.size()*2),{},vector<int>(2*B.pi.size())};
  for(int j:B.pi)for(int t=0;t<2;t++)M.pi.push_back(2*j+t);
  size_t k=0;
  for(size_t i=0;i<B.A.size();++i)for(auto [j,h]:B.A[i]){
    int beta=T.u.at(k)*a[w-2]+T.v.at(k)*a[w-1];
    int swap=T.swaps.at(k)-'0';
    int alpha=h-(j<B.pi[j]?B.h[j]:0);
    for(int t=0;t<2;t++)M.A[2*i+t].push_back({2*j+(t^swap),M.mod(alpha+(t?-beta:beta))});
    ++k;
  }
  return M;
}
inline void check_pairs(const Lift& L){
  for(auto &a:L.A) for(auto &b:L.A){
    vector<int> residues;
    for(auto [j,x]:a)for(auto [k,y]:b)if(j==L.pi.at(k))residues.push_back(L.mod(x+y));
    sort(residues.begin(),residues.end());
    if(residues.size()%2) throw runtime_error("odd overlap size");
    for(size_t i=0;i<residues.size();i+=2)if(residues[i]!=residues[i+1])throw runtime_error("unpaired overlap");
  }
}
