#pragma once
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
struct Lift {
  int p;
  vector<vector<pair<int,int>>> A;
  vector<int> pi,h;
  int mod(int x) const {return (x%p+p)%p;}
  int D(int q) const {return pi.at(q/p)*p+mod(h.at(q/p)-q%p);}
  vector<vector<int>> rows(bool flip) const {
    vector<vector<int>> ans;
    for (auto &a:A) for (int r=0;r<p;r++){
      vector<int> row;
      for(auto [j,s]:a){
        int q=p*j+mod(r+s);
        row.push_back(flip?D(q):q);
      }
      ans.push_back(row);
    }
    return ans;
  }
};
static Lift six(int p,int b,int c,int d,int e) {
  Lift M{p,{
    {{0,0},{6,0},{7,0},{8,0},{10,0},{17,-2*d}},
    {{4,0},{8,0},{9,-2*d},{13,-b-d},{16,-d},{17,-d}},
    {{2,0},{5,0},{6,0},{10,e},{11,c-2*d},{14,-b+c-3*d}},
    {{2,0},{4,b},{5,b+d},{7,0},{9,b+e},{16,b+e}},
    {{3,0},{6,0},{8,2*d},{13,d},{14,0},{15,0}},
    {{0,0},{1,b},{2,b-c+2*d},{4,b-d},{11,b+e},{15,b}},
    {{3,0},{10,2*d},{11,c},{12,c},{15,c},{16,c}},
    {{1,0},{3,d},{7,d},{12,2*d},{14,e},{17,0}}
  },{},vector<int>(18)};
  for(int i=0;i<18;++i)M.pi.push_back((i+9)%18);
  return M;
}
static Lift eight(int p,int F,int G,int H,int J,int K,int L) {
  int u[]={0,G-K,-F+G-K,G-H+J-L,J-L,G-H+J-K-L,-F+G+J-K-L,G};
  int v[]={0,-F+G+J-K,-F+G,-H+J,-H+J-L,-F+G-H+J-K,-F+G-H+J-L,J};
  int x=F-G+K,y=H-J+L;
  Lift M{p,vector<vector<pair<int,int>>>(3),{7,2,1,4,3,6,5,0},{0,x,x,y,y,x+y,x+y,0}};
  for(int j=0;j<8;++j){
    M.A[0].push_back({j,0}); M.A[1].push_back({j,-u[j]}); M.A[2].push_back({j,-v[j]});
  }
  return M;
}
