// Finds the short words of WIDER.md, section 4, for a, b, c = [[0,1],[1,0]], [[1,-1],[0,-1]], [[1,2],[0,-1]] mod q:
// even r <= |bc|/2, product 1, r distinct first columns. Letters: b for ab = [[0,-1],[1,-1]], c for ac = [[0,-1],[1,2]].
// Random self-avoiding halves without bb (bb always leads to a repeated point), joined in the middle. A line "q -" only means that none was found.
// g++ -O3 -o find_turns find_turns.cpp && ./find_turns 100 1000 > turns.txt      # first and last q
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef array<int,4>A;
int main(int,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);
 for(int q=lo;q<=hi;q++){mt19937_64 R(q);int m=q%3?q:q/3;
  auto st=[&](const A&x,int t){int e=(t*x[1]-x[0]+2*q)%q,f=(t*x[3]-x[2]+2*q)%q;return A{x[1],e,x[3],f};};
  auto key=[&](const A&x){return (((u)x[0]*q+x[1])*q+x[2])*q+x[3];};string best;long N=8*pow(q,1.5)+1000;
  vector<int>mark((size_t)q*q,0);int stamp=0;auto dist=[&](u w1,u w2,int h){stamp++;A x{1,0,0,1};for(int i=0;i<2*h;i++){x=st(x,((i<h?w1>>i:w2>>(i-h))&1)?-1:2);int&k=mark[x[0]*q+x[2]];if(k==stamp)return false;k=stamp;}return x==A{1,0,0,1};};
  int sz=1;while(sz<2*N)sz*=2;vector<pair<u,u>>T;
  for(int h=5;4*h<=m&&h<=60&&best.empty();h++){T.assign(sz,{~0ull,0});long n=h<30?min(N,1L<<h):N;
   for(long k=0;k<n&&best.empty();k++){u w=0;A x{1,0,0,1};stamp++;bool ok=true;for(int i=0;i<h&&ok;i++){u bit=(i<1||!(w>>(i-1)&1))&&R()%2;w|=bit<<i;x=st(x,bit?-1:2);int&y=mark[x[0]*q+x[2]];ok=y!=stamp;y=stamp;}
    if(!ok)continue;u K=key(x);size_t p=K*0x9E3779B97F4A7C15ull>>20&(sz-1);while(T[p].first!=~0ull&&T[p].first!=K)p=(p+1)&(sz-1);T[p]={K,w};
    K=key(A{x[3],(q-x[1])%q,(q-x[2])%q,x[0]});p=K*0x9E3779B97F4A7C15ull>>20&(sz-1);while(T[p].first!=~0ull&&T[p].first!=K)p=(p+1)&(sz-1);
    if(T[p].first==K&&dist(T[p].second,w,h)){for(int i=0;i<2*h;i++)best+=(i<h?T[p].second>>i:w>>(i-h))&1?'b':'c';}}}
  printf("%d %s\n",q,best.empty()?"-":best.c_str());fflush(stdout);}}
