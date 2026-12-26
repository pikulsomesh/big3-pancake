// exact number of Hamilton cycles by full backtracking; also longest-path check for Hamilton paths
#include <bits/stdc++.h>
using namespace std; int n; vector<vector<int>> A; long c; vector<char> in; bool paths; 
void rec(int v,int k,int s){ if(k==n){ if(paths)c++; else for(int w:A[v])if(w==s)c++; return;} for(int w:A[v])if(!in[w]){in[w]=1;rec(w,k+1,s);in[w]=0;} }
int main(){ string l; while(getline(cin,l)){ istringstream is(l); string nm; int m; is>>nm>>n; A.assign(n,{}); int u,v; m=0; while(is>>u>>v){A[u].push_back(v);A[v].push_back(u);m++;} for(auto&a:A) if(a.size()!=3){printf("%s not cubic\n",nm.c_str());}
 in.assign(n,0); in[0]=1; c=0; paths=false; rec(0,1,0); long hc=c/2; double e=exp(1)*sqrt(M_PI/(2*n))*pow(4/3.,n/2.); long hp=-1; if(n<=30){c=0;paths=true;rec(0,1,0);hp=c;} printf("%s n=%d cycles=%ld random-average=%.1f ratio=%.2f paths-from-one-vertex=%ld\n",nm.c_str(),n,hc,e,hc/e,hp);} }
