// largest number of edges of a graph on i<=12 vertices without 4-cycle: branch and bound
#include <bits/stdc++.h>
using namespace std; int n,best;int A[20];int E[20]={0,0,1,3,4,6,7,9,11,13,16,18,21};
bool ok(int v,int S){ // new vertex v joined to set S: no two vertices of S have a common neighbour; each older vertex has <=1 nbr in S
 for(int u=0;u<v;u++)if(__builtin_popcount(A[u]&S)>1)return false;return true;}
bool rec(int v,int m,int target){ if(v==n)return m>=target; if(m+ (0)+0<0)return false;
 // remove-min-degree order: vertex added last has the least degree => degree of v in graph so far <= 2m'/(v+1)
 for(int S=(1<<v)-1;S>=0;S--){int d=__builtin_popcount(S); int mm=m+d; if(2*mm<d*(v+1))continue; // min degree d of a graph with v+1 vertices
  if(!ok(v,S))continue; // bound: later vertices i add at most floor(2e/(i+1))
  if(mm>E[v+1]&&v+1<n)continue; int b=mm;for(int i=v+1;i<n;i++){int x=0;while(x<i&&2*(b+x+1)>=(x+1)*(i+1))x++;b+=x;} if(b<target)continue;
  A[v]=S;for(int u=0;u<v;u++)if(S>>u&1)A[u]|=1<<v; bool r=rec(v+1,mm,target); for(int u=0;u<v;u++)A[u]&=~(1<<v); A[v]=0; if(r)return true;}
 return false;}
int main(){for(n=2;n<=11;n++){memset(A,0,sizeof A);bool a=rec(0,0,E[n]);memset(A,0,sizeof A);bool b=rec(0,0,E[n]+1);printf("ex(%d;C4)=%d: reached %d, exceeded %d\n",n,E[n],a,b);fflush(stdout);}}
