// each line: n i |G| deg adj ; test every edge at vertex 0 on Ham cycle (vertex-transitive)
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u;
int n,d; vector<vector<int>> A; mt19937 R(1);
bool heur(int a,int b){ // path from a.. with fixed edge a-b: rotate, keep edge a-b
 for(int tr=0;tr<300;tr++){ vector<int>p={a,b};vector<char>in(n);in[a]=in[b]=1;
  for(int st=0;st<60*n;st++){ int e=p.back();vector<int>f;for(int y:A[e])if(!in[y])f.push_back(y);
   if(p.size()==(size_t)n){ if(find(A[e].begin(),A[e].end(),a)!=A[e].end())return true;}
   if(f.size()){ // least free degree
     int best=1e9,bv=0;shuffle(f.begin(),f.end(),R);for(int y:f){int c=0;for(int z:A[y])c+=!in[z];if(c<best)best=c,bv=y;}
     p.push_back(bv);in[bv]=1;}
   else{ int y=A[e][R()%A[e].size()];int k=find(p.begin(),p.end(),y)-p.begin(); if(k<1)continue; reverse(p.begin()+k+1,p.end());}
  }} return false;}
u adj[64]; long long nodes; int B; 
bool dfs(int v,u vis,int c){ if(c==n)return adj[v]>>0&1; if(++nodes>200000000)throw 1;
 u rem=~vis&((n==64?0:(1ull<<n))-1); u ok=rem|1|(1ull<<v); for(u r=rem;r;r&=r-1){int x=__builtin_ctzll(r); if(__builtin_popcountll(adj[x]&ok)<2)return false;}
 for(u r=adj[v]&rem;r;r&=r-1){int x=__builtin_ctzll(r); if(dfs(x,vis|1ull<<x,c+1))return true;} return false;}
int main(){string s;long g=0,e=0,bad=0;while(getline(cin,s)){istringstream is(s);int id;long o;is>>n>>id>>o>>d;A.assign(n,{});for(auto&v:A)for(int j=0;j<d;j++){int x;is>>x;v.push_back(x);}
 g++;for(int b:A[0]){e++;if(!heur(0,b)){ for(int i=0;i<n;i++){adj[i]=0;for(int x:A[i])adj[i]|=1ull<<x;}nodes=0;int r;try{r=dfs(b,1|1ull<<b,2);}catch(int){r=2;} if(r!=1){bad++;printf("FAIL n=%d id=%d |G|=%ld d=%d edge 0-%d %s\n",n,id,o,d,b,r?"unknown":"NO");}}}}
 printf("graphs %ld edges %ld bad %ld\n",g,e,bad);}
