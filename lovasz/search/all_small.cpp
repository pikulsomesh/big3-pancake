// Reads transitive permutation groups, one per line: "n id k  gen1 ... genk" (images, 1-based).
// For each group lists every MINIMAL connected union of orbital graphs and looks for a Hamilton cycle.
// Every connected vertex-transitive graph on n vertices contains such a union (take its full
// automorphism group), so a cycle in each of them settles every graph on n vertices.
// A graph with no cycle found by the quick search is printed for the exact programs.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n; mt19937 rng(1);
bool connected(const vector<u64>&a){u64 all=(n==64?~0ull:(1ull<<n)-1),s=1,f=1;while(f){int v=__builtin_ctzll(f);f&=f-1;u64 w=a[v]&~s;s|=w;f|=w;}return s==all;}
// rotation-extension search; the cycle is verified edge by edge before it is accepted
bool ham(const vector<u64>&a){
  if(n==2) return false;
  for(int tr=0;tr<400;tr++){ vector<int>p{(int)(rng()%n)}; u64 in=1ull<<p[0];
    for(int st=0;st<60*n;st++){ int e=p.back(); u64 f=a[e]&~in;
      if(f){ int best=-1,bd=1<<30; u64 g=f; while(g){int v=__builtin_ctzll(g);g&=g-1;int d=__builtin_popcountll(a[v]&~in)*4+rng()%4;if(d<bd){bd=d;best=v;}} p.push_back(best);in|=1ull<<best; continue;}
      if((int)p.size()==n && (a[e]>>p[0]&1)){ u64 s=0; bool ok=true; for(int i=0;i<n;i++){s|=1ull<<p[i]; ok&=a[p[i]]>>p[(i+1)%n]&1;} if(ok&&__builtin_popcountll(s)==n) return true; abort(); }
      if(rng()%8==0){reverse(p.begin(),p.end());continue;}
      u64 g=a[e]; int k=rng()%__builtin_popcountll(g); while(k--) g&=g-1; int v=__builtin_ctzll(g);
      int i=find(p.begin(),p.end(),v)-p.begin(); reverse(p.begin()+i+1,p.end()); } }
  return false; }
int main(){ string line; long groups=0,graphs=0,bad=0; unordered_set<u64> seen,badset; long ext=0; map<int,long> byval; int lastn=0;
  while(getline(cin,line)){ istringstream is(line); int id,k; if(!(is>>n>>id>>k)) continue; groups++; lastn=n;
    vector<vector<int>>g(k,vector<int>(n)); for(auto&x:g)for(int&y:x){ if(!(is>>y)){fprintf(stderr,"bad input\n");return 1;} y--;}
    vector<int> uf(n*n); iota(uf.begin(),uf.end(),0); function<int(int)> F=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){ uf[F(i*n+j)]=F(j*n+i); for(auto&x:g) uf[F(i*n+j)]=F(x[i]*n+x[j]); }
    for(int j=1;j<n;j++){} map<int,vector<u64>> orb; for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){auto&o=orb[F(i*n+j)];if(o.empty())o.assign(n,0);o[i]|=1ull<<j;}
    vector<vector<u64>> O; for(auto&o:orb)O.push_back(o.second); int m=O.size();
    auto uni=[&](const vector<int>&s,int skip){vector<u64>a(n,0);for(int t=0;t<(int)s.size();t++)if(t!=skip)for(int i=0;i<n;i++)a[i]|=O[s[t]][i];return a;};
    // components of a union: number shrinks strictly along a minimal set, in any order
    auto comps=[&](const vector<u64>&a){u64 d=0;int c=0;for(int i=0;i<n;i++)if(!(d>>i&1)){c++;u64 s=1ull<<i,f=s;while(f){int v=__builtin_ctzll(f);f&=f-1;u64 w=a[v]&~s;s|=w;f|=w;}d|=s;}return c;};
    vector<int> s; function<void(int,int)> rec=[&](int from,int c){
      if(c==1){ for(int t=0;t<(int)s.size();t++) if(s.size()>1&&connected(uni(s,t))) return;
        auto a=uni(s,-1); u64 h=n; for(u64 x:a){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);h*=0xff51afd7ed558ccdull;h^=h>>33;} 
        // Hamiltonicity passes to larger graphs, so above a failing union it is enough to add one more orbital
        auto above=[&](){ for(int t=0;t<m;t++) if(find(s.begin(),s.end(),t)==s.end()){ auto b=a; for(int i=0;i<n;i++)b[i]|=O[t][i]; ext++; if(!ham(b)){bad++;printf("NOCYCLE-ABOVE n=%d group=%d val=%d\n",n,id,__builtin_popcountll(b[0]));} } };
        if(!seen.insert(h).second){ if(badset.count(h)) above(); return; }
        graphs++; byval[__builtin_popcountll(a[0])]++;
        if(!ham(a)){ bad++; badset.insert(h); above(); printf("NOCYCLE n=%d group=%d val=%d adj",n,id,__builtin_popcountll(a[0])); for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a[i]>>j&1)printf(" %d-%d",i,j); puts(""); } return; }
      for(int t=from;t<m;t++){ s.push_back(t); int c2=comps(uni(s,-1)); if(c2<c) rec(t+1,c2); s.pop_back(); } };
    rec(0,n); }
  printf("DONE n=%d groups=%ld distinct labelled graphs=%ld no cycle found=%ld (one-orbital extensions of those checked=%ld)\n",lastn,groups,graphs,bad,ext); }
