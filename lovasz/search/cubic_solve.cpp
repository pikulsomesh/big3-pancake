// Hamilton cycles in large cubic graphs, by switching a 2-factor along alternating cycles.
// Input, one graph per line, either
//   C name deg k t1 perm1 ... : cubic Cayley graph; k generators with type 2 (involution) or 0 (use g and g^-1)
//   E name n m u1 v1 ...      : cubic graph by edges (1-based)
// A reported cycle is walked and checked. TIMEOUT proves nothing.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; mt19937 rng(7);
int n; vector<array<int,3>> A; vector<int> M; // M[v] = neighbour joined by the matching edge left out of the 2-factor
int cycles(vector<int>&lab){ lab.assign(n,-1); int c=0; for(int s=0;s<n;s++)if(lab[s]<0){int p=-1,v=s; do{lab[v]=c; int nx=-1; for(int w:A[v]) if(w!=M[v]&&w!=p){nx=w;break;} p=v; v=nx;}while(v!=s); c++;} return c; }
int girth(){ int g=1<<30; for(int s=0;s<1;s++){ vector<int>d(n,-1),pa(n,-1); deque<int>q{s}; d[s]=0; while(q.size()){int v=q.front();q.pop_front(); for(int w:A[v]){ if(d[w]<0){d[w]=d[v]+1;pa[w]=v;q.push_back(w);} else if(w!=pa[v]) g=min(g,d[v]+d[w]+1);} } } return g; }
bool solve(double limit,int&it){ clock_t t0=clock(); vector<int>lab,l2; int c=cycles(lab); it=0;
  vector<int> mark(n,0); int stamp=0; vector<int> path;
  while(c>1){ if(it%4000==3999){ fill(M.begin(),M.end(),-1); for(int s=0;s<n;s++){int u=s; while(u>=0&&M[u]<0){int w=A[u][rng()%3],x=M[w]; M[u]=w;M[w]=u; if(x>=0)M[x]=-1; u=x;}} c=cycles(lab); }
    if((clock()-t0)/(double)CLOCKS_PER_SEC>limit) return false; it++;
    int u; do u=rng()%n; while(lab[u]==lab[M[u]]);
    // random alternating search from M-edge u - M[u] back to u; breadth first with random order
    stamp++; vector<array<int,2>> q; q.push_back({M[u],-1}); mark[u]=mark[M[u]]=stamp; int goal=-1; bool longer=rng()%4==0;
    for(size_t h=0;h<q.size()&&goal<0;h++){ int v=q[h][0]; int r=rng()%3; for(int i=0;i<3;i++){int w=A[v][(i+r)%3]; if(w==M[v]) continue; if(w==u&&h>0){goal=h; if(longer&&rng()%2){goal=-1;continue;} break;} if(mark[w]==stamp||mark[M[w]]==stamp) continue; mark[w]=mark[M[w]]=stamp; q.push_back({M[w],(int)h}); } }
    if(goal<0) continue; path.clear(); for(int h=goal;h>=0;h=q[h][1]) path.push_back(q[h][0]); // vertices x with M-edge M[x]-x traversed, last is M[u]
    vector<pair<int,int>> nw; vector<int> xs(path.rbegin(),path.rend()), ms; for(int x:xs) ms.push_back(M[x]); int k=xs.size();
    for(int i=0;i<k;i++) nw.push_back({xs[i],ms[(i+1)%k]});
    for(auto&e:nw){M[e.first]=e.second;M[e.second]=e.first;}
    int c2=cycles(l2); if(c2<=c||rng()%200==0){c=c2;lab.swap(l2);} else for(int i=0;i<k;i++){M[xs[i]]=ms[i];M[ms[i]]=xs[i];} }
  // independent walk
  vector<char> seen(n,0); int p=-1,v=0; for(int i=0;i<n;i++){ if(seen[v]) abort(); seen[v]=1; int nx=-1; for(int w:A[v]) if(w!=M[v]&&w!=p){nx=w;break;} bool ok=false; for(int w:A[v]) ok|=w==nx; if(!ok) abort(); p=v; v=nx;} if(v!=0) abort(); return true; }
int main(int argc,char**argv){ double lim=argc>1?atof(argv[1]):20; string line; while(getline(cin,line)){ istringstream is(line); string ty,name; is>>ty>>name; A.clear(); M.clear(); 
    if(ty=="C"){ int d,k; is>>d>>k; vector<P> g; vector<int> inv; for(int i=0;i<k;i++){int t;is>>t;P p(d),q(d);for(int j=0;j<d;j++){int y;is>>y;p[j]=y-1;q[y-1]=j;} g.push_back(p); if(t==0)g.push_back(q);} if(g.size()!=3||!is){printf("bad %s\n",name.c_str());continue;}
      auto hs=[](const P&p){size_t h=1469598103934665603ull;for(auto c:p){h^=c;h*=1099511628211ull;}return h;}; unordered_map<P,int,decltype(hs)> id(1<<16,hs); vector<const P*> el; P e(d); iota(e.begin(),e.end(),0); el.push_back(&id.emplace(e,0).first->first);
      bool big=false; for(size_t h=0;h<el.size();h++){ array<int,3> r; for(int i=0;i<3;i++){P x(d);const P&y=*el[h];for(int j=0;j<d;j++)x[j]=g[i][y[j]];auto z=id.emplace(x,(int)el.size());if(z.second)el.push_back(&z.first->first);r[i]=z.first->second;} A.push_back(r); if(el.size()>400000){big=true;break;} }
      if(big){printf("skip %s\n",name.c_str());continue;} n=A.size(); if(g[0]==g[1]) continue;
      if(k==2&&A[A[A[0][0]][0]][0]==0){ // generator of order 3: contract the triangles (same Hamiltonicity)
        vector<int> tr(n,-1); int c=0; for(int v=0;v<n;v++)if(tr[v]<0){int x=A[v][0];tr[v]=tr[x]=tr[A[x][0]]=c++;} vector<array<int,3>>B(c); vector<int>q(c,0); for(int v=0;v<n;v++)B[tr[v]][q[tr[v]]++]=tr[A[v][2]]; bool simple=true; for(int v=0;v<c;v++)simple&=B[v][0]!=B[v][1]&&B[v][0]!=B[v][2]&&B[v][1]!=B[v][2]&&B[v][0]!=v; if(!simple){printf("not simple %s\n",name.c_str());continue;} A=B;n=c;name+="/C3"; } }
    else { int m; is>>n>>m; A.assign(n,{-1,-1,-1}); M.assign(n,-1); vector<int>cnt(n,0);
      for(int i=0;i<m;i++){int u,v;is>>u>>v;u--;v--;if(!is||cnt[u]>2||cnt[v]>2){puts("not cubic");exit(1);}A[u][cnt[u]++]=v;A[v][cnt[v]++]=u;} }
    M.assign(n,-1);
    // random perfect matching: an unmatched vertex takes a random neighbour, which frees that one's partner
      for(int s=0;s<n;s++){int u=s; while(u>=0&&M[u]<0){int w=A[u][rng()%3],x=M[w]; M[u]=w;M[w]=u; if(x>=0)M[x]=-1; u=x;}}
    int it; bool ok=solve(lim,it); printf("%s %s vertices=%d girth=%d steps=%d\n",ok?"CYCLE":"TIMEOUT",name.c_str(),n,girth(),it); fflush(stdout);
    if(ok&&argc>2){ ofstream f(argv[2]); int p=-1,v=0; for(int i=0;i<n;i++){f<<v+1<<"\n"; int nx=-1; for(int w:A[v])if(w!=M[v]&&w!=p){nx=w;break;} p=v;v=nx;} } } }
