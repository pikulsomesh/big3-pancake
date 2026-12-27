// writes down and verifies Hamilton cycles for the dense family, m=(p-1)/2, all s of order m
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef array<int,4> M; int p; vector<int> inv;
M norm(M x){int f=0;for(int i=0;i<4;i++)if(x[i]){f=inv[x[i]];break;}for(auto&y:x)y=(ll)y*f%p;return x;}
M mul(const M&x,const M&y){return norm({(x[0]*y[0]+x[1]*y[2])%p,(x[0]*y[1]+x[1]*y[3])%p,(x[2]*y[0]+x[3]*y[2])%p,(x[2]*y[1]+x[3]*y[3])%p});}
struct DSU{vector<int> f;DSU(int n):f(n){iota(f.begin(),f.end(),0);}int g(int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;}};
int main(int c,char**v){mt19937 R(5);int bad=0,good=0;
 for(int ai=1;ai<c;ai++){p=atoi(v[ai]);int m=(p-1)/2;inv.assign(p,0);for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)inv[i]=j;
 for(int s=1;s<p;s++){int z=1,o=0;do{z=z*s%p;o++;}while(z!=1);if(o!=m)continue;
  M g[3]={norm({1,0,1,p-1}),norm({0,1,1,0}),norm({0,s,1,0})};
  map<M,int> id;vector<M> el;M e=norm({1,0,0,1});id[e]=0;el.push_back(e);vector<array<int,3>> nx;
  for(size_t i=0;i<el.size();i++){array<int,3> r;for(int j=0;j<3;j++){M h=mul(el[i],g[j]);auto it=id.find(h);if(it==id.end()){it=id.emplace(h,el.size()).first;el.push_back(h);}r[j]=it->second;}nx.push_back(r);}
  int N=el.size();
  // points
  vector<int> pt(N,-1);int V=0;for(int i=0;i<N;i++)if(pt[i]<0){int x=i,t=1;do{pt[x]=V;x=nx[x][t];t=3-t;pt[x]=V;}while(x!=i||t!=1);V++;}
  // unused colour: col[x] in {a,b,c}; start: a unused. Loop: a,b,a,c,...
  vector<int> col(N,0);vector<char> inS(V,0);int x=0,len=0,sp=0;int w[4]={0,1,0,2};
  // edges on the loop change state: at a vertex of the loop the unused edge becomes the b or c edge there
  do{int y=nx[x][w[len%4]];if(len%4==1||len%4==3){int t=w[len%4];col[x]=t;col[y]=t;if(!inS[pt[x]])sp++;inS[pt[x]]=1;}x=y;len++;}while(!(x==0&&len%4==0));
  // free triples
  vector<array<int,3>> T;vector<int> tr;vector<char> seen(N,0);
  for(int i=0;i<N;i++)if(!seen[i]){int y=i;int q[3];for(int j=0;j<3;j++){seen[y]=1;q[j]=pt[y];y=nx[y][0];seen[y]=1;y=nx[y][1];}
   // points of i, ia.., walk a,b: vertices i, ia, iab(same point as ia)
   int cS=inS[q[0]]+inS[q[1]]+inS[q[2]];if(cS<=1){array<int,3> u;for(int j=0;j<3;j++)u[j]=inS[q[j]]?V:q[j];T.push_back(u);tr.push_back(i);}}
  int comps=V-sp+1,need=(comps-1)/2;vector<char> in(T.size(),0);vector<int> F;
  auto build=[&](DSU&d){for(int t:F){int A=d.g(T[t][0]),B=d.g(T[t][1]),C=d.g(T[t][2]);d.f[B]=A;d.f[C]=A;}};
  vector<int> ord(T.size());iota(ord.begin(),ord.end(),0);int it=0;
  if(comps%2==1)for(;it<200000;it++){
   DSU d(V+1);build(d);shuffle(ord.begin(),ord.end(),R);
   for(int t:ord)if(!in[t]){int A=d.g(T[t][0]),B=d.g(T[t][1]),C=d.g(T[t][2]);if(A!=B&&B!=C&&A!=C){d.f[B]=A;d.f[C]=A;in[t]=1;F.push_back(t);}}
   if((int)F.size()==need)break;
   // drop one or two random triples and refill in another order
   for(int r=0;r<1+(int)(R()%2)&&F.size();r++){int j=R()%F.size();in[F[j]]=0;F[j]=F.back();F.pop_back();}}
  bool ok=(int)F.size()==need&&comps%2==1;
  if(ok){for(int t:F){int y=tr[t];for(int j=0;j<6;j++){if(col[y]!=0)ok=false;col[y]=1;y=nx[y][j%2];}}
   // verify: unused colours match along edges, and one cycle
   for(int i=0;i<N;i++)if(col[nx[i][col[i]]]!=col[i])ok=false;
   int y=0,pr=-1,L=0;vector<char> vis(N,0);do{if(vis[y]){ok=false;break;}vis[y]=1;int q=-1;for(int j=0;j<3;j++)if(j!=col[y]&&nx[y][j]!=pr){q=nx[y][j];break;}pr=y;y=q;L++;}while(y!=0);if(L!=N)ok=false;}
  (ok?good:bad)++;printf("p %d s %d |G| %d points %d loop points %d tries %d %s\n",p,s,N,V,sp,it,ok?"HAMILTON CYCLE VERIFIED":"FAILED");fflush(stdout);}}
 printf("good %d bad %d\n",good,bad);}
