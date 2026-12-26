// Parameters of one face and exact forest test.  usage: face_params psl|sym q_or_degree maxorder seconds seed maxv dmin dmax
// Random involutions a,b,c with (ab)^3=1.  Point = coset of <b,c>, S = points of <a,c>, l=|ac| even, |S|=l, 4<=l<=d/2.
// All triple counts are printed as raw counts; one unit = mu triples.
// J = neighbours in S of a point of S, p = triples with exactly two points in S, zeta = max number of S-neighbours of an outside
// point, T = max of z+4bl over outside points with bl>0 (raw), lam = common neighbours of two adjacent points,
// conn = outside points connected by unblocked triples, miss = missing rank (0 = certificate that the forest exists; -1 not computed)
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> Perm; typedef unsigned long long u64;
static const u64 P=2147483647ULL; mt19937_64 rng; int N; vector<int> R[3];
Perm mul(const Perm&g,const Perm&h){Perm r(g.size());for(size_t i=0;i<g.size();i++)r[i]=h[g[i]];return r;}
int ord(const Perm&g){Perm e(g.size()),h=g;iota(e.begin(),e.end(),0);int k=1;while(h!=e){h=mul(h,g);k++;}return k;}
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int rankMod(vector<vector<u64>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u64 iv=pw(A[r][c],P-2);
 for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=P-A[i][c]*iv%P;u64*x=A[i].data();const u64*y=A[r].data();for(int j=c;j<n;j++)x[j]=(x[j]+f*y[j])%P;}r++;}return r;}
int Qp;
Perm mob(int A,int B,int C,int D){auto inv=[](int x){return (int)([&]{long long r=1,b=x;int e=Qp-2;for(;e;e>>=1,b=b*b%Qp)if(e&1)r=r*b%Qp;return r;}());};
 Perm p(Qp+1);for(int x=0;x<=Qp;x++){int n=x==Qp?A:(A*x+B)%Qp,d=x==Qp?C:(C*x+D)%Qp;p[x]=d?n*inv(d)%Qp:Qp;}return p;}
Perm invol(bool sym){if(!sym)for(;;){int a=rng()%Qp,b=rng()%Qp,c=rng()%Qp;if((a*a+b*c)%Qp)return mob(a,b,c,(Qp-a)%Qp);}
 Perm r(Qp),s(Qp);iota(r.begin(),r.end(),0);s=r;shuffle(s.begin(),s.end(),rng);int c=1+rng()%(Qp/2);for(int j=0;j<c;j++){r[s[2*j]]=s[2*j+1];r[s[2*j+1]]=s[2*j];}return r;}
bool build(const Perm*g,int maxo){Perm e(g[0].size());iota(e.begin(),e.end(),0);map<Perm,int>ix{{e,0}};vector<Perm>el{e};for(auto&r:R)r.clear();
 for(size_t i=0;i<el.size();i++)for(int j=0;j<3;j++){Perm w=mul(el[i],g[j]);auto z=ix.emplace(w,(int)el.size());if(z.second)el.push_back(w);R[j].push_back(z.first->second);if((int)el.size()>maxo)return false;}N=el.size();return true;}
int main(int argc,char**argv){bool sym=string(argv[1])=="sym";Qp=atoi(argv[2]);int maxo=atoi(argv[3]),secs=atoi(argv[4]);rng.seed(atoi(argv[5]));int maxv=atoi(argv[6]),dmin=atoi(argv[7]),dmax=atoi(argv[8]);
 map<vector<int>,int>seen;
 for(time_t t0=time(0);time(0)-t0<secs;){Perm g[3]={invol(sym),invol(sym),invol(sym)};if(g[0]==g[1]||ord(mul(g[0],g[1]))!=3||g[2]==g[0]||g[2]==g[1])continue;
  int l=ord(mul(g[0],g[2])),m=ord(mul(g[1],g[2])),k=ord(mul(mul(g[0],g[1]),mul(g[0],g[2])));
  if(l%2||l<4||2*m<dmin||l>m)  {swap(l,m);swap(g[0],g[1]);} if(l%2||l<4||2*m<dmin||l>m)continue;
  if(seen[{l,m,k}]>=3)continue;if(!build(g,maxo)){seen[{l,m,k}]++;continue;}if(seen[{l,m,k,N}]++>=2)continue;
  vector<int>pt(N,-1);int v=0;for(int x=0;x<N;x++)if(pt[x]<0){int u=x;do{pt[u]=v;u=R[2][u];pt[u]=v;u=R[1][u];}while(u!=x);v++;}
  vector<array<int,3>>tr;{vector<char>s(N,0);for(int x=0;x<N;x++)if(!s[x]){int u=x;for(int i=0;i<3;i++){s[u]=1;u=R[0][u];s[u]=1;u=R[1][u];}
    array<int,3>t={pt[x],pt[R[0][x]],pt[R[0][R[1][x]]]};if(t[0]==t[1]||t[1]==t[2]||t[0]==t[2]){tr.clear();break;}tr.push_back(t);}}
  if(tr.empty())continue;
  set<int>S;{int x=0;for(int i=0;i<l;i++){S.insert(pt[x]);x=R[2][R[0][x]];}} if((int)S.size()!=l)continue;
  vector<char>in(v,0);for(int s:S)in[s]=1;vector<set<int>>nb(v);for(auto&t:tr)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)nb[t[i]].insert(t[j]);
  int d=nb[0].size();if(d<dmin||d>dmax||2*l>d||v<=l)continue;int mu=2*m/d,J=0;for(int x:nb[0])J+=in[x];
  int y=*nb[0].begin(),lam=0;for(int x:nb[y])lam+=nb[0].count(x);
  vector<int>z(v,0),bl(v,0),up(v);iota(up.begin(),up.end(),0);function<int(int)>rt=[&](int x){return up[x]==x?x:up[x]=rt(up[x]);};int p=0;
  for(auto&t:tr){int c=in[t[0]]+in[t[1]]+in[t[2]];if(c==2)p++;for(int x:t)if(!in[x]){if(c==1)z[x]++;if(c==2)bl[x]++;}if(c<2){int f=-1;for(int x:t)if(!in[x]){if(f<0)f=x;else up[rt(x)]=rt(f);}}}
  int T=0,zeta=0,co=0,B=0;for(int x=0;x<v;x++)if(!in[x]){if(bl[x])T=max(T,z[x]+4*bl[x]);B=max(B,bl[x]);zeta=max(zeta,(z[x]+2*bl[x])/mu);co+=rt(x)==x;}
  int miss=-1;if(v%2==0&&v<=maxv){vector<int>id(v);int n=1;for(int x=0;x<v;x++)id[x]=in[x]?0:n++;vector<vector<u64>>A(n,vector<u64>(n,0));
   for(auto&t:tr)if(in[t[0]]+in[t[1]]+in[t[2]]<2){u64 q=1+rng()%(P-1);for(int i=0;i<3;i++){int x=id[t[i]],w=id[t[(i+1)%3]];A[x][w]=(A[x][w]+q)%P;A[w][x]=(A[w][x]+P-q)%P;}}miss=n-1-rankMod(A);}
  printf("%s=%d N=%d m=%d mu=%d d=%d l=%d k=%d v=%d J=%d p=%d bl=%d zeta=%d T=%d lam=%d conn=%d miss=%d\n",argv[1],Qp,N,m,mu,d,l,k,v,J,p,B,zeta,T,lam,co==1,miss);fflush(stdout);}
}
