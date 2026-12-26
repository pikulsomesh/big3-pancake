// Checks for lovasz/HARD_CASE.md, Theorem D: involutions a, b, c with (ab)^3 = (abac)^2 = 1.
// Random such triples in S_deg, or (deg = 0) the family PGL(2,p), p = 3 mod 4.
// For v even it checks the claims used in the proof, finds a forest of (v-4)/2 triples after
// contracting the four gadget points, and walks the resulting cycle through all of G.
// Usage: check_triangulations deg maxorder seconds | check_triangulations 0 p seconds
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
typedef vector<int> P;
mt19937_64 R(5);
int n;
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=x[y[i]];return r;}
P idp(){P r(n);iota(r.begin(),r.end(),0);return r;}
int ord(const P&p){P e=idp(),x=p;int k=1;while(x!=e)x=mul(x,p),k++;return k;}
P randInv(){P r=idp(),s=idp();shuffle(s.begin(),s.end(),R);int k=1+R()%(n/2);for(int i=0;i<k;i++)swap(r[s[2*i]],r[s[2*i+1]]);return r;}
map<string,int> tally;

// returns false on a violated claim
bool test(const P&a,const P&b,const P&c,int maxN,double secs,bool verbose){
  const P*gs[3]={&a,&b,&c};
  map<P,int> ix;vector<P> el{idp()};ix[el[0]]=0;vector<array<int,3>> nb;
  for(size_t i=0;i<el.size();i++){array<int,3> z;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(r,(int)el.size());if(it.second){el.push_back(r);if((int)el.size()>maxN)return true;}z[s]=it.first->second;}nb.push_back(z);}
  int N=el.size(),m=ord(mul(b,c)),l=ord(mul(a,c)),v=0;
  if(N==2*m){tally["dihedral, skipped"]++;return true;}
  if(l!=m){puts("CLAIM l = m FAILS");return false;}
  static set<array<int,3>> seen;
  vector<int> side(N,-1),Q{0};side[0]=0;bool bip=true;
  for(size_t i=0;i<Q.size();i++)for(int y:nb[Q[i]])if(side[y]<0)side[y]=1-side[Q[i]],Q.push_back(y);else if(side[y]==side[Q[i]])bip=false;
  if(!seen.insert({N,m,(int)bip}).second)return true;
  vector<int> D(N,-1),hx(N,-1);
  for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;x=nb[x][1];D[x]=v;x=nb[x][2];}while(x!=i);v++;}
  vector<array<int,3>> E;vector<set<int>> adj(v);
  for(int i=0;i<N;i++)if(hx[i]<0){int x=i;array<int,3>t;for(int j=0;j<3;j++){hx[x]=E.size();t[j]=D[x];x=nb[x][1];hx[x]=E.size();x=nb[x][0];}for(int j=0;j<3;j++)for(int k=0;k<3;k++)if(j!=k)adj[t[j]].insert(t[k]);E.push_back(t);}
  int d=adj[0].size();
  if(v%2){tally["v odd, PROOF.md applies"]++;return true;}
  if(bip&&m%2)tally["hard case (bipartite, orders odd)"]++;
  vector<int> Z,rem(N);vector<char> J(N);int g=0;
  for(int s:{1,2,1,2}){int y0=nb[g][0];J[g]=J[y0]=1;int y=nb[y0][s];rem[y0]=rem[y]=s;Z.push_back(D[y]);g=y;}
  if(g||set<int>(Z.begin(),Z.end()).size()!=4){printf("GADGET CLAIM FAILS N=%d m=%d d=%d\n",N,m,d);return false;}
  vector<int> par(v);function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
  int want=(v-4)/2;vector<int> cur;
  auto add=[&](int e,vector<int>&r){int p=f(E[e][0]),w=f(E[e][1]),s=f(E[e][2]);if(p!=w&&w!=s&&p!=s){par[p]=w;par[w]=s;r.push_back(e);}};
  auto t0=clock();
  for(long it=0;(int)cur.size()<want&&(clock()-t0)/1e6<secs;it++){iota(par.begin(),par.end(),0);for(int z:Z)par[z]=Z[0];vector<int> r;int e=R()%E.size();add(e,r);shuffle(cur.begin(),cur.end(),R);for(int x:cur)add(x,r);for(int j=0;j<(int)E.size();j++)add((j+e)%E.size(),r);if(r.size()+(it%7?0:1)>=cur.size())cur=r;}
  if((int)cur.size()<want){tally["forest search ran out of time"]++;printf("search stopped: |G|=%d m=%d d=%d v=%d short by %d\n",N,m,d,v,want-(int)cur.size());return true;}
  vector<char> on(E.size());for(int e:cur)on[e]=1;
  auto used=[&](int x){array<bool,3> z{false,true,true};if(on[hx[x]])z={true,false,true};if(J[x]){z={true,true,true};z[rem[x]]=false;}return z;};
  vector<char> vis(N);int steps=0,x=0,from=-1;
  do{vis[x]=1;steps++;auto z=used(x);int nx=-1,s0=-1;for(int s=0;s<3;s++)if(z[s]&&s!=from){nx=nb[x][s];s0=s;break;}if(!used(nx)[s0]){puts("NOT A 2-FACTOR");return false;}from=s0;x=nx;}while(x&&!vis[x]);
  if(steps!=N||x){printf("NOT HAMILTON N=%d\n",N);return false;}
  tally["Hamilton cycle walked"]++;if(d<6)tally["  of these with d < 6"]++;
  if(bip&&m%2)tally["  of these in the hard case"]++;
  if(verbose||(bip&&m%2))printf("|G|=%d m=l=%d d=%d v=%d bipartite=%d  Hamilton cycle walked\n",N,m,d,v,bip);
  return true;}

int main(int ac,char**av){
  int deg=atoi(av[1]),X=atoi(av[2]);double secs=atof(av[3]);bool ok=true;
  if(deg==0){long q=X;n=q+1;
    auto inv=[&](long x){x=(x%q+q)%q;long r=1,e=q-2;for(;e;e>>=1,x=x*x%q)if(e&1)r=r*x%q;return r;};
    auto mk=[&](long a,long b,long c,long d){P p(n);auto f=[&](long x){return (x%q+q)%q;};for(long x=0;x<=q;x++){long s=x==q?f(a):f(a*x+b),t=x==q?f(c):f(c*x+d);p[x]=t?s*inv(t)%q:q;}return p;};
    long h=inv(2);ok=test(mk(h,3*h%q*h%q,1,-h),mk(1,0,0,-1),mk(1,1,0,-1),1<<30,secs,true);
  }else{n=deg;auto t0=clock();
    while(ok&&(clock()-t0)/1e6<secs){P a=randInv(),b=randInv(),r=randInv();if(mul(a,r)!=mul(r,a)||a==b||ord(mul(a,b))!=3)continue;P c=mul(b,mul(r,b));if(c==a||c==b)continue;ok=test(a,b,c,X,8,false);}}
  for(auto&t:tally)printf("%-36s %d\n",t.first.c_str(),t.second);
  puts(ok?"no claim failed":"FAILURE");return !ok;}
