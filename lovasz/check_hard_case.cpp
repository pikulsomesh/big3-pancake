// Hard core: PGL(2,q), a,b,c outside PSL, |ab|=3, |bc|=m odd, |ac|=l odd, v even.  Gadget: closed walk a x1 a x2 ... a xr = 1, xi in {b,c}, r even, r distinct points.
// Usage: check_hard_case q seconds rmax [1 = only cases with m >= 19 and D cap aDa = 1]
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef vector<int> P;
int q,n; mt19937_64 R(5);
int inv(int x){int r=1,e=q-2,b=x;for(;e;e>>=1,b=b*b%q)if(e&1)r=r*b%q;return r;}
P mk(int a,int b,int c,int d){P p(q+1);for(int x=0;x<=q;x++){int s,t;if(x==q)s=a,t=c;else s=(a*x+b)%q,t=(c*x+d)%q;p[x]=t?s*inv(t)%q:q;}return p;}
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=y[x[i]];return r;}
int ord(const P&p){int k=1;vector<char> s(n);for(int i=0;i<n;i++)if(!s[i]){int c=0,x=i;while(!s[x])s[x]=1,x=p[x],c++;k=k/__gcd(k,c)*c;}return k;}
P rinv(){for(;;){int a=R()%q,b=R()%q,c=R()%q;if((a*a+b*c)%q==0)continue;return mk(a,b,c,(q-a)%q);}}
int main(int ac,char**av){q=atoi(av[1]);n=q+1;double tl=atof(av[2]);int rmax=atoi(av[3]);bool strict=ac>4;auto t0=clock();auto T=[&]{return (clock()-t0)/1e6;};
 map<array<int,2>,int> seen;map<string,int> out;
 while(T()<tl){P a=rinv(),b=rinv();if(ord(mul(a,b))!=3)continue;P c=rinv();if(c==a||c==b)continue;int m=ord(mul(b,c)),l=ord(mul(a,c));if(m%2==0||l%2==0||m<(strict?19:5)||l<3)continue;
  if(seen[{m,l}]>=1)continue;
  auto key=[&](const P&p){return (u)p[0]*n*n+p[1]*n+p[2];};P id(n);iota(id.begin(),id.end(),0);unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;const P*gs[3]={&a,&b,&c};
  for(size_t i=0;i<el.size();i++){array<int,3> z;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(key(r),el.size());if(it.second)el.push_back(r);z[s]=it.first->second;}nb.push_back(z);}
  int N=el.size(),v=0;vector<int> D(N,-1),hx(N,-1),side(N,-1);side[0]=0;bool bip=true;{vector<int> Q{0};for(size_t i=0;i<Q.size();i++)for(int y:nb[Q[i]])if(side[y]<0)side[y]=1-side[Q[i]],Q.push_back(y);else if(side[y]==side[Q[i]])bip=false;}
  for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;x=nb[x][1];D[x]=v;x=nb[x][2];}while(x!=i);v++;}
  if(!bip||v%2||v<4)continue;
  if(strict){set<int> S;int y=0;do{S.insert(D[nb[y][0]]);y=nb[y][1];S.insert(D[nb[y][0]]);y=nb[y][2];}while(y);if((int)S.size()!=2*m)continue;}
  seen[{m,l}]++;
  vector<array<int,3>> E;set<pair<int,int>> pr;bool mu1=true;for(int i=0;i<N;i++)if(hx[i]<0){int x=i;array<int,3>t;for(int k=0;k<3;k++){hx[x]=E.size();t[k]=D[x];x=nb[x][1];hx[x]=E.size();x=nb[x][0];}for(int k=0;k<3;k++)if(!pr.insert(minmax(t[k],t[(k+1)%3])).second)mu1=false;E.push_back(t);}
  // shortest even positive word with distinct points
  vector<int> w;vector<char> pu(v);int tgt=0;vector<int> best;long nodes=0;
  function<bool(int,int)> dfs=[&](int g,int dep){if(++nodes>40000000)return false;if(dep==tgt)return g==0;for(int s=1;s<=2;s++){int y=nb[nb[g][0]][s],p=D[y];if(pu[p])continue;if((p==D[0])!=(dep==tgt-1))continue;pu[p]=1;w.push_back(s);if(dfs(y,dep+1))return true;w.pop_back();pu[p]=0;}return false;};
  for(tgt=4;tgt<=rmax&&best.empty();tgt+=2){fill(pu.begin(),pu.end(),0);w.clear();nodes=0;if(dfs(0,0))best=w;}
  char buf[200];string W;for(int s:best)W+=s==1?'b':'c';
  string res;
  if(best.empty())res="no short word";else{
   vector<int> par(v),Z;vector<char> J(N,0);/*bit1: a in J; removed edge s*/vector<int> rem(N,0);int g=0;for(int s:best){int h=nb[g][0];J[g]=J[h]=1;int y=nb[h][s];rem[h]=rem[y]=s;Z.push_back(D[y]);g=y;}
   function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};int want=(v-(int)Z.size())/2;vector<int> cur;
   auto add=[&](int e,vector<int>&r){int p=f(E[e][0]),w=f(E[e][1]),s=f(E[e][2]);if(p!=w&&w!=s&&p!=s){par[p]=w;par[w]=s;r.push_back(e);}};
   double t1=T();for(long it=0;(int)cur.size()<want&&T()-t1<(strict?25:12);it++){iota(par.begin(),par.end(),0);for(int z:Z)par[z]=Z[0];vector<int> r;int e=R()%E.size();add(e,r);shuffle(cur.begin(),cur.end(),R);for(int x:cur)add(x,r);for(int k=0;k<(int)E.size();k++)add((k+e)%E.size(),r);if(r.size()+(it%7?0:1)>=cur.size())cur=r;}
   if((int)cur.size()<want)res="forest not found ("+to_string(want-cur.size())+" short)";else{
    vector<char> on(E.size());for(int e:cur)on[e]=1;vector<char> vis(N);int steps=0,x=0,from=-1;
    auto used=[&](int x){array<bool,3> z{false,true,true};if(on[hx[x]])z={true,false,true};if(J[x]){z={true,true,true};z[rem[x]]=false;}return z;};
    do{vis[x]=1;steps++;auto z=used(x);int nx=-1,s0=-1;for(int s=0;s<3;s++)if(z[s]&&s!=from){nx=nb[x][s];s0=s;break;}if(!used(nx)[s0]){puts("BAD");return 1;}from=s0;x=nx;}while(x&&!vis[x]);
    res=steps==N&&x==0?"HAMILTON CYCLE WALKED":"wrong "+to_string(steps);}}
  printf("q=%d |G|=%d v=%d m=%d l=%d H=%s r=%d word=%s : %s\n",q,N,v,m,l,mu1?"yes":"no",(int)best.size(),W.c_str(),res.c_str());fflush(stdout);
 }}
