// Glover-Marusic family: G=<a,x>, a^2=x^s=(ax)^3=1, exceptional case s=2 mod 4, |G|=0 mod 4.
// Start: all x-cycles ("points"). Gadget: closed walk a x^{e1} a x^{e2} ... = 1, r even, r distinct points. Then switch a forest of hexagons; walk the result.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef vector<int> P;
int q,n; mt19937_64 R(5);
int inv(int x){int r=1,e=q-2,b=x;for(;e;e>>=1,b=b*b%q)if(e&1)r=r*b%q;return r;}
P mk(int a,int b,int c,int d){P p(q+1);for(int x=0;x<=q;x++){int s,t;if(x==q)s=a,t=c;else s=(a*x+b)%q,t=(c*x+d)%q;p[x]=t?s*inv(t)%q:q;}return p;}
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=y[x[i]];return r;}
int ord(const P&p){int k=1;vector<char> s(n);for(int i=0;i<n;i++)if(!s[i]){int c=0,x=i;while(!s[x])s[x]=1,x=p[x],c++;k=k/__gcd(k,c)*c;}return k;}
int main(int ac,char**av){q=atoi(av[1]);n=q+1;double tl=atof(av[2]);int rmax=atoi(av[3]);auto t0=clock();auto T=[&]{return (clock()-t0)/1e6;};
 map<array<int,3>,int> seen;
 while(T()<tl){int A=R()%q,B=R()%q,C=R()%q;if((A*A+B*C)%q==0)continue;P a=mk(A,B,C,(q-A)%q);int a1=R()%q,b1=R()%q,c1=R()%q,d1=R()%q;if(((a1*d1-b1*c1)%q+q)%q==0)continue;P t=mk(a1,b1,c1,d1);if(ord(t)!=3)continue;P x=mul(a,t);int s=ord(x);if(s%4!=2||s<6)continue;
  P xi(n);for(int i=0;i<n;i++)xi[x[i]]=i;
  auto key=[&](const P&p){return (u)p[0]*n*n+p[1]*n+p[2];};P id(n);iota(id.begin(),id.end(),0);unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;const P*gs[3]={&a,&x,&xi};
  for(size_t i=0;i<el.size();i++){array<int,3> z;for(int k=0;k<3;k++){P r=mul(el[i],*gs[k]);auto it=ix.emplace(key(r),el.size());if(it.second)el.push_back(r);z[k]=it.first->second;}nb.push_back(z);}
  int N=el.size();if(N%4)continue;P com=mul(mul(a,x),mul(a,xi));int k=ord(com);if(seen[{N,s,k}]++)continue;
  int v=0;vector<int> D(N,-1),hx(N,-1);for(int i=0;i<N;i++)if(D[i]<0){int y=i;do{D[y]=v;y=nb[y][1];}while(y!=i);v++;}
  if(v<4)continue;vector<array<int,3>> E;for(int i=0;i<N;i++)if(hx[i]<0){int y=i;array<int,3> tt;for(int j=0;j<3;j++){hx[y]=E.size();tt[j]=D[y];y=nb[nb[y][1]][0];}if(y!=i){puts("BADhex");return 1;}E.push_back(tt);}
  vector<int> w,best;vector<char> pu(v);int tgt=0;long nodes=0;
  function<bool(int,int)> dfs=[&](int g,int dep){if(++nodes>30000000)return false;if(dep==tgt)return g==0;for(int z=1;z<=2;z++){int y=nb[nb[g][0]][z],p=D[y];if(pu[p])continue;if((p==D[0])!=(dep==tgt-1))continue;pu[p]=1;w.push_back(z);if(dfs(y,dep+1))return true;w.pop_back();pu[p]=0;}return false;};
  for(tgt=4;tgt<=rmax&&best.empty()&&v%2==0;tgt+=2){fill(pu.begin(),pu.end(),0);w.clear();nodes=0;if(dfs(0,0))best=w;}
  string W,res;for(int z:best)W+=z==1?'+':'-';
  if(best.empty())res="no short word";else{
   vector<int> par(v),Z;vector<array<char,3>> us(N,{0,1,1});int g=0;for(int z:best){int h=nb[g][0];us[g][0]=us[h][0]=1;int y=nb[h][z];us[h][z]=0;us[y][3-z]=0;Z.push_back(D[y]);g=y;}
   function<int(int)> f=[&](int y){while(par[y]!=y)y=par[y]=par[par[y]];return y;};int want=(v-(int)Z.size())/2;vector<int> cur;
   auto add=[&](int e,vector<int>&r){int p=f(E[e][0]),w=f(E[e][1]),z=f(E[e][2]);if(p!=w&&w!=z&&p!=z){par[p]=w;par[w]=z;r.push_back(e);}};
   double t1=T();for(long it=0;(int)cur.size()<want&&T()-t1<9;it++){iota(par.begin(),par.end(),0);for(int z:Z)par[z]=Z[0];vector<int> r;int e=R()%E.size();add(e,r);shuffle(cur.begin(),cur.end(),R);for(int y:cur)add(y,r);for(int j=0;j<(int)E.size();j++)add((j+e)%E.size(),r);if(r.size()+(it%7?0:1)>=cur.size())cur=r;}
   if((int)cur.size()<want)res="forest not found ("+to_string(want-cur.size())+" short)";else{
    vector<char> on(E.size());for(int e:cur)on[e]=1;for(int i=0;i<N;i++)if(on[hx[i]]){int y=nb[i][1];us[i][1]=0;us[y][2]=0;us[i][0]=us[y][0]=1;}
    bool ok=true;for(int i=0;i<N;i++){if(us[i][0]+us[i][1]+us[i][2]!=2)ok=false;if(us[i][0]!=us[nb[i][0]][0]||us[i][1]!=us[nb[i][1]][2])ok=false;}
    int y=0,from=-1,st=0;if(ok)do{int z=0;while(!us[y][z]||z==from)z++;y=nb[y][z];from=z==0?0:3-z;st++;}while(y&&st<=N);
    res=ok&&st==N?"HAMILTON CYCLE WALKED":"wrong";}}
  printf("q=%d |G|=%d s=%d v=%d |[a,x]|=%d r=%d word=%s : %s\n",q,N,s,v,k,(int)best.size(),W.c_str(),res.c_str());fflush(stdout);}}
