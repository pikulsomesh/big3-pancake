// own check of the dense family: a=(1 0;1 -1), D=<b,diag(1,s)>, points as signed pairs of lines.
#include <bits/stdc++.h>
using namespace std; typedef long long ll;
int p; vector<int> inv; vector<char> sq;
struct M{int a,b,c,d;};
M mul(M x,M y){return {(int)(((ll)x.a*y.a+(ll)x.b*y.c)%p),(int)(((ll)x.a*y.b+(ll)x.b*y.d)%p),(int)(((ll)x.c*y.a+(ll)x.d*y.c)%p),(int)(((ll)x.c*y.b+(ll)x.d*y.d)%p)};}
int line(int x,int y){return x? (int)((ll)y*inv[x]%p):p;}      // F(x e1+y e2) -> y/x
int key(M g){int A=line(g.a,g.c),B=line(g.b,g.d);ll det=((ll)g.a*g.d-(ll)g.b*g.c)%p;if(det<0)det+=p; if(!sq[det])swap(A,B); return A*(p+1)+B;}
int main(int c,char**v){int lo=atoi(v[1]),hi=atoi(v[2]);int cnt=0;
 for(p=lo;p<=hi;p++){bool pr=p>2;for(int d=2;d*d<=p;d++)if(p%d==0)pr=false;if(!pr||p%4!=3)continue;cnt++;
  inv.assign(p,0);sq.assign(p,0);inv[1]=1;for(int i=2;i<p;i++)inv[i]=(int)((ll)(p-p/i)*inv[p%i]%p);
  for(int i=1;i<p;i++)sq[(ll)i*i%p]=1;
  int m=(p-1)/2; vector<M> xa; M a{1,0,1,p-1},b{0,1,1,0};
  for(int y=1;y<p;y++)if(sq[y]){M r{1,0,0,y};xa.push_back(mul(r,a));xa.push_back(mul(mul(r,b),a));}
  int N=(p+1)*(p+1);vector<int> dist(N,-1);vector<M> rep(N);vector<int> q;M e{1,0,0,1};int k0=key(e);dist[k0]=0;rep[k0]=e;q.push_back(k0);
  ll sum=0;int diam=0;size_t b2=0; set<int> nb; vector<vector<int>> adjc;
  int com=0; vector<int> cn(N,0);
  for(size_t i=0;i<q.size();i++){int k=q[i];int d=dist[k];sum+=d;diam=max(diam,d);if(d<=2)b2++;
   for(auto&x:xa){M g=mul(rep[k],x);int kk=key(g);if(d==0)nb.insert(kk);if(d==1)cn[kk]++;if(dist[kk]<0){dist[kk]=d+1;rep[kk]=g;q.push_back(kk);}}}
  cn[k0]=0;for(int x:cn)com=max(com,x);
  // loop for every s of order m : max number of loop points next to a point
  int nmin=99,nmax=0,ns=0,kmin=1e9,kmax=0;bool dis=true;
  for(int s=1;s<p;s++){ll z=1;int o=0;do{z=z*s%p;o++;}while(z!=1);if(o!=m)continue;ns++;
   M C{0,s,1,0};M t=mul(mul(mul(a,b),a),C);M g=e;vector<int> pts;vector<M> gs;
   do{pts.push_back(key(g));gs.push_back(g);M h=mul(g,a);pts.push_back(key(h));gs.push_back(h);g=mul(g,t);}while(!(g.b==0&&g.c==0&&g.a==g.d));
   int k=gs.size()/2;kmin=min(kmin,k);kmax=max(kmax,k);set<int> st(pts.begin(),pts.end());if((int)st.size()!=2*k)dis=false;
   unordered_map<int,int> ct;for(auto&h:gs)for(auto&x:xa)ct[key(mul(h,x))]++;
   int n=0;for(auto&w:ct)n=max(n,w.second);nmin=min(nmin,n);nmax=max(nmax,n);}
  double av=(double)sum/q.size();
  printf("p %d m %d v %zu full %d deg %zu diam %d b2 %zu com %d avg %.4f m/8 %.4f %s | s %d n %d..%d k %d..%d distinct %d\n",p,m,q.size(),(int)(q.size()==(size_t)p*(p+1)),nb.size(),diam,b2,com,av,m/8.0,8*sum<=(ll)m*(ll)q.size()?"OK":"no",ns,nmin,nmax,kmin,kmax,dis);fflush(stdout);}
 printf("primes %d\n",cnt);}
