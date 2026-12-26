// independent test of Theorem U
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; typedef long long ll;
mt19937 R; int rnd(int n){return R()%n;}
const ll p=32749; ll pw(ll a,ll e){ll r=1;a%=p;for(;e;e>>=1,a=a*a%p)if(e&1)r=r*a%p;return r;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int ord(const P&x){P y=x;int k=1;auto id=[&]{for(size_t i=0;i<y.size();i++)if(y[i]!=i)return false;return true;};while(!id()){y=mul(y,x);k++;}return k;}
typedef array<P,3> T;
bool good(const T&g){for(auto&x:g)if(ord(x)!=2)return false;return g[0]!=g[1]&&g[1]!=g[2]&&g[0]!=g[2]&&ord(mul(g[0],g[1]))==3&&ord(mul(g[1],g[2]))==3;}
T permT(int n){ // b fixed; a,c random conjugates by centraliser via rejection on S3 actions
  while(1){P b(n);vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);iota(b.begin(),b.end(),0);
    int m=1+rnd(n/2);for(int i=0;i<m;i++){b[o[2*i]]=o[2*i+1];b[o[2*i+1]]=o[2*i];}
    auto half=[&](P&a)->bool{ a.assign(n,255);vector<array<int,2>>t;vector<int>f;for(int i=0;i<n;i++){if(b[i]==i)f.push_back(i);else if(b[i]>i)t.push_back({i,b[i]});}
      shuffle(t.begin(),t.end(),R);shuffle(f.begin(),f.end(),R);
      while(t.size()){auto x=t.back();t.pop_back();if(rnd(2))swap(x[0],x[1]);int r=rnd(5);
        if(r<3&&f.size()){int y=f.back();f.pop_back();a[y]=x[0];a[x[0]]=y;a[x[1]]=x[1];}
        else if(r<4&&t.size()>=2){auto y=t.back();t.pop_back();auto z=t.back();t.pop_back();if(rnd(2))swap(y[0],y[1]);if(rnd(2))swap(z[0],z[1]);
          // hexagon x0-x1~y0-y1~z0-z1~x0
          a[x[1]]=y[0];a[y[0]]=x[1];a[y[1]]=z[0];a[z[0]]=y[1];a[z[1]]=x[0];a[x[0]]=z[1];}
        else {a[x[0]]=x[1];a[x[1]]=x[0];}}
      for(int y:f)a[y]=y;return true;};
    T g;g[1]=b;half(g[0]);half(g[2]);if(good(g))return g;}}
T proj(int q){ // PGL(2,q) on projective line
  auto inv=[&](){while(1){int a=rnd(q),b=rnd(q),c=rnd(q);int d=(q-a)%q;if((a*d-b*c)%q==0)continue;P z(q+1);
     auto iv=[&](int x){x=((x%q)+q)%q;for(int i=1;i<q;i++)if(i*x%q==1)return i;return 0;};
     for(int x=0;x<=q;x++){int u=x==q?a:(a*x+b)%q,v=x==q?c:(c*x+d)%q;z[x]=v?u*iv(v)%q:q;}return z;}};
  while(1){T g;g[1]=inv();int t=0;do g[0]=inv();while(ord(mul(g[0],g[1]))!=3&&++t<3000);t=0;do g[2]=inv();while(ord(mul(g[1],g[2]))!=3&&++t<3000);if(good(g))return g;}}
T aff(int m){T g;for(int r=0;r<3;r++){g[r].resize(3*m);for(int i=0;i<3*m;i++){int s=i%3;g[r][i]= s==r?(i+1)%(3*m): s==(r+1)%3?(i+3*m-1)%(3*m):i;}}return g;}
T uni(const T&x,const T&y){T g;for(int r=0;r<3;r++){g[r]=x[r];for(auto v:y[r])g[r].push_back(v+x[r].size());}return g;}
struct H{size_t operator()(const P&x)const{size_t h=14695981039346656037ull;for(auto c:x)h=(h^c)*1099511628211ull;return h;}};
#define BAD(s) do{printf("FAIL %s N=%d l=%d k=%d\n",s,N,l,k);fails++;}while(0)
int fails=0;
int main(int c_,char**v){int mode=atoi(v[1]),cap=atoi(v[2]);double T0=atof(v[3]);R.seed(atoi(v[4]));int walkcap=atoi(v[5]);auto t0=chrono::steady_clock::now();
 set<array<int,6>>seen;map<string,int>st;int qs[]={5,7,11,13,17,19,23,29,31};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){
  T g; int which=mode==3?rnd(3):mode;
  if(which==0)g=permT(5+rnd(8));else if(which==1)g=proj(qs[rnd(9)]);else {g=aff(2+rnd(28));if(rnd(3))g=uni(g,permT(3+rnd(5)));}
  if(rnd(6)==0)g=uni(g,permT(3+rnd(4)));
  T sg;sg[0]=sg[1]=sg[2]=P{1,0};g=uni(g,sg); // sign: always bipartite
  int l=ord(mul(g[0],g[2]));if(l%2==0&&rnd(3))continue;
  int deg=g[0].size();unordered_map<P,int,H>id;vector<P>el;P e(deg);iota(e.begin(),e.end(),0);id[e]=0;el.push_back(e);vector<array<int,3>>n;bool over=false;
  for(size_t i=0;i<el.size();i++){n.push_back({});for(int r=0;r<3;r++){P z=mul(el[i],g[r]);auto it=id.find(z);if(it==id.end()){it=id.emplace(z,el.size()).first;el.push_back(z);}n[i][r]=it->second;}if((int)el.size()>cap){over=true;break;}}
  if(over)continue;int N=el.size();if(N%4)continue;
  auto go=[&](int x,const char*w){for(;*w;w++)x=n[x][*w-'a'];return x;};
  int k=0;{int x=0;do{x=go(x,"babc");k++;}while(x);}
  // left mult via element: act(y,x)=y*x
  vector<int>par(N,-1);par[0]=0;{vector<int>q{0};for(size_t i=0;i<q.size();i++)for(int r=0;r<3;r++)if(par[n[q[i]][r]]<0){par[n[q[i]][r]]=1-par[q[i]];q.push_back(n[q[i]][r]);}}
  // hexagons
  vector<array<int,2>>hx(N,{-1,-1});int V=0;vector<int>ty;for(int s=0;s<2;s++)for(int x=0;x<N;x++)if(hx[x][s]<0){int y=x;do{hx[y][s]=V;y=n[y][1];hx[y][s]=V;y=n[y][s?2:0];}while(y!=x);V++;ty.push_back(s);}
  if(V!=N/3)BAD("V");
  vector<vector<array<int,2>>>ad(V);int M=0;vector<int>be(N,-1);vector<array<int,2>>ee;for(int x=0;x<N;x++)if(be[x]<0){be[x]=be[n[x][1]]=M;int u=hx[x][0],w=hx[x][1];ad[u].push_back({w,M});ad[w].push_back({u,M});ee.push_back({u,w});M++;}
  for(auto&x:ad){if(x.size()!=3)BAD("cubic");if(x[0][0]==x[1][0]||x[1][0]==x[2][0]||x[0][0]==x[2][0])BAD("simple");}
  // girth: 4-cycle?
  bool four=false;for(int u=0;u<V;u++){map<int,int>m;for(auto x:ad[u])for(auto y:ad[x[0]])if(y[0]!=u&&++m[y[0]]>1)four=true;} if(four!=(V==8))BAD("girth/cube");
  // zigzag
  vector<int>hC;vector<int>kap;vector<char>We(M,0);{int x=0;for(int i=0;i<k;i++){We[be[x]]=1;x=n[x][1];hC.push_back(hx[x][0]);kap.push_back(x);x=n[x][0];We[be[x]]=1;x=n[x][1];hC.push_back(hx[x][1]);kap.push_back(x);x=n[x][2];}}
  int K2=2*k;vector<int>pos(V,-1);for(int i=0;i<K2;i++){if(pos[hC[i]]>=0)BAD("L2");pos[hC[i]]=i;}
  vector<int>ni(K2,-1),se(K2,-1);bool ch=false;for(int i=0;i<K2;i++)for(auto x:ad[hC[i]])if(!We[x[1]]){ni[i]=x[0];se[i]=x[1];if(pos[x[0]]>=0)ch=true;}
  if(ch){BAD("L3");continue;}
  // components
  vector<int>co(V,-1);int kc=0;vector<int>sz,gm;vector<int>ps;for(int u=0;u<V;u++)if(pos[u]<0&&co[u]<0){vector<int>q{u};co[u]=kc;for(size_t i=0;i<q.size();i++)for(auto x:ad[q[i]])if(pos[x[0]]<0&&co[x[0]]<0){co[x[0]]=kc;q.push_back(x[0]);}sz.push_back(q.size());kc++;}
  gm.assign(kc,0);ps.assign(kc,0);for(int i=0;i<K2;i++){gm[co[ni[i]]]++;ps[co[ni[i]]]|=1<<(i&1);}
  map<int,vector<int>>sm;for(int i=0;i<K2;i++)sm[ni[i]].push_back(i);for(auto&x:sm)if(x.second.size()>1&&(x.second.size()!=3||sz[co[x.first]]!=1))BAD("L4");
  bool pure=false,odd=false,same=true;int b0=(sz[0]+gm[0])/2;for(int c=0;c<kc;c++){if(ps[c]!=3)pure=true;int b=(sz[c]+gm[c])/2;if(b%2)odd=true;if((b-b0)%2)same=false;}
  bool star=!odd||(same&&kc%2);
  if(l%2&&!star)BAD("star");if(l%2&&pure)BAD("pure");
  // bridges in Y-C
  {vector<int>lo(V,0),dn(V,0);int tm=0;bool br=false;function<void(int,int)>d=[&](int u,int pe){dn[u]=lo[u]=++tm;for(auto x:ad[u])if(pos[x[0]]<0&&x[1]!=pe){if(!dn[x[0]]){d(x[0],x[1]);lo[u]=min(lo[u],lo[x[0]]);if(lo[x[0]]>dn[u])br=true;}else lo[u]=min(lo[u],dn[x[0]]);}};for(int u=0;u<V;u++)if(pos[u]<0&&!dn[u])d(u,-1);if(br)BAD("L5 bridge");}
  // faces: triples per face, arcs
  vector<int>cc(N,-1);for(int i=0;i<K2;i++){int x=kap[i];cc[x]=i;cc[n[x][i&1?2:0]]=i;} // corner edge of centre
  int c1=0,hh=0;{vector<char>vis(N,0);for(int x=0;x<N;x++)if(!vis[x]){int y=x,ev=0,od=0;vector<int>seq;do{vis[y]=1;vis[n[y][0]]=1;
      int z=n[y][0];if(cc[y]>=0&&cc[y]==cc[z]&&!(cc[y]&1)&&hx[y][0]==hC[cc[y]])ev++;int w=n[z][2];if(cc[z]>=0&&cc[z]==cc[w]&&(cc[z]&1)&&hx[z][1]==hC[cc[z]])od++;y=w;}while(y!=x);
      if(ev&&od){c1=1;if(ev!=od)BAD("counts");}if(ev+od){int h=max(ev,od);if(hh&&hh!=h)BAD("h varies");hh=h;if(l%h)BAD("h|l");}}}
  if(l%2&&c1&&k%2==0)BAD("case1 k odd");
  array<int,6>key{N,l,k,kc,hh,c1};if(!seen.insert(key).second)continue;
  // H: contract C -> vertex 0 ; cycle space
  int B=V/2;vector<int>hid(V,0);int nv=1;for(int u=0;u<V;u++)if(pos[u]<0)hid[u]=nv++;vector<vector<array<int,2>>>ha(nv);vector<array<int,2>>he(M,{-1,-1});for(int i=0;i<M;i++)if(!We[i]){int u=hid[ee[i][0]],w=hid[ee[i][1]];he[i]={u,w};ha[u].push_back({w,i});ha[w].push_back({u,i});}
  vector<int>pa(nv,-1),pe(nv,-1),bf{0},dep(nv,0);vector<char>sn(nv,0),te(M,0);sn[0]=1;for(size_t i=0;i<bf.size();i++)for(auto x:ha[bf[i]])if(!sn[x[0]]){sn[x[0]]=1;pa[x[0]]=bf[i];pe[x[0]]=x[1];dep[x[0]]=dep[bf[i]]+1;te[x[1]]=1;bf.push_back(x[0]);}
  vector<vector<pair<int,int>>>f(M);int nb=0;for(int i=0;i<M;i++)if(!We[i]&&!te[i]){int u=he[i][0],w=he[i][1];f[i].push_back({nb,1});while(u!=w){if(dep[u]>=dep[w]){int e=pe[u];f[e].push_back({nb,he[e][1]==u?1:-1});u=pa[u];}else{int e=pe[w];f[e].push_back({nb,he[e][0]==w?1:-1});w=pa[w];}}nb++;}
  if(nb!=B)BAD("betti");
  string res="norank";bool dorank=B<=2100;
  if(dorank){typedef vector<int>Row;vector<Row>A(B,Row(B,0));vector<int>xh(nv,0);vector<array<int,2>>uv(nv);for(int h=1;h<nv;h++){int e1=ha[h][0][1],e2=ha[h][1][1];uv[h]={e1,e2};ll x=1+rnd(p-1);xh[h]=x;for(auto&s:f[e1])for(auto&t:f[e2]){ll z=x*s.second*t.second;A[s.first][t.first]=((A[s.first][t.first]+z)%p+p)%p;A[t.first][s.first]=((A[t.first][s.first]-z)%p+p)%p;}}
   bool walk=N<=walkcap;int W=walk?2*B:B;if(walk)for(int i=0;i<B;i++){A[i].resize(2*B,0);A[i][B+i]=1;}
   int rk=0;for(int c=0;c<B;c++){int q=rk;while(q<B&&!A[q][c])q++;if(q==B)continue;swap(A[q],A[rk]);int iv=pw(A[rk][c],p-2);int*r=A[rk].data();for(int j=c;j<W;j++)r[j]=r[j]*iv%(int)p;for(int i=walk?0:rk+1;i<B;i++)if(i!=rk&&A[i][c]){int m=p-A[i][c];int*a=A[i].data();for(int j=c;j<W;j++)a[j]=(a[j]+m*r[j])%(int)p;}rk++;}
   if(rk<B){res="NOJ?";if(l%2)BAD("rank");}
   else if(!walk)res="J";
   else{vector<Row>I(B,Row(B));for(int i=0;i<B;i++)for(int j=0;j<B;j++)I[i][j]=A[i][B+j];
    vector<int>od;for(int h=1;h<nv;h++)od.push_back(h);shuffle(od.begin(),od.end(),R);vector<char>inJ(nv,1);inJ[0]=0;int cnt=nv-1;
    for(int h:od){ll x=xh[h];Row a(B,0),b(B,0);for(int i=0;i<B;i++){ll s=0;for(auto&t:f[uv[h][0]])s+=I[i][t.first]*t.second;a[i]=(s%p+p)%p;s=0;for(auto&t:f[uv[h][1]])s+=I[i][t.first]*t.second;b[i]=(s%p+p)%p;}
      ll q=0;for(auto&t:f[uv[h][0]])q+=b[t.first]*t.second;q=(q%p+p)%p;ll d=(1+x*q)%p;if(!d)continue;ll c=x*pw(d,p-2)%p;inJ[h]=0;cnt--;
      for(int i=0;i<B;i++){int m1=(p-c*a[i]%p)%p,m2=c*b[i]%p;int*r=I[i].data();for(int j=0;j<B;j++)r[j]=(r[j]+(m1*b[j])%(int)p+(m2*a[j])%(int)p)%(int)p;}}
    if(cnt!=B/2)BAD("J size");
    // switch in X, walk
    vector<array<char,3>>on(N,{1,0,1});auto tog=[&](int x,int r){on[x][r]^=1;on[n[x][r]][r]^=1;};
    {int x=0;for(int i=0;i<k;i++)for(int r:{1,0,1,2}){tog(x,r);x=n[x][r];}}
    vector<char>dn(V,0);for(int x=0;x<N;x++)for(int s=0;s<2;s++){int h=hx[x][s];if(!dn[h]&&pos[h]<0&&inJ[hid[h]]){dn[h]=1;int y=x;for(int i=0;i<3;i++){tog(y,1);y=n[y][1];tog(y,s?2:0);y=n[y][s?2:0];}}}
    bool ok=true;for(auto&o:on)if(o[0]+o[1]+o[2]!=2)ok=false;vector<char>vs(N,0);int x=0,last=-1,len=0;if(ok)do{if(vs[x]){ok=false;break;}vs[x]=1;len++;for(int r=0;r<3;r++)if(on[x][r]&&r!=last){x=n[x][r];last=r;break;}}while(x);
    if(!ok||len!=N){res="walkfail";BAD("walk");}else res="WALK";}}
  st[string(l%2?"odd ":"even ")+res]++;if(l%2){st["odd groups"]++;if(kc>1)st["odd disconnected"]++;if(c1)st["odd case1"]++;if(hh>1)st["odd h>1"]++;}else{if(kc>1)st["even disc"]++;if(pure)st["even pure"]++;if(!star)st["even star fails"]++;}
  if(1)printf("N=%d l=%d k=%d comps=%d h=%d case1=%d pure=%d star=%d %s\n",N,l,k,kc,hh,c1,pure,star,res.c_str()),fflush(stdout);
 }
 for(auto&x:st)printf("## %s: %d\n",x.first.c_str(),x.second);printf("## fails %d\n",fails);}
