// Tests two-letter loops of ANY length (powers of short words, and random ones) for the statements of ANY_HEXAGONS.md.
// Build: g++ -O3 -march=native -std=c++17 -w -o cl cl.cpp
// Usage: ./cl mode deg cap secs seed mfilter ovfilter lmin maxv tries verbose [file]     (arguments as in existence/tl.cpp;
//        tries = random loops per group; mode 0 random permutations, 2 cyclic covers, 3 generators from file)
// Runs used: ./cl 0 13 5000 70 11 0 1 5 200 40 0   and   ./cl 0 13 4500 80 91 0 0 5 170 40 0
// Environment: CHECK=20 also toggles 20 random hexagon sets per loop and compares the walked cycles with 1 + corank.
// Output: "BAD/good" = old test (hexagons with at most one point on the loop); "ext-" = all untouched hexagons.
// "CORANK==ODD CLUSTERS": corank equals the number of clusters of Theorem 2; "nX" marks a closed-off piece with n points.
// A sample (1 in 20) of the old-good loops is tested with ext, and every old-bad one. Runs stop by the clock.
// Tests shortest two-letter loops a s1 a s2 ... = 1 (s in {b,c}, both letters, distinct points). See EXISTENCE.md.
// Build: g++ -O3 -march=native -std=c++17 -o tl tl.cpp
// Usage: ./tl mode deg cap secs seed mfilter ovfilter lmin maxv maxcls verbose [file]
//   mode     0 random permutations on 6..deg points; 1 triples of involutions in PGL(2,deg), deg prime, with a sign added;
//            2 covers of random triples by Z_p, p <= 7; 3 generators from file (three lines a, b, c per triple, as printed here)
//   cap      largest |G|;  secs  run time;  seed  random seed (runs stop by the clock, so counts vary)
//   mfilter  only this |bc| (0 = any);  ovfilter  0 any, 1 overlap 1, 2 overlap 2, 3 overlap > 2, 4 only K = 1
//   lmin     smallest |ac|; if lmin >= 5 then |bc| >= 5, otherwise |bc| >= 3
//   maxv     most points;  maxcls  most loops per side (up to rotation and reversal);  verbose 1 prints every side
// Environment: BOTH=1 tests (a,b,c) and then (b,a,c), lines PRI and SEC.
//              EXTRA=n: for K = 1, if every shortest loop is bad, also try loops up to n steps longer.
// Full rank mod 2^31-1 is a certificate; a bad loop is evaluated twice. "NO LOOP AT ALL" is an exhaustive search.
// Example: BOTH=1 ./tl 0 13 6000 80 401 0 0 5 700 12 1 > c1.txt
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned short>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
struct H_{size_t operator()(const P&p)const{U h=1469598103934665603ULL;for(auto x:p)h=(h^x)*1099511628211ULL;return h^(h>>29);}};
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);U*ar=A[r].data();for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;U*ak=A[k].data();for(int j=c;j<n;j++){U t=ak[j]+f*ar[j];t=(t&M)+(t>>31);t=(t&M)+(t>>31);ak[j]=t>=M?t-M:t;}}r++;}return r;}
void rpair(P&a,P&b,int n,vector<int>&o){a.resize(n);iota(a.begin(),a.end(),0);b=a;shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}}
P rinv(int n,vector<int>&o){P c(n);iota(c.begin(),c.end(),0);shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}return c;}
int pp;P mob(int a,int b,int c,int d){int p=pp;auto inv=[&](int x){int r=1,e=p-2;x%=p;while(e){if(e&1)r=r*x%p;x=x*x%p;e/=2;}return r;};P z(p+3);for(int x=0;x<=p;x++){int u,w;if(x==p)u=a,w=c;else u=(a*x+b)%p,w=(c*x+d)%p;z[x]=w?u*inv(w)%p:p;}z[p+1]=p+2;z[p+2]=p+1;return z;}
P minv(){int p=pp;for(;;){int a=rnd(p),b=rnd(p),c=rnd(p);if((a*a+b*c)%p)return mob(a,b,c,(p-a)%p);}}

typedef unsigned short W;static W EX[131072];static int LG[65536];
void gfi(){int x=1;for(int i=0;i<65535;i++){EX[i]=x;LG[x]=i;x<<=1;if(x&65536)x^=0x1100B;}for(int i=65535;i<131072;i++)EX[i]=EX[i-65535];}
int rk2(vector<vector<W>>&A,int C){int n=A.size(),r=0;static W T0[256],T1[256];for(int c=0;c<C&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);int iv=65535-LG[A[r][c]];W*ar=A[r].data();
 // normalise pivot row
 for(int j=c;j<C;j++)if(ar[j])ar[j]=EX[(LG[ar[j]]+iv)%65535];
 vector<int>nz;for(int j=c;j<C;j++)if(ar[j])nz.push_back(j);
 for(int k=r+1;k<n;k++)if(A[k][c]){int f=LG[A[k][c]];W*ak=A[k].data();if((int)nz.size()*4<C-c){for(int j:nz)ak[j]^=EX[LG[ar[j]]+f];}else{for(int j:nz)ak[j]^=EX[LG[ar[j]]+f];}}r++;}return r;}
int main(int C,char**V){int mode=atoi(V[1]),dg=atoi(V[2]),cap=atoi(V[3]);double T0=atof(V[4]);gfi();R.seed(atoi(V[5]));int mf=atoi(V[6]),of=atoi(V[7]),lmin=atoi(V[8]),maxv=atoi(V[9]),maxc=atoi(V[10]),vb=atoi(V[11]);auto t0=chrono::steady_clock::now();
 set<vector<int>>seen;bool cbc=false;map<string,long>st;map<int,int>mh,lh;int Nm=0,vm=0;
 auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 ifstream gf;if(mode==3)gf.open(V[12]);bool both=getenv("BOTH"),second=false,runsec=false;P sa,sb,sc;while(el_()<T0||runsec){P a,b,c;int n;second=runsec;runsec=false;if(second){a=sb;b=sa;c=sc;n=a.size();}else if(mode==3){string ln;P*q[3]={&a,&b,&c};bool g=true;for(int i=0;i<3;i++){if(!getline(gf,ln)){g=false;break;}for(char&ch:ln)if(!isdigit(ch))ch=' ';stringstream ss(ln);int x;while(ss>>x)q[i]->push_back(x);}if(!g)break;n=a.size();}else 
  if(mode==0){n=6+rnd(dg-5);vector<int>o(n);iota(o.begin(),o.end(),0);rpair(a,b,n,o);c=rinv(n,o);}
  else if(mode==1){pp=dg;a=minv();do b=minv();while([&]{P u=mul(a,b),w=mul(u,mul(u,u));for(size_t i=0;i<w.size();i++)if(w[i]!=i)return true;return a==b;}());c=minv();n=pp+3;}
  else{int p=2+rnd(6),k=4+rnd(dg-3);if(p==6)p=7;vector<int>o(k);iota(o.begin(),o.end(),0);P A,B;rpair(A,B,k,o);P Cc=rinv(k,o);n=k*p+2;a.resize(n);b=c=a;int s=rnd(2),nz=1+rnd(2);
   vector<int>t(k,0);while(nz--){int i=rnd(k);if(Cc[i]!=i){int x=rnd(p);t[i]=x;t[Cc[i]]=s?x:(p-x)%p;}else if(s)t[i]=rnd(p);}
   for(int i=0;i<k;i++)for(int x=0;x<p;x++){a[i*p+x]=A[i]*p+x;b[i*p+x]=B[i]*p+x;c[i*p+x]=Cc[i]*p+(s?(p+t[i]-x)%p:(x+t[i])%p);}
   a[n-2]=b[n-2]=c[n-2]=n-1;a[n-1]=b[n-1]=c[n-1]=n-2;}
  if(a==b||a==c||b==c)continue;P e(n);iota(e.begin(),e.end(),0);
  auto po=[&](const P&x){P y=x;int k=1;while(y!=e){y=mul(y,x);k++;if(k>5000)break;}return k;};
  P ab=mul(a,b),bc=mul(b,c),ac=mul(a,c);if(po(ab)!=3)continue;int m=po(bc),l=po(ac);if(m<(lmin<5?3:5)||l<lmin||(mf&&m!=mf))continue;
  unordered_map<P,int,H_>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<char>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();if(N/(2*m)%2||N/(2*l)%2||N/(2*m)>maxv)continue;
  auto wo=[&](const char*w){int g=0,k=0;do{for(const char*q=w;*q;q++)g=nb[g][*q-'a'];k++;}while(g);return k;};
  vector<int>sg{N,m,l};for(auto w:{"abac","acbc","abacac","abcbcb","abacacac","acacbc","abacbc","abacabacac","abcbcbcb","abcbacbcbc"})sg.push_back(wo(w));if(!second&&!seen.insert(sg).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(pt[0]==pt[nb[0][0]])continue;
  vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);int d=nbh.size();int ov=d==2*m?1:d==m?2:3;int K=0;{int r=0;for(int i=0;i<m;i++){int y=nb[0][0],q=0;/* a r^i a */ y=nb[0][0];for(int j=0;j<i;j++)y=nb[nb[y][1]][2];y=nb[y][0];if(pt[y]==pt[0])K++;}}if(of==4&&K>1&&!second)continue;if(of&&of<4&&ov!=of&&!second)continue;if(both&&!second){runsec=true;sa=a;sb=b;sc=c;}

  st["groups"]++;mh[m]++;lh[l]++;Nm=max(Nm,N);vm=max(vm,v);vector<int>w;string out;int cnt=0,good=0;
  auto test=[&](string&info){vector<int>lab(v,-1);vector<char>bl(H);int g=0,L=w.size();for(int s:w){int x=nb[g][0];bl[hx[g]]=1;lab[pt[x]]=(L%2&&s==2)?1:0;int y=nb[x][s];bl[hx[x]]=bl[hx[y]]=1;g=y;}
    vector<char>S(v);for(int i=0;i<v;i++)S[i]=lab[i]>=0;
    int k=L%2?2:1;for(int i=0;i<v;i++)if(lab[i]<0)lab[i]=k++;int D=k-1;int def=0;
    for(int rep=0;rep<2;rep++){vector<vector<U>>A(D,vector<U>(D));
    for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;U t=1+R()%(M-1);
      vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}
    def=D-rk(A);if(!def)return 0;info+=" def"+to_string(def);}
    // deficit forced by blocks (2-connected pieces) of the merged triple system: D - sum 2*floor((n_i-1)/2)
    {vector<set<int>>ad(k);for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;ad[p].insert(q);ad[q].insert(p);ad[p].insert(r);ad[r].insert(p);ad[q].insert(r);ad[r].insert(q);}
     vector<int>dn(k,0),lo(k,0),stv;int tm=0,cap2=0;map<pair<int,int>,int>bs;function<void(int,int)>go=[&](int x,int p){dn[x]=lo[x]=++tm;stv.push_back(x);for(int y:ad[x])if(y!=p){if(dn[y])lo[x]=min(lo[x],dn[y]);else{go(y,x);lo[x]=min(lo[x],lo[y]);if(lo[y]>=dn[x]){int c=1,z;do{z=stv.back();stv.pop_back();c++;}while(z!=y);bs[{c,0}]++;cap2+=2*((c-1)/2);}}}};int nc=0;for(int i=0;i<k;i++)if(!dn[i]){stv.clear();go(i,-1);nc++;}
     info+=" blocks{";for(auto&x:bs)info+=to_string(x.first.first)+"^"+to_string(x.second)+" ";info+="}";info+=(D-cap2==def)?" BLOCKS-EXPLAIN":" forced"+to_string(D-cap2);st[string(K==1?"K1 ":"K>1 ")+(D-cap2==def?"bad: deficit = that forced by blocks":"bad: deficit > blocks")]++;}
    // components outside S
    vector<int>uf(v);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){return uf[x]==x?x:uf[x]=f(uf[x]);};
    for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;int z=-1;for(int x:tr[h])if(!S[x]){if(z<0)z=x;else uf[f(x)]=f(z);}}
    map<int,int>cs;for(int i=0;i<v;i++)if(!S[i])cs[f(i)]++;map<int,int>sz;int od=0;for(auto&x:cs)sz[x.second]++,od+=x.second%2;info+=" out"+to_string(v-L)+" comps{";for(auto&x:sz)info+=to_string(x.first)+"^"+to_string(x.second)+" ";info+="} odd"+to_string(od);int ex=max(0,od-(L%2));st[def==ex?"bad: deficit == odd comps (minus 1 if L odd)":"bad: deficit > odd comps"]++;if(def!=ex)info+=" UNEXPLAINED";
    return def;};

  // extended test: is there a set of untouched hexagons whose toggling (after the loop) gives one cycle?
  long HC=0;
  auto ext=[&](const vector<int>&w,int check)->int{vector<char>mis(N,0);int g=0;for(int s:w){int x=nb[g][0];int y=nb[x][s];mis[x]=mis[y]=s;g=y;}
    // loop vertices: a-edges added: vertex g (start of a) was the end of an s edge; all loop vertices are ends of removed s edges
    vector<int>pos(N,-1),ord;vector<pair<int,int>>J;int cy=0;for(int s=0;s<N;s++)if(pos[s]<0){int st0=ord.size();int x=s,e=mis[s]==1?2:1;do{pos[x]=ord.size();ord.push_back(x);int y=nb[x][e];int e2=3-mis[y]-e;x=y;e=e2;}while(x!=s);if(cy)J.push_back({st0*10+1,((int)ord.size()-1)*10+9});cy++;}
    vector<int>nx(N);// successor
    {int i=0;while(i<N){int j=i;nx[ord[i]]=-1;// find end of cycle using J
       int en=N;for(auto&q:J)if(q.first/10>i){en=q.first/10;break;}for(j=i;j<en;j++)nx[ord[j]]=ord[j+1<en?j+1:i];i=en;}}
    vector<array<int,2>>ch;vector<int>tw;vector<array<int,6>>hs;vector<char>dn(H);
    for(int g=0;g<N;g++)if(par[g]==0&&!dn[hx[g]]){dn[hx[g]]=1;array<int,6>u;int x=g;bool ok=true;for(int i=0;i<6;i++){u[i]=x;if(mis[x])ok=false;x=nb[x][i%2?0:1];}if(!ok)continue;hs.push_back(u);
      auto f=[&](int i){return nx[u[2*i]]==u[2*i+1];};auto base=[&](int i){return 10*(f(i)?pos[u[2*i]]:pos[u[2*i+1]]);};
      for(int i=0;i<3;i++)if(!f(i)&&nx[u[2*i+1]]!=u[2*i]){puts("ERR edge");exit(1);}
      int e2=base(1);ch.push_back({base(0)+5,e2+(f(1)?3:7)});tw.push_back(f(0)!=f(1));ch.push_back({e2+(f(1)?7:3),base(2)+5});tw.push_back(f(1)!=f(2));}
    int h=hs.size();for(auto&q:J){ch.push_back({q.first,q.second});tw.push_back(0);}int n=ch.size();for(auto&c:ch)if(c[0]>c[1])swap(c[0],c[1]);
    vector<vector<W>>A(n,vector<W>(n));for(int i=0;i<n;i++){A[i][i]=tw[i];for(int j=0;j<i;j++){auto&p=ch[i];auto&q=ch[j];bool a=p[0]<q[0]&&q[0]<p[1],b=p[0]<q[1]&&q[1]<p[1];if(a!=b)A[i][j]=A[j][i]=1;}}
    for(int c=0;c<check;c++){vector<int>S;vector<char>on(N);int k=rnd(h+1);for(int i=0;i<h;i++)if(rnd(h)<k){S.push_back(2*i);S.push_back(2*i+1);for(int x:hs[i])on[x]=1;}for(int i=2*h;i<n;i++)S.push_back(i);
      vector<vector<W>>B(S.size(),vector<W>(S.size()));for(size_t i=0;i<S.size();i++)for(size_t j=0;j<S.size();j++)B[i][j]=A[S[i]][S[j]];int cor=S.size()-rk2(B,S.size());
      vector<char>vs(N);int cc=0;for(int s=0;s<N;s++)if(!vs[s]){cc++;auto ms=[&](int x){return on[x]?1:(int)mis[x];};int x=s,e=ms(s)==0?1:0;do{vs[x]=1;int y=nb[x][e];e=3-ms(y)-e;x=y;}while(x!=s);}
      if(cc!=cor+1){printf("MISMATCH %d %d\n",cc,cor+1);exit(1);}HC++;}
    int best=n;for(int rep=0;rep<2;rep++){auto B=A;for(int i=0;i<h;i++){W x=1+R()%65535;B[2*i][2*i+1]^=x;B[2*i+1][2*i]^=x;}best=min(best,n-rk2(B,n));if(!best)return 0;}return best;};

  // clusters: returns number of odd coherent clusters; info
  auto clus=[&](const vector<int>&w,string&inf)->int{vector<char>mis(N,0);vector<char>S(v);int g=0;for(int s:w){int x=nb[g][0];int y=nb[x][s];mis[x]=mis[y]=s;S[pt[x]]=1;g=y;}
    vector<int>pos(N,-1),dir(N,0);int L=0;{int x=0,e=mis[0]==1?2:1;do{pos[x]=L++;int y=nb[x][e];if(e==1)dir[x]=1;int e2=3-mis[y]-e;x=y;e=e2;}while(x!=0);}
    vector<int>uf(v+H);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){return uf[x]==x?x:uf[x]=f(uf[x]);};vector<char>unt(H,1);for(int g=0;g<N;g++)if(mis[g])unt[hx[g]]=0;
    for(int h=0;h<H;h++)if(unt[h])for(int z:tr[h])if(!S[z])uf[f(v+h)]=f(z);
    map<int,vector<array<int,2>>>E;map<int,int>sz;for(int i=0;i<v;i++)if(!S[i])sz[f(i)]++;
    for(int g=0;g<N;g++)if(unt[hx[g]]&&pos[g]>=0&&dir[g])E[f(v+hx[g])].push_back({pos[g],par[g]});// arc g->gb, sign = parity of start
    vector<int>lb;vector<vector<array<int,2>>>ar;for(auto&x:E){lb.push_back(x.first);sort(x.second.begin(),x.second.end());ar.push_back(x.second);}
    int k=lb.size();vector<int>cu(k);iota(cu.begin(),cu.end(),0);function<int(int)>q=[&](int x){return cu[x]==x?x:cu[x]=q(cu[x]);};
    for(int i=0;i<k;i++){int r=ar[i].size();if(r<2)continue;for(int j=0;j<k;j++)if(j!=i&&q(i)!=q(j)){int g0=-1;for(auto&p:ar[j]){int gp=(upper_bound(ar[i].begin(),ar[i].end(),array<int,2>{p[0],9})-ar[i].begin())%r;if(g0<0)g0=gp;else if(g0!=gp){cu[q(i)]=q(j);break;}}}}
    map<int,int>csz,cs;for(int i=0;i<k;i++){int c=q(i);csz[c]+=sz.count(lb[i])?sz[lb[i]]:0;for(auto&p:ar[i])cs[c]|=1<<p[1];}
    int bad=0;string z;for(auto&x:sz)if(!E.count(x.first)){bad++;z+=to_string(x.second)+"X ";}for(auto&x:csz){if(x.second%2&&cs[x.first]<3)bad++;if(x.second)z+=to_string(x.second)+(cs[x.first]<3?"o ":"n ");}inf=" clusters{"+z+"}";return bad;};
  set<string>done;auto go=[&](const vector<int>&u,const char*tag){string z;for(int i:u)z+="abc"[i];string t=z,bs=z;for(int q=0;q<2;q++){for(size_t i=0;i<z.size();i++){rotate(t.begin(),t.begin()+1,t.end());bs=min(bs,t);}reverse(t.begin(),t.end());}if(!done.insert(bs).second)return;
    w=u;string inf;int def=test(inf);st[string(tag)+" loops"]++;int chk=getenv("CHECK")?atoi(getenv("CHECK")):0;bool samp=chk||rnd(20)==0;if(def||samp){int e=ext(u,chk);string ci;int cb=clus(u,ci);inf+=ci+" cb"+to_string(cb);st[e==cb?"CORANK==ODD CLUSTERS":"corank!=odd clusters"]++;if(e){st["corank>0 total"]++;if(ci.find("X")==string::npos)st["corank>0 without closed-off piece"]++;}if(e!=cb)st["  corank>odd clusters, m="+to_string(m)+" ov"+to_string(ov)]++;st[string(tag)+(def?" BAD":" good")+(e?" ext-BAD":" ext-good")]++;st["checked toggles"]+=HC;HC=0;if(e!=cb||(e&&getenv("SHOW"))){printf("N=%d m=%d l=%d K=%d v=%d d=%d len=%zu %s def%d ext%d%s\n",N,m,l,K,v,d,u.size(),z.substr(0,60).c_str(),def,e,inf.c_str());if(e!=cb)for(P*g:g3){printf("  [");for(auto x:*g)printf("%d,",x);puts("]");}fflush(stdout);}}};
  auto isloop=[&](const vector<int>&u){vector<char>us(v);int g=0;bool B=0,Cc=0;for(int s:u){int x=nb[g][0];if(us[pt[x]])return false;us[pt[x]]=1;g=nb[x][s];(s==1?B:Cc)=1;}return g==0&&B&&Cc;};
  // powers of short words
  for(int len=2;len<=10&&el_()<T0;len++)for(int c=1;c<(1<<len)-1;c++){vector<int>p;for(int i=0;i<len;i++)p.push_back(1+(c>>i&1));vector<char>us(v);vector<int>u;int g=0;bool ok=true;do{for(int s:p){int x=nb[g][0];if(us[pt[x]]){ok=false;break;}us[pt[x]]=1;u.push_back(s);g=nb[x][s];}}while(ok&&g);if(ok&&isloop(u))go(u,"power");}
  // random loops: random self-avoiding walks closed by distance
  vector<int>dist(N,999);{deque<int>Q{0};dist[0]=0;while(Q.size()){int y=Q.front();Q.pop_front();for(int s=1;s<3;s++){int x=nb[nb[y][s]][0];if(dist[x]>998){dist[x]=dist[y]+1;Q.push_back(x);}}}}
  for(int tr_=0;tr_<maxc&&el_()<T0;tr_++){int L=3+rnd(max(1,v*2/3));long nd=0;vector<char>us(v);vector<int>u;bool F=false;function<void(int,int)>df=[&](int g,int left){if(F||++nd>20000)return;int x=nb[g][0];if(us[pt[x]])return;us[pt[x]]=1;int f=rnd(2);for(int q=0;q<2&&!F;q++){int s=1+(q^f);int y=nb[x][s];u.push_back(s);if(left==1){if(y==0&&isloop(u)){F=true;return;}}else if(dist[y]<=left-1)df(y,left-1);if(F)return;u.pop_back();}us[pt[x]]=0;};df(0,L);if(F)go(u,"random");}
 }
 for(auto&x:st)printf("## %s: %ld\n",x.first.c_str(),x.second);printf("## maxN %d maxv %d\n",Nm,vm);}
