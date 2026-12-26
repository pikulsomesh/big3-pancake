// Checks for ZIGZAG.md. G = <a,x>, a^2 = x^s = (ax)^3 = 1, s = 2 mod 4, |G| = 0 mod 4.
// For random groups: test the structural lemmas on the zigzag cycle C, then find J exactly
// (linear algebra mod p, no search), build the 2-factor F and walk it through all of G.
// usage: check_zigzag degree maxorder seconds seed mode     mode 0: permutations, 1: signed permutations,
// 2: subgroups of the Weyl group W(E8) with x^(s/2) = z^(k/2), which reach the case m = 2 (degree is ignored)
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> P; typedef unsigned long long u;
const u M = 2147483647ULL;
mt19937_64 R;
P mul(const P&x, const P&y){ P r(x.size()); for(size_t i=0;i<x.size();i++) r[i]=y[x[i]]; return r; }  // first x, then y
u pw(u b,u e){ u r=1; for(;e;e>>=1,b=b*b%M) if(e&1) r=r*b%M; return r; }
struct Group{ int N; vector<int> A,X,Xi; };                                  // right multiplication by a, x, x^-1
bool build(const P&a,const P&x,int lim,Group&g){
  map<P,int> ix; vector<P> el; P id(a.size()); iota(id.begin(),id.end(),0); ix[id]=0; el.push_back(id); g.A.clear(); g.X.clear();
  for(size_t i=0;i<el.size();i++) for(int k=0;k<2;k++){
    P r=mul(el[i],k?x:a); auto it=ix.emplace(r,(int)el.size());
    if(it.second){ el.push_back(r); if((int)el.size()>lim) return false; }
    (k?g.X:g.A).push_back(it.first->second); }
  g.N=el.size(); g.Xi.assign(g.N,0); for(int i=0;i<g.N;i++) g.Xi[g.X[i]]=i; return true; }
#define REQ(c,msg) if(!(c)){ printf("FAILED: %s (|G|=%d)\n",msg,g.N); exit(1); }
set<array<int,3>> seen;

void run(const Group&g){
  int N=g.N,s=0,y=0; do{ y=g.X[y]; s++; }while(y);
  // corner g = x-edge {g,gx}; the hexagon of corner g contains the corners g, gxa, gxaxa
  vector<int> H(N,-1),F(N,-1); int n=0,v=0;
  for(int i=0;i<N;i++) if(H[i]<0){ y=i; for(int j=0;j<3;j++){ H[y]=n; y=g.A[g.X[y]]; } REQ(y==i,"hexagon") n++; }
  for(int i=0;i<N;i++) if(F[i]<0){ y=i; do{ F[y]=v; y=g.X[y]; }while(y!=i); v++; }
  // zigzag walk W = 1, a, ax, axa, z = axax^-1, ...   we: a-edge used by W, wv: vertex of W, kc: its corners
  vector<int> on(n,-1),kc; vector<char> we(N),wv(N); y=0; int r=0;
  do{ for(int f=0;f<2;f++){
      int q=g.A[y]; REQ(!wv[y]&&!wv[q],"W simple") wv[y]=wv[q]=1; we[y]=we[q]=1; y=f?g.Xi[q]:g.X[q];
      int c=f?y:q; REQ(on[H[c]]<0,"C simple") on[H[c]]=r++; kc.push_back(c); } }while(y);
  int k=r/2;
  if(!seen.insert({N,s,k}).second) return;
  int m=0; for(int c:kc) m+=F[c]==F[kc[0]];                                  // number of triples in one face
  // the graph Y/C, vertex 0 = C; the a-edge {g,ga} joins the hexagons H[g] and H[ga]
  vector<int> id(n); int V=1; for(int i=0;i<n;i++) id[i]=on[i]>=0?0:V++;
  vector<array<int,2>> E;
  for(int i=0;i<N;i++){ int j=g.A[i]; if(i<j&&!we[i]){ int p=id[H[i]],q=id[H[j]]; REQ(p||q,"no chord") E.push_back({p,q}); } }
  vector<vector<pair<int,int>>> ad(V);
  for(int e=0;e<(int)E.size();e++){ ad[E[e][0]].push_back({E[e][1],e}); ad[E[e][1]].push_back({E[e][0],e}); }
  int comps=0;
  { vector<char> z(V); for(int i=1;i<V;i++) if(!z[i]){ comps++; vector<int> st{i}; z[i]=1;
      while(!st.empty()){ int w=st.back(); st.pop_back(); for(auto&pr:ad[w]) if(pr.first&&!z[pr.first]) z[pr.first]=1,st.push_back(pr.first); } } }
  // cycle space basis from a spanning tree, and each edge as a functional on it
  vector<int> pa(V,-1),pe(V),dep(V),q{0}; pa[0]=0; vector<char> tr(E.size());
  for(size_t i=0;i<q.size();i++) for(auto&pr:ad[q[i]]) if(pa[pr.first]<0){
    pa[pr.first]=q[i]; pe[pr.first]=pr.second; dep[pr.first]=dep[q[i]]+1; tr[pr.second]=1; q.push_back(pr.first); }
  int b=0; vector<vector<pair<int,u>>> f(E.size());
  for(int e=0;e<(int)E.size();e++) if(!tr[e]){ int p=E[e][0],w=E[e][1]; f[e].push_back({b,1});
    while(p!=w){ if(dep[w]>=dep[p]){ int d=pe[w]; f[d].push_back({b,E[d][0]==w?1:M-1}); w=pa[w]; }
                 else { int d=pe[p]; f[d].push_back({b,E[d][0]==p?M-1:1}); p=pa[p]; } } b++; }
  REQ(b==n/2,"Betti number n/2")
  // random skew matrix, inverse by Gauss-Jordan; nonsingular certifies that J exists
  vector<vector<u>> A(b,vector<u>(2*b)); vector<u> xh(V);
  for(int i=0;i<b;i++) A[i][b+i]=1;
  for(int h=1;h<V;h++){ xh[h]=1+R()%(M-1);
    for(auto&p:f[ad[h][0].second]) for(auto&w:f[ad[h][1].second]){ u c=xh[h]*(p.second*w.second%M)%M;
      A[p.first][w.first]=(A[p.first][w.first]+c)%M; A[w.first][p.first]=(A[w.first][p.first]+M-c)%M; } }
  for(int c=0;c<b;c++){ int p=c; while(p<b&&!A[p][c]) p++; REQ(p<b,"deficiency 0") swap(A[p],A[c]);
    u iv=pw(A[c][c],M-2); for(int j=c;j<2*b;j++) A[c][j]=A[c][j]*iv%M;
    for(int i=0;i<b;i++) if(i!=c&&A[i][c]){ u t=M-A[i][c]; for(int j=c;j<2*b;j++) A[i][j]=(A[i][j]+t*A[c][j])%M; } }
  vector<vector<u>> I(b); for(int i=0;i<b;i++) I[i].assign(A[i].begin()+b,A[i].end()); vector<vector<u>>().swap(A);
  // drop vertices one at a time while the matrix stays nonsingular (Woodbury update of the inverse)
  vector<int> ord(V-1),J; iota(ord.begin(),ord.end(),1); shuffle(ord.begin(),ord.end(),R);
  for(int h:ord){ auto&U=f[ad[h][0].second]; auto&W=f[ad[h][1].second]; vector<u> nu(b),nw(b);
    for(int i=0;i<b;i++){ u t=0; for(auto&p:U) t=(t+I[i][p.first]*p.second)%M; nu[i]=t;
                          t=0; for(auto&p:W) t=(t+I[i][p.first]*p.second)%M; nw[i]=t; }
    u qf=0; for(auto&p:U) qf=(qf+p.second*nw[p.first])%M;
    u pp=(pw(xh[h],M-2)+qf)%M; if(!pp){ J.push_back(h); continue; }
    u ip=pw(pp,M-2);
    for(int i=0;i<b;i++){ u c1=nw[i]*ip%M,c2=(M-nu[i])*ip%M;
      if(c1||c2) for(int j=0;j<b;j++) I[i][j]=(I[i][j]+c1*nu[j]+c2*nw[j]%M)%M; } }
  REQ((int)J.size()==n/4,"|J| = n/4")
  // build F and walk it
  vector<char> inJ(V); for(int h:J) inJ[h]=1;
  vector<array<char,3>> us(N,{0,1,1});                                       // edges a, x, x^-1 used at g
  auto toggle=[&](int c){ us[c][1]^=1; us[g.X[c]][2]^=1; };
  for(int c:kc) toggle(c);
  for(int i=0;i<N;i++) if(we[i]) us[i][0]^=1;
  for(int i=0;i<N;i++) if(inJ[id[H[i]]]){ toggle(i); int d=g.X[i]; us[d][0]^=1; us[g.A[d]][0]^=1; }
  for(int i=0;i<N;i++) REQ(us[i][0]+us[i][1]+us[i][2]==2&&us[i][0]==us[g.A[i]][0]&&us[i][1]==us[g.X[i]][2],"2-factor")
  vector<char> vis(N); int from=-1,len=0; y=0;
  do{ REQ(!vis[y],"walk") vis[y]=1; int z=0; while(!us[y][z]||z==from) z++;
      y=z==0?g.A[y]:z==1?g.X[y]:g.Xi[y]; from=z==0?0:3-z; len++; }while(y);
  REQ(len==N,"Hamilton cycle")
  printf("|G|=%d s=%d n=%d |C|=%d m=%d components=%d : HAMILTON CYCLE WALKED\n",N,s,n,r,m,comps); fflush(stdout); }

P inv(const P&p){ P r(p.size()); for(size_t i=0;i<p.size();i++) r[p[i]]=i; return r; }
int order(const P&p){ long l=1; vector<char> z(p.size()); for(size_t i=0;i<p.size();i++) if(!z[i]){ long q=0; int y=i; while(!z[y]) z[y]=1,y=p[y],q++; l=l/__gcd(l,q)*q; } return l; }
P power(P p,int e){ P r(p.size()); iota(r.begin(),r.end(),0); for(;e;e>>=1,p=mul(p,p)) if(e&1) r=mul(r,p); return r; }
// random a of order 2 and t of order 3 in W(E8), acting on the 240 roots (coordinates doubled)
void weyl(int lim,double tl){
  typedef array<int,8> V8; vector<V8> rt; map<V8,int> ix; vector<P> ref,A,T;
  for(int i=0;i<8;i++) for(int j=0;j<i;j++) for(int p=-2;p<=2;p+=4) for(int q=-2;q<=2;q+=4){ V8 x{}; x[i]=p; x[j]=q; rt.push_back(x); }
  for(int m=0;m<256;m++) if(__builtin_popcount(m)%2==0){ V8 x; for(int i=0;i<8;i++) x[i]=m>>i&1?-1:1; rt.push_back(x); }
  for(int i=0;i<240;i++) ix[rt[i]]=i;
  for(auto&r:rt){ P p(240); for(int i=0;i<240;i++){ int d=0; for(int j=0;j<8;j++) d+=r[j]*rt[i][j]; d/=4; V8 y=rt[i]; for(int j=0;j<8;j++) y[j]-=d*r[j]; p[i]=ix[y]; } ref.push_back(p); }
  P w(240); iota(w.begin(),w.end(),0);
  while(A.size()<400||T.size()<400){ for(int i=0;i<9;i++) w=mul(w,ref[R()%240]); int o=order(w);
    if(o%2==0&&A.size()<400) A.push_back(power(w,o/2)); if(o%3==0&&T.size()<400) T.push_back(power(w,o/3)); }
  while(clock()/1e6<tl){ P a=A[R()%A.size()],t=T[R()%T.size()],h=ref[R()%240]; if(R()%2) a=mul(mul(h,a),h);
    P x=mul(a,t); int s=order(x); if(s%4!=2||s<6) continue;
    P z=mul(mul(a,x),mul(a,inv(x))); int k=order(z); if(k%2||power(x,s/2)!=power(z,k/2)) continue;
    Group g; if(build(a,x,lim,g)&&g.N%4==0) run(g); } }

int main(int c,char**v){
  if(c<6){ puts("usage: check_zigzag degree maxorder seconds seed mode"); return 1; }
  int d=atoi(v[1]),lim=atoi(v[2]); double tl=atof(v[3]); R.seed(atoi(v[4])); int mode=atoi(v[5]);
  if(mode==2){ weyl(lim,tl); return 0; }
  while(clock()/1e6<tl){
    P a(d),t(d),o; iota(a.begin(),a.end(),0); t=a; o=a; shuffle(o.begin(),o.end(),R); int k=R()%(d/2+1);
    for(int i=0;i<k;i++) swap(a[o[2*i]],a[o[2*i+1]]);
    shuffle(o.begin(),o.end(),R); k=1+R()%(d/3);
    for(int i=0;i<k;i++) t[o[3*i]]=o[3*i+1],t[o[3*i+1]]=o[3*i+2],t[o[3*i+2]]=o[3*i];
    if(mode){                                                                // signs: equal on a 2-cycle of a, product 1 on a 3-cycle of t
      P a2(2*d),t2(2*d),e(d),w(d);
      for(int i=0;i<d;i++) if(a[i]>=i) e[i]=e[a[i]]=R()%2;
      for(int i=0;i<d;i++) if(t[i]!=i&&i<t[i]&&i<t[t[i]]){ w[i]=R()%2; w[t[i]]=R()%2; w[t[t[i]]]=w[i]^w[t[i]]; }
      for(int i=0;i<d;i++) for(int z=0;z<2;z++) a2[2*i+z]=2*a[i]+(z^e[i]),t2[2*i+z]=2*t[i]+(z^w[i]);
      a=a2; t=t2; }
    P x=mul(a,t);
    if(order(x)%4!=2) continue;
    Group g; if(!build(a,x,lim,g)||g.N%4||g.N<12) continue; run(g); } }
