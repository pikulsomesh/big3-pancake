// g.cpp with the first test of Theorem N: classes of loop neighbours, h, and relation (C) (printed as C2).
// Build: g++ -O3 -march=native -o g2 g2.cpp
// Usage: ./g2 MODE SIZE MAXORDER SECONDS SEED MMIN LODD [RKMAX]
//   MODE 0, 1 as in g.cpp.  MODE 2: PGL(2,p) and a random permutation triple side by side.  MODE 3: monomial groups on 3*SIZE points.
//   Lines with # are totals. "C2 holds BOUND VIOLATED" is no error: the bound 2*omega+2 is claimed only if (C) fails.
// random groups: mode 0 permutation (deg), mode 1 PGL2(p) on P^1 (det nonsquare involutions)
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e,U M=::M){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;for(int j=c;j<n;j++)A[k][j]=(A[k][j]+f*A[r][j])%M;}r++;}return r;}
bool randperm(int dg,P&a,P&b,P&c){int n=6+rnd(dg-5);a.assign(n,0);iota(a.begin(),a.end(),0);b=c=a;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}
  shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}return true;}
bool inv2(int p,P&a){int x=rnd(p),y=rnd(p),z=rnd(p);/* [x y; z -x] det=-x^2-yz */int d=((-x*x-y*z)%p+p)%p;if(!d||pw(d,(p-1)/2,p)==1)return false;a.resize(p+1);for(int s=0;s<=p;s++){int u,w;if(s==p){u=x;w=z;}else{u=(x*s+y)%p;w=((z*s-x)%p+p)%p;}a[s]=w?u*pw(w,p-2,p)%p:p;}return true;}
int main(int C,char**V){int mode=atoi(V[1]),dg=atoi(V[2]),cap=atoi(V[3]);double T0=atof(V[4]);R.seed(atoi(V[5]));int mlo=atoi(V[6]);int lodd=atoi(V[7]);int rkmax=C>8?atoi(V[8]):800;auto t0=chrono::steady_clock::now();set<array<int,4>>seen;map<string,int>st;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){P a,b,c;
  if(mode==0){randperm(dg,a,b,c);}else if(mode==2){P a1,b1,c1;int ps[]={7,11,13,17,19,23};int p;do p=ps[rnd(6)];while(p>dg);if(!inv2(p,a)||!inv2(p,b)||!inv2(p,c))continue;randperm(6+rnd(4),a1,b1,c1);int q=a.size();for(size_t i=0;i<a1.size();i++){a.push_back(q+a1[i]);b.push_back(q+b1[i]);c.push_back(q+c1[i]);}}else if(mode==3){/* affine/monomial Z_M^3:S3-like via perms on 3 cycles*/int M0=dg,q=3*M0;if(q>250)exit(1);a.resize(q);b=c=a;int x=rnd(M0),y=rnd(M0),z=rnd(M0),r=rnd(M0);int s1=rnd(2)?1:-1;for(int i=0;i<M0;i++){auto f=[&](int t){return ((t%M0)+M0)%M0;};a[i]=M0+f(-i);a[M0+i]=f(-i);a[2*M0+i]=2*M0+f(-i);b[M0+i]=2*M0+f(-i);b[2*M0+i]=M0+f(-i);b[i]=f(-i);c[M0+i]=2*M0+f(x-i);c[2*M0+i]=M0+f(x-i);c[i]=f(y-i);}(void)z;(void)r;(void)s1;}else{int ps[]={13,17,19,23,29,31,37,41,43,47};int p;do p=ps[rnd(10)];while(p>dg);if(!inv2(p,a)||!inv2(p,b)||!inv2(p,c))continue;}
  if(a==b||a==c||b==c)continue;int n=a.size();P e(n);iota(e.begin(),e.end(),0);auto O=[&](P x){int k=1;P y=x;while(y!=e){y=mul(y,x);k++;}return k;};
  if(O(mul(a,b))!=3)continue;int m=O(mul(b,c)),l=O(mul(a,c)),k=O(mul(mul(a,b),mul(a,c)));if(m<mlo||l<5||!(m%2)||(lodd&&!(l%2)))continue;
 int om=0;vector<int>pr;for(int p=2;p<=m;p++){bool q=m%p==0;for(int r=2;r*r<=p;r++)if(p%r==0)q=false;if(q){om++;pr.push_back(p);}}P u=mul(b,c);auto PW=[&](P x,int e1){P y=e;while(e1--)y=mul(y,x);return y;};int C2=0;for(int p:pr)for(int q:pr){P x=PW(u,m/p),y=mul(mul(a,PW(u,m/q)),a);if(mul(x,y)==mul(y,x))C2=1;}
  map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<int>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  int N=el.size();if(!ok)continue;int v=N/(2*m);if(v%2){st[string("vodd C2=")+char('0'+C2)+" omega="+char('0'+om)]++;continue;}
  vector<int>pt(N,-1),hx(N,-1),lg(N,-1);v=0;int H=0,L=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}if(lg[g]<0){int x=g;do{lg[x]=L;x=nb[x][0];lg[x]=L;x=nb[x][2];}while(x!=g);L++;}}
  vector<set<int>>G(v);for(int g=0;g<N;g++)G[pt[g]].insert(pt[nb[g][0]]);if((int)G[0].size()!=2*m||G[0].count(0)){st["overlap>1"]++;continue;}
  if(!seen.insert({N*10+C2,m,l,k}).second)continue;
  vector<int>Z(v),ord;int g=0;vector<int>xs,ys;for(int i=0;i<k;i++){xs.push_back(pt[g]);int x=nb[g][0];ys.push_back(pt[x]);g=nb[x][1];x=nb[g][0];g=nb[x][2];}
  for(int x:xs)Z[x]++;for(int x:ys)Z[x]++;bool dist=true;for(int i=0;i<v;i++)if(Z[i]>1)dist=false;
  vector<vector<int>>tr(H);for(int g=0;g<N;g++){auto&z=tr[hx[g]];if(find(z.begin(),z.end(),pt[g])==z.end())z.push_back(pt[g]);}
  vector<char>X(v),Y(v);for(int x:xs)X[x]=1;for(int y:ys)Y[y]=1;
  int nx=0,nin=0,nout=0;for(int i=0;i<v;i++){int q=0;for(int j:G[i])q+=Z[j]>0;(Z[i]?nin:nout)=max(Z[i]?nin:nout,q);}
  int mxX=0,mxY=0,clX=0,clY=0,hh=1;if(dist){vector<int>act(v);{/* t acting on points: tg */P t=mul(mul(a,b),mul(a,c));vector<int>rep(v,-1);for(int g=0;g<N;g++)if(rep[pt[g]]<0)rep[pt[g]]=g;for(int i=0;i<v;i++)act[i]=pt[id[mul(t,el[rep[i]])]];}
   for(int w=0;w<v;w++){int px=0,py=0;for(int j:G[w]){px+=X[j];py+=Y[j];}int o=1;for(int z=act[w];z!=w;z=act[z])o++;int h=k/o;if(px+py)hh=max(hh,h);if(px%h||py%h)puts("NONINT");mxX=max(mxX,px);mxY=max(mxY,py);clX=max(clX,px/h);clY=max(clY,py/h);}
   string z=C2?"C2 holds":"C2 fails";st[z+(max(clX,clY)<=2*om+2?" bound ok":" BOUND VIOLATED")]++;if(!C2&&max(clX,clY)==2*om+2)st["C2 fails, bound attained"]++;if(!C2&&hh>1)st["C2 fails, h>1"]++;if(C2)st["C2 & v even"]++;}
  int xx=0,xy=0,yx=0,yy=0;for(int j:G[xs[0]]){xx+=X[j];xy+=Y[j];}for(int j:G[ys[0]]){yx+=X[j];yy+=Y[j];}
  // l-gon chords at x0: number of the m l-gons at x0 containing further Z points
  vector<set<int>>lp;map<int,vector<int>>lgp;for(int g=0;g<N;g++)lgp[lg[g]].push_back(pt[g]);int bx=0,by=0;{set<int>s;for(int g=0;g<N;g++)if(pt[g]==xs[0])s.insert(lg[g]);for(int q:s){set<int>u(lgp[q].begin(),lgp[q].end());int w=0;for(int p:u)w+=Z[p]>0;bx+=w>1;}s.clear();for(int g=0;g<N;g++)if(pt[g]==ys[0])s.insert(lg[g]);for(int q:s){set<int>u(lgp[q].begin(),lgp[q].end());int w=0;for(int p:u)w+=Z[p]>0;by+=w>1;}}
  // balls
  vector<int>dd(v,-1),Q{0};dd[0]=0;for(size_t i=0;i<Q.size();i++)for(int j:G[Q[i]])if(dd[j]<0){dd[j]=dd[Q[i]]+1;Q.push_back(j);}int diam=dd[Q.back()];int b2=0;for(int i=0;i<v;i++)b2+=dd[i]<=2;double av=0;for(int i=0;i<v;i++)av+=dd[i];av/=v;
  int kap=0;{map<int,int>cn;for(int j:G[0])for(int h:G[j])if(h)cn[h]++;for(auto&x:cn)kap=max(kap,x.second);}
  vector<int>co(v,-1);int nc=0,odd=0;for(int i=0;i<v;i++)if(!Z[i]&&co[i]<0){vector<int>q{i};co[i]=nc;for(size_t j=0;j<q.size();j++)for(int p:G[q[j]])if(!Z[p]&&co[p]<0){co[p]=nc;q.push_back(p);}odd+=q.size()%2;nc++;}
  int good=-1;if(dist&&v<=rkmax){vector<int>lab(v);int q=1;for(int i=0;i<v;i++)lab[i]=Z[i]?0:q++;int D=q-1;vector<vector<U>>A(D,vector<U>(D));for(int h=0;h<H;h++){int w=0;for(int p:tr[h])w+=Z[p]>0;if(w>1)continue;int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];U t=1+R()%(M-1);vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}good=rk(A)==D;}
  printf("C2=%d om=%d clX=%d clY=%d h=%d ",C2,om,clX,clY,hh);printf("N=%d m=%d l=%d k=%d v=%d dist=%d n_in=%d n_out=%d xx=%d xy=%d yx=%d yy=%d bx=%d by=%d b2/m=%.1f kap=%d diam=%d av=%.2f comps=%d odd=%d good=%d 2k<=m:%d\n",N,m,l,k,v,dist,nin,nout,xx,xy,yx,yy,bx,by,b2/(double)m,kap,diam,av,nc,odd,good,2*k<=m);fflush(stdout);
 }for(auto&x:st)printf("# %s %d\n",x.first.c_str(),x.second);}
