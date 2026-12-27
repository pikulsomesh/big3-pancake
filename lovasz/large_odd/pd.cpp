// Groups G = <(A,s),(B,s),(C,s')> inside PGL(2,p) x D_L, L = |BC| odd. Here m = |bc| = L.
// Points are the elements of PSL(2,p); the neighbours of g are g*X(AB)X^-1, X in <B,C>;
// x_i = T^i (BC)^-i, y_i = T^i AB (BC)^-i, T = ABAC; t acts by g -> T g (BC)^-1.
// Prints n, average distance, condition (1), components off the loop, bound of Theorem N; for v <= VMAX tests
// the forest by Wiedemann's method mod 2^61-1 (sparse skew matrix; a full recurrence with nonzero last term is a certificate).
// Build: g++ -O3 -march=native -o pd pd.cpp      Usage: ./pd P SECONDS SEED MMIN VMAX MAXCASES
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long U;typedef __uint128_t W;const U Q=(1ULL<<61)-1;int p;mt19937_64 R;
U md(W x){x=(x&Q)+(x>>61);U r=(U)(x&Q)+(U)(x>>61);r=(r&Q)+(r>>61);return r>=Q?r-Q:r;}U pwQ(U a,U e){U r=1;for(;e;e>>=1,a=md((W)a*a))if(e&1)r=md((W)r*a);return r;}
struct M{int a,b,c,d;};vector<int>iv,sq;
M mul(M x,M y){return{(x.a*y.a+x.b*y.c)%p,(x.a*y.b+x.b*y.d)%p,(x.c*y.a+x.d*y.c)%p,(x.c*y.b+x.d*y.d)%p};}
int det(M x){return((x.a*x.d-x.b*x.c)%p+p)%p;}M sc(M x,int s){return{x.a*s%p,x.b*s%p,x.c*s%p,x.d*s%p};}
M nrm(M x){int s=sq[det(x)];if(s<0){puts("nonsquare");exit(1);}return sc(x,iv[s]);}
M inv(M x){return{x.d,(p-x.b)%p,(p-x.c)%p,x.a};}
bool scal(M x){return!x.b&&!x.c&&x.a==x.d;}int ord(M x){M y=x;int k=1;while(!scal(y)){y=mul(y,x);k++;}return k;}
int code(M x){int f=x.a?x.a:x.b;if(f>p/2)x=sc(x,p-1);return x.a?(x.a*p+x.b)*p+x.c:p*p*p+x.b*p+x.d;}
int main(int C,char**V){p=atoi(V[1]);double T0=atof(V[2]);R.seed(atoi(V[3]));int mmin=atoi(V[4]);long vmax=atol(V[5]);int maxc=atoi(V[6]);iv.assign(p,0);sq.assign(p,-1);for(int i=1;i<p;i++){for(int j=1;j<p;j++)if(i*j%p==1)iv[i]=j;if(sq[i*i%p]<0)sq[i*i%p]=i;}
 vector<int>id(p*p*p+p*p,-1);vector<M>el;for(int a=0;a<=p/2;a++)for(int b=0;b<p;b++)if(a){for(int c=0;c<p;c++){M x{a,b,c,(1+b*c)%p*iv[a]%p};id[code(x)]=el.size();el.push_back(x);}}else if(b&&b<=p/2)for(int d=0;d<p;d++){M x{0,b,(p-iv[b])%p,d};id[code(x)]=el.size();el.push_back(x);}
 int v=el.size();auto ID=[&](M x){return id[code(x)];};auto t0=chrono::steady_clock::now();auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};set<array<int,5>>seen;int cases=0;
 while(el_()<T0&&cases<maxc){auto rinv=[&]{for(;;){int x=R()%p,y=R()%p,z=R()%p;M q{x,y,z,(p-x)%p};if(det(q))return q;}};M A=rinv(),B=rinv(),D=rinv();
  int qa=sq[det(A)]>=0,qb=sq[det(B)]>=0,qc=sq[det(D)]>=0;if(qa!=qb||qb!=qc||ord(mul(A,B))!=3)continue;M u=nrm(mul(B,D));int m=ord(u);if(m%2==0||m<mmin)continue;int lac=ord(mul(A,D)),l=lac/__gcd(lac,m)*m;M T=nrm(mul(mul(A,B),mul(A,D)));int ot=ord(T),k=ot/__gcd(ot,m)*m;
  if(!seen.insert({m,l,k,qa,0}).second)continue;
  M h=nrm(mul(A,B));vector<M>con;{M X{1,0,0,1};for(int i=0;i<m;i++){for(int j=0;j<2;j++){M Y=j?mul(X,B):X;int d=det(Y);con.push_back(sc(mul(mul(Y,h),inv(Y)),iv[d]));}X=mul(X,u);}}
  {set<int>s;for(M x:con)s.insert(ID(x));if((int)s.size()!=2*m||s.count(ID({1,0,0,1})))continue;}
  vector<int>nb((size_t)v*2*m);for(int g=0;g<v;g++)for(int i=0;i<2*m;i++)nb[(size_t)g*2*m+i]=ID(mul(el[g],con[i]));
  vector<int>dd(v,-1),Qe{ID({1,0,0,1})};dd[Qe[0]]=0;for(size_t i=0;i<Qe.size();i++)for(int j=0;j<2*m;j++){int w=nb[(size_t)Qe[i]*2*m+j];if(dd[w]<0){dd[w]=dd[Qe[i]]+1;Qe.push_back(w);}}if((int)Qe.size()!=v)continue;cases++;
  double av=0;long b2=0;for(int x:dd){av+=x;b2+=x<=2;}av/=v;int diam=dd[Qe.back()];
  vector<char>Z(v);bool dist=true;M ui=inv(u);vector<int>nx(v),ny(v);
  {M Ti{1,0,0,1},ri{1,0,0,1};for(int i=0;i<k;i++){int g=ID(mul(Ti,ri)),y=ID(mul(mul(Ti,h),ri));if(Z[g]++)dist=false;if(Z[y]++)dist=false;for(int j=0;j<2*m;j++){nx[nb[(size_t)g*2*m+j]]++;ny[nb[(size_t)y*2*m+j]]++;}Ti=mul(Ti,T);ri=mul(ri,ui);}}
  int n=0,cl=0,H=1;for(int g=0;g<v;g++)if(nx[g]+ny[g]){n=max(n,nx[g]+ny[g]);int o=1;for(int z=ID(mul(mul(T,el[g]),ui));z!=g;z=ID(mul(mul(T,el[z]),ui)))o++;int s=k/o;H=max(H,s);cl=max({cl,nx[g]/s,ny[g]/s});}
  int sum=0;for(int q=2;q<=m;q++){bool pr=m%q==0;for(int r=2;r*r<=q;r++)if(q%r==0)pr=false;if(!pr)continue;M w{1,0,0,1};for(int i=0;i<m/q;i++)w=mul(w,u);w=nrm(mul(mul(A,w),A));M X{1,0,0,1};for(int i=0;i<m;i++){if(ID(mul(X,w))==ID(mul(w,X)))sum++;X=mul(X,u);}}
  vector<char>vis(v);int comps=0;for(int g=0;g<v;g++)if(!Z[g]&&!vis[g]){comps++;vector<int>q{g};vis[g]=1;for(size_t i=0;i<q.size();i++)for(int j=0;j<2*m;j++){int w=nb[(size_t)q[i]*2*m+j];if(!Z[w]&&!vis[w]){vis[w]=1;q.push_back(w);}}}
  bool c1=dist&&3*n<=m&&(n+4)*av<=m;string good="-";
  if(dist&&v<=vmax){/* the third point of the triple {g, gy}, y = X(AB)X^-1, is gyy */
   vector<int>lab(v,-1);int D0=0;for(int g=0;g<v;g++)if(!Z[g])lab[g]=D0++;vector<vector<pair<int,U>>>A2(D0);auto add=[&](int i,int j,U t){if(lab[i]<0||lab[j]<0)return;A2[lab[i]].push_back({lab[j],t});A2[lab[j]].push_back({lab[i],Q-t});};
   for(int g=0;g<v;g++)for(int i=0;i<2*m;i+=2){int q=nb[(size_t)g*2*m+i],r=nb[(size_t)q*2*m+i];if(g>q||g>r)continue;if(Z[g]+Z[q]+Z[r]>1)continue;U t=1+R()%(Q-1);add(g,q,t);add(q,r,t);add(r,g,t);}
   vector<U>a(D0),bv(D0),s;for(auto&z:a)z=R()%Q;for(auto&z:bv)z=R()%Q;for(int it=0;it<2*D0+4;it++){W acc=0;for(int i=0;i<D0;i++){acc+=md((W)a[i]*bv[i]);}s.push_back(md(acc));vector<U>c(D0);for(int i=0;i<D0;i++){W y=0;int cnt=0;for(auto&e:A2[i]){y+=(W)e.second*a[e.first];if(++cnt==60){y=md(y);cnt=0;}}c[i]=md(y);}a.swap(c);}
   vector<U>Cc{1},Bb{1};int L=0,mm=1;U b0=1;for(size_t i=0;i<s.size();i++){W y=s[i];int cnt=0;for(int j=1;j<=L&&j<(int)Cc.size();j++){y+=(W)Cc[j]*s[i-j];if(++cnt==50){y=md(y);cnt=0;}}U d=md(y);if(!d){mm++;continue;}auto Tt=Cc;U co=md((W)d*pwQ(b0,Q-2));if(Cc.size()<Bb.size()+mm)Cc.resize(Bb.size()+mm);for(size_t j=0;j<Bb.size();j++){U z=md((W)co*Bb[j]);Cc[j+mm]=Cc[j+mm]>=z?Cc[j+mm]-z:Cc[j+mm]+Q-z;}if(2*L<=(int)i){L=i+1-L;Bb=Tt;b0=d;mm=1;}else mm++;}
   good=(L==D0&&(int)Cc.size()>D0&&Cc[D0])?"yes":"not certified (recurrence "+to_string(L)+" of "+to_string(D0)+")";}
  printf("p=%d v=%d m=%d l=%d k=%d v^(1/3)=%.1f distinct=%d n=%d h=%d classes=%d boundN=%d%s diam=%d avdist=%.3f b2/m=%.1f comps=%d cond1=%d good=%s\n",p,v,m,l,k,cbrt(v),dist,n,H,cl,2+2*sum,dist&&cl>2+2*sum?" VIOLATED":"",diam,av,b2/(double)m,comps,c1,good.c_str());fflush(stdout);}
}
