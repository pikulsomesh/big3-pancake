// The dense family: b=(0 1;1 0), c=(0 s;1 0), a=(1 0;1 -1) in PGL(2,p), p = 3 mod 4 prime, s of odd order m.
// A point gD is stored as {P,Q}, the lines of the two columns of g, with the ratio of the columns modulo <s>.
// Prints overlap, distinct points, n, J, diameter, average distance, components of U, conditions of Theorem 1 and G, and the
// forest test (Wiedemann, mod 2^61-1; "yes" is a certificate) for v <= VMAX.
// Build: g++ -O3 -march=native -o dense dense.cpp     Usage: ./dense PMIN PMAX MMIN VTOTMAX VMAX FULLONLY ALLS     (FULLONLY 1: only m = (p-1)/2; ALLS 1: every s of order m)
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long U;typedef __uint128_t W;const U Q=(1ULL<<61)-1;mt19937_64 R(1);int p;
U md(W x){x=(x&Q)+(x>>61);U r=(U)(x&Q)+(U)(x>>61);return r>=Q?r-Q:r;}U pwQ(U a,U e){U r=1;for(;e;e>>=1,a=md((W)a*a))if(e&1)r=md((W)r*a);return r;}
struct M{int a,b,c,d;};M mul(M x,M y){return{(x.a*y.a+x.b*y.c)%p,(x.a*y.b+x.b*y.d)%p,(x.c*y.a+x.d*y.c)%p,(x.c*y.b+x.d*y.d)%p};}
bool forest(vector<vector<pair<int,U>>>&A2){int D0=A2.size();vector<U>a(D0),bv(D0),s;for(auto&z:a)z=R()%Q;for(auto&z:bv)z=R()%Q;for(int it=0;it<2*D0+4;it++){W acc=0;for(int i=0;i<D0;i++)acc+=md((W)a[i]*bv[i]);s.push_back(md(acc));vector<U>c(D0);for(int i=0;i<D0;i++){W y=0;int cnt=0;for(auto&e:A2[i]){y+=(W)e.second*a[e.first];if(++cnt==50){y=md(y);cnt=0;}}c[i]=md(y);}a.swap(c);}
 vector<U>C{1},B{1};int L=0,mm=1;U b0=1;for(size_t i=0;i<s.size();i++){W y=s[i];int cnt=0;for(int j=1;j<=L&&j<(int)C.size();j++){y+=(W)C[j]*s[i-j];if(++cnt==50){y=md(y);cnt=0;}}U d=md(y);if(!d){mm++;continue;}auto T=C;U co=md((W)d*pwQ(b0,Q-2));if(C.size()<B.size()+mm)C.resize(B.size()+mm);for(size_t j=0;j<B.size();j++){U z=md((W)co*B[j]);C[j+mm]=C[j+mm]>=z?C[j+mm]-z:C[j+mm]+Q-z;}if(2*L<=(int)i){L=i+1-L;B=T;b0=d;mm=1;}else mm++;}
 return L==D0&&(int)C.size()>D0&&C[D0];}
int main(int ac,char**V){int p0=atoi(V[1]),p1=atoi(V[2]),mmin=atoi(V[3]);long vt=atol(V[4]),vmax=atol(V[5]);int full=atoi(V[6]),alls=atoi(V[7]);for(p=max(p0,3);p<=p1;p++){bool pr=p%4==3;for(int r=2;r*r<=p;r++)if(p%r==0)pr=false;if(!pr)continue;
 vector<int>iv(p),lg(p);for(int i=1;i<p;i++)for(int j=1;j<p;j++)if(i*j%p==1)iv[i]=j;int g0=2;for(;;g0++){int x=1,k=0;do{lg[x]=k++;x=x*g0%p;}while(x!=1);if(k==p-1)break;}
 for(int m=(p-1)/2;m>=mmin;m--){if((p-1)/2%m)continue;if(full&&m!=(p-1)/2)break;long vex=(long)p*(p*p-1)/(2*m);if(vex>vt)break;int E=(p-1)/m,s1=1;for(int i=0;i<E;i++)s1=s1*g0%p;
  for(int ex=1;ex<=(alls?m:1);ex++){if(__gcd(ex,m)!=1)continue;int s=1;for(int i=0;i<ex;i++)s=s*s1%p;
  M a{1,0,1,p-1},b{0,1,1,0},c{0,s,1,0},u=mul(b,c);{M y=mul(a,c);int l=1;M z=y;while(!(z.b==0&&z.c==0&&z.a==z.d)){z=mul(z,y);l++;}M t=mul(mul(a,b),mul(a,c));int k=1;z=t;while(!(z.b==0&&z.c==0&&z.a==z.d)){z=mul(z,t);k++;}
  unordered_map<long,int>id;vector<M>rep;auto norm=[&](int x,int y,int&P){if(y){P=x*iv[y]%p;return y;}P=p;return x;};
  auto code=[&](const M&g){int P,q;int al=norm(g.a,g.c,P),be=norm(g.b,g.d,q);int r=(lg[be]-lg[al]+p-1)%(p-1);if(P>q){swap(P,q);r=(p-1-r)%(p-1);}return ((long)P*(p+1)+q)*E+r%E;};
  auto get=[&](const M&g){long z=code(g);auto it=id.find(z);if(it!=id.end())return it->second;int i=rep.size();id.emplace(z,i);rep.push_back(g);return i;};
  vector<M>con;{M x{1,0,0,1};for(int i=0;i<m;i++){con.push_back(mul(x,a));con.push_back(mul(mul(x,b),a));x=mul(x,u);}}
  get({1,0,0,1});vector<int>nb,dd{0};for(size_t i=0;i<rep.size();i++)for(auto&x:con){size_t o=rep.size();int w=get(mul(rep[i],x));if(rep.size()>o)dd.push_back(dd[i]+1);nb.push_back(w);}
  int v=rep.size();{set<int>S(nb.begin(),nb.begin()+2*m);if((int)S.size()!=2*m||S.count(0)){printf("p=%d m=%d OVERLAP\n",p,m);continue;}}
  double av=0;long b2=0;for(int x:dd){av+=x;b2+=x<=2;}av/=v;int diam=dd.back();
  vector<char>Z(v);vector<int>S;bool dist=true;{M g{1,0,0,1};for(int i=0;i<k;i++){int x=get(g);if(Z[x]++)dist=false;S.push_back(x);g=mul(g,a);x=get(g);if(Z[x]++)dist=false;S.push_back(x);g=mul(mul(mul(g,b),a),c);}}
  vector<int>cn(v);for(int x:S)for(int j=0;j<2*m;j++)cn[nb[(size_t)x*2*m+j]]++;int n=*max_element(cn.begin(),cn.end());
  int J=0;{vector<int>q(v);for(int j=0;j<2*m;j++)for(int h=0;h<2*m;h++)q[nb[(size_t)nb[j]*2*m+h]]++;q[0]=0;J=*max_element(q.begin(),q.end());}
  int comps=0;{vector<char>vis(v);for(int g=0;g<v;g++)if(!Z[g]&&!vis[g]){comps++;vector<int>q{g};vis[g]=1;for(size_t i=0;i<q.size();i++)for(int j=0;j<2*m;j++){int w=nb[(size_t)q[i]*2*m+j];if(!Z[w]&&!vis[w]){vis[w]=1;q.push_back(w);}}}}
  bool c1=dist&&3*n<=m&&(n+4)*av<=m,G2=dist&&m>=15&&4*n<=m&&comps==1&&(b2>=100L*m||diam<=2);string good="-";
  if(dist&&v<=vmax&&v>2*k){vector<int>lab(v,-1);int D0=0;for(int g=0;g<v;g++)if(!Z[g])lab[g]=D0++;vector<vector<pair<int,U>>>A(D0);auto add=[&](int i,int j,U t){if(lab[i]<0||lab[j]<0)return;A[lab[i]].push_back({lab[j],t});A[lab[j]].push_back({lab[i],Q-t});};
   for(int g=0;g<v;g++)for(int i=0;i<2*m;i+=2){int q=nb[(size_t)g*2*m+i],r=nb[(size_t)g*2*m+i+1];if(g>q||g>r||Z[g]+Z[q]+Z[r]>1)continue;U t=1+R()%(Q-1);add(g,q,t);add(q,r,t);add(r,g,t);}
   good=forest(A)?"yes":"NOT CERTIFIED";}
  printf("p=%d m=%d s=%d e=%d l=%d k=%d v=%d%s dist=%d n=%d J=%d b2=%ld%s diam=%d av=%.3f comps=%d thm1=%d thmG=%d forest=%s\n",p,m,s,(p-1)/2/m,l,k,v,v==vex?"":"(smaller group)",dist,n,J,b2,b2>=(long)m*(m-1)?"":" B2LOW",diam,av,comps,c1,G2,good.c_str());fflush(stdout);}}
 }}}
