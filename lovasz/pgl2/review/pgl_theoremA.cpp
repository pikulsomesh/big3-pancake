// Theorem A, Lemmas 1, 2, Prop. D for random involutions in PGL(2,q), q an odd prime power
#include <bits/stdc++.h>
using namespace std; typedef array<int,4> M; int q,P; vector<int> ad,mu,iv,ng;
void field(int p,int e){P=p;q=1;for(int i=0;i<e;i++)q*=p;ad.assign(q*q,0);mu=ad;iv.assign(q,0);ng=iv;
 auto dig=[&](int x){vector<int> d(e);for(int i=0;i<e;i++){d[i]=x%p;x/=p;}return d;};auto und=[&](vector<int> d){int r=0;for(int i=e-1;i>=0;i--)r=r*p+d[i];return r;};
 for(int cc=0;cc<q;cc++){vector<int> f=dig(cc); // x^e = -f
  bool ok=true;
  for(int x=0;x<q;x++)for(int y=0;y<q;y++){auto a=dig(x),b=dig(y);vector<int> s(e),r(2*e,0);for(int i=0;i<e;i++)s[i]=(a[i]+b[i])%p;for(int i=0;i<e;i++)for(int j=0;j<e;j++)r[i+j]+=a[i]*b[j];
   for(int k=2*e-1;k>=e;k--){r[k]%=p;for(int i=0;i<e;i++)r[k-e+i]+=(p-f[i])*r[k];r[k]=0;}for(auto&z:r)z%=p;r.resize(e);ad[x*q+y]=und(s);mu[x*q+y]=und(r);}
  for(int x=1;x<q&&ok;x++){int c=0;for(int y=0;y<q;y++)if(mu[x*q+y]==1)c++;if(c!=1)ok=false;}
  if(ok)break;}
 for(int x=0;x<q;x++)for(int y=0;y<q;y++){if(mu[x*q+y]==1)iv[x]=y;if(ad[x*q+y]==0)ng[x]=y;}}
inline int A(int x,int y){return ad[x*q+y];} inline int X(int x,int y){return mu[x*q+y];}
M raw(const M&x,const M&y){return {A(X(x[0],y[0]),X(x[1],y[2])),A(X(x[0],y[1]),X(x[1],y[3])),A(X(x[2],y[0]),X(x[3],y[2])),A(X(x[2],y[1]),X(x[3],y[3]))};}
M norm(M x){int f=0;for(int i=0;i<4;i++)if(x[i]){f=iv[x[i]];break;}for(auto&y:x)y=X(y,f);return x;}
M mul(const M&x,const M&y){return norm(raw(x,y));}
int code(const M&x){return ((x[0]*q+x[1])*q+x[2])*q+x[3];}
M inve(const M&x){return {x[3],ng[x[1]],ng[x[2]],x[0]};}
int det(const M&x){return A(X(x[0],x[3]),ng[X(x[1],x[2])]);}
M conj(const M&g,const M&Y){M r=raw(raw(g,Y),inve(g));int d=iv[det(g)];for(auto&z:r)z=X(z,d);return r;}
M neg(M x){for(auto&y:x)y=ng[y];return x;} int form(const M&x,const M&y){M r=raw(x,y);return A(r[0],r[3]);}
bool dep(const M&x,const M&y){for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(X(x[i],y[j])!=X(x[j],y[i]))return false;return true;}
int half; M axis(const M&g){int h=X(A(g[0],g[3]),half);return {A(g[0],ng[h]),g[1],g[2],A(g[3],ng[h])};}
int main(int c,char**v){mt19937 R(atoi(v[1]));int tries=atoi(v[2]);M e{1,0,0,1};long tot=0,uni=0,c2=0,kap=0,viol=0,tuni=0,big=0;
 for(int ai=3;ai+1<c;ai+=2){field(atoi(v[ai]),atoi(v[ai+1]));half=iv[A(1,1)];
  set<array<int,5>> types;vector<M> I;for(int x=0;x<q;x++)for(int y=0;y<q;y++)for(int z=0;z<q;z++){M g{x,y,z,ng[x]};if(det(g)&&code(norm(g))==code(g))I.push_back(g);}
  long n0=0,u0=0;
  for(int t0=0;t0<tries;t0++){M a=I[R()%I.size()],b,cc;int g=0,cap=0;do{if(cap++>5000)break;b=I[R()%I.size()];M ab=mul(a,b);g=code(ab)!=code(e)&&code(mul(mul(ab,ab),ab))==code(e);}while(!g);if(!g)continue;
   cc=I[R()%I.size()];if(R()%3==0){/* force bc unipotent or of large order sometimes */for(int z=0;z<200;z++){cc=I[R()%I.size()];M u=mul(b,cc);int tr=A(u[0],u[3]);if(A(X(tr,tr),ng[X(A(A(1,1),A(1,1)),det(u))])==0&&code(u)!=code(e))break;}}
   if(code(cc)==code(a)||code(cc)==code(b))continue;
   M u=mul(b,cc);vector<M> rot{e};for(M z=u;code(z)!=code(e);z=mul(z,u))rot.push_back(z);int m=rot.size();if(m<3)continue;M ac=mul(a,cc);if(code(mul(ac,ac))==code(e))continue;
   vector<M> D=rot;vector<int> eps(m,1);for(auto&z:rot){D.push_back(mul(z,b));eps.push_back(-1);}
   set<int> DS;for(auto&z:D)DS.insert(code(z));if(DS.count(code(a)))continue;bool ov=false;for(auto&z:D)if(code(z)!=code(e)&&DS.count(code(mul(mul(a,z),a))))ov=true;if(ov)continue;
   // bipartite: parity on the group
   unordered_map<int,int> par;vector<M> st{e};par[code(e)]=1;bool bip=true;M ge[3]={a,b,cc};for(size_t i=0;i<st.size()&&bip;i++)for(auto&s:ge){M h=mul(st[i],s);int w=-par[code(st[i])];auto it=par.find(code(h));if(it==par.end()){par[code(h)]=w;st.push_back(h);}else if(it->second!=w){bip=false;break;}}
   if(!bip)continue;
   M t=mul(mul(mul(a,b),a),cc);int k=0;{M z=e;do{z=mul(z,t);k++;}while(code(z)!=code(e));}
   M acac=mul(a,cc);int l=0;{M z=e;do{z=mul(z,acac);l++;}while(code(z)!=code(e));}
   int trr=A(u[0],u[3]);bool un=A(X(trr,trr),ng[X(A(A(1,1),A(1,1)),det(u))])==0;int trt=A(t[0],t[3]);bool tu=A(X(trt,trt),ng[X(A(A(1,1),A(1,1)),det(t))])==0;
   array<int,5> ty{m,l,k,(int)st.size(),un*2+tu};if(!types.insert(ty).second)continue;
   auto key=[&](const M&g){int r=INT_MAX;for(auto&z:D)r=min(r,code(mul(g,z)));return r;};
   bool bad=false;string why;auto fail=[&](const char*s){bad=true;why+=s;why+=' ';};
   M J=axis(u),J1=conj(a,J),N=axis(t);if(dep(J,J1))fail("L1i");for(int i=m;i<2*m;i++)if(conj(D[i],J1)==neg(J1))fail("L1ii");
   auto pi=[&](const M&g){M r=conj(g,J);return par[code(norm(g))]==1?r:neg(r);};int ka=ng[form(J,J1)];
   set<M> ps;for(auto&z:D){M w=mul(z,a);ps.insert(pi(w));if(form(pi(w),J)!=ka)fail("L1iv");}if((int)ps.size()!=2*m)fail("L1iii");
   if(dep(J,N)||dep(J,conj(a,N)))fail("A1");
   map<int,pair<int,int>> ct;map<int,M> rp;set<int> S;M z=e;for(int i=0;i<k;i++){for(int j=0;j<2;j++){M h=j?mul(z,a):z;S.insert(key(h));for(auto&d:D){M w=mul(mul(h,d),a);int kk=key(w);if(j)ct[kk].second++;else ct[kk].first++;rp[kk]=w;}}z=mul(z,t);}
   if((int)S.size()!=2*k)fail("distinct");int n=0;for(auto&w:ct){n=max(n,w.second.first+w.second.second);if(w.second.first>2||w.second.second>2)fail("A4");}if(n!=4)fail("n");
   for(auto&w:rp)if(dep(pi(w.second),N))fail("A3");
   map<int,int> two;for(auto&d:D){M w=mul(d,a);two[key(w)]+=0;for(auto&d2:D)two[key(mul(mul(w,d2),a))]++;}int k0=key(e);two[k0]=0;int com=0;for(auto&w:two)com=max(com,w.second);int b2=two.size();
   // common eigenline of a and u
   bool cl=false;for(int i=0;i<=q;i++){int x=i<q?1:0,y=i<q?i:1;auto ev=[&](const M&g){int X1=A(X(g[0],x),X(g[1],y)),Y1=A(X(g[2],x),X(g[3],y));return X(X1,y)==X(Y1,x);};if(ev(a)&&ev(u))cl=true;}
   if(b2<m*m)fail("L2");if(!cl&&b2<2*m*(m-1))fail("L2case1");if(com>2&&!cl&&ka!=0)fail("D");
   n0++;if(un)u0++;if(tu)tuni++;if(cl)c2++;if(ka==0)kap++;if(com>2)big++;if(bad){viol++;printf("VIOLATION q %d m %d l %d k %d: %s\n",q,m,l,k,why.c_str());}}
  tot+=n0;uni+=u0;printf("q %d: %ld kinds, %ld with bc unipotent\n",q,n0,u0);fflush(stdout);}
 printf("total %ld, bc unipotent %ld, t unipotent %ld, common line %ld, kappa=0 %ld, Com>2 %ld, violations %ld\n",tot,uni,tuni,c2,kap,big,viol);}
