// Tests for CHAINS.md. Permutation groups (random, or signed affine monomial over Z_n). Whole group is enumerated.
// Usage: chain mode seed seconds mmin maxG treeSeconds [mode rnd: degree] [mode mon: n blocks]
#include <bits/stdc++.h>
using namespace std; typedef vector<uint8_t> P; mt19937_64 rng; int N;
P mul(const P&x,const P&y){P z(N);for(int i=0;i<N;i++)z[i]=y[x[i]];return z;}
P id(){P z(N);iota(z.begin(),z.end(),0);return z;}
int ord(const P&x){P y=x,I=id();int k=1;while(y!=I&&k<5000){y=mul(y,x);k++;}return k;}
struct H{size_t operator()(const P&p)const{size_t h=1469598103934665603ull;for(auto v:p){h^=v;h*=1099511628211ull;}return h;}};
map<string,long> st; int bad=0;
#define CHECK(x,s) do{st[string("ok? ")+s]++;if(!(x)){st[string("VIOLATION ")+s]++;bad++;}}while(0)
P rinv(){P z=id();vector<int>o(N);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);int f=rng()%N;for(int i=0;i+1<N-f;i+=2)z[o[i]]=o[i+1],z[o[i+1]]=o[i];return z;}
int main(int ac,char**av){string mode=av[1];rng.seed(atoi(av[2]));double T=atof(av[3]);int mmin=atoi(av[4]);size_t maxG=atol(av[5]);double TT=atof(av[6]);int q1=atoi(av[7]),q2=ac>8?atoi(av[8]):0;
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};set<array<int,6>> seen;map<array<int,3>,int> worst;
 while(el()<T){P a,b,c;
  if(mode=="rnd"){N=q1;a=id();b=id();vector<int>o(N);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);int i=0;while(i+2<N){int t=rng()%5;if(t<2){int q=o[i],r=o[i+1],s=o[i+2];a[q]=r;a[r]=q;b[r]=s;b[s]=r;i+=3;}else if(t==2&&i+5<N){int q[6];for(int j=0;j<6;j++)q[j]=o[i+j];for(int j=0;j<6;j+=2){a[q[j]]=q[j+1];a[q[j+1]]=q[j];int u=q[j+1],w=q[(j+2)%6];b[u]=w;b[w]=u;}i+=6;}else if(t==3){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}c=rinv();}
  else{int n=q1,k=q2;N=n*k;a=id();b=id();c=id();auto put=[&](P&x,int i,int j,int e,int t){for(int s=0;s<n;s++){int d=((e*s+t)%n+n)%n;x[i*n+s]=j*n+d;x[j*n+d]=i*n+s;}};
   vector<int>o(k);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rng);int i=0;auto sg=[&]{return rng()%2?1:-1;};
   while(i<k){int t=rng()%4;if(t<2&&i+2<k){int e=sg(),f=sg();int x=o[i],y=o[i+1],z=o[i+2];/*S3 on 3 blocks, stabiliser acts by f*/(void)e;put(a,x,y,1,0);put(a,z,z,f,0);put(b,y,z,1,0);put(b,x,x,f,0);i+=3;}else if(t==2&&i+1<k){int e=sg();put(a,o[i],o[i+1],e,0);put(b,o[i],o[i+1],e,0);i+=2;}else if(t==3&&i+5<k){int*q=&o[i];for(int j=0;j<6;j+=2)put(a,q[j],q[j+1],1,0),put(b,q[j+1],q[(j+2)%6],1,0);i+=6;}else{int e=sg();put(a,o[i],o[i],e,0);put(b,o[i],o[i],e,0);i++;}}
   shuffle(o.begin(),o.end(),rng);i=0;while(i<k){if(rng()%3&&i+1<k){put(c,o[i],o[i+1],sg(),rng()%n);i+=2;}else{int e=sg();put(c,o[i],o[i],e,e<0?rng()%n:0);i++;}}}
  P I=id();if(a==b||a==c||b==c||a==I||b==I||c==I)continue;P ab=mul(a,b);if(mul(mul(ab,ab),ab)!=I||mul(a,a)!=I||mul(b,b)!=I)continue;P r=mul(c,b);int m=ord(r);if(m<mmin||m%2==0||m>=5000)continue;int l=ord(mul(a,c));if(l==3)continue;
  {vector<P>D;P x=I;for(int i=0;i<m;i++){D.push_back(x);D.push_back(mul(x,b));x=mul(x,r);}unordered_set<P,H>S(D.begin(),D.end());bool ov=false;for(auto&x:D)if(x!=I&&S.count(mul(mul(a,x),a)))ov=true;if(ov||S.count(a))continue;}
  unordered_map<P,int,H>ix;vector<P>E{I};ix[I]=0;vector<int>gg[3];bool big=false;vector<char>par{0};bool bip=true;
  for(size_t i=0;i<E.size()&&!big;i++)for(int s=0;s<3;s++){P y=mul(E[i],s==0?a:s==1?b:c);auto it=ix.find(y);int j;if(it==ix.end()){j=E.size();if(E.size()>=maxG){big=true;break;}ix[y]=j;E.push_back(y);par.push_back(par[i]^1);}else{j=it->second;if(par[j]==par[i])bip=false;}gg[s].push_back(j);}
  if(big)continue;{bool pr=m>=5;for(int q=2;q*q<=m;q++)if(m%q==0)pr=false;long vv=E.size()/(2*m);if(pr&&vv%2==0){static set<array<long,3>>sn;if(sn.insert({m,l,vv}).second){st["prime m, v even"]++;CHECK(4*vv>=(long)m*m-1,"v>=(m^2-1)/4");double q=4.0*vv/((double)m*m-1);if(q<3)printf("  tight: m=%d l=%d v=%ld ratio %.3f\n",m,l,vv,q);}}else if(pr)st["prime m, v odd (repeats)"]++;}
  if(!bip)continue;int n=E.size();if((n/(2*m))%2)continue;auto&A=gg[0];auto&B=gg[1];auto&C=gg[2];
  vector<int>pt(n,-1),hx(n,-1);int v=0,nh=0;for(int i=0;i<n;i++)if(pt[i]<0){int x=i;do{pt[x]=v;x=B[x];pt[x]=v;x=C[x];}while(x!=i);v++;}for(int i=0;i<n;i++)if(hx[i]<0){int x=i;do{hx[x]=nh;x=A[x];hx[x]=nh;x=B[x];}while(x!=i);nh++;}
  vector<vector<int>>hp(nh);for(int i=0;i<n;i++)if(!par[i])hp[hx[i]].push_back(pt[i]);
  // chains from the even element 0: state g at entry (even, number 0). leave after turn t (1..m-1): element x=g r^t b (odd); sign -: x -> x a^{-1}.. use words: g r^t w^e
  auto R=[&](int g,int t){for(int i=0;i<t;i++)g=B[C[g]];return g;};// g r^t with r=cb : g c b
  vector<int> rp(m);vector<array<int,2>> dummy;auto W=[&](int g,int e){return e>0?A[B[g]]:B[A[g]];};// w=ba
  struct Ch{vector<int>t,e;};vector<Ch> pure,mixed;
  for(int e1:{1,-1})for(int e2:{1,-1})for(int e3:{1,-1})for(int x=1;x<m;x++)for(int y=1;y<m;y++){int g=W(R(W(R(0,x),e1),y),e2);/*need g r^z w^e3=1*/int z=W(0,-e3);if(pt[z]!=pt[g])continue;int tt=-1,h=g;for(int k=1;k<m;k++){h=B[C[h]];if(h==z){tt=k;break;}}if(tt<0)continue;Ch q{{x,y,tt},{e1,e2,e3}};if(e1==e2&&e2==e3){CHECK(x==y&&y==tt,"Lemma A pure");pure.push_back(q);}else{mixed.push_back(q);}}
  // 3-colouring test: does r -> 1, a,b -> transpositions extend?
  {vector<int>col(n,-1);static int pa[3]={1,0,2},pb[3]={0,2,1};vector<int>im(n*3,-1);bool ok=true;for(int k=0;k<3;k++){vector<int>s{0};im[k]=k;while(!s.empty()){int x=s.back();s.pop_back();for(int g=0;g<3;g++){int y=gg[g][x],z=(g==0?pa:pb)[im[x*3+k]];if(im[y*3+k]<0){im[y*3+k]=z;s.push_back(y);}else if(im[y*3+k]!=z)ok=false;}}}if(ok){st["3-colourable groups"]++;CHECK(mixed.empty(),"3-colourable => no mixed chain");}}
  Ch ch;int cas;int x0=0;
  if(!mixed.empty()){cas=1;int best=m;for(auto&q:mixed)for(int i=0;i<3;i++)if(q.e[i]!=q.e[(i+1)%3]&&q.e[i]!=q.e[(i+2)%3]){CHECK(q.t[i]==q.t[(i+1)%3],"Lemma A mixed");if(q.t[i]<best){best=q.t[i];ch.t={q.t[i],q.t[(i+1)%3],q.t[(i+2)%3]};ch.e={q.e[i],q.e[(i+1)%3],q.e[(i+2)%3]};}}x0=best;}
  else if(!pure.empty()){cas=0;int best=m;for(auto&q:pure)if(q.e[0]<0&&q.t[0]<best)best=q.t[0],ch=q;x0=best;}
  else{cas=2;vector<Ch> cs;for(int e1:{1,-1})for(int e2:{1,-1})for(int x=1;x<m;x++)for(int y=1;y<m;y++){/* signs e1,e2,-e2,-e1 */int g=W(R(W(R(0,x),e1),y),e2);for(int k=1;k<m;k++){g=B[C[g]];int f=W(g,-e2);int z=W(0,e1);if(pt[z]!=pt[f])continue;int h=f;for(int k2=1;k2<m;k2++){h=B[C[h]];if(h==z&&x+y+k+k2<=2*m)cs.push_back({{x,y,k,k2},{e1,e2,-e2,-e1}});}}}
    if(cs.empty()){st["no usable 4-chain"]++;continue;}ch=cs[rng()%cs.size()];}
  int L=ch.t.size();array<int,6> sig{m,l,v,cas,(int)pure.size(),(int)mixed.size()};if(!seen.insert(sig).second)continue;
  st[cas==0?"groups P":cas==1?"groups M":"groups L4"]++;
  // build F
  vector<char>eA(n,0),eB(n,1),eC(n,1),used(nh,0);vector<int>role(v,0);/*1 P,2 U*/vector<int>PP,UU,PE;int g=0;vector<vector<array<int,2>>>band(v);int nbands=0;vector<int>bandOf;
  for(int i=0;i<L;i++){role[pt[g]]=1;PP.push_back(pt[g]);PE.push_back(g);int x=g;for(int j=0;j<ch.t[i];j++){eC[x]=0;x=C[x];eC[x]=0;x=B[x];if(j+1<ch.t[i]){int h=hx[x];CHECK(!used[h],"exploded once");used[h]=2;}}
    /*x = g r^t; leave at xb*/int y=B[x];used[hx[y]]=1;if(ch.e[i]>0){eA[y]=eA[A[y]]=1;g=A[y];}else{eA[y]=eA[A[y]]=1;/*reach U*/int u=A[y];role[pt[u]]=2;UU.push_back(pt[u]);int w=B[u];eB[u]=eB[w]=0;eA[w]=eA[A[w]]=1;g=A[w];}
    }
  CHECK(g==0,"closed");
  {int q=0;for(int i=0;i<L;i++)q+=ch.t[i]-1;int e2=0;for(int h=0;h<nh;h++)e2+=used[h]==2;CHECK(q==e2,"number exploded");}
  vector<int>uf(v);iota(uf.begin(),uf.end(),0);function<int(int)>fd=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};vector<int>deg(v,0);
  for(int h=0;h<nh;h++)if(used[h]==2){int k=0;vector<int>o;for(int z:hp[h])if(role[z]==1)k++;else o.push_back(z);CHECK(k==1&&o.size()==2&&!role[o[0]]&&!role[o[1]],"exploded: one P, no U");if(o.size()!=2)continue;CHECK(fd(o[0])!=fd(o[1]),"band graph forest");uf[fd(o[0])]=fd(o[1]);deg[o[0]]++;deg[o[1]]++;}
  for(int x=0;x<n;x++)if(used[hx[x]]==2){eA[x]=1;if(!role[pt[x]])eB[x]=0;}
  auto cycles=[&](vector<int>&cy){cy.assign(n,-1);int k=0;for(int i=0;i<n;i++)if(eA[i]+eB[i]+eC[i]!=2)return -1;for(int i=0;i<n;i++)if(cy[i]<0){int x=i,f=-1;do{cy[x]=k;f=(eA[x]&&f!=0)?0:(eB[x]&&f!=1)?1:2;x=gg[f][x];}while(x!=i);k++;}return k;};
  vector<int>cy;int NF=cycles(cy);if(NF<0){CHECK(false,"2-factor");continue;}
  set<int>comp;for(int z=0;z<v;z++)if(!role[z])comp.insert(fd(z));CHECK((int)comp.size()+1==NF,"cycles = components + C0");
  // bags
  map<int,vector<int>>cm;for(int z=0;z<v;z++)if(!role[z])cm[fd(z)].push_back(z);int exc=0,mxs=0,hang=0;for(auto&k:cm){exc+=max(0,(int)k.second.size()-2);mxs=max(mxs,(int)k.second.size());}
  CHECK(mxs<=(cas==0?2:cas==1?6:3),"component size");if(cas==1){CHECK(exc<=2*(x0-1),"excess <= 2(x-1)");int np=0;set<int>sm;for(auto&q:pure)if(q.e[0]>0)np++;for(auto&q:mixed)if(q.e[0]<0&&q.e[1]>0&&q.e[2]>0)sm.insert(q.t[0]);CHECK(exc<=3*np+2*(int)sm.size(),"excess <= 3|P|+2|M|");if(exc)st["mixed groups with excess > 0"]++;}
  // lines with 2 points in one component, unexploded
  vector<int>b2(v,0);int tot2=0;for(int h=0;h<nh;h++)if(!used[h]){auto&t=hp[h];for(int i=0;i<3;i++){int u=t[i],w=t[(i+1)%3],z=t[(i+2)%3];if(!role[u]&&!role[w]&&fd(u)==fd(w)){b2[z]++;tot2++;}}}
  int mb=*max_element(b2.begin(),b2.end());if(cas!=1)CHECK(tot2==0,"no line with two points of a component");else{CHECK(mb<=exc,"at most excess many such lines at a point");CHECK(tot2<=5*(x0-1),"at most 5(x-1) such lines");}
  if(tot2)st["groups with lines inside components"]++;
  // vertices V'
  bool two=NF%2==0;int NB=NF;auto isU=[&](int x){return role[pt[x]]==2;};int c0=cy[0];
  vector<array<int,4>>F;for(int h=0;h<nh;h++)if(!used[h]){array<int,4>f;f[3]=h;int k=0;bool Pp=false;for(int z:hp[h])if(role[z]==1)Pp=true;(void)Pp;vector<int>es;for(int z:hp[h])es.push_back(z);int e0=-1;(void)e0;f={-1,-1,-1,h};for(int z:es){int id;if(role[z]==0)id=1000000+fd(z);else if(role[z]==2)id=1;else id=two?0:1;f[k++]=id;}int np=0;for(int z:es)np+=role[z]==1;if(np&&!two&&!UU.empty())continue;F.push_back(f);}
  map<int,int>nm;nm[1]=0;if(two)nm[0]=1;for(auto&k:cm){int s=nm.size();nm[1000000+k.first]=s;}NB=nm.size();CHECK(NB%2==1,"V' odd");CHECK(NB==NF+two,"V' size");for(auto&f:F)for(int i=0;i<3;i++)f[i]=nm[f[i]];
  st[two?"split":"no split"]++;(void)c0;(void)isU;
  int nt=F.size();vector<int>best,o(nt);iota(o.begin(),o.end(),0);bool ok=false;double t1=el();vector<int>u2(NB);auto f2=[&](int x){while(u2[x]!=x)x=u2[x]=u2[u2[x]];return x;};
  while(el()-t1<TT){iota(u2.begin(),u2.end(),0);vector<int>S;int k=NB;auto add=[&](int i){int x=f2(F[i][0]),y=f2(F[i][1]),z=f2(F[i][2]);if(x!=y&&y!=z&&x!=z){u2[x]=z;u2[y]=z;S.push_back(i);k-=2;}};double p=0.02+0.3*(rng()%1000)/1000.;for(int i:best)if((rng()%10000)/10000.>=p)add(i);shuffle(o.begin(),o.end(),rng);for(int i:o)add(i);if(S.size()>=best.size())best=S;if(k==1){ok=true;break;}}
  if(!ok){st["tree not found"]++;printf("  not found: m=%d l=%d v=%d case %d turns",m,l,v,cas);for(int t:ch.t)printf(" %d",t);printf(" missing %d\n",(int)((NB-1)/2-best.size()));continue;}
  st["tree found"]++;{vector<char>s(nh,0);for(int i:best)s[F[i][3]]=1;for(int x=0;x<n;x++)if(s[hx[x]]){eA[x]=1;eB[x]=0;}}int k=cycles(cy);CHECK(k==1,"Hamilton cycle");
  int lam=1;for(auto&q:pure)if(q.e[0]>0)lam++;{set<int>s;for(auto&q:mixed)if(q.e[0]<0&&q.e[1]>0&&q.e[2]>0)s.insert(q.t[0]);lam+=3*s.size();}
  if(5*lam>=m&&cas<2){st["lambda >= m/5"]++;printf("  big: m=%d l=%d v=%d lambda=%d case %d turns",m,l,v,lam,cas);for(int t:ch.t)printf(" %d",t);printf("\n");}
 }
 for(auto&x:st)printf("%s: %ld\n",x.first.c_str(),x.second);printf("violations %d\n",bad);}
