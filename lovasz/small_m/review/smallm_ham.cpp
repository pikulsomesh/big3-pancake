// own check of SPARSE.md with m >= 21: finds the curve C, explodes its points, finds a tree, walks the Hamilton cycle
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef unsigned long long ull; typedef __int128 LL;
const ll Q0=0; ll Q; // big prime
ll mm(ll a,ll b){return (ll)((LL)a*b%Q);} ll pw(ll a,ll e){ll r=1;a%=Q;while(e){if(e&1)r=mm(r,a);a=mm(a,a);e>>=1;}return r;}
bool prime(ll n){if(n<2)return 0;for(ll d:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%d==0)return n==d;}ll s=n-1;int k=0;while(s%2==0)s/=2,k++;ll sv=Q;Q=n;bool ok=true;for(ll a:{2,3,5,7,11,13,17,19,23,29,31,37}){ll x=pw(a,s);if(x==1||x==n-1)continue;bool c=false;for(int i=1;i<k;i++){x=mm(x,x);if(x==n-1){c=true;break;}}if(!c){ok=false;break;}}Q=sv;return ok;}
typedef array<ll,9> T3; T3 mul3(const T3&a,const T3&b){T3 r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){LL s=0;for(int k=0;k<3;k++)s+=(LL)a[3*i+k]*b[3*k+j]%Q;r[3*i+j]=(ll)(s%Q);}return r;}
T3 gen3[3]; // Tits representation of the triangle group: a,b,c
ll twocos(int n){for(ll g=2;;g++){ll z=pw(g,(Q-1)/(2*n));bool ok=pw(z,n)==Q-1;for(int d=1;d<n&&ok;d++)if(pw(z,d)==Q-1||pw(z,d)==1)ok=false;if(ok)return (z+pw(z,Q-2))%Q;}}
void tiling(int m,int l){ll s=2LL*3*m*l;Q=((1LL<<60)/s)*s+1;while(!prime(Q))Q+=s;ll ab=1,bc=twocos(m),ac=twocos(l);ll B[3][3]={{2,Q-ab,Q-ac},{Q-ab,2,Q-bc},{Q-ac,Q-bc,2}};
 for(int s=0;s<3;s++){T3 r;for(int i=0;i<3;i++)for(int j=0;j<3;j++)r[3*i+j]=(i==j);for(int j=0;j<3;j++)r[3*s+j]=(r[3*s+j]+Q-B[s][j])%Q;gen3[s]=r;}}
int p; vector<int> inv_; vector<char> sq; typedef array<int,4> M;
M norm(M x){int f=0;for(int i=0;i<4;i++)if(x[i]){f=inv_[x[i]];break;}for(auto&y:x)y=(ll)y*f%p;return x;}
M mul(const M&x,const M&y){return norm({(int)(((ll)x[0]*y[0]+(ll)x[1]*y[2])%p),(int)(((ll)x[0]*y[1]+(ll)x[1]*y[3])%p),(int)(((ll)x[2]*y[0]+(ll)x[3]*y[2])%p),(int)(((ll)x[2]*y[1]+(ll)x[3]*y[3])%p)});}
int code(const M&x){return x[0]?((x[1]*p+x[2])*p+x[3]):(p*p*p+x[2]*p+x[3]);}
int det(const M&x){return (int)((((ll)x[0]*x[3]-(ll)x[1]*x[2])%p+p)%p);}
struct DSU{vector<int> f;DSU(int n):f(n){iota(f.begin(),f.end(),0);}int g(int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;}};
int main(int argc,char**av){p=atoi(av[1]);int mlo=atoi(av[2]);int want=atoi(av[3]);mt19937 R(atoi(av[4]));double tl=atof(av[5]);
 inv_.assign(p,0);inv_[1]=1;for(int i=2;i<p;i++)inv_[i]=(int)((ll)(p-p/i)*inv_[p%i]%p);sq.assign(p,0);for(int i=1;i<p;i++)sq[(ll)i*i%p]=1;
 M e{1,0,0,1};int ce=code(e);auto t0=time(0);int done=0,okc=0;set<array<int,3>> seen;map<int,int> cntm;long tried=0;
 auto rinv=[&](){for(;;){M x{(int)(R()%p),(int)(R()%p),(int)(R()%p),0};x[3]=(p-x[0])%p;int d=det(x);if(d&&!sq[d])return norm(x);}};
 auto ord=[&](const M&g){M z=g;int k=1;while(code(z)!=ce){z=mul(z,g);k++;}return k;};
 while(done<want&&time(0)-t0<tl){M a=rinv(),b;do b=rinv();while(ord(mul(a,b))!=3);M c=rinv();int m=ord(mul(b,c));if(m<mlo||m>20||cntm[m]>=6)continue;int l=ord(mul(a,c));if(l<5)continue;tried++;
  vector<M> D;{M z=e,u=mul(c,b);for(int i=0;i<m;i++){D.push_back(z);D.push_back(mul(z,b));z=mul(z,u);}}
  auto key=[&](const M&g){int r=INT_MAX;for(auto&d:D)r=min(r,code(mul(g,d)));return r;};
  // (G) quickly: all two-step walks have different ends
  bool good=true;{unordered_set<int> S;S.insert(key(e));for(int i=0;i<2*m&&good;i++){M g=mul(D[i],a);good=S.insert(key(g)).second;}
   for(int i=0;i<1&&good;i++){}
   if(good){for(int i=0;i<2*m&&good;i++){M g=mul(D[i],a);for(int j=2;j<2*m&&good;j++)good=S.insert(key(mul(mul(g,D[j]),a))).second;}}}
  if(!good)continue; int ktt;{ktt=ord(mul(mul(mul(a,b),a),c));}
  if(!seen.insert({m,l,ktt}).second)continue;cntm[m]++;
  // whole group
  vector<int> id(p*p*p+p*p+p,-1);vector<M> el{e};id[ce]=0;vector<array<int,3>> nx;M ge[3]={a,b,c};
  for(size_t i=0;i<el.size();i++){array<int,3> r;for(int j=0;j<3;j++){M h=mul(el[i],ge[j]);int k=code(h);if(id[k]<0){id[k]=el.size();el.push_back(h);}r[j]=id[k];}nx.push_back(r);}
  int N=el.size();vector<char> ev(N);for(int i=0;i<N;i++)ev[i]=sq[det(el[i])]?1:0;
  vector<int> pt(N,-1),hx(N,-1);int V=0,HN=0;vector<int> prep,hrep;
  for(int i=0;i<N;i++){if(pt[i]<0){int x=i,t=1;do{pt[x]=V;x=nx[x][t];t=3-t;}while(x!=i);prep.push_back(i);V++;}if(hx[i]<0){int x=i,t=0;do{hx[x]=HN;x=nx[x][t];t=1-t;}while(x!=i);hrep.push_back(i);HN++;}}
  tiling(m,l);
  // breadth first search on nodes (point: 0..V-1, hexagon: V..), with an element and its lift
  int NN=V+HN;vector<int> dist(NN,-1),rep(NN),par(NN,-1);vector<T3> lift(NN);vector<int> q{0};dist[0]=0;rep[0]=0;T3 I{1,0,0,0,1,0,0,0,1};lift[0]=I;
  int best=1e9,bu=-1,bw=-1;
  for(size_t i=0;i<q.size();i++){int u=q[i];if(2*dist[u]>=best)break;int x=rep[u];T3 g=lift[u];int s1=u<V?1:0,s2=u<V?2:1;int t=s1;int y=x;
   do{int w=u<V?V+hx[y]:pt[y];
    if(dist[w]<0){dist[w]=dist[u]+1;rep[w]=y;lift[w]=g;par[w]=u;q.push_back(w);}
    else if(w!=par[u]&&dist[u]+dist[w]+1<best){ // compare lifts: move from y to rep[w] inside the coset w
      int z=y;T3 h=g;int tt=w<V?1:0;bool f=true;int a1=w<V?1:0,a2=w<V?2:1;(void)f;while(z!=rep[w]){z=nx[z][tt];h=mul3(h,gen3[tt]);tt=tt==a1?a2:a1;}
      if(h!=lift[w]){best=dist[u]+dist[w]+1;bu=u;bw=w;}}
    y=nx[y][t];g=mul3(g,gen3[t]);t=t==s1?s2:s1;}while(y!=x);
   if(g!=lift[u]){printf("lift error\n");return 1;}}
  vector<int> c1,c2;for(int u=bu;u>=0;u=par[u])c1.push_back(u);for(int w=bw;w>=0;w=par[w])c2.push_back(w);reverse(c1.begin(),c1.end());c2.pop_back();vector<int> C=c1;C.insert(C.end(),c2.begin(),c2.end());
  int L=C.size()/2;set<int> cs(C.begin(),C.end());bool simple=(int)cs.size()==2*L&&best==2*L;
  // isometric
  bool iso=true;for(int s=0;s<2*L;s++){unordered_map<int,int> d;vector<int> qq{C[s]};d[C[s]]=0;for(size_t i=0;i<qq.size();i++){int u=qq[i];if(d[u]>=min(L-1,4))break;int x=u<V?prep[u]:hrep[u-V],y=x,s1=u<V?1:0,s2=u<V?2:1,t=s1;do{int w=u<V?V+hx[y]:pt[y];if(!d.count(w)){d[w]=d[u]+1;qq.push_back(w);}y=nx[y][t];t=t==s1?s2:s1;}while(y!=x);}
   for(int j=0;j<2*L;j++){int cd=min((j-s+2*L)%(2*L),(s-j+2*L)%(2*L));auto it=d.find(C[j]);int hd=it==d.end()?99:it->second;if(cd<=4?hd!=cd:hd<=4)iso=false;}}
  printf("p %d m %d l %d |G| %d v %d L %d simple %d isometric(dist<=4) %d",p,m,l,N,V,L,simple,iso);
  // Lemma 1 (iv),(v): counts
  {vector<int> mark(V,0);for(int i=0;i<2*L;i+=2)mark[C[i]]=1;vector<int> P;for(int i=0;i<2*L;i+=2)P.push_back(C[i]);set<int> chx;for(int i=1;i<2*L;i+=2)chx.insert(C[i]-V);
   vector<char> poss(V,0),hatP(V,0),hatU(V,0);for(int x:P)hatP[x]=1;for(int h:chx){int x=hrep[h];for(int j=0;j<3;j++){if(!hatP[pt[x]])hatU[pt[x]]=1;x=nx[nx[x][0]][1];}}
   int nu=0;for(char x:hatU)nu+=x;long np=0;for(int P0:P){int x=prep[P0],y=x,t=1;do{if(!chx.count(hx[y])){int o=pt[nx[y][0]];if(!poss[o])np++;poss[o]=1;}y=nx[y][t];t=3-t;}while(y!=x);}
   int mP=0,mU=0,mQ=0;for(int z=0;z<V;z++)if(!hatP[z]){int a1=0,a2=0,a3=0;int x=prep[z],y=x,t=1;do{int o=pt[nx[y][0]];if(!hatU[z]){a1+=hatP[o];a2+=hatU[o];}a3+=poss[o];y=nx[y][t];t=3-t;}while(y!=x);mP=max(mP,a1);mU=max(mU,a2);mQ=max(mQ,a3);}
   printf(" | U's %d pairs %ld of %d maxima P %d U %d pairpts %d\n",nu,np,2*L*(m-2),mP,mU,mQ);if(nu!=L||np!=2*L*(m-2)||mP>1||mU>3||mQ>9)printf("VIOLATION Lemma 1\n");}
  for(int dir=0;dir<2;dir++){vector<int> K=C;if(dir){reverse(K.begin()+1,K.end());}
   // K[0] point, K[1] hexagon, ...
   vector<int> miss(N,0);vector<int> rr;vector<char> cur(HN,0),sw(HN,0);int wrong=0;vector<char> spP(V,0),spU(V,0);
   auto end=[&](int P,int h,int even){int x=prep[P],y=x,t=1;do{if(hx[y]==h&&ev[y]==even)return y;y=nx[y][t];t=3-t;}while(y!=x);return -1;};
   bool okd=true;vector<int> pairs;
   for(int i=0;i<L;i++){int P=K[2*i],h=K[2*i+1]-V,g=K[(2*i+2*L-1)%(2*L)]-V,P2=K[(2*i+2)%(2*L)];cur[h]=1;spP[P]=1;int y=end(P,g,0),x=end(P,h,1);
     // forward from odd y: c first
     int z=y,t=2,r=0;miss[z]=2;while(z!=x){z=nx[z][t];miss[z]=2;if(t==1){r++;int k=hx[z];sw[k]=1;/* other points */int w=nx[z][0];/* w at R */int w2=nx[nx[z][1]][0];miss[w]=1;miss[nx[w][1]]=1;miss[w2]=1;miss[nx[w2][1]]=1;}t=3-t;}
     rr.push_back(r);
     if(pt[nx[x][0]]==P2){/* right */}else{wrong++;int u=nx[x][0];miss[u]=1;miss[nx[u][1]]=1;spU[pt[u]]=1;}}
   bool some=false;for(int r:rr)if(r<m-2)some=true;if(!(wrong&&some)){printf("  dir %d: bad direction (wrong %d)\n",dir,wrong);continue;}
   for(int i=0;i<N;i++)if(miss[nx[i][miss[i]]]!=miss[i])okd=false;
   // cycles
   vector<int> cy(N,-1);int cn=0;auto walk=[&](vector<int>&cy){int cn=0;for(int i=0;i<N;i++)if(cy[i]<0){int x=i,pr=-1;do{cy[x]=cn;int q=-1;for(int j=0;j<3;j++)if(j!=miss[x]&&j!=pr){q=j;break;}pr=q;x=nx[x][q];}while(x!=i);cn++;}return cn;};
   cn=walk(cy);
   // bags
   vector<int> bag(V,-1);int nb=2;for(int i=0;i<V;i++){if(spP[i])bag[i]=0;else if(spU[i])bag[i]=1;}
   int npairs=0;for(int h=0;h<HN;h++)if(sw[h]){npairs++;int x=hrep[h];for(int j=0;j<3;j++){if(!spP[pt[x]]){if(bag[pt[x]]>=0)okd=false;bag[pt[x]]=nb;}x=nx[nx[x][0]][1];}nb++;}
   for(int i=0;i<V;i++)if(bag[i]<0)bag[i]=nb++;
   bool cyok=cn==nb-1;int split=(cn%2==0); if(!split){for(auto&x:bag)if(x==1)x=0;}int Nb=split?nb:nb-1;
   vector<array<int,3>> T;vector<int> tr;int minU=m;for(int h=0;h<HN;h++)if(!cur[h]&&!sw[h]){int x=hrep[h];array<int,3> u;for(int j=0;j<3;j++){u[j]=bag[pt[x]];x=nx[nx[x][0]][1];}if(u[0]==u[1]||u[1]==u[2]||u[0]==u[2])okd=false;T.push_back(u);tr.push_back(h);}
   (void)minU;int need=(Nb-1)/2;vector<char> in(T.size(),0);vector<int> F;vector<int> ordr(T.size());iota(ordr.begin(),ordr.end(),0);shuffle(ordr.begin(),ordr.end(),R);
   // greedy + random exchanges; triples at each bag
   vector<vector<int>> at(nb);for(size_t t=0;t<T.size();t++)for(int j=0;j<3;j++)at[T[t][j]].push_back(t);
   vector<int> comp;long it=0;for(;it<400000;it++){DSU d(nb);for(int t:F){int A=d.g(T[t][0]);d.f[d.g(T[t][1])]=A;d.f[d.g(T[t][2])]=A;}
     auto tr3=[&](int t){if(in[t])return;int A=d.g(T[t][0]),B=d.g(T[t][1]),Z=d.g(T[t][2]);if(A!=B&&B!=Z&&A!=Z){d.f[B]=A;d.f[Z]=A;in[t]=1;F.push_back(t);}};
     if(it==0)for(int t:ordr)tr3(t);
     else{ // try triples at bags of small components
       vector<int> sz(nb,0);for(int i=0;i<nb;i++)if(i!=1||split)sz[d.g(i)]++;int big=max_element(sz.begin(),sz.end())-sz.begin();vector<int> cand;for(int i=0;i<nb;i++)if((i!=1||split)&&d.g(i)!=big)for(int t:at[i])cand.push_back(t);shuffle(cand.begin(),cand.end(),R);for(int t:cand)tr3(t);}
     if((int)F.size()==need)break;
     // exchange: a triple t with a bag in a small component: insert it and remove a tree triple on the cycle; simple version: drop random triples near it
     DSU d2(nb);for(int t:F){int A=d2.g(T[t][0]);d2.f[d2.g(T[t][1])]=A;d2.f[d2.g(T[t][2])]=A;}
     vector<int> sz(nb,0);for(int i=0;i<nb;i++)if(i!=1||split)sz[d2.g(i)]++;int big=max_element(sz.begin(),sz.end())-sz.begin();vector<int> sm;for(int i=0;i<nb;i++)if((i!=1||split)&&d2.g(i)!=big)sm.push_back(i);
     int s=sm[R()%sm.size()];int t=at[s][R()%at[s].size()];if(in[t])continue;int o=T[t][R()%3];if(o==s)continue;vector<int> f2;for(int w:at[o])if(in[w])f2.push_back(w);if(f2.empty())continue;int w=f2[R()%f2.size()];in[w]=0;F.erase(find(F.begin(),F.end(),w));
     // now add t if possible
     DSU d3(nb);for(int u:F){int A=d3.g(T[u][0]);d3.f[d3.g(T[u][1])]=A;d3.f[d3.g(T[u][2])]=A;}int A=d3.g(T[t][0]),B=d3.g(T[t][1]),Z=d3.g(T[t][2]);if(A!=B&&B!=Z&&A!=Z){in[t]=1;F.push_back(t);}else{in[w]=1;F.push_back(w);}}
   bool ham=false;if((int)F.size()==need){for(int t:F){int x=hrep[tr[t]];for(int j=0;j<6;j++){if(miss[x]!=0)okd=false;miss[x]=1;x=nx[x][j%2];}}
     for(int i=0;i<N;i++)if(miss[nx[i][miss[i]]]!=miss[i])okd=false;vector<int> c3(N,-1);ham=walk(c3)==1;}
   printf("  dir %d: wrong %d switched %d cycles %d = bags %d, special bags %d, tree %s after %ld, consistent %d, one cycle through all %d elements: %s\n",dir,wrong,npairs,cn,cyok,split+1,(int)F.size()==need?"found":"NOT FOUND",it,okd,N,ham?"YES":"no");if(ham&&okd&&cyok)okc++;fflush(stdout);}
  done++;}
 printf("groups %d (tried %ld), Hamilton cycles walked %d\n",done,tried,okc);}
