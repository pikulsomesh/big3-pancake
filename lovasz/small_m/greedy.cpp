// Test of SMALL_M.md, sections 3 and 6 (variant of sparse/sparse.cpp; needs attach.txt made by mktab.py):
// neighbour bounds, and greedy sets B of bags: cr(B) >= f(|B|), x(B) <= X(|B|).
// Test of SPARSE.md: the curve C, the 2-factor, the counts, and complete Hamilton cycles.
// Groups: PGL(2,p) (kind 0; a,b,c outside PSL) or PSL(2,p) x C2 (kind 1; a,b,c in PSL, second part -1), so X is bipartite.
// Usage: sparse kind p m seed tries maxFound [vmax: largest v for which a spanning tree is searched, default 8000]      build: g++ -O2 -std=c++17 -o sparse sparse.cpp
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128; typedef array<int,4> M;
int p; mt19937_64 rng; vector<int> iv;
int md(long long x){x%=p;return x<0?x+p:x;}
M norm(M x){int k=0;while(!x[k])k++;int t=iv[x[k]];for(int&y:x)y=md(1LL*y*t);return x;}
M mul(const M&x,const M&y){return norm({md(1LL*x[0]*y[0]+1LL*x[1]*y[2]),md(1LL*x[0]*y[1]+1LL*x[1]*y[3]),md(1LL*x[2]*y[0]+1LL*x[3]*y[2]),md(1LL*x[2]*y[1]+1LL*x[3]*y[3])});}
u64 key(const M&x){return ((u64)x[0]*p+x[1])*(u64)p*p+(u64)x[2]*p+x[3];}
bool sq(int x){long long r=1,b=x;for(int e=(p-1)/2;e;e/=2,b=b*b%p)if(e&1)r=r*b%p;return r==1;}
M I2={1,0,0,1};
int ord(M x){M y=x;int k=1;while(y!=I2&&k<100000){y=mul(y,x);k++;}return k;}
M inv(int kind){for(;;){int a=rng()%p,b=rng()%p,c=rng()%p;int d=md(-1LL*a*a-1LL*b*c);if(!d)continue;if(sq(d)==(kind==1))return norm({a,b,c,p-a==p?0:p-a});}}
// arithmetic mod a large prime for the triangle group
u64 Q;u64 mm(u64 a,u64 b){return (u128)a*b%Q;}u64 pw(u64 a,u64 e){u64 r=1;for(;e;e/=2,a=mm(a,a))if(e&1)r=mm(r,a);return r;}
bool prime(u64 n){u64 s=Q;Q=n;bool ok=true;for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 d=n-1;int k=0;while(d%2==0)d/=2,k++;u64 x=pw(a,d);if(x==1||x==n-1)continue;bool c=true;for(int i=1;i<k&&c;i++){x=mm(x,x);if(x==n-1)c=false;}if(c){ok=false;break;}}Q=s;return ok;}
typedef array<u64,9> T3;typedef array<u64,3> V3;
T3 mt(const T3&x,const T3&y){T3 z;for(int i=0;i<3;i++)for(int j=0;j<3;j++){u128 s=0;for(int k=0;k<3;k++)s+=mm(x[3*i+k],y[3*k+j]);z[3*i+j]=s%Q;}return z;}
V3 mv(const T3&x,const V3&y){V3 z;for(int i=0;i<3;i++){u128 s=0;for(int k=0;k<3;k++)s+=mm(x[3*i+k],y[k]);z[i]=s%Q;}return z;}
struct Tri{T3 r[3];V3 pD,pH;};
Tri tri(int m,int l){u64 n=1;n=2ULL*m/__gcd(2*m,2*l)*2*l;u64 k=(1ULL<<60)/n;while(!prime(k*n+1))k++;Q=k*n+1;
 auto tc=[&](int o){for(u64 g=2;;g++){u64 z=pw(g,(Q-1)/(2*o));bool ok=pw(z,o)==Q-1;for(int d=2;d<=2*o&&ok;d++)if(2*o%d==0&&pw(z,2*o/d)==1)ok=false;if(ok)return (z+pw(z,Q-2))%Q;}};
 u64 A[3][3];for(auto&x:A)for(u64&y:x)y=2;A[0][1]=A[1][0]=Q-1;u64 t=tc(l);A[0][2]=A[2][0]=(Q-t)%Q;t=tc(m);A[1][2]=A[2][1]=(Q-t)%Q; // a,b,c = 0,1,2
 Tri R;for(int i=0;i<3;i++){for(int x=0;x<3;x++)for(int y=0;y<3;y++)R.r[i][3*x+y]=((x==y)+(x==i?Q-A[i][y]:0))%Q;}
 // vector fixed by i,j: orthogonal to rows i,j of A
 auto fx=[&](int i,int j){V3 v;for(int k=0;k<3;k++){int x=(k+1)%3,y=(k+2)%3;v[k]=(mm(A[i][x],A[j][y])+Q-mm(A[i][y],A[j][x]))%Q;}return v;};
 R.pD=fx(1,2);R.pH=fx(0,1);return R;}
#define CHECK(x,s) do{if(!(x)){printf("VIOLATION %s\n",s);bad++;}}while(0)
int bad=0; map<int,array<int,6>> AT; vector<int> EX; long greedy=0; double minratio=1e9; int seenK[6]={0,0,0,0,0,0};
int main(int ac,char**av){{ifstream f("attach.txt");int L,q;while(f>>L&&L>0){auto&x=AT[L];for(int i=0;i<6;i++)f>>x[i];}while(f>>q)EX.push_back(q);}
int kind=atoi(av[1]);p=atoi(av[2]);int m=atoi(av[3]);rng.seed(atoi(av[4]));int tries=atoi(av[5]),maxF=atoi(av[6]),vmax=ac>7?atoi(av[7]):8000;
 iv.assign(p,0);iv[1]=1;for(int i=2;i<p;i++)iv[i]=md(-1LL*(p/i)*iv[p%i]);
 map<string,int> st;int found=0;int mxC=0,mxU=0,mxC0=0,mxM=0;
 for(int tr=0;tr<tries&&found<maxF;tr++){
  M a=inv(kind),b,c;int g=0;do b=inv(kind);while(++g<200000&&(a==b||ord(mul(a,b))!=3));g=0;do c=inv(kind);while(++g<200000&&(c==a||c==b||ord(mul(b,c))!=m));if(g>=200000){st["no c"]++;continue;}
  int l=ord(mul(a,c));if(l<5){st["l<5"]++;continue;}
  // quick test by powers for relations: enumerate G
  vector<M> E;unordered_map<u64,int> ix;vector<int> gA,gB,gC;vector<char> par;
  auto K=[&](const M&x,int e){return key(x)*2+(kind?e:0);};
  E.push_back(I2);par.push_back(0);ix[K(I2,0)]=0;
  // quick chain test at the base: ends of 2-step walks from D (points as cosets need G), done after enumeration
  for(size_t i=0;i<E.size();i++){for(int s=0;s<3;s++){M y=mul(E[i],s==0?a:s==1?b:c);int e=par[i]^1;auto it=ix.find(K(y,e));int j;if(it==ix.end()){j=E.size();ix[K(y,e)]=j;E.push_back(y);par.push_back(e);}else j=it->second;(s==0?gA:s==1?gB:gC).push_back(j);}}
  int n=E.size();long long full=(long long)p*(p*(long long)p-1);if(n!=full){st["not whole"]++;continue;}
  bool bip=true;for(int i=0;i<n;i++)if(par[gA[i]]==par[i]||par[gB[i]]==par[i]||par[gC[i]]==par[i])bip=false;if(!bip){st["not bip"]++;continue;}
  vector<int> pt(n,-1),hx(n,-1);int v=0,nh=0;
  for(int i=0;i<n;i++)if(pt[i]<0){int x=i;do{pt[x]=v;x=gB[x];pt[x]=v;x=gC[x];}while(x!=i);v++;}
  for(int i=0;i<n;i++)if(hx[i]<0){int x=i;do{hx[x]=nh;x=gA[x];hx[x]=nh;x=gB[x];}while(x!=i);nh++;}
  if(v%2){st["v odd"]++;continue;}
  vector<vector<int>> hp(nh),ph(v);{vector<char> s(n,0);for(int i=0;i<n;i++)if(!par[i]){hp[hx[i]].push_back(pt[i]);ph[pt[i]].push_back(hx[i]);}}
  auto edge=[&](int x,int h){for(int q:hp[h])if(q==x)return true;return false;};
  // girth of H at a base point (transitive): no closed chain with <=4 hexagons
  {vector<int> d(v+nh,-1),pa(v+nh,-1);deque<int> q{0};d[0]=0;bool sh=false;while(!q.empty()&&!sh){int x=q.front();q.pop_front();if(d[x]>=4)continue;auto&N=x<v?ph[x]:hp[x-v];for(int y0:N){int y=x<v?y0+v:y0;if(y==pa[x])continue;if(d[y]>=0){sh=true;break;}d[y]=d[x]+1;pa[y]=x;q.push_back(y);}}
   if(sh){st["short chain"]++;continue;}}
  found++;st["groups"]++;
  // BFS with lifts
  Tri R=tri(m,l);vector<int> d(v+nh,-1),pa(v+nh,-1),rep(v+nh,-1);vector<T3> L(v+nh);T3 id={1,0,0,0,1,0,0,0,1};
  deque<int> q{pt[0]};d[pt[0]]=0;rep[pt[0]]=0;L[pt[0]]=id;int best=1e9,bx=-1,by=-1;
  while(!q.empty()){int x=q.front();q.pop_front();if(2*d[x]+1>=best)break;bool isP=x<v;int s1=1,s2=isP?2:0;int e=rep[x];T3 t=L[x];int e0=e;
   do{int y=isP?v+hx[e]:pt[e];if(y!=pa[x]){if(d[y]<0){d[y]=d[x]+1;pa[y]=x;rep[y]=e;L[y]=t;q.push_back(y);}
      else if(d[x]+d[y]+1<best){V3 z=isP?R.pH:R.pD;if(mv(t,z)!=mv(L[y],z)){best=d[x]+d[y]+1;bx=x;by=y;}}}
     // next: b then other
     e=gB[e];t=mt(t,R.r[s1]);e=(s2==2?gC:gA)[e];t=mt(t,R.r[s2]);}while(e!=e0);
   if(mv(t,isP?R.pD:R.pH)!=mv(L[x],isP?R.pD:R.pH))CHECK(false,"lift");}
  vector<int> cyc;{vector<int> A,B;for(int x=bx;x>=0;x=pa[x])A.push_back(x);for(int y=by;y>=0;y=pa[y])B.push_back(y);reverse(A.begin(),A.end());B.pop_back();cyc=A;cyc.insert(cyc.end(),B.begin(),B.end());}
  int L2=cyc.size();CHECK(L2==best&&L2%2==0,"length");{set<int> s(cyc.begin(),cyc.end());CHECK((int)s.size()==L2,"simple");}
  int LL=L2/2;vector<int> P(LL),h(LL);for(int i=0;i<LL;i++){P[i]=cyc[2*i];h[i]=cyc[2*i+1]-v;}
  CHECK(LL>=5,"L>=5");st["L="+to_string(LL)]++;
  // isometric
  for(int i=0;i<L2;i++){vector<int> D(v+nh,-1);deque<int> w{cyc[i]};D[cyc[i]]=0;while(!w.empty()){int x=w.front();w.pop_front();if(D[x]>=LL)break;auto&N=x<v?ph[x]:hp[x-v];for(int y0:N){int y=x<v?y0+v:y0;if(D[y]<0){D[y]=D[x]+1;w.push_back(y);}}}for(int j=0;j<L2;j++){int z=abs(i-j);z=min(z,L2-z);CHECK(D[cyc[j]]==z,"isometric");}}
  vector<int> U(LL);for(int i=0;i<LL;i++)for(int x:hp[h[i]])if(x!=P[i]&&x!=P[(i+1)%LL])U[i]=x;
  {set<int> s(P.begin(),P.end());s.insert(U.begin(),U.end());CHECK((int)s.size()==2*LL,"U distinct");}
  // spread walks: different walks of r steps with turns >= 2 end at different points
  {int r=(LL-1)/2;vector<int> seen(v,0);long cnt=0;bool dup=false;function<void(int,int)> go=[&](int g,int k){// g = element at the current point on the b-edge of the hexagon used to arrive; k steps left
     if(!k){cnt++;if(seen[pt[g]]++)dup=true;return;}
     int e=g;for(int j=0;j<m;j++){if(k==r||(j>=2&&j<=m-2)){int x=gA[e];go(x,k-1);x=gA[gB[e]];go(x,k-1);}e=gC[gB[e]];}};
   go(0,r);CHECK(!dup,"spread walks");long ex=2*m;for(int i=1;i<r;i++)ex*=2*m-6;CHECK(cnt==ex,"number of walks");st["walk tests r="+to_string(r)]++;}
  // orientation data
  auto data=[&](const vector<int>&P,const vector<int>&h,vector<int>&right,vector<int>&r,vector<int>&ex,vector<int>&en){right.assign(LL,0);r=ex=en=right;
   for(int i=0;i<LL;i++){int Pn=P[(i+1)%LL];for(int x=0;x<n;x++)if(hx[x]==h[i]){if(!par[x]&&pt[x]==P[i]){ex[i]=x;right[i]=pt[gA[x]]==Pn;}if(par[x]&&pt[x]==Pn)en[(i+1)%LL]=x;}}
   for(int i=0;i<LL;i++){int y=en[i],k=0;y=gC[y];while(y!=ex[i]){y=gC[gB[y]];k++;}r[i]=k;}};
  vector<int> P2(LL),h2(LL);for(int i=0;i<LL;i++){P2[i]=P[(LL-i)%LL];h2[i]=h[(2*LL-i-1)%LL];}
  vector<int> r1,q1,x1,n1,r2,q2,x2,n2;data(P,h,r1,q1,x1,n1);data(P2,h2,r2,q2,x2,n2);
  int nok=0;for(int i=0;i<LL;i++){CHECK(r1[i]+r2[(2*LL-i-1)%LL]==1,"right/wrong");CHECK(q1[i]+q2[(LL-i)%LL]==m-2,"r reverse");CHECK(q1[i]>=0&&q1[i]<=m-2,"r range");}
  auto good=[&](vector<int>&r,vector<int>&q){bool w=false,f=false;for(int x:r)if(!x)w=true;for(int x:q)if(x<m-2)f=true;return w&&f;};
  for(int sense=0;sense<2;sense++){if(!good(sense?r2:r1,sense?q2:q1))continue;nok++;
   auto&PP=sense?P2:P;auto&hh=sense?h2:h;auto&rt=sense?r2:r1;auto&en=sense?n2:n1;auto&ex=sense?x2:x1;auto&rr=sense?q2:q1;
   vector<char> eA(n,0),eB(n,1),eC(n,1);vector<char> used(nh,0);vector<int> bag(v,-1);
   for(int i=0;i<LL;i++){used[hh[i]]=1;bag[PP[i]]=0;int x=ex[i];
     if(rt[i]){eA[x]=eA[gA[x]]=1;}
     else{int u=0;for(int z:hp[hh[i]])if(z!=PP[i]&&z!=PP[(i+1)%LL])u=z;bag[u]=1;
       eA[x]=eA[gA[x]]=1;CHECK(pt[gA[x]]==u,"wrong goes to U");int w=gB[gA[x]];CHECK(pt[w]==u,"U");eB[w]=eB[gA[x]]=0;eA[w]=eA[gA[w]]=1;CHECK(gA[w]==en[(i+1)%LL],"arrive");}}
   int nb=2,np=0;set<int> Mset;
   for(int i=0;i<LL;i++){int y=en[i];for(;;){eC[y]=0;y=gC[y];eC[y]=0;if(y==ex[i])break;int hh1=hx[y];CHECK(!used[hh1],"hexagon used twice");used[hh1]=2;int z=y;for(int k=0;k<3;k++){eA[z]=eA[gA[z]]=1;z=gA[z];if(k<2){CHECK(pt[z]!=PP[i],"pair");CHECK(bag[pt[z]]<0,"pair disjoint");bag[pt[z]]=nb;Mset.insert(pt[z]);eB[z]=0;z=gB[z];eB[z]=0;}}nb++;np++;y=gB[y];}}
   for(int x=0;x<v;x++)if(bag[x]<0)bag[x]=nb++;
   // walk cycles
   auto nxt=[&](int x,int from){int c3[3]={gA[x],gB[x],gC[x]};char e3[3]={eA[x],eB[x],eC[x]};for(int k=0;k<3;k++)if(e3[k]&&k!=from)return k;return -1;};
   auto cycles=[&](vector<int>&cy){cy.assign(n,-1);int k=0;for(int i=0;i<n;i++){int dg=eA[i]+eB[i]+eC[i];if(dg!=2)return -1;}for(int i=0;i<n;i++)if(cy[i]<0){int x=i,f=-1;do{cy[x]=k;f=nxt(x,f);x=f==0?gA[x]:f==1?gB[x]:gC[x];}while(x!=i);k++;}return k;};
   vector<char> isPt(v,0);for(int x:P)isPt[x]=1;int cbad=0;vector<int> cy;int k=cycles(cy);auto cb=[&](int b){return b<2?0:b-1;};
   CHECK(k==nb-1,"number of cycles");map<int,int> mp;vector<int> eb(n);for(int i=0;i<n;i++)eb[i]=cb(bag[pt[i]]);
   // elements of a curve point on an inner b-edge belong to the cycle of the pair of that hexagon
   for(int i=0;i<n;i++)if(isPt[pt[i]]&&used[hx[i]]==2)for(int q:hp[hx[i]])if(!isPt[q])eb[i]=cb(bag[q]);
   for(int i=0;i<n;i++){auto it=mp.emplace(cy[i],eb[i]).first;if(it->second!=eb[i])cbad++;}CHECK(cbad==0,"cycle=bag");
   // directions: every kept b-edge of a point of C0: forward (even->odd) at the U's, backward at the P's
   {int i0=-1;for(int i=0;i<n&&i0<0;i++)if(isPt[pt[i]]&&eb[i]==0)i0=i;int x=i0,f=-1;int sg[2][2]={{0,0},{0,0}};do{f=nxt(x,f);if(f==1&&!used[hx[x]])sg[isPt[pt[x]]?0:1][par[x]]++;x=f==0?gA[x]:f==1?gB[x]:gC[x];}while(x!=i0);
     CHECK(!(sg[0][0]&&sg[0][1])&&!(sg[1][0]&&sg[1][1]),"one direction each");CHECK(!(sg[0][0]&&sg[1][0])&&!(sg[0][1]&&sg[1][1]),"P and U opposite");CHECK(sg[0][0]+sg[0][1]>0,"free hexagon at P");CHECK(sg[1][0]+sg[1][1]>0,"free hexagon at U");}
   // counts
   vector<int> isP(v,0),isU(v,0);for(int x:P)isP[x]=1;for(int x:U)isU[x]=1;
   vector<vector<int>> F;
   for(int z=0;z<v;z++){int cp=0,cu=0,cf=0,cm=0,nf=0;for(int y:ph[z]){if(used[y])nf++;for(int w:hp[y])if(w!=z){if(isP[w])cp++;if(isU[w])cu++;if(!used[y]&&bag[w]<2)cf++;if(Mset.count(w))cm++;}}
     if(!isP[z]&&!isU[z]){mxC=max(mxC,cp);mxU=max(mxU,cu);CHECK(cp<=2,"2 on C");CHECK(cu<=3,"3 on U");}
     if(bag[z]>=2){mxC0=max(mxC0,cf);mxM=max(mxM,cm);CHECK(cf<=4,"4 on C0 free");CHECK(cm<=9,"9 in M");CHECK(cp+cu<=4,"4 in C0");CHECK(nf<=1,"one non-free");}
     if(isU[z]&&bag[z]>=2)CHECK(nf==1,"right U nonfree");}
   for(int y=0;y<nh;y++)if(!used[y]){auto&t=hp[y];int s=0;for(int x:t)s+=bag[x]<2;CHECK(s<=1,"free<=1 in C0");set<int> bs;for(int x:t)bs.insert(bag[x]);CHECK(bs.size()==3,"free three bags");bool hP=false;int mc=0;for(int x:t){if(bag[x]==0)hP=true;mc+=Mset.count(x);}if(hP)CHECK(mc==0,"free at P no M");F.push_back({bag[t[0]],bag[t[1]],bag[t[2]],y});}
   {map<pair<int,int>,int> pr;bool dup=false;for(auto&f:F)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(f[i]<f[j]&&f[i]>=2)if(pr[{f[i],f[j]}]++)dup=true;CHECK(!dup,"one collinear pair for two bags");}
   {auto T=AT[min(LL,14)];vector<vector<int>> at(v);vector<array<int,3>> H3;for(int y=0;y<nh;y++)if(!used[y]){H3.push_back({hp[y][0],hp[y][1],hp[y][2]});for(int x:hp[y])at[x].push_back(H3.size()-1);}
    for(int z=0;z<v;z++)if(bag[z]>=2){int c0=0,mm=0;for(int h:at[z])for(int w:H3[h])if(w!=z){if(bag[w]<2)c0++;else if(Mset.count(w))mm++;}
      if(Mset.count(z)){CHECK(c0<=T[3]&&mm<=T[4]&&c0+mm<=T[5],"R bounds");seenK[3]=max(seenK[3],c0);seenK[4]=max(seenK[4],mm);seenK[5]=max(seenK[5],c0+mm);}
      else{CHECK(c0<=T[0]&&mm<=T[1]&&c0+mm<=T[2],"single bounds");seenK[0]=max(seenK[0],c0);seenK[1]=max(seenK[1],mm);seenK[2]=max(seenK[2],c0+mm);}}
    vector<vector<int>> bp(nb);for(int x=0;x<v;x++)if(bag[x]>=2)bp[bag[x]].push_back(x);
    double mu=min(min(m-T[0]/4.0,m-1-T[3]/4.0),m-1.0);
    for(int g=0;g<60;g++){vector<char> in(v,0);int n0=0;int w=2+rng()%(nb-2);set<int> cand;auto add=[&](int w){for(int x:bp[w]){in[x]=1;n0++;for(int h:at[x])for(int y:H3[h])if(bag[y]>=2)cand.insert(bag[y]);}cand.erase(w);for(auto it=cand.begin();it!=cand.end();)if(in[bp[*it][0]])it=cand.erase(it);else ++it;};
      if(g%2){int u=P[rng()%LL];vector<int> c;for(int h:at[U[rng()%LL]])for(int y:H3[h])if(bag[y]>=2)c.push_back(bag[y]);if(c.size())w=c[rng()%c.size()];}
      add(w);auto crx=[&](long&x){set<int> hs;for(int y=0;y<v;y++)if(in[y])for(int h:at[y])hs.insert(h);long cr=0;x=0;for(int h:hs){int i=0,o=0;for(int y:H3[h]){if(in[y])i++;else if(bag[y]>=2)o++;}if(o)cr++;x+=i-1;}return cr;};
      while(n0<45){long bestc=1e9;int bw=-1;for(int w:cand){long d=0;for(int x:bp[w])for(int h:at[x]){int i=0,o=0;for(int y:H3[h]){if(in[y])i++;else if(bag[y]>=2)o++;}/*new crossing minus old crossing*/int oldc=(i>0&&o>0),newc=(o-1>0);d+=newc-oldc;}d=d*100+rng()%100-(long)bp[w].size()*50*(g%3==0);if(d<bestc){bestc=d;bw=w;}}if(bw<0)break;add(bw);long x;long cr=crx(x);greedy++;CHECK(x<=(n0<=LL-1?max(n0-1,(5*n0-10)/3):EX[n0]),"x(B)");double f=mu*n0-1.5*(n0<=LL-1?min(EX[n0],max(n0-1,(5*n0-10)/3)):EX[n0]);CHECK(cr>=f-1e-9,"cr(B)");minratio=min(minratio,double(cr)/n0);}}}
   continue;
   bool two=(nb-1)%2==0;st[two?"two specials":"one special"]++;int NB=nb;
   if(!two)for(auto&f:F)for(int i=0;i<3;i++)f[i]=cb(f[i]);if(!two)NB=nb-1;
   if(v>vmax){st["tree not tried"]++;continue;}
   // spanning tree of triples by random exchange
   int nt=F.size();vector<char> in(nt,0);vector<vector<int>> inc(NB);for(int i=0;i<nt;i++)for(int j=0;j<3;j++)inc[F[i][j]].push_back(i);
   vector<int> cmp(NB),cp(NB);auto recompute=[&](){fill(cmp.begin(),cmp.end(),-1);int k=0;for(int i=0;i<NB;i++)if(cmp[i]<0){vector<int> s{i};cmp[i]=k;while(!s.empty()){int x=s.back();s.pop_back();for(int e:inc[x])if(in[e])for(int j=0;j<3;j++){int y=F[e][j];if(cmp[y]<0){cmp[y]=k;s.push_back(y);}}}k++;}return k;};
   {vector<int> f(NB);iota(f.begin(),f.end(),0);function<int(int)> fd=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};vector<int> od(nt);iota(od.begin(),od.end(),0);shuffle(od.begin(),od.end(),rng);for(int e:od){int x=fd(F[e][0]),y=fd(F[e][1]),z=fd(F[e][2]);if(x!=y&&y!=z&&x!=z){f[x]=y;f[y]=z;in[e]=1;}}}
   int comps=recompute();long steps=0;auto path=[&](int x,int y){vector<int> pe(NB,-2),pr(NB,-1);deque<int> w{x};pe[x]=-1;while(!w.empty()&&pe[y]==-2){int u=w.front();w.pop_front();for(int e:inc[u])if(in[e])for(int j=0;j<3;j++){int z=F[e][j];if(pe[z]==-2){pe[z]=e;pr[z]=u;w.push_back(z);}}}vector<int> o;while(y!=x){o.push_back(pe[y]);y=pr[y];}return o;};
   auto t0=clock();
   while(comps>1&&double(clock()-t0)/CLOCKS_PER_SEC<20){steps++;// pick a random vertex outside the largest component
     vector<int> cnt(comps,0);for(int x:cmp)cnt[x]++;int big=max_element(cnt.begin(),cnt.end())-cnt.begin();vector<int> cand;for(int i=0;i<NB;i++)if(cmp[i]!=big)cand.push_back(i);int x=cand[rng()%cand.size()];int e=inc[x][rng()%inc[x].size()];if(in[e])continue;
     set<int> s;for(int j=0;j<3;j++)s.insert(cmp[F[e][j]]);
     if(s.size()==3){in[e]=1;}
     else if(s.size()==2){int i0=0,j0=1;if(cmp[F[e][0]]!=cmp[F[e][1]]){j0=2;if(cmp[F[e][0]]!=cmp[F[e][2]])i0=1;}auto w=path(F[e][i0],F[e][j0]);in[w[rng()%w.size()]]=0;in[e]=1;}
     else continue;comps=recompute();}
   if(comps>1){st["tree not found"]++;continue;}st["tree found"]++;
   vector<int> order;int last=-1;if(two){auto w=path(0,1);last=w[rng()%w.size()];}for(int i=0;i<nt;i++)if(in[i]&&i!=last)order.push_back(i);
   auto sw=[&](int e){for(int x=0,y=F[e][3];x<n;x++)if(hx[x]==y){eA[x]=1;eB[x]=0;}};
   {vector<char> s(nh,0);for(int e:order)s[F[e][3]]=1;for(int x=0;x<n;x++)if(s[hx[x]]){eA[x]=1;eB[x]=0;}}
   if(two){k=cycles(cy);CHECK(k==2,"two cycles before the last");sw(last);}
   k=cycles(cy);CHECK(k==1,"Hamilton");if(k==1)st["Hamilton cycle walked"]++;
  }
  CHECK(nok>=1,"orientation");
  if(found<=1)printf("  example p=%d kind=%d m=%d l=%d v=%d L=%d\n",p,kind,m,l,v,LL);
 }
 printf("kind=%d p=%d m=%d:",kind,p,m);for(auto&x:st)printf(" %s:%d",x.first.c_str(),x.second);printf(" | max nbrs on C %d, among U %d, free C0 %d, M %d | greedy sets %ld, least cr/|B| %.2f, seen kC kM kT rC rM rT %d %d %d %d %d %d | violations %d\n",mxC,mxU,mxC0,mxM,greedy,minratio,seenK[0],seenK[1],seenK[2],seenK[3],seenK[4],seenK[5],bad);}
