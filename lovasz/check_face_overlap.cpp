// Random groups G=<a,b,c> <= Q x Dih_n, a,b->s, c->s t (always bipartite), (ab)^3=1.
// Toggle the coset <a,c> (and the exchanged one), split S into the g cycles that are left,
// decide by rank of a random skew matrix if untouched hexagons finish (full rank = certificate).
// usage: face mode param maxorder seconds seed nmax maxcyc dmin ; mode sym k | pgl q
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef long long ll;
mt19937_64 R; const u64 P=2147483647ULL;
u64 pw(u64 b,u64 e){u64 r=1;for(;e;e>>=1,b=b*b%P)if(e&1)r=r*b%P;return r;}
typedef vector<int> V;
struct Grp{int N; vector<int> r[3];};
bool gen(const V g[3],int n,int maxo,Grp&G,int tc){ // element: perm string + (t,eps)
  int k=g[0].size(); unordered_map<string,int> id; vector<string> el;
  auto key=[&](const vector<int>&p,int t,int e){string s(k+3,0);for(int i=0;i<k;i++)s[i]=p[i];s[k]=t&255;s[k+1]=t>>8;s[k+2]=e;return s;};
  V p(k);iota(p.begin(),p.end(),0);el.push_back(key(p,0,0));id[el[0]]=0;for(int j=0;j<3;j++)G.r[j].clear();
  for(size_t i=0;i<el.size();i++){string s=el[i];int t=(unsigned char)s[k]|((unsigned char)s[k+1]<<8),e=s[k+2];
    for(int j=0;j<3;j++){V q(k);for(int x=0;x<k;x++)q[x]=(unsigned char)s[g[j][x]]; // (s*g)(x)=s(g(x))
      int gt=j==2?tc:0; int nt=e?((t-gt)%n+n)%n:(t+gt)%n; string u=key(q,nt,e^1);
      auto it=id.find(u);int w;if(it==id.end()){w=el.size();if(w>=maxo)return false;id[u]=w;el.push_back(u);}else w=it->second;
      G.r[j].push_back(w);}}
  G.N=el.size();return true;}
int rnk(vector<vector<uint32_t>>&A){int n=A.size(),r=0;for(int c=0;c<n;c++){int p=-1;for(int i=r;i<n;i++)if(A[i][c]){p=i;break;}if(p<0)continue;swap(A[p],A[r]);
  u64 iv=pw(A[r][c],P-2);for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=P-(u64)A[i][c]*iv%P;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%P;}r++;}return r;}
struct Res{int m,l,k,g,lp,v,d,lb,vb,db,mp,good,ok,beta;int zmax,J,T,NN,mu,iv;};
int maxcyc=1500;
// toggle several cosets of <A,c>; returns 1 if the untouched hexagons finish (rank certificate)
int multi(const Grp&G,int A,int B,const vector<int>&reps,int&bt,int&lam,int&g){const auto&ra=G.r[A],&rb=G.r[B],&rc=G.r[2];int N=G.N;vector<char> tog(N,0),in;V pt(N,-1);int v=0;
  for(int i=0;i<N;i++)if(pt[i]<0){int x=i;do{pt[x]=v;x=rb[x];pt[x]=v;x=rc[x];}while(x!=i);v++;}in.assign(v,0);
  for(int e:reps){if(tog[e])return -1;int x=e;do{tog[x]=1;in[pt[x]]=1;x=ra[x];tog[x]=1;in[pt[x]]=1;x=rc[x];}while(x!=e);}
  lam=0;for(char q:in)lam+=q;V cy(N,-1);bt=0;for(int i=0;i<N;i++)if(cy[i]<0){int y=i;do{cy[y]=bt;y=rb[y];cy[y]=bt;y=tog[y]?ra[y]:rc[y];}while(y!=i);bt++;}
  g=bt-(v-lam);if(bt%2==0)return -2;vector<vector<uint32_t>> M(bt,vector<uint32_t>(bt,0));vector<char> sn(N,0);
  for(int i=0;i<N;i++)if(!sn[i]){int y=i;int c[3];bool t=false;for(int s=0;s<3;s++){sn[y]=1;t|=tog[y];c[s]=cy[y];y=rb[y];sn[y]=1;t|=tog[y];y=ra[y];}
    if(t||c[0]==c[1]||c[0]==c[2]||c[1]==c[2])continue;u64 r=R()%P;for(int s=0;s<3;s++){int a=c[s],b=c[(s+1)%3];M[a][b]=(M[a][b]+r)%P;M[b][a]=(M[b][a]+P-r)%P;}}
  return rnk(M)==bt-1;}
Res test(const Grp&G,int A,int B,bool dorank){const int C=2;int N=G.N;const auto&ra=G.r[A],&rb=G.r[B],&rc=G.r[C];Res z{};
  V pt(N,-1);int v=0;V rep;for(int i=0;i<N;i++)if(pt[i]<0){int x=i;do{pt[x]=v;x=rb[x];pt[x]=v;x=rc[x];}while(x!=i);rep.push_back(i);v++;}
  z.v=v;z.m=N/(2*v);V E;int x=0;do{E.push_back(x);x=ra[x];E.push_back(x);x=rc[x];}while(x);z.l=E.size()/2;int l=z.l;
  vector<char> inS(v,0),tog(N,0);for(int e:E){tog[e]=1;inS[pt[e]]=1;}for(int i=0;i<v;i++)z.lp+=inS[i];z.k=l/z.lp;
  // N': least i|l with (tau^i b)^2=1
  int lb=l;for(int i=1;i<=l;i++)if(l%i==0){int y=E[(2*i)%(2*l)];y=rb[y];for(int s=0;s<i;s++){y=ra[y];y=rc[y];}y=rb[y];if(y==0){lb=i;break;}}
  z.lb=lb; // orbits of N' on points
  V sg(N,-1);sg[0]=0;{V q{0};for(size_t i=0;i<q.size();i++)for(int j=0;j<3;j++){int w=G.r[j][q[i]];if(sg[w]<0){sg[w]=sg[q[i]]^1;q.push_back(w);}}}
  V orb(v,-1);int vb=0;V ev(v);for(int i=0;i<v;i++)ev[i]=sg[rep[i]]?rb[rep[i]]:rep[i];
  for(int i=0;i<v;i++)if(orb[i]<0){int p=i;while(orb[p]<0){orb[p]=vb;int y=ev[p];for(int s=0;s<lb;s++){y=ra[y];y=rc[y];}p=pt[y];}vb++;}
  z.vb=vb;{set<int> s1,s2;int y=0;do{s1.insert(pt[ra[y]]);s2.insert(orb[pt[ra[y]]]);y=rb[y];s1.insert(pt[ra[y]]);s2.insert(orb[pt[ra[y]]]);y=rc[y];}while(y);z.d=s1.size();z.db=s2.size();}
  // order of bc in G/N' : m/k
  z.mp=z.m/z.k; {vector<char> seen(N,0);for(int i=0;i<N;i++)if(!seen[i]){bool hit=false;int y=i;do{seen[y]=1;hit|=inS[pt[y]];y=ra[y];seen[y]=1;hit|=inS[pt[y]];y=rc[y];}while(y!=i);z.good+=!hit;}}
  {map<int,set<int>> nb;for(int i=0;i<N;i++)if(inS[pt[i]]){nb[pt[ra[i]]].insert(pt[i]);}for(auto&q:nb)if(inS[q.first])z.J=max(z.J,(int)q.second.size());else z.zmax=max(z.zmax,(int)q.second.size());}
  // T=1 iff (abac)^2 commutes with ab ; NN=|N| ; mu ; iv=1 iff D∩E bigger than <K,c>
  {auto W=[&](int x,const vector<int>&w){for(int j:w)x=G.r[j][x];return x;};vector<int> t2{0,1,0,2,0,1,0,2},p{0,1},q=t2;p.insert(p.end(),t2.begin(),t2.end());q.push_back(0);q.push_back(1);z.T=W(0,p)==W(0,q);
   for(int y=0;;){y=rb[y];y=rc[y];(void)0;break;}
   z.mu=2*z.m/z.d;z.NN=0;vector<int> Dv;{int y=0;do{Dv.push_back(y);y=rb[y];Dv.push_back(y);y=rc[y];}while(y);}
   for(int i=0;i<z.m;i++){int y=Dv[2*i];y=ra[y];for(int s=0;s<i;s++){y=rb[y];y=rc[y];}y=ra[y];if(y==0)z.NN++;}
   int cnt=0;for(int e:E)cnt+=pt[e]==0;z.iv=cnt!=2*z.k;}
  // cycles after the toggle
  V cy(N,-1);int bt=0;for(int i=0;i<N;i++)if(cy[i]<0){int y=i,letter=0;do{cy[y]=bt;y=rb[y];cy[y]=bt;y=tog[y]?ra[y]:rc[y];}while(y!=i);bt++;}
  z.beta=bt;z.g=bt-(v-z.lp);z.ok=-1;if(!dorank||bt>maxcyc)return z; if(bt%2==0){z.ok=-2;return z;}
  vector<vector<uint32_t>> M(bt,vector<uint32_t>(bt,0));vector<char> sn(N,0);
  for(int i=0;i<N;i++)if(!sn[i]){int y=i;int c[3];bool t=false;for(int s=0;s<3;s++){sn[y]=1;t|=tog[y];c[s]=cy[y];y=rb[y];sn[y]=1;t|=tog[y];y=ra[y];}
    if(t||c[0]==c[1]||c[0]==c[2]||c[1]==c[2])continue;u64 r=R()%P;
    for(int s=0;s<3;s++){int a=c[s],b=c[(s+1)%3];M[a][b]=(M[a][b]+r)%P;M[b][a]=(M[b][a]+P-r)%P;}}
  z.ok=rnk(M)==bt-1;return z;}
int main(int c,char**v){string mode=v[1];int k=atoi(v[2]),maxo=atoi(v[3]);double secs=atof(v[4]);R.seed(atoi(v[5]));int nmax=atoi(v[6]);maxcyc=atoi(v[7]);int dmin=atoi(v[8]);bool openonly=c>9&&atoi(v[9]);
  auto t0=chrono::steady_clock::now();set<vector<int>> seen;V ord;
  auto mul=[&](const V&a,const V&b){V r(a.size());for(size_t i=0;i<a.size();i++)r[i]=a[b[i]];return r;};
  auto oo=[&](V p){int n=p.size(),r=1;vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int L=0,x=i;while(!s[x]){s[x]=1;x=p[x];L++;}r=r/__gcd(r,L)*L;}return r;};
  auto rinv=[&](){V p;if(mode=="sym"){p.resize(k);iota(p.begin(),p.end(),0);V q=p;shuffle(q.begin(),q.end(),R);int t=1+R()%(k/2);for(int i=0;i<t;i++)swap(p[q[2*i]],p[q[2*i+1]]);return p;}
    int q=k;p.resize(q+1);while(1){int x=R()%q,y=R()%q,w=R()%q;int det=((-(x*x)-y*w)%q+q)%q;if(!det)continue;
      for(int i=0;i<=q;i++){int nu,de;if(i==q){nu=x;de=w;}else{nu=(x*i+y)%q;de=(w*i+q-x)%q;}if(de==0)p[i]=q;else{int iv=1;for(int e=q-2,b=de;e;e>>=1,b=b*b%q)if(e&1)iv=iv*b%q;p[i]=nu*iv%q;}}return p;}};
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){V g[3];g[0]=rinv();do g[1]=rinv();while(oo(mul(g[0],g[1]))!=3);g[2]=rinv();
    int m0=oo(mul(g[1],g[2])),l0=oo(mul(g[0],g[2]));if(m0<4&&l0<4)continue;int n; int lc=m0/__gcd(m0,l0)*l0;
    switch(R()%5){case 0:n=1+R()%nmax;break;case 1:n=lc*(1+R()%4);break;case 2:n=2*(1+R()%3);break;case 3:n=m0*(1+R()%4);break;default:n=l0*(1+R()%4);}
    if(n>nmax)continue;Grp G;if(!gen(g,n,maxo,G,1))continue;Res q[2];for(int s=0;s<2;s++)q[s]=test(G,s,1-s,false);
    if(q[0].m%2||q[0].l%2||q[0].m<6||q[0].l<6||q[0].v%2||q[1].v%2||max(q[0].db,q[1].db)<dmin)continue;
    auto kn=[&](Res&a){return a.g==1&&2*a.lp<=a.d&&a.lp%2==0;};if(openonly&&(kn(q[0])||kn(q[1])))continue;
    vector<int> key{G.N,q[0].m,q[0].l,q[0].k,q[0].g,q[1].g,q[0].d,q[1].d,q[0].good,q[1].good};if(!seen.insert(key).second)continue;
    Res rr[2];
    for(int s=0;s<2;s++){Res a=test(G,s,1-s,true);rr[s]=a;printf("G=%d n=%d s=%d m=%d l=%d k=%d g=%d lp=%d v=%d d=%d | lb=%d vb=%d db=%d mp=%d good=%d z=%d J=%d T=%d N=%d mu=%d iv=%d ok=%d\n",G.N,n,s,a.m,a.l,a.k,a.g,a.lp,a.v,a.d,a.lb,a.vb,a.db,a.mp,a.good,a.zmax,a.J,a.T,a.NN,a.mu,a.iv,a.ok);}
    if(rr[0].ok==0&&rr[1].ok==0){int hit=0,tr=0,L=0,g=0,bt;map<int,int> gs;for(int i=0;i<400&&!hit;i++){int j=3+2*(R()%2);vector<int> rp{0};for(int t=1;t<j;t++)rp.push_back(R()%G.N);int o=multi(G,0,1,rp,bt,L,g);if(o<0)continue;tr++;hit=o==1;gs[g]++;}
      printf("  MULTI hit=%d tries=%d lam=%d g=%d d=%d v=%d T=%d\n",hit,tr,L,g,rr[0].d,rr[0].v,rr[0].T);}
    fflush(stdout);}
}
