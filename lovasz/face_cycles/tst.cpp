// Rank tests of the abstract systems M_g in R = G/N' (points: U and S_1..S_g; every unblocked triple {s,x,x'} -> {S_i,x,x'} for all i).
// A: S = face.  corank of M_g for g=1..; compare with Theorems A (eta=1) and C (eta=2).
// B: S = random set, eta=2, f<=2, sum of deg_S(s) < 2d, each umbrella at s has an S-neighbour: corank(M_1) <= 2.
// usage: tst mode param maxorder seconds seed nmax vmax
#include "scanlib.h"
typedef unsigned long long u64;const u64 P=2147483647ULL;
u64 pw(u64 b,u64 e){u64 r=1;for(;e;e>>=1,b=b*b%P)if(e&1)r=r*b%P;return r;}
int rnk(vector<vector<uint32_t>>&A){int n=A.size(),r=0;for(int c=0;c<n;c++){int p=-1;for(int i=r;i<n;i++)if(A[i][c]){p=i;break;}if(p<0)continue;swap(A[p],A[r]);
 u64 iv=pw(A[r][c],P-2);for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=P-(u64)A[i][c]*iv%P;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%P;}r++;}return r;}
int corank(int v,const set<array<int,3>>&T,const vector<char>&S,int g){V id(v,-1);int c=g;for(int i=0;i<v;i++)if(!S[i])id[i]=c++;
 vector<vector<uint32_t>> M(c,vector<uint32_t>(c,0));auto add=[&](int a,int b,int e){u64 r=R()%P;int q[3]={a,b,e};for(int s=0;s<3;s++){int x=q[s],y=q[(s+1)%3];M[x][y]=(M[x][y]+r)%P;M[y][x]=(M[y][x]+P-r)%P;}};
 for(auto&t:T){int k=S[t[0]]+S[t[1]]+S[t[2]];if(k>1)continue;if(!k)add(id[t[0]],id[t[1]],id[t[2]]);else{V u;for(int x:t)if(!S[x])u.push_back(id[x]);for(int i=0;i<g;i++)add(i,u[0],u[1]);}}
 return c-rnk(M);}
int main(int c,char**v){string mode=v[1];int k=atoi(v[2]),maxo=atoi(v[3]);double secs=atof(v[4]);R.seed(atoi(v[5]));int nmax=atoi(v[6]),vmax=atoi(v[7]);
 auto t0=chrono::steady_clock::now();set<V> seen;map<string,long> cnt;
 auto mul=[&](const V&a,const V&b){V r(a.size());for(size_t i=0;i<a.size();i++)r[i]=a[b[i]];return r;};
 auto oo=[&](V p){int n=p.size(),r=1;vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int L=0,x=i;while(!s[x]){s[x]=1;x=p[x];L++;}r=r/__gcd(r,L)*L;}return r;};
 auto rinv=[&](){V p;if(mode=="sym"){p.resize(k);iota(p.begin(),p.end(),0);V q=p;shuffle(q.begin(),q.end(),R);int t=1+R()%(k/2);for(int i=0;i<t;i++)swap(p[q[2*i]],p[q[2*i+1]]);return p;}
  int q=k;p.resize(q+1);while(1){int x=R()%q,y=R()%q,w=R()%q;int det=((-(x*x)-y*w)%q+q)%q;if(!det)continue;
   for(int i=0;i<=q;i++){int nu,de;if(i==q){nu=x;de=w;}else{nu=(x*i+y)%q;de=(w*i+q-x)%q;}if(de==0)p[i]=q;else{int iv=1;for(int e=q-2,b=de;e;e>>=1,b=b*b%q)if(e&1)iv=iv*b%q;p[i]=nu*iv%q;}}return p;}};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){V g[3];g[0]=rinv();do g[1]=rinv();while(oo(mul(g[0],g[1]))!=3);g[2]=rinv();
  int n=R()%2?2:2+R()%nmax;Grp G;if(!gen(g,n,maxo,G))continue;
  for(int s=0;s<2;s++){int A=s,B=1-s;int l=ord(G,A,2),m=ord(G,B,2);if(m<4||l<3)continue;
   int i=npr(G,A,B,l);Grp Q=quo(G,A,i);int lb=ord(Q,A,2),mb=ord(Q,B,2);if(lb<3)continue;
   V pt(Q.N,-1);int vv=0;for(int x=0;x<Q.N;x++)if(pt[x]<0){int y=x;do{pt[y]=vv;y=Q.r[B][y];pt[y]=vv;y=Q.r[2][y];}while(y!=x);vv++;}
   if(vv>vmax)continue;vector<set<int>> nb(vv);set<array<int,3>> T;for(int x=0;x<Q.N;x++){nb[pt[x]].insert(pt[Q.r[A][x]]);array<int,3> t{pt[x],pt[Q.r[A][x]],pt[Q.r[A][Q.r[B][x]]]};sort(t.begin(),t.end());T.insert(t);}
   int d=nb[0].size();if(nb[0].count(0)||d<8)continue;int nN=mb/npr(Q,B,A,mb);int eta=2*mb/d/nN;
   // umbrellas at each point
   vector<map<int,int>> um(vv);{vector<map<int,int>> par(vv);function<int(map<int,int>&,int)> fd=[&](map<int,int>&p,int x){while(p[x]!=x)x=p[x];return x;};
    for(int w=0;w<vv;w++)for(int x:nb[w])par[w][x]=x;for(auto&t:T)for(int z=0;z<3;z++){int w=t[z],x=t[(z+1)%3],y=t[(z+2)%3];int a=fd(par[w],x),b=fd(par[w],y);if(a!=b)par[w][a]=b;}
    for(int w=0;w<vv;w++)for(int x:nb[w])um[w][x]=fd(par[w],x);}
   set<int> us;for(auto&q:um[0])us.insert(q.second);int f=us.size();if(eta!=1&&eta!=2)continue;if(eta==1)f=0;
   vector<char> S(vv,0);{int x=0;for(int t=0;t<lb;t++){S[pt[x]]=1;x=W(Q,x,A,2,1);}}int J=0;for(int x:nb[pt[0]])J+=S[x];int L=0;for(char q:S)L+=q;
   V key{Q.N,lb,mb,d,eta,f,J};if(!seen.insert(key).second)continue;int U=vv-L;double nn=d/2.0;int bl=0;double z0=0;
   {int z=0,tot=0;for(auto&t:T)if(t[0]==pt[0]||t[1]==pt[0]||t[2]==pt[0]){tot++;if(S[t[0]]+S[t[1]]+S[t[2]]==1)z++;}z0=L*nn*z/tot;bl=0;}
   // A
   if((eta==1&&2*L<=d&&L>=4)||(eta==2&&L<d&&f<=2)){
     int gm=eta==1?(int)floor(1+z0/nn+1e-9):(d-7)/2;if(eta==2&&J!=2)gm=1;if(eta==1&&(d<18||J>8*(nn-1)/15))gm=1;
     set<int> gs{1,2,3,4,gm-1,gm,gm+1,U/2,U-1,U+1};string o;
     for(int gg:gs)if(gg>=1&&U+gg<=vmax+100){int co=corank(vv,T,S,gg);bool perfect=co==((U+gg)%2?1:2);bool cov=gg<=max(gm,1)&&(eta==1?L*2<=d:L*J<2*d);
       string kx=string(eta==1?"A eta1 ":"A eta2 ")+(cov?"covered ":"notcov ")+(perfect?"ok":"FAIL");cnt[kx]++;if(!perfect||(cov&&!perfect))o+=" g="+to_string(gg)+(cov?"!!":"")+":"+to_string(co);}
     if(o.size())printf("face R=%d l=%d L=%d mb=%d d=%d eta=%d f=%d J=%d v=%d U=%d gm=%d fails%s\n",Q.N,lb,L,mb,d,eta,f,J,vv,U,gm,o.c_str());}
   // B
   if(eta==2&&f<=2)for(int rep=0;rep<12;rep++){fill(S.begin(),S.end(),0);int sum=0;V mem;auto degS=[&](int x){int q=0;for(int y:nb[x])q+=S[y];return q;};
     int fail=0;while(fail<200){// add a point with its needed partners
       vector<char> S2=S;V ad{(int)(R()%vv)};if(S[ad[0]]){fail++;continue;}S[ad[0]]=1;
       for(size_t q=0;q<ad.size()&&ad.size()<40;q++){int x=ad[q];set<int> have;for(int y:nb[x])if(S[y])have.insert(um[x][y]);for(auto&e:um[x])if(!have.count(e.second)&&R()%3==0){S[e.first]=1;ad.push_back(e.first);have.insert(e.second);}
          for(auto&e:um[x])if(!have.count(e.second)){S[e.first]=1;ad.push_back(e.first);have.insert(e.second);}}
       int t=0;bool okk=true;for(int x=0;x<vv;x++)if(S[x]){t+=degS(x);set<int> have;for(int y:nb[x])if(S[y])have.insert(um[x][y]);if((int)have.size()<f)okk=false;}
       if(t>=2*d||!okk){S=S2;fail+=20;}else sum=t;}
     int sz=0;for(char q:S)sz+=q;if(sz<2||vv-sz<3)continue;int co=corank(vv,T,S,1);string kx="B f"+to_string(f)+(sz>=d?" size>=d ":" size<d ")+(co<=2?"ok":"FAIL");cnt[kx]++;if(co>2)printf("SET FAIL R=%d d=%d f=%d size=%d sum=%d co=%d\n",Q.N,d,f,sz,sum,co);}
   fflush(stdout);}
 }
 for(auto&q:cnt)printf("%-32s %ld\n",q.first.c_str(),q.second);}
