// PGL(2,q): random a,b,c with |ab|=3. (1) contraction lemma on random even sets Z0; (2) full Hamilton cycle from a gadget, walked.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; const u M=2147483647ULL; typedef vector<int> P;
int q,n; mt19937_64 R(11);
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<u>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%M;}r++;}return r;}
int inv(int x){int r=1,e=q-2,b=x;for(;e;e>>=1,b=b*b%q)if(e&1)r=r*b%q;return r;}
P mk(int a,int b,int c,int d){P p(q+1);for(int x=0;x<=q;x++){int s,t;if(x==q)s=a,t=c;else s=(a*x+b)%q,t=(c*x+d)%q;p[x]=t?s*inv(t)%q:q;}return p;}
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=y[x[i]];return r;}
int ord(P p){P x=p;int k=1;for(;;k++){bool id=true;for(int i=0;i<n;i++)if(x[i]!=i)id=false;if(id)return k;x=mul(x,p);}}
P rinv(){for(;;){int a=R()%q,b=R()%q,c=R()%q;if((a*a+b*c)%q==0)continue;return mk(a,b,c,(q-a)%q);}}
int main(int ac,char**av){q=atoi(av[1]);n=q+1;int trials=atoi(av[2]);double tl=atof(av[3]);auto t0=clock();
 map<string,int> out;map<array<int,4>,int> seen;long lem=0,lemf=0;
 for(int tr=0;tr<trials&&(clock()-t0)/1e6<tl;tr++){P a=rinv(),b=rinv();if(ord(mul(a,b))!=3)continue;P c=rinv();if(c==a||c==b)continue;
  int m=ord(mul(b,c)),l=ord(mul(a,c));if(m<8)continue;
  auto key=[&](const P&p){return (u)p[0]*n*n+p[1]*n+p[2];};
  P id(n);iota(id.begin(),id.end(),0);unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;const P*gs[3]={&a,&b,&c};
  for(size_t i=0;i<el.size();i++){array<int,3> z;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(key(r),el.size());if(it.second)el.push_back(r);z[s]=it.first->second;}nb.push_back(z);}
  int N=el.size(),v=0;vector<int> D(N,-1),hx(N,-1),col(N);for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;col[x]=0;x=nb[x][1];D[x]=v;col[x]=1;x=nb[x][2];}while(x!=i);v++;}
  if(v%2||v<40||v>300)continue;
  vector<array<int,3>> E;vector<array<int,3>> ES;set<pair<int,int>> pr;bool mu1=true;
  for(int i=0;i<N;i++)if(hx[i]<0){int x=i;array<int,3>t,s;for(int k=0;k<3;k++){hx[x]=E.size();t[k]=D[x];s[k]=col[x];x=nb[x][1];hx[x]=E.size();x=nb[x][0];}
    for(int k=0;k<3;k++){int p=t[k],w=t[(k+1)%3];if(!pr.insert({min(p,w),max(p,w)}).second)mu1=false;}E.push_back(t);ES.push_back(s);}
  if(!mu1){out["skipped mu>1"]++;continue;}
  if(seen[{N,m,l,0}]++>=2)continue;
  vector<vector<int>> at(v);for(int e=0;e<(int)E.size();e++)for(int x:E[e])at[x].push_back(e);
  auto full=[&](const vector<int>&Z){vector<int> id2(v,-1);for(int z:Z)id2[z]=0;int k=1;for(int i=0;i<v;i++)if(id2[i]<0)id2[i]=k++;vector<vector<u>> A(k,vector<u>(k));
    for(auto&t:E){u w=R()%M;for(int j=0;j<3;j++){int p=id2[t[j]],r=id2[t[(j+1)%3]];if(p==r)continue;A[p][r]=(A[p][r]+w)%M;A[r][p]=(A[r][p]+M-w)%M;}}return rnk(A)==k-1&&k%2==1;};
  // (1) random even sets, half of them grown greedily to be dense
  for(int rep=0;rep<6;rep++){int lam=2*(1+R()%(max(1,m/4)));vector<int> Z{(int)(R()%v)};set<int> S(Z.begin(),Z.end());while((int)Z.size()<lam){int best=-1,bs=-1;for(int t=0;t<(rep%2?30:1);t++){int y=R()%v;if(S.count(y))continue;int s=0;for(int z:Z)s+=pr.count({min(z,y),max(z,y)});if(s>bs)bs=s,best=y;}if(best>=0)Z.push_back(best),S.insert(best);}lem++;if(!full(Z))lemf++,printf("LEMMA FAIL v=%d m=%d lam=%d\n",v,m,lam);}
  // (2) gadgets
  vector<char> aE(N,0);vector<int> Z,H;string kind="none";
  if(l%2==0&&l>2&&l<=m/2){int x=0;do{Z.push_back(D[x]);aE[x]=1;x=nb[x][0];aE[x]=1;x=nb[x][2];}while(x);kind="E-face";}
  else{ // unbalanced hypercycle of r triples, r=2..4 -> search r=3 (r=2 impossible when mu=1)
   for(int tt=0;tt<200000&&H.empty();tt++){int r=3+R()%2;if(2*r>m/2)r=3;if(2*r>m/2)break;int p0=R()%v,p=p0;vector<int> hs;set<int> pts{p0};int sg=0;bool ok=true;
     for(int i=0;i<r-1&&ok;i++){int e=at[p][R()%at[p].size()];int k=0;while(E[e][k]!=p)k++;int k2=(k+1+R()%2)%3;sg^=ES[e][k]^ES[e][k2];hs.push_back(e);for(int j=0;j<3;j++)if(j!=k&&!pts.insert(E[e][j]).second)ok=false;p=E[e][k2];}
     if(!ok)continue;for(int e:at[p]){int k=0;while(E[e][k]!=p)k++;for(int j=0;j<3;j++)if(j!=k&&E[e][j]==p0){int th=3-j-k;if(pts.count(E[e][th]))continue;if((sg^ES[e][k]^ES[e][j])==1){H=hs;H.push_back(e);for(int x:pts)Z.push_back(x);Z.push_back(E[e][th]);}}}}
   if(!H.empty())kind="odd-loop";}
  string tag=kind+(l%2?" l odd":" l even")+(m%2?" m odd":" m even");
  if(kind=="none"){out[tag]++;continue;}
  // forest on contracted system
  vector<int> par(v);function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};int lam=Z.size(),want=(v-lam)/2;vector<int> cur,all(E.size());
  auto add=[&](int e,vector<int>&r){int p=f(E[e][0]),w=f(E[e][1]),s=f(E[e][2]);if(p!=w&&w!=s&&p!=s){par[p]=w;par[w]=s;r.push_back(e);}};
  for(long it=0;it<60000&&(int)cur.size()<want;it++){iota(par.begin(),par.end(),0);for(int z:Z)par[z]=Z[0];vector<int> r;int e=R()%E.size();add(e,r);shuffle(cur.begin(),cur.end(),R);for(int x:cur)add(x,r);for(int k=0;k<(int)E.size();k++)add((k+e)%E.size(),r);if(r.size()+(it%7?0:1)>=cur.size())cur=r;}
  if((int)cur.size()<want){out[tag+" (search gave up)"]++;continue;}
  vector<char> on(E.size());for(int e:cur)on[e]=1;for(int e:H)on[e]=1;
  vector<char> vis(N);int x=0,steps=0;bool byc=false;do{if(vis[x]){printf("BAD\n");return 1;}vis[x]=1;steps++;int y;if(byc)y=aE[x]?nb[x][0]:nb[x][2];else y=on[hx[x]]?nb[x][0]:nb[x][1];byc=!byc;x=y;}while(x||byc);
  out[tag+(steps==N?" HAMILTON CYCLE WALKED":" WRONG")]++;
  if(steps!=N)printf("wrong %d of %d\n",steps,N);}
 printf("q=%d lemma tests %ld fails %ld\n",q,lem,lemf);for(auto&x:out)printf("  %s: %d\n",x.first.c_str(),x.second);}
