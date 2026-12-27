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
  for(int s=0;s<2;s++){int A=s,B=1-s;int l=ord(G,A,2),m=ord(G,B,2);if(m<4||l<4)continue;
   int i=npr(G,A,B,l);Grp Q=quo(G,A,i);
   struct D{int v,L,d;set<array<int,3>> T;vector<char> S;V sz;};auto mk=[&](const Grp&X,bool top){D z;V pt(X.N,-1);z.v=0;for(int x=0;x<X.N;x++)if(pt[x]<0){int y=x;do{pt[y]=z.v;y=X.r[B][y];pt[y]=z.v;y=X.r[2][y];}while(y!=x);z.v++;}
     z.S.assign(z.v,0);int x=0;do{z.S[pt[x]]=1;x=W(X,x,A,2,1);}while(x);z.L=0;for(char q:z.S)z.L+=q;set<int> nb;for(x=0;x<X.N;x++)if(pt[x]==0)nb.insert(pt[X.r[A][x]]);z.d=nb.size();if(nb.count(0))z.d=0;
     if(top&&z.v>vmax)return z;for(x=0;x<X.N;x++){array<int,3> t{pt[x],pt[X.r[A][x]],pt[X.r[A][X.r[B][x]]]};sort(t.begin(),t.end());z.T.insert(t);}return z;};
   D r=mk(Q,false);if(r.d<12||r.L<4||2*r.L>r.d)continue;D t=mk(G,true);if(t.v>vmax||t.L==r.L)continue;int nu=t.L/r.L;
   V key{G.N,l,m,r.L,r.d,t.L,t.d};if(!seen.insert(key).second)continue;
   // graph H in R: pairs xx' with an unblocked {s,x,x'}; largest component
   V p(r.v);iota(p.begin(),p.end(),0);function<int(int)> fd=[&](int x){return p[x]==x?x:p[x]=fd(p[x]);};for(auto&q:r.T)if(r.S[q[0]]+r.S[q[1]]+r.S[q[2]]==1){V u;for(int x:q)if(!r.S[x])u.push_back(x);p[fd(u[0])]=fd(u[1]);}
   V cs(r.v,0);int big=0;for(int x=0;x<r.v;x++)if(!r.S[x])big=max(big,++cs[fd(x)]);
   bool right=(r.v-r.L)%2==0;int K=min(big,r.d/2-r.L);while(K>0&&(K%2==0)!=right)K--;
   int g0=right?1:nu+1,g1=max(1,1+nu*(K-2));if(K<2)g1=1;if(!right&&K<3){printf("noroom G=%d nu=%d l=%d d=%d\n",G.N,nu,r.L,r.d);continue;}
   for(int gg:set<int>{g0,min(g1,g0+2),(g0+g1)/4*2+g0%2,g1})if(gg>=g0&&gg<=g1&&(gg-g0)%2==0&&t.v-t.L+gg<=vmax+300){int co=corank(t.v,t.T,t.S,gg);cnt[string(right?"right ":"wrong ")+(gg==1?"g=1 ":gg==g0?"g=g0 ":"g>g0 ")+(co==1?"ok":"FAIL")]++;
      printf("G=%d nu=%d lb=%d db=%d vb=%d v=%d g0=%d g1=%d g=%d corank=%d\n",G.N,nu,r.L,r.d,r.v,t.v,g0,g1,gg,co);}
   if(!right)for(int gg=nu%2?2:1;gg<g0;gg+=2){int co=corank(t.v,t.T,t.S,gg);cnt[string("wrong g<g0 (not claimed) ")+(co==1?"ok":"FAIL")]++;}
   fflush(stdout);}
 }
 for(auto&q:cnt)printf("%-32s %ld\n",q.first.c_str(),q.second);}
