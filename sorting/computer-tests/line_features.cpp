// line version. (1) which feature sets determine the cost? (2) targets with exactly two optimal words. (3) direct-sum additivity
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;int n;u64 F[21];
static inline u64 rk(const u8*p){unsigned used=0;u64 r=0;for(int i=0;i<n;i++){r+=F[n-1-i]*(p[i]-__builtin_popcount(used&((1u<<p[i])-1)));used|=1u<<p[i];}return r;}
static inline void unrk(u64 r,u8*p){unsigned fr=(1u<<n)-1;for(int i=0;i<n;i++){u64 f=F[n-1-i];int q=r/f;r-=q*f;unsigned b=_pdep_u32(1u<<q,fr);p[i]=__builtin_ctz(b);fr^=b;}}
vector<u8> S;vector<unsigned> W;int G;
void bfs(){u64 N=F[n];G=2*(n+1);S.assign(N*G,255);W.assign(N*G,0);vector<u64>q{(u64)2*n};S[2*n]=0;W[2*n]=1;
 for(size_t h=0;h<q.size();h++){u64 z=q[h],r=z/G;int g=(z%G)/2,o=z&1,d=S[z];u8 p[16];unrk(r,p);
  for(int k=0;k<3;k++){int g2=o?g+k:g-k;if(g2<0||g2>n)continue;u64 rr=r;if(k==2){int a=min(g,g2);swap(p[a],p[a+1]);rr=rk(p);swap(p[a],p[a+1]);}u64 y=rr*G+2*g2+!o;if(S[y]==255){S[y]=d+1;q.push_back(y);}if(S[y]==d+1)W[y]=min<u64>(1000000000,(u64)W[y]+W[z]);}}}
void words(u64 z,string s){if(z==(u64)2*n){reverse(s.begin(),s.end());printf("   %s\n",s.c_str());return;}u64 r=z/G;int g=(z%G)/2,o=!(z&1);u8 p[16];unrk(r,p);
 for(int k=0;k<3;k++){int g0=o?g-k:g+k;if(g0<0||g0>n)continue;u64 rr=r;if(k==2){int a=min(g,g0);swap(p[a],p[a+1]);rr=rk(p);swap(p[a],p[a+1]);}u64 y=rr*G+2*g0+o;if(S[y]!=255&&S[y]+1==S[z])words(y,s+"ABC"[k]);}}
int main(int c,char**v){n=atoi(v[1]);F[0]=1;for(int i=1;i<21;i++)F[i]=F[i-1]*i;bfs();
 const char*nm[]={"length only","length+fixed points+cut profile","ordered (L,R) capped at 2 + length","multiset of (L,R)","length+descent set of p and of inverse","length+cut profile+descents of both"};
 for(int mode=0;mode<2;mode++){vector<map<vector<int>,array<int,3>>> M(6);
  for(u64 r=0;r<F[n];r++){u8 p[16];unrk(r,p);int L[16]={0},R[16]={0},l=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(p[j]>p[i])l++,L[i]++,R[j]++;
   int g=mode?n:0;int t=min(S[r*G+2*g],S[r*G+2*g+1]);vector<int>a[6];for(auto&x:a)x.push_back(l);int mx=0;
   for(int i=0;i+1<n;i++){mx=0;for(int j=0;j<=i;j++)mx+=p[j]>i;a[1].push_back(mx);a[5].push_back(mx);}
   for(int i=0;i<n;i++)a[1].push_back(p[i]==i),a[2].push_back(min(L[i],2)*3+min(R[i],2)),a[3].push_back(L[i]*20+R[i]);sort(a[3].begin()+1,a[3].end());
   int inv[16];for(int i=0;i<n;i++)inv[p[i]]=i;for(int i=0;i+1<n;i++){int x=(p[i]>p[i+1])*2+(inv[i]>inv[i+1]);a[4].push_back(x);a[5].push_back(x);}
   for(int k=0;k<6;k++){auto it=M[k].find(a[k]);if(it==M[k].end())M[k][a[k]]={t,t,1};else{it->second[0]=min(it->second[0],t);it->second[1]=max(it->second[1],t);it->second[2]++;}}}
  printf("n=%d %s\n",n,mode?"back":"through");for(int k=0;k<6;k++){int multi=0,bad=0,sp=0;for(auto&x:M[k])if(x.second[2]>1){multi++;int w=x.second[1]-x.second[0];bad+=w>0;sp=max(sp,w);}printf("  %-42s classes %zu, with >1 member %d, of those ambiguous %d, largest spread %d\n",nm[k],M[k].size(),multi,bad,sp);}
  if(n<=5){int sh=0;for(u64 r=0;r<F[n]&&sh<6;r++){int g=mode?n:0;u64 z=r*G+2*g;if(S[z+1]<S[z])z++;u8 p[16];unrk(r,p);int mx=-1;bool ind=true;for(int i=0;i+1<n;i++){mx=max(mx,(int)p[i]);if(mx==i)ind=false;}if(ind&&W[z]==2){sh++;printf("  two optimal words, cost %d:",S[z]);for(int i=0;i<n;i++)printf(" %d",p[i]+1);puts("");words(z,"");}}}}
 // additivity: compare costs (through) for direct sums, by phase
 if(n>=4&&n<=8){int N0=n;auto S0=S;int G0=G;for(int a=2;a<=N0-2;a++){int b=N0-a;n=a;bfs();auto Sa=S;int Ga=G;n=b;bfs();auto Sb=S;int Gb=G;map<int,long>h;for(u64 x=0;x<F[a];x++)for(u64 y=0;y<F[b];y++){u8 p[16],q[16];n=a;unrk(x,p);n=b;unrk(y,q);for(int i=0;i<b;i++)p[a+i]=a+q[i];n=N0;u64 z=rk(p);
   int t=min(S0[z*G0],S0[z*G0+1]);int fa=min(Sa[x*Ga],Sa[x*Ga+1]),fb=min(Sb[y*Gb],Sb[y*Gb+1]);h[t-fa-fb]++;}
  printf("n=%d direct sum %d+%d, cost minus sum of block costs:",N0,a,b);for(auto&x:h)printf(" %d:%ld",x.first,x.second);puts("");}}}
