// BFS where the flip of n-2 is allowed only at steps of one parity; compare with true distance. oneway n burnt
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;int n;u64 F[21];
static inline u64 rk(const u8*p){unsigned used=0;u64 r=0;for(int i=0;i<n;i++){r+=F[n-1-i]*(p[i]-__builtin_popcount(used&((1u<<p[i])-1)));used|=1u<<p[i];}return r;}
static inline void unrk(u64 r,u8*p){unsigned fr=(1u<<n)-1;for(int i=0;i<n;i++){u64 f=F[n-1-i];int q=r/f;r-=q*f;unsigned b=_pdep_u32(1u<<q,fr);p[i]=__builtin_ctz(b);fr^=b;}}
int main(int c,char**v){n=atoi(v[1]);int bu=atoi(v[2]);F[0]=1;for(int i=1;i<21;i++)F[i]=F[i-1]*i;u64 N=F[n]<<(bu?n:0);
 ifstream f(string(bu?"b":"p")+to_string(n)+".bin",ios::binary);vector<u8> D((istreambuf_iterator<char>(f)),{}),B(N,255);
 for(int ph=0;ph<2;ph++){vector<u8> S(2*N,255);vector<u64> q{0};S[0]=0;for(size_t h=0;h<q.size();h++){u64 z=q[h],i=z>>1;int o=z&1,d=S[z];B[i]=min<int>(B[i],d);u8 p[16],x[16];unsigned m=0;u64 r=i;if(bu){m=i&((1u<<n)-1);r=i>>n;}unrk(r,p);
  for(int k=(o==ph)?n-2:n-1;k<=n;k++){for(int j=0;j<k;j++)x[j]=p[k-1-j];for(int j=k;j<n;j++)x[j]=p[j];u64 t=rk(x);if(bu){unsigned mm=0;for(int j=0;j<k;j++)mm|=(((m>>(k-1-j))&1)^1)<<j;mm|=m&~((1u<<k)-1);t=(t<<n)|mm;}u64 y=2*t+!o;if(S[y]==255){S[y]=d+1;q.push_back(y);}}}}
 map<int,u64>e;int sh=0;for(u64 i=0;i<N;i++){int k=B[i]-D[i];e[k]++;if(k&&sh<5&&n<9){sh++;u8 p[16];unrk(bu?i>>n:i,p);for(int j=0;j<n;j++)printf("%s%d ",bu&&(i>>j&1)?"-":"",p[j]+1);printf(" d=%d oneway=%d\n",D[i],B[i]);}}
 printf("n=%d burnt=%d oneway-d:",n,bu);for(auto&x:e)printf(" %d:%llu",x.first,x.second);puts("");}
