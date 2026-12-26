// exact BFS from sorted stack. usage: bfs n burnt [dumpfile]
#include <bits/stdc++.h>
#include <immintrin.h>
#include <omp.h>
using namespace std; typedef unsigned long long u64; typedef unsigned char u8;
int n; u64 F[21];
static inline u64 rk(const u8*p){unsigned used=0;u64 r=0;for(int i=0;i<n;i++){r+=F[n-1-i]*(p[i]-__builtin_popcount(used&((1u<<p[i])-1)));used|=1u<<p[i];}return r;}
static inline void unrk(u64 r,u8*p){unsigned fr=(1u<<n)-1;for(int i=0;i<n;i++){u64 f=F[n-1-i];int q=r/f;r-=q*f;unsigned b=_pdep_u32(1u<<q,fr);p[i]=__builtin_ctz(b);fr^=b;}}
int main(int c,char**v){n=atoi(v[1]);int burnt=atoi(v[2]);F[0]=1;for(int i=1;i<21;i++)F[i]=F[i-1]*i;
 u64 N=F[n]<<(burnt?n:0);u8*D=(u8*)malloc(N);memset(D,255,N);D[0]=0;u64 last=1;u64 tot=1;printf("n=%d burnt=%d\n0:1",n,burnt);
 u64 lastidx=0;
 for(int d=0;;d++){u64 cnt=0,ex=0;
 #pragma omp parallel for schedule(dynamic,1<<16) reduction(+:cnt) reduction(max:ex)
 for(u64 i=0;i<N;i++){ if((i&7)==0&&i+8<=N){u64 w=*(u64*)(D+i);if(w==~0ull){i+=7;continue;}}
  if(D[i]!=d)continue;u8 p[16],q[16];unsigned m=0;u64 r=i;if(burnt){m=i&((1u<<n)-1);r=i>>n;}unrk(r,p);
  for(int k=n-2;k<=n;k++){for(int j=0;j<k;j++)q[j]=p[k-1-j];for(int j=k;j<n;j++)q[j]=p[j];
   u64 t=rk(q);if(burnt){unsigned mm=0;for(int j=0;j<k;j++)mm|=(((m>>(k-1-j))&1)^1)<<j;mm|=m&~((1u<<k)-1);t=(t<<n)|mm;}
   u8 e=255;if(__atomic_load_n(D+t,__ATOMIC_RELAXED)==255&&__atomic_compare_exchange_n(D+t,&e,(u8)(d+1),false,__ATOMIC_RELAXED,__ATOMIC_RELAXED)){cnt++;ex=max(ex,t);}}}
 if(!cnt)break;printf(" %d:%llu",d+1,cnt);fflush(stdout);lastidx=ex;last=cnt;tot+=cnt;}
 u8 p[16];unrk(burnt?lastidx>>n:lastidx,p);printf("\ntotal %llu of %llu; one farthest:",tot,N);for(int i=0;i<n;i++)printf(" %s%d",burnt&&(lastidx>>i&1)?"-":"",p[i]+1);puts("");
 if(c>3){FILE*f=fopen(v[3],"wb");fwrite(D,1,N,f);fclose(f);}}
