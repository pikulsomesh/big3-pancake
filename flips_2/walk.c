/* ./walk n file : stacks listed in file are representatives of 8-cycles of <r_n, r_2>.
   Rule: do r_{n-1}; then r_2 if the current stack lies in a listed 8-cycle, else r_n. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned char u8; typedef unsigned long long u64; int n; u64 F[20];
static u64 rk(const u8*s){u64 r=0;unsigned used=0;for(int i=0;i<n;i++){int v=s[i]-1;r+=(v-__builtin_popcount(used&((1u<<v)-1)))*F[n-1-i];used|=1u<<v;}return r;}
static void rev(u8*s,int k){for(int i=0,j=k-1;i<j;i++,j--){u8 t=s[i];s[i]=s[j];s[j]=t;}}
#define G(b,i) (b[(i)>>3]>>((i)&7)&1)
#define S(b,i) (b[(i)>>3]|=1<<((i)&7))
int main(int c,char**a){n=atoi(a[1]);F[0]=1;for(int i=1;i<20;i++)F[i]=F[i-1]*i;u64 N=F[n];u8*on=calloc(N/8+1,1),*seen=calloc(N/8+1,1);
 FILE*f=fopen(a[2],"r");int x;u8 s[20];u64 m=0;for(;;){int i=0;for(;i<n&&fscanf(f,"%d",&x)==1;i++)s[i]=x;if(i<n)break;m++;for(int j=0;j<4;j++){u64 r=rk(s);if(G(on,r)){puts("repeat");return 1;}S(on,r);rev(s,n);r=rk(s);S(on,r);rev(s,2);}
 }
 for(int i=0;i<n;i++)s[i]=i+1;u64 k=0,r=rk(s);do{ if(G(seen,r)){puts("REVISIT");return 1;}S(seen,r);k++; rev(s,n-1);r=rk(s); if(G(seen,r)){puts("REVISIT");return 1;}S(seen,r);k++; rev(s,G(on,r)?2:n);r=rk(s);}while(r);
 printf("n=%d squares=%llu visited %llu of %llu: %s\n",n,m,k,N,k==N?"HAMILTON CYCLE":"NOT ALL");return k!=N;}
