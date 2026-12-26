/* Second, separately written check of the rule in ../PROOF.md. It works on stacks and flips only, and marks every
   visited stack in a bitmap over all n! stacks (n = 12 needs 60 MB).
   Usage: ./rulechk N         full walk, expected HAMILTON
          ./rulechk N drop    negative control: leaves out the last gluing (type 2), expected FAIL */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long U;
static int n,drop;
static void flip(int*p,int k){for(int i=0,j=k-1;i<j;i++,j--){int t=p[i];p[i]=p[j];p[j]=t;}}
static int inS(int*p){int x=p[n-1],k=n-1,m=n-1; if(x<=2)return 0;
  int pos[20]; for(int i=0;i<k;i++)pos[p[i]]=i;
  if(x==n){if(drop)return 0;int o=pos[1],up=1,dn=1;for(int v=1;v<=m;v++){if(pos[v]!=(o+v-1)%k)up=0;if(pos[v]!=((o-v+1)%k+k)%k)dn=0;}return up||dn;}
  int a=pos[n],d1=(pos[1]-a+k)%k,d2=(pos[2]-a+k)%k; int r=d1<d2?p[(a+1)%k]:p[(a+k-1)%k];
  return x==((r==1||r==3)?m:r-1);}
static U rk(int*p){U r=0;unsigned used=0;for(int i=0;i<n;i++){int c=p[i]-1-__builtin_popcount(used&((1u<<(p[i]-1))-1));r=r*(n-i)+c;used|=1u<<(p[i]-1);}return r;}
int main(int c,char**v){n=atoi(v[1]);drop=c>2;U F=1;for(int i=2;i<=n;i++)F*=i;unsigned char*b=calloc(F/8+1,1);int p[20];for(int i=0;i<n;i++)p[i]=i+1;U st=0,cc=0;
 for(;;){U r=rk(p);if(b[r>>3]>>(r&7)&1)break;b[r>>3]|=1<<(r&7);st++;
  if(st&1)flip(p,n);else{if(inS(p)){flip(p,n-2);cc++;}else flip(p,n-1);}}
 int home=1;for(int i=0;i<n;i++)home&=p[i]==i+1; printf("n=%d visited=%llu n!=%llu returned=%d Cflips=%llu %s\n",n,st,F,home,cc,st==F&&home?"HAMILTON":"FAIL");return 0;}
