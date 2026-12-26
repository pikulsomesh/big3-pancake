// Independent fast verifier (C) for large n: reads a flip string (0/1/2 = reverse top n, n-1, n-2)
// from stdin, checks it visits all n! permutations exactly once and returns to the identity.
// Usage: xz -dc cycles/big3_n11.txt.xz | ./verify_fast 11
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){ int n=atoi(argv[1]); long f=1; for(int i=2;i<=n;i++) f*=i;
  unsigned char *seen=calloc((f+7)/8,1); int p[16]; for(int i=0;i<n;i++) p[i]=i; long fact[16]; fact[0]=1; for(int i=1;i<16;i++) fact[i]=fact[i-1]*i;
  long steps=0; int c; int fl[3]={n,n-1,n-2};
  while((c=getchar())!=EOF){ if(c<'0'||c>'2') continue;
    long r=0; for(int i=0;i<n;i++){ int k=0; for(int j=i+1;j<n;j++) if(p[j]<p[i]) k++; r+=k*fact[n-1-i]; }
    if(seen[r>>3]&(1<<(r&7))){ printf("REPEAT at step %ld\n",steps); return 1; } seen[r>>3]|=1<<(r&7); steps++;
    int k=fl[c-'0']; for(int i=0;i<k/2;i++){ int t=p[i]; p[i]=p[k-1-i]; p[k-1-i]=t; } }
  int ok=1; for(int i=0;i<n;i++) if(p[i]!=i) ok=0;
  printf("n=%d steps=%ld n!=%ld closes=%d %s\n",n,steps,f,ok,(ok&&steps==f)?"VALID":"INVALID"); return !(ok&&steps==f); }
