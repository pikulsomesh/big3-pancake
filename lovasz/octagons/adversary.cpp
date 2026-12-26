// adversary over ALL linear systems with n circles of d strands: swaps strands anywhere, keeps "two octagons share at most one circle"
// Usage: ./adversary CIRCLES STRANDS SECONDS SEED
#include <bits/stdc++.h>
using namespace std; mt19937 R;
int main(int c,char**v){int n=atoi(v[1]),d=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4]));int F=n*d/4,N=n*d;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 vector<int> at(N),nxt(N);
 auto bad=[&]{vector<int> M(n,0);int b=0;for(int l=0;l<n;l++)for(int i=0;i<d;i++){int o=at[l*d+i]/4;if(M[l]>>o&1)b+=2;M[l]|=1<<o;}for(int i=0;i<n;i++)for(int j=0;j<i;j++){int q=__builtin_popcount(M[i]&M[j]);if(q>1)b+=q-1;}return b;};
 auto conn=[&]{vector<int> M(n,0);for(int l=0;l<n;l++)for(int i=0;i<d;i++)M[l]|=1<<(at[l*d+i]/4);int r=M[0];for(int k=0;k<n;k++)for(int l=0;l<n;l++)if(r&M[l])r|=M[l];return __builtin_popcount(r)==F;};
 auto one=[&](unsigned m){int x=0,k=0;do{int y=nxt[x];if(m>>(y/4)&1)y=(y&~3)|((y+3)&3);x=y;k++;}while(x);return k==N;};
 int par=(n-1)&1;auto score=[&](long lim){for(int l=0;l<n;l++)for(int i=0;i<d;i++)nxt[at[l*d+i]]=at[l*d+(i+1)%d];long k=0;for(unsigned m=0;m<(1u<<F);m++)if((__builtin_popcount(m)&1)==par&&one(m)){if(++k>lim)return k;}return k;};
 int starts=0,z=0;long mn=1e9;double sum=0;
 while(now()-t0<secs){iota(at.begin(),at.end(),0);shuffle(at.begin(),at.end(),R);int b=bad();for(int t=0;t<300000&&b;t++){int i=R()%N,j=R()%N;swap(at[i],at[j]);int q=bad();if(q<=b||(R()%1000)<2)b=q;else swap(at[i],at[j]);}if(b||!conn())continue;starts++;
  long cur=score(1e9);sum+=cur;int stall=0;while(cur&&stall<800&&now()-t0<secs){int i=R()%N,j;if(R()%2)j=(i/d)*d+R()%d;else j=R()%N;if(i==j)continue;int e=R()%3;swap(at[i],at[j]);stall++;if(bad()||!conn()){swap(at[i],at[j]);continue;}long s=score(cur);if(s<=cur){if(s<cur)stall=0;cur=s;}else swap(at[i],at[j]);}
  mn=min(mn,cur);if(!cur){z++;if(z<3){printf("ZERO:");for(int i=0;i<N;i++)printf("%s%d.%d",i%d?" ":" | ",at[i]/4,at[i]%4);puts("");}}}
 printf("n=%d d=%d F=%d starts=%d mean=%.1f min=%ld zeros=%d\n",n,d,F,starts,starts?sum/starts:0,mn,z);fflush(stdout);}
