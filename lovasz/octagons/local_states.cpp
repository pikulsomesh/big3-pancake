// all 2^F states of random/adversarial linear systems: how many switches are needed to lower the number of cycles
// Usage: ./local_states CIRCLES STRANDS SECONDS SEED AIMED   (AIMED = 1 looks for states that are hard to improve)
#include <bits/stdc++.h>
using namespace std; mt19937 R;
int main(int c,char**v){int n=atoi(v[1]),d=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4]));int adv=atoi(v[5]);int F=n*d/4,N=n*d;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 vector<int> at(N),nxt(N);vector<unsigned char> C(1u<<F);
 auto bad=[&]{vector<int> M(n,0);int b=0;for(int l=0;l<n;l++)for(int i=0;i<d;i++){int o=at[l*d+i]/4;if(M[l]>>o&1)b+=2;M[l]|=1<<o;}for(int i=0;i<n;i++)for(int j=0;j<i;j++){int q=__builtin_popcount(M[i]&M[j]);if(q>1)b+=q-1;}return b;};
 // cut condition: connected after removing any one octagon
 auto conn=[&]{vector<int> M(n,0);for(int l=0;l<n;l++)for(int i=0;i<d;i++)M[l]|=1<<(at[l*d+i]/4);for(int o=-1;o<F;o++){int del=o<0?0:1<<o,al=((1<<F)-1)&~del;int r=M[0]&al;for(int k=0;k<n;k++)for(int l=0;l<n;l++)if(r&M[l])r|=M[l]&al;if(r!=al)return false;}return true;};
 long H[8];auto eval=[&]{memset(H,0,sizeof H);for(int l=0;l<n;l++)for(int i=0;i<d;i++)nxt[at[l*d+i]]=at[l*d+(i+1)%d];
  for(unsigned m=0;m<(1u<<F);m++){uint64_t seen=0;int k=0;for(int s=0;s<N;s++)if(!(seen>>s&1)){k++;int x=s;do{seen|=1ull<<x;int y=nxt[x];if(m>>(y/4)&1)y=(y&~3)|((y+3)&3);x=y;}while(x!=s);}C[m]=k;}
  for(unsigned m=0;m<(1u<<F);m++){int k=C[m];if(k==1)continue;int r=9;for(int i=0;i<F&&r>1;i++)if(C[m^1u<<i]<k)r=1;
   if(r>1){for(int i=0;i<F&&r>2;i++)for(int j=0;j<i;j++)if(C[m^1u<<i^1u<<j]<k){r=2;break;}}
   if(r>2){for(int i=0;i<F&&r>3;i++)for(int j=0;j<i&&r>3;j++)for(int l=0;l<j;l++)if(C[m^1u<<i^1u<<j^1u<<l]<k){r=3;break;}}
   if(r>3)r=4; H[r]++; if(r>=2&&k>2)H[5]++; if(r>=4&&k>2)H[6]++;}
  return H[4]*1000000+H[3];};
 long S[8]={0},sys=0,sb=0;long worst=-1;while(now()-t0<secs){iota(at.begin(),at.end(),0);shuffle(at.begin(),at.end(),R);int b=bad();for(int t=0;t<300000&&b;t++){int i=R()%N,j=R()%N;swap(at[i],at[j]);int q=bad();if(q<=b||(R()%1000)<2)b=q;else swap(at[i],at[j]);}if(b||!conn())continue;
  long cur=eval();auto add=[&]{sys++;if(H[4])sb++;for(int i=0;i<8;i++)S[i]+=H[i];worst=max(worst,H[4]);};add();
  for(int stall=0;adv&&stall<150&&now()-t0<secs;){int i=R()%N,j=R()%2?(i/d)*d+R()%d:R()%N;if(i==j)continue;stall++;swap(at[i],at[j]);if(bad()||!conn()){swap(at[i],at[j]);continue;}long s=eval();add();if(s>=cur){if(s>cur)stall=0;cur=s;}else swap(at[i],at[j]);}}
 printf("n=%d d=%d adv=%d systems=%ld states: one=%ld two=%ld three=%ld stuck>3=%ld | not lowered by one with >=3 cycles=%ld, stuck>3 with >=3 cycles=%ld | systems with stuck=%ld worst=%ld\n",n,d,adv,sys,S[1],S[2],S[3],S[4],S[5],S[6],sb,worst);}
