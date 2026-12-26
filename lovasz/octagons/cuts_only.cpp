// any octagon system (4-in 4-out digraph), all cuts (strands leaving a set) >= K; adversary minimises number of one-cycle subsets
// Usage: ./cuts_only OCTAGONS CUT SECONDS SEED SHORTEST_CIRCLE
#include <bits/stdc++.h>
using namespace std; mt19937 R;
int main(int c,char**v){int F=atoi(v[1]),K=atoi(v[2]);double secs=atof(v[3]);int G=atoi(v[5]);R.seed(atoi(v[4]));int N=4*F;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 vector<int> nx(N);vector<int> best;
 auto mincut=[&]{int A[16][16]={};for(int s=0;s<N;s++)A[s/4][nx[s]/4]++;int mn=99;static int out[1<<16];for(unsigned m=1;m<(1u<<(F-1));m++){int k=0;for(int i=0;i<F;i++)if(m>>i&1)for(int j=0;j<F;j++)if(!(m>>j&1))k+=A[i][j];mn=min(mn,2*k);if(mn<K)return mn;}return mn;};
 auto sh=[&]{int b=0;for(int s=0;s<N;s++)for(int a=0;a<2;a++){int x=s;for(int k=1;k<G;k++){int y=nx[x];if(a)y=(y&~3)|((y+3)&3);x=y;if(x==s){b++;break;}}}return b;};
 auto score=[&](long lim){long k=0;for(unsigned m=0;m<(1u<<F);m++){int x=0,q=0;do{int y=nx[x];if(m>>(y/4)&1)y=(y&~3)|((y+3)&3);x=y;q++;}while(x);if(q==N&&++k>lim)return k;}return k;};
 long starts=0,z=0,mn=1e9;double sum=0;while(now()-t0<secs){iota(nx.begin(),nx.end(),0);shuffle(nx.begin(),nx.end(),R);bool ok=false;auto bd=[&]{int m=mincut();return sh()+(m<K?20*(K-m):0);};int b=bd();for(int t=0;t<20000&&b;t++){int i=R()%N,j=R()%N;swap(nx[i],nx[j]);int q=bd();if(q<=b||R()%300<1)b=q;else swap(nx[i],nx[j]);}ok=!b;if(!ok)continue;starts++;
  long cur=score(1e9);sum+=cur;for(int st=0;cur&&st<1500&&now()-t0<secs;st++){int i=R()%N,j=R()%N;if(i==j)continue;swap(nx[i],nx[j]);if(sh()||mincut()<K){swap(nx[i],nx[j]);continue;}long s=score(cur);if(s<=cur){if(s<cur)st=0;cur=s;}else swap(nx[i],nx[j]);}
  if(cur<mn){mn=cur;best=nx;}z+=!cur;}
 printf("G=%d F=%d cut>=%d starts=%ld mean=%.1f min=%ld zeros=%ld best:",G,F,K,starts,starts?sum/starts:0,mn,z);for(int x:best)printf(" %d",x);puts("");fflush(stdout);}
