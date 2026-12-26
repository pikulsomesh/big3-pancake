// piece attached to the rest by one octagon with k strands in the piece (k=2 or 3); adversary minimises usable states.
// k=2: #subsets with two cycles separating the two strands [needed when the outer octagon is XXYY]; k=3: one cycle in order 3,2,1 or three cycles separating
// Usage: ./adversary_neck CIRCLES STRANDS K SECONDS SEED
#include <bits/stdc++.h>
using namespace std; mt19937 R;
int main(int c,char**v){int n=atoi(v[1]),d=atoi(v[2]),K=atoi(v[3]);double secs=atof(v[4]);R.seed(atoi(v[5]));int F=n*d/4,N0=n*d,N=N0+K;
 auto now=[]{return chrono::duration<double>(chrono::steady_clock::now().time_since_epoch()).count();};double t0=now();
 vector<vector<int>> L(n);vector<int> nxt(N);
 auto lines=[&]{vector<unsigned> M(n,0);for(int l=0;l<n;l++)for(int s:L[l])M[l]|=1u<<(s<N0?s/4:F);return M;};
 auto bad=[&]{int b=0;vector<unsigned> M(n,0);for(int l=0;l<n;l++)for(int s:L[l]){int o=s<N0?s/4:F;if(M[l]>>o&1)b+=2;M[l]|=1u<<o;}for(int i=0;i<n;i++)for(int j=0;j<i;j++){int q=__builtin_popcount(M[i]&M[j]);if(q>1)b+=q-1;}return b;};
 auto use=[&](unsigned m){int col[3]={-1,-1,-1};int tot=0,cy=0;int ord[3],oc=0;for(int e=0;e<K;e++){if(col[e]>=0)continue;cy++;int x=N0+e;do{if(x>=N0){col[x-N0]=e;ord[oc++]=x-N0;}int y=nxt[x];if(y<N0&&(m>>(y/4)&1))y=(y&~3)|((y+3)&3);x=y;tot++;}while(x!=N0+e);}
  if(tot!=N)return false;if(K==2)return cy==2;if(cy==3)return true;return cy==1&&ord[1]==2;};
 auto score=[&](long lim){for(auto&l:L)for(size_t i=0;i<l.size();i++)nxt[l[i]]=l[(i+1)%l.size()];int par=K==2?(n&1):((n-1)&1);long k=0;for(unsigned m=0;m<(1u<<F);m++)if((__builtin_popcount(m)&1)==par&&use(m))if(++k>lim)return k;return k;};
 int starts=0,z=0;long mn=1e9;double sum=0;while(now()-t0<secs){vector<int> p(N0);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);for(int l=0;l<n;l++)L[l]=vector<int>(p.begin()+l*d,p.begin()+(l+1)*d);
  int b=bad();for(int t=0;t<400000&&b;t++){int a=R()%n,i=R()%d,e=R()%n,j=R()%d;swap(L[a][i],L[e][j]);int q=bad();if(q<=b||R()%1000<2)b=q;else swap(L[a][i],L[e][j]);}if(b)continue;
  // attach outer strands to K lines pairwise not sharing an octagon if possible
  bool ok=false;for(int t=0;t<300&&!ok;t++){auto sv=L;for(int e=0;e<K;e++){auto&l=L[R()%n];l.insert(l.begin()+R()%(l.size()+1),N0+e);}if(!bad())ok=true;else L=sv;}
  if(!ok){vector<int> q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),R);for(int e=0;e<K;e++){auto&l=L[q[e]];l.insert(l.begin()+R()%(l.size()+1),N0+e);}}
  int b0=bad();starts++;long cur=score(1e9);sum+=cur;int stall=0;while(cur&&stall<800&&now()-t0<secs){auto sv=L;if(R()%2){auto&l=L[R()%n];swap(l[R()%l.size()],l[R()%l.size()]);}else{int o=R()%F,x=4*o+R()%4,y=4*o+R()%4;for(auto&l:L)for(auto&s:l)if(s==x)s=y;else if(s==y)s=x;}stall++;if(bad()>b0){L=sv;continue;}long s=score(cur);if(s<=cur){if(s<cur)stall=0;cur=s;}else L=sv;}
  mn=min(mn,cur);z+=!cur;}
 printf("n=%d d=%d K=%d starts=%d mean=%.1f min=%ld zeros=%d\n",n,d,K,starts,starts?sum/starts:0,mn,z);fflush(stdout);}
