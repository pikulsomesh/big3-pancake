// 6-regular graph, rigid 6-valent vertices (cyclic order), smoothings a:(01)(23)(45) b:(12)(34)(50). minimise #one-cycle smoothings
#include <bits/stdc++.h>
using namespace std;int n;mt19937 R;typedef vector<int> V;
int st[2][6]={{1,0,3,2,5,4},{5,2,1,4,3,0}};
int cyc(const V&M,int S){static bool u[200];int N=6*n;fill(u,u+N,0);int c=0;for(int i=0;i<N;i++)if(!u[i]){c++;int x=i;do{u[x]=1;x=M[x];u[x]=1;int h=x/6;x=6*h+st[S>>h&1][x%6];}while(x!=i);}return c;}
int cnt(const V&M,int cap=1e9){int k=0;for(int S=0;S<1<<n&&k<cap;S++)k+=cyc(M,S)==1;return k;}
int mincut(const V&M){int b=99;for(int S=1;S<(1<<(n-1));S++){int c=0;for(int i=0;i<6*n;i++)if((S>>(i/6)&1)&&!(S>>(M[i]/6)&1))c++;b=min(b,c);}return b;}
bool cons(const V&M){vector<int> s(n,-1);s[0]=0;V q{0};while(q.size()){int h=q.back();q.pop_back();for(int i=0;i<6;i++){int y=M[6*h+i],k=y/6,t=(s[h]+i+y%6+1)&1;if(s[k]<0){s[k]=t;q.push_back(k);}else if(s[k]!=t)return false;}}return true;}
int main(int c,char**v){n=atoi(v[1]);double T=atof(v[2]);R.seed(atoi(v[3]));int C=atoi(v[4]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 int runs=0,hit=0;map<int,int> best;long evs=0;set<V> out;
 while(el()<T){V M(6*n);V o(6*n);do{iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);for(int i=0;i<6*n;i+=2){M[o[i]]=o[i+1];M[o[i+1]]=o[i];}}while(mincut(M)<C||cons(M));
  int f=cnt(M);double Te=0.15*f/2+0.5;int still=0;
  for(int it=0;it<6000&&f&&el()<T;it++){int a=R()%(6*n),b=R()%(6*n);int a2=M[a],b2=M[b];if(b==a||b==a2)continue;V K=M;K[a]=b;K[b]=a;K[a2]=b2;K[b2]=a2;if(a/6==b/6||a2/6==b2/6)if(C>=6)continue;
   double tp=max(0.2,0.05*f);int lim=f+tp*-log((R()%100000+1)/100001.0);int g=cnt(K,lim+1);evs++;if(g>lim)continue;if(mincut(K)<C||cons(K))continue;M=K;f=g;}
  runs++;best[f]++;if(!f){hit++;if(hit<=3){printf("FAIL n=%d:",n);for(int i=0;i<6*n;i++)if(M[i]>i)printf(" %d.%d-%d.%d",i/6,i%6,M[i]/6,M[i]%6);int mn=9,m2=0;for(int S=0;S<1<<n;S++){int q=cyc(M,S);if(q<mn)mn=q,m2=0;if(q==mn)m2++;}printf(" | min cycles %d by %d\n",mn,m2);}}}
 printf("n=%d cut>=%d runs %d fail %d evals %ld; final counts:",n,C,runs,hit,evs);for(auto&x:best)printf(" %d:%d",x.first,x.second);puts("");}
