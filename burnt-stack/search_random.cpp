// Depth-first search over flip sequences from -I_n in which every flip raises Cibulka's potential by exactly 4/3
// (necessary for a solution with 3n/2 + 1 flips, n even). For n <= 32.
//
//   g++ -O3 -march=native -fopenmp -o search_random search_random.cpp     (needs AVX-512 VBMI)
//   ./search_random 20                     exhaustive (n = 20 takes about 40 seconds on 4 cores)
//   ./search_random 28 1700 11 11          1700 seconds of random 11-flip prefixes, each searched fully; seed 11
#include <bits/stdc++.h>
#include <immintrin.h>
using namespace std; typedef __m256i V; typedef uint32_t U; typedef uint64_t U6;
static int n; static V PERM[33],NEGM[33],SHL1,ONE; static U NM; 
static inline V flip(V x,int k){ V y=_mm256_permutexvar_epi8(PERM[k],x); return _mm256_sub_epi8(_mm256_xor_si256(y,NEGM[k]),NEGM[k]); }
struct St{V x;U A,B;int v;}; // A: adjacency bits i (i,i+1); B: anti-adjacency bits
static inline U eqm(V x,int v){return _mm256_movemask_epi8(_mm256_cmpeq_epi8(x,_mm256_set1_epi8(v)));}
static inline void ev(St&s){ V x=s.x,nx=_mm256_permutexvar_epi8(SHL1,x); U m=NM>>1;
  U A=_mm256_movemask_epi8(_mm256_cmpeq_epi8(nx,_mm256_add_epi8(x,ONE)))&m, B=_mm256_movemask_epi8(_mm256_cmpeq_epi8(nx,_mm256_sub_epi8(x,ONE)))&m;
  // values -1,+1 have difference 2, and 0 never occurs inside the stack, so these are the true adjacencies
  s.A=A;s.B=B; int a=__builtin_popcount(A),b=__builtin_popcount(B); int db=__builtin_popcount(A&~(A<<1)&~1u),dc=__builtin_popcount(B&~(B<<1)&~1u);
  U p=eqm(x,1),q=eqm(x,-1),one=p|q; int o=((q&1)&&!((A|B)&1))||(one&(A|(A<<1))), om=((p&1)&&!((A|B)&1))||(one&(B|(B<<1)));
  U bn=eqm(x,n),bm=eqm(x,-n); U last=1u<<(n-1); int l=(bn&last)!=0,lm=(bm&last)!=0; int ll=l&&(A&(last>>1)),llm=lm&&(B&(last>>1));
  s.v=3*(a-b)-(db-dc)+(o-om)+3*(l-lm)+(ll-llm); }
static int D; 
struct W{ U6 nodes=0; U6 prog[64]={}; int ks[80]; vector<vector<int>> sol; int best=0; 
 void dfs(const St&s,int d){ nodes++; 
  if(!s.B&&!(eqm(s.x,-n)>>(n-1)&1)){ // no anti-adjacency left: only forced joins remain
    St c=s;int e=d; prog[__builtin_popcount(c.A)+((eqm(c.x,n)>>(n-1))&1)]++;
    while(1){ if(e==D){ sol.push_back(vector<int>(ks,ks+D));
      _Pragma("omp critical(pr)") { printf("  FOUND n=%d:",n);for(int i=0;i<D;i++)printf(" %d",ks[i]);puts("");fflush(stdout);} return;} int t=(signed char)_mm256_extract_epi8(c.x,0); int k; if(t==-n)k=n; else{U m=eqm(c.x,1-t); if(!m)return; k=__builtin_ctz(m);} if(k==0)return; St f;f.x=flip(c.x,k);ev(f); if(f.v-c.v!=4)return; ks[e++]=k; c=f; prog[__builtin_popcount(c.A)+((eqm(c.x,n)>>(n-1))&1)]++; } }
  int t=(signed char)_mm256_extract_epi8(s.x,0); int k=0; if(t==-n)k=n; else{U m=eqm(s.x,1-t); if(m)k=__builtin_ctz(m);}
  St f; if(k>0){f.x=flip(s.x,k);ev(f);if(f.v-s.v==4){ks[d]=k;dfs(f,d+1);}}
  if((s.B|s.A)&1 || t==1 ){ for(U b=s.B;b;b&=b-1){int q=__builtin_ctz(b)+1; if(q==k)continue; f.x=flip(s.x,q);ev(f);if(f.v-s.v==4){ks[d]=q;dfs(f,d+1);}}
   if(k!=n){f.x=flip(s.x,n);ev(f);if(f.v-s.v==4){ks[d]=n;dfs(f,d+1);}} } }
};
static void init(){ for(int k=0;k<=32;k++){signed char r[32],m[32];for(int i=0;i<32;i++){r[i]=i<k?k-1-i:i;m[i]=i<k?-1:0;}PERM[k]=_mm256_loadu_si256((V*)r);NEGM[k]=_mm256_loadu_si256((V*)m);} signed char s[32];for(int i=0;i<32;i++)s[i]=min(i+1,31);SHL1=_mm256_loadu_si256((V*)s);ONE=_mm256_set1_epi8(1);NM=n==32?~0u:(1u<<n)-1;D=3*n/2+1;}
int main(int ac,char**av){ n=atoi(av[1]); double secs=ac>2?atof(av[2]):0; int cut=ac>3?atoi(av[3]):0; U6 seed=ac>4?atoll(av[4]):1; init(); signed char z[32]={};for(int i=0;i<n;i++)z[i]=-(i+1); for(int i=n;i<32;i++)z[i]=100; St r;r.x=_mm256_loadu_si256((V*)z);ev(r);
 W tot; auto t0=chrono::steady_clock::now(); auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}; U6 samples=0;
 #pragma omp parallel
 { W w; 
   if(secs==0){ // exhaustive, split at depth 4
     vector<pair<St,vector<int>>> L{{r,{}}}; for(int d=0;d<4;d++){vector<pair<St,vector<int>>>N;for(auto&p:L)for(int k=1;k<=n;k++){St f;f.x=flip(p.first.x,k);ev(f);if(f.v-p.first.v==4){auto q=p.second;q.push_back(k);N.push_back({f,q});}}L.swap(N);}
     #pragma omp for schedule(dynamic,1)
     for(size_t i=0;i<L.size();i++){copy(L[i].second.begin(),L[i].second.end(),w.ks);w.dfs(L[i].first,4);} }
   else { int id=0;
     #ifdef _OPENMP
     id=__builtin_ctz(1);
     #endif
     static atomic<int> cnt{0}; mt19937_64 g(seed*1000+cnt++); U6 sm=0; while(el()<secs){ St s=r;int d=0;for(;d<cut;d++){int ch[33],m=0;St fs[33];for(int k=1;k<=n;k++){St f;f.x=flip(s.x,k);ev(f);if(f.v-s.v==4){ch[m]=k;fs[m++]=f;}}if(!m)break;int j=g()%m;w.ks[d]=ch[j];s=fs[j];}if(d<cut)continue;sm++;w.dfs(s,d);}
     #pragma omp atomic
     samples+=sm; }
   #pragma omp critical
   {tot.nodes+=w.nodes;for(int i=0;i<64;i++)tot.prog[i]+=w.prog[i];for(auto&s:w.sol)tot.sol.push_back(s);} }
 printf("n=%d D=%d nodes=%llu samples=%llu time=%.1fs\n  a reached with a-=0:",n,D,(unsigned long long)tot.nodes,(unsigned long long)samples,el());for(int i=0;i<=n;i++)if(tot.prog[i])printf(" %d:%llu",i,(unsigned long long)tot.prog[i]);printf("\n  SOLUTIONS %zu\n",tot.sol.size());
 for(size_t i=0;i<tot.sol.size()&&i<20;i++){printf("  SOL");for(int k:tot.sol[i])printf(" %d",k);puts("");}}
