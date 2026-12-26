// Exhaustive search for flip sequences from -I_n to I_n of length 3n/2 + 1 (n even, n <= 32).
//
//   g++ -O3 -march=native -fopenmp -o search_rotation search_rotation.cpp     (needs AVX-512 VBMI)
//   ./search_rotation 22                                                      (a few minutes on 4 cores)
//
// Every flip must raise Cibulka's potential v by exactly 4/3 (a "tight" flip), since 3n/2 + 1 equals his bound.
// The flips of a solution multiply to -1, which commutes with everything, so every rotation of a solution is a
// solution. Two consequences are used: some flip must be a full flip, so the first one may be assumed full; and
// every contiguous piece of a solution, started from -I_n, must itself be tight. Every flip length is tried.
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
static int D; static atomic<U6> prefixes{0};
struct W{ U6 nodes=0; U6 dep[80]={}; int ks[80]; St st[80][80]; vector<vector<int>> sol; bool rnd=false; mt19937_64 g; double tlim=1e18; chrono::steady_clock::time_point t0; bool stop=false;
 // st[d][i]: state after flips i..d-1 from -I, i<=d
 bool push(int d,int k){ const St*s=st[d]; St*t=st[d+1]; for(int i=0;i<=d;i++){ t[i].x=flip(s[i].x,k); ev(t[i]); if(t[i].v-s[i].v!=4) return false; } ks[d]=k; t[d+1]=st[0][0]; return true; }
 void dfs(int d,int lim=99){ nodes++; dep[d]++; if((nodes&0xfffff)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tlim)stop=true; if(stop)return;
  if(d==D){ sol.push_back(vector<int>(ks,ks+D)); _Pragma("omp critical(pr)") {printf("%d:",n);for(int i=0;i<D;i++)printf(" %d",ks[i]);puts("");fflush(stdout);} return; }
  if(d==lim){ out.push_back(vector<int>(ks,ks+d)); return; }
  for(int k=1;k<=n;k++) if(push(d,k)) dfs(d+1,lim); }
 vector<vector<int>> out;
};
static void init(){ for(int k=0;k<=32;k++){signed char r[32],m[32];for(int i=0;i<32;i++){r[i]=i<k?k-1-i:i;m[i]=i<k?-1:0;}PERM[k]=_mm256_loadu_si256((V*)r);NEGM[k]=_mm256_loadu_si256((V*)m);} signed char s[32];for(int i=0;i<32;i++)s[i]=min(i+1,31);SHL1=_mm256_loadu_si256((V*)s);ONE=_mm256_set1_epi8(1);NM=n==32?~0u:(1u<<n)-1;D=3*n/2+1;}
int main(int ac,char**av){ n=atoi(av[1]); double secs=ac>2?atof(av[2]):1e18; init(); signed char z[32];for(int i=0;i<32;i++)z[i]=i<n?-(i+1):100; St r;r.x=_mm256_loadu_si256((V*)z);ev(r);
 auto t0=chrono::steady_clock::now(); static W w0; w0.st[0][0]=r;w0.t0=t0; w0.push(0,n); w0.dfs(1,6); auto P=w0.out; mt19937_64 g(ac>3?atoi(av[3]):1); shuffle(P.begin(),P.end(),g); U6 nodes=0,sols=0;size_t done=0; U6 dep[80]={};
 #pragma omp parallel
 { auto w=make_unique<W>(); w->t0=t0;w->tlim=secs;w->st[0][0]=r;
  #pragma omp for schedule(dynamic,1)
  for(size_t i=0;i<P.size();i++){ if(w->stop)continue; for(int d=0;d<(int)P[i].size();d++)w->push(d,P[i][d]); w->dfs(P[i].size()); if(!w->stop){
   #pragma omp atomic
   done++; } }
  #pragma omp critical
  {nodes+=w->nodes;sols+=w->sol.size();for(int i=0;i<80;i++)dep[i]+=w->dep[i];} }
 fprintf(stderr,"n=%d D=%d prefixes %zu/%zu nodes %llu words starting with a full flip: %llu time %.1f\n depth:",n,D,done,P.size(),(unsigned long long)nodes,(unsigned long long)sols,chrono::duration<double>(chrono::steady_clock::now()-t0).count()); for(int i=0;i<=D;i++)fprintf(stderr," %llu",(unsigned long long)dep[i]);fputs("\n",stderr);}
