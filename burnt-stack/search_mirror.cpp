// Search for mirror-symmetric flip sequences from -I_n to I_n of length D = 3n/2 + 1, for n = 2 mod 4, n <= 32.
//
//   g++ -O3 -march=native -fopenmp -o search_mirror search_mirror.cpp     (needs AVX-512 VBMI)
//   ./search_mirror 30                                                    (about 20 seconds on 4 cores)
//
// Every flip must raise Cibulka's potential v by exactly 4/3 (a "tight" flip), since 3n/2 + 1 equals his bound.
// The flips multiply to -1, which commutes with everything, so every rotation of a solution is a solution, and so
// is its reversal. Hence every contiguous piece of a solution, started from -I_n, must itself be tight.
// The search grows words p_d..p_1 C p_1..p_d from the centre (C = n or n-1), checks all pieces, and closes with C.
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
static int D; static St R0; static int H; static atomic<long> found{0};
struct W{ U6 nodes=0,dep[64]={}; int p[64]; int C; vector<vector<int>> out; int lim=99; chrono::steady_clock::time_point t0; double tl=1e18; bool stop=false;
 St st[40][80];   // st[d]: states of all 2d+2 start points (incl. empty) of the centred word k_d..k_1 C k_1..k_d ; index j = letters skipped from the right end
 bool step(const St&a,int k,St&o){int v0=a.v;o.x=flip(a.x,k);ev(o);return o.v-v0==4;}
 // st[d][j] = -I followed by the last j letters, j=0..2d+1
 bool push(int d,int k){ int L=2*d+1; const St*s=st[d];St*t=st[d+1]; t[0]=R0; for(int j=L;j>=0;j--) if(!step(s[j],k,t[j+1]))return false; p[d+1]=k;
   St z=R0; if(!step(z,k,z))return false; for(int i=d;i>=1;i--)if(!step(z,p[i],z))return false; if(!step(z,C,z))return false; for(int i=1;i<=d+1;i++)if(!step(z,p[i],z))return false; t[L+2]=z; return true; }
 void dfs(int d){ nodes++;dep[d]++; if((nodes&0xffff)==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>tl)stop=true; if(stop)return;
  if(d==lim){out.push_back(vector<int>(p+1,p+d+1));return;}
  if(d==H){ St f; if(step(st[d][2*d+1],C,f)&&f.v==-R0.v){ // potential maximal: check sorted
      signed char q[32];_mm256_storeu_si256((V*)q,f.x);for(int i=0;i<n;i++)if(q[i]!=i+1)return; found++;
      _Pragma("omp critical(pr)"){printf("%d:",n);for(int i=d;i>=1;i--)printf(" %d",p[i]);printf(" %d",C);for(int i=1;i<=d;i++)printf(" %d",p[i]);printf(" %d\n",C);fflush(stdout);} } return; }
  for(int k=1;k<=n;k++) if(push(d,k)) dfs(d+1); }
};
static void init(){ for(int k=0;k<=32;k++){signed char r[32],m[32];for(int i=0;i<32;i++){r[i]=i<k?k-1-i:i;m[i]=i<k?-1:0;}PERM[k]=_mm256_loadu_si256((V*)r);NEGM[k]=_mm256_loadu_si256((V*)m);} signed char s[32];for(int i=0;i<32;i++)s[i]=min(i+1,31);SHL1=_mm256_loadu_si256((V*)s);ONE=_mm256_set1_epi8(1);NM=n==32?~0u:(1u<<n)-1;D=3*n/2+1;}
int main(int ac,char**av){ n=atoi(av[1]); double secs=ac>2?atof(av[2]):1e18; init(); if(D%2){puts("D odd");return 0;} H=(D-2)/2; signed char z[32];for(int i=0;i<32;i++)z[i]=i<n?-(i+1):100; R0.x=_mm256_loadu_si256((V*)z);ev(R0);
 auto t0=chrono::steady_clock::now(); for(int C:{n,n-1}){ auto w0=make_unique<W>(); auto setup=[&](W&w){w.C=C;w.t0=t0;w.tl=secs;w.st[0][0]=R0;return w.step(R0,C,w.st[0][1]);}; if(!setup(*w0)){printf("# centre %d not tight\n",C);continue;}
  w0->lim=min(4,H-1); w0->dfs(0); auto P=w0->out; mt19937_64 g(ac>3?atoi(av[3]):1);shuffle(P.begin(),P.end(),g); U6 nodes=0,dep[64]={};size_t done=0;
  #pragma omp parallel
  { auto w=make_unique<W>(); setup(*w);
   #pragma omp for schedule(dynamic,1)
   for(size_t i=0;i<P.size();i++){ if(w->stop)continue; bool ok=true;for(int d=0;d<(int)P[i].size();d++)ok&=w->push(d,P[i][d]); w->dfs(P[i].size()); if(!w->stop){
    #pragma omp atomic
    done++;} }
   #pragma omp critical
   {nodes+=w->nodes;for(int i=0;i<64;i++)dep[i]+=w->dep[i];} }
  fprintf(stderr,"n=%d D=%d centre %d prefixes %zu/%zu nodes %llu found %ld time %.1f depth:",n,D,C,done,P.size(),(unsigned long long)nodes,found.load(),chrono::duration<double>(chrono::steady_clock::now()-t0).count());for(int i=0;i<=H;i++)fprintf(stderr," %llu",(unsigned long long)dep[i]);fputs("\n",stderr);} }
