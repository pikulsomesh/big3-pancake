// Big-3 pancake network: symmetric Hamilton cycle search in a quotient graph.
//
// Let g be a relabelling of the pancake values with disjoint cycles of pairwise coprime
// lengths c1,...,cm (c1+...+cm = n), so g has order h = c1*...*cm. Relabelling commutes with
// flips and never fixes a stack, so the stacks fall into N = n!/h orbits, and the flips act on
// the orbits. Factor group lemma: if a flip word w is a Hamilton cycle on the orbits, and its
// net effect on a stack is a relabelling that generates <g>, then w repeated h times is a
// Hamilton cycle of the full network.
//
// The search is the bracelet-gluing search of hamsearch.c, run on orbits: start from the
// A/B cycles and switch gluing cycles (B C)^(n-1) on or off, evaluating each switch exactly
// with treaps. When it is stuck, or the net relabelling is not a generator, it makes some
// sideways switches (cycle count unchanged) and carries on.
//
// Usage: ./symsearch c1,c2,...,cm seed max_passes out.txt      e.g. ./symsearch 5,7 1 40 w.txt
// The output file holds w. Its first line is "n h", its second line is w in digits 0/1/2.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, N, h, m;         // N = number of orbits, h = order of g, m = number of value classes
static int len_[16], base[16]; // class c holds the values base[c] .. base[c]+len_[c]-1
static int cls[16];            // class of each value
static int *nb;                // nb[3*v+f] = orbit reached from orbit v by flip f
static unsigned char *mflip;   // the flip at v that is NOT in the current 2-factor
static int fl[3];

// ---------- orbits ----------
// An orbit's representative has, in every class, its first (topmost) value equal to base[c].
static int64_t fact[21];
static int64_t arrangements(const int *cnt){ int t=0; for(int c=0;c<m;c++) t+=cnt[c];
  int64_t r=fact[t]; for(int c=0;c<m;c++) r/=fact[cnt[c]]; return r; }
// Rank of the orbit of p. off[c] receives the shift taking the representative to p in class c.
static int rank_orbit(const int *p,int *off){
  int cnt[16], sub[16][16], k[16]={0}; memcpy(cnt,len_,sizeof cnt);
  int64_t r=0;
  for(int i=0;i<n;i++){ int c=cls[p[i]];
    for(int d=0;d<c;d++) if(cnt[d]){ cnt[d]--; r+=arrangements(cnt); cnt[d]++; }
    cnt[c]--; int v=p[i]-base[c]; if(!k[c]) off[c]=v;
    sub[c][k[c]++]=(v-off[c]+len_[c])%len_[c]; }
  for(int c=0;c<m;c++){ int l=len_[c]; int64_t q=0;
    for(int i=1;i<l;i++){ int s=0; for(int j=i+1;j<l;j++) s+=sub[c][j]<sub[c][i]; q+=s*fact[l-1-i]; }
    r=r*fact[l-1]+q; }
  return (int)r; }
static void unrank_orbit(int64_t r,int *p){
  int sub[16][16], cnt[16], k[16]={0};
  for(int c=m-1;c>=0;c--){ int l=len_[c]; int64_t q=r%fact[l-1]; r/=fact[l-1];
    int used[16]={0}; sub[c][0]=0; used[0]=1;
    for(int i=1;i<l;i++){ int s=q/fact[l-1-i]; q%=fact[l-1-i];
      for(int v=0;v<l;v++) if(!used[v] && s--==0){ sub[c][i]=v; used[v]=1; break; } } }
  memcpy(cnt,len_,sizeof cnt);
  for(int i=0;i<n;i++) for(int c=0;c<m;c++) if(cnt[c]){ cnt[c]--; int64_t a=arrangements(cnt);
    if(r<a){ p[i]=base[c]+sub[c][k[c]++]; break; } r-=a; cnt[c]++; } }
static void flip(int *p,int k){ for(int i=0,j=k-1;i<j;i++,j--){ int t=p[i]; p[i]=p[j]; p[j]=t; } }

// ---------- treap ----------
static int *L,*R,*P,*SZ; static unsigned *PR; static unsigned char *RV;
static uint64_t rs=88172645463325252ULL;
static unsigned rnd(){ rs^=rs<<13; rs^=rs>>7; rs^=rs<<17; return (unsigned)rs; }
static inline int sz(int t){ return t<0?0:SZ[t]; }
static inline void push(int t){ if(t>=0&&RV[t]){ int a=L[t]; L[t]=R[t]; R[t]=a; if(L[t]>=0) RV[L[t]]^=1; if(R[t]>=0) RV[R[t]]^=1; RV[t]=0; } }
static inline void upd(int t){ SZ[t]=1+sz(L[t])+sz(R[t]); if(L[t]>=0)P[L[t]]=t; if(R[t]>=0)P[R[t]]=t; }
static int merge(int a,int b){ if(a<0){ if(b>=0)P[b]=-1; return b;} if(b<0){P[a]=-1; return a;}
  if(PR[a]>PR[b]){ push(a); R[a]=merge(R[a],b); upd(a); P[a]=-1; return a; }
  else { push(b); L[b]=merge(a,L[b]); upd(b); P[b]=-1; return b; } }
static void split(int t,int k,int *a,int *b){ // first k into a
  if(t<0){*a=*b=-1;return;} push(t);
  if(sz(L[t])<k){ int x,y; split(R[t],k-sz(L[t])-1,&x,&y); R[t]=x; upd(t); P[t]=-1; *a=t; *b=y; if(y>=0)P[y]=-1; }
  else { int x,y; split(L[t],k,&x,&y); L[t]=y; upd(t); P[t]=-1; *a=x; *b=t; if(x>=0)P[x]=-1; } }
static int stk[256];
static int rootpos(int v,int *pos){ // returns root, sets position
  int k=0,u=v; while(u>=0){ stk[k++]=u; u=P[u]; }
  for(int i=k-1;i>=0;i--) push(stk[i]);
  int p=sz(L[v]); u=v; while(P[u]>=0){ int q=P[u]; if(R[q]==u) p+=sz(L[q])+1; u=q; }
  *pos=p; return u; }
static int seq_first(int t){ while(1){ push(t); if(L[t]<0) return t; t=L[t]; } }

// ---------- words ----------
static int wl[2]; static unsigned char ws[2][64]; // (B C)^(n-1) and (C B)^(n-1)
static int slack=0;                               // 1 also accepts switches that keep the count

static long ncomp;
// build initial treaps from current 2-factor
static void build_all(){
  char *vis=calloc(N,1); ncomp=0;
  for(int i=0;i<N;i++){L[i]=R[i]=P[i]=-1;SZ[i]=1;RV[i]=0;PR[i]=rnd();}
  for(int s=0;s<N;s++) if(!vis[s]){
    int prev=-1,u=s,t=-1;
    do{ vis[u]=1; t=merge(t,u); int a=-1,b=-1;
        for(int g=0;g<3;g++) if(g!=mflip[u]){ if(a<0)a=nb[3*(size_t)u+g]; else b=nb[3*(size_t)u+g]; }
        int nx=(a!=prev)?a:b; // the 2-factor neighbour that is not prev
        prev=u; u=nx; } while(u!=s);
    ncomp++; }
  free(vis); }

// ---------- move evaluation ----------
#define MAXK 32
static int cv[2*MAXK+2], cg[2*MAXK+2];
static int tryword(int v,int w){
  int len=wl[w]; unsigned char *g=ws[w]; int u=v; if(len<2||len>2*MAXK) return 0;
  for(int i=0;i<len;i++){ int isM=(mflip[u]==g[i]); if(isM!=(i&1)) return 0; cv[i]=u; cg[i]=g[i]; u=nb[3*u+g[i]]; }
  if(u!=v) return 0;
  for(int i=0;i<len;i++) for(int j=i+1;j<len;j++) if(cv[i]==cv[j]) return 0;
  int k=len/2; // F edges: (cv[2i],cv[2i+1]) ; new M edges: (cv[2i+1],cv[2i+2])
  // endpoints = all cv; get root & pos
  int root[2*MAXK], pos[2*MAXK];
  for(int i=0;i<len;i++) root[i]=rootpos(cv[i],&pos[i]);
  // distinct comps
  int comps[MAXK], nc=0;
  for(int i=0;i<len;i++){ int f=0; for(int j=0;j<nc;j++) if(comps[j]==root[i]) f=1; if(!f) comps[nc++]=root[i]; }
  // for each comp, cuts (edge after position c, mod s)
  // segment structure: for each endpoint, find its segment's other end via sorted cuts.
  // Represent each endpoint by index i; cut for F edge e (i=2e,2e+1).
  int segother[2*MAXK]; // index of endpoint at other end of its path
  for(int c=0;c<nc;c++){
    int s=SZ[comps[c]];
    int cuts[MAXK], cl[MAXK], cr[MAXK], m=0; // cut position, endpoint idx at left(pos c) and right(pos c+1)
    for(int e=0;e<k;e++){ int a=2*e,b=2*e+1; if(root[a]!=comps[c]) continue;
      int pa=pos[a],pb=pos[b],cpos,li,ri;
      if(pb==pa+1){cpos=pa;li=a;ri=b;} else if(pa==pb+1){cpos=pb;li=b;ri=a;}
      else if(pa==s-1&&pb==0){cpos=s-1;li=a;ri=b;} else if(pb==s-1&&pa==0){cpos=s-1;li=b;ri=a;}
      else return 0; // shouldn't happen
      cuts[m]=cpos; cl[m]=li; cr[m]=ri; m++; }
    // sort by cut
    for(int i=1;i<m;i++){ int j=i; while(j>0&&cuts[j-1]>cuts[j]){ int t; t=cuts[j];cuts[j]=cuts[j-1];cuts[j-1]=t; t=cl[j];cl[j]=cl[j-1];cl[j-1]=t; t=cr[j];cr[j]=cr[j-1];cr[j-1]=t; j--; } }
    for(int i=0;i<m;i++){ int j=(i+1)%m; // segment from cr[i] to cl[j]
      segother[cr[i]]=cl[j]; segother[cl[j]]=cr[i]; }
  }
  // new edge partner: for i odd -> i+1, i even -> i-1 (cyclic)
  char seen[2*MAXK]; memset(seen,0,len);
  int ncyc=0;
  for(int i=0;i<len;i++) if(!seen[i]){ ncyc++; int x=i;
    do{ seen[x]=1; int y=segother[x]; seen[y]=1; int z=(y&1)?(y+1)%len:(y-1+len)%len; x=z; } while(!seen[x]); }
  if(ncyc>=nc+slack) return 0;
  // ---- apply ----
  // split each comp into segments (treaps) keyed by endpoints
  int segT[2*MAXK]; // treap for segment starting (in sequence order) at endpoint idx
  
  for(int c=0;c<nc;c++){
    int t=comps[c]; int s=SZ[t];
    // rotate so sequence starts at some segment start: pick endpoint r = right end of max cut.
    int cuts[MAXK], cr[MAXK], mc=0;
    for(int e=0;e<k;e++){ int a=2*e,b=2*e+1; if(root[a]!=t) continue; int pa=pos[a],pb=pos[b],cpos,ri;
      if(pb==pa+1){cpos=pa;ri=b;} else if(pa==pb+1){cpos=pb;ri=a;} else if(pa==s-1&&pb==0){cpos=s-1;ri=b;} else {cpos=s-1;ri=a;}
      cuts[mc]=cpos; cr[mc]=ri; mc++; }
    for(int i=1;i<mc;i++){ int j=i; while(j>0&&cuts[j-1]>cuts[j]){ int x; x=cuts[j];cuts[j]=cuts[j-1];cuts[j-1]=x; x=cr[j];cr[j]=cr[j-1];cr[j-1]=x; j--; } }
    int a,b; int off=(cuts[mc-1]+1)%s; split(t,off,&a,&b); t=merge(b,a);
    // new cut positions shifted
    // segments in order: start at cr[mc-1], then cr[0], cr[1], ...
    int order[MAXK]; order[0]=cr[mc-1]; for(int i=0;i<mc-1;i++) order[i+1]=cr[i];
    int lens[MAXK];
    // compute lengths: segment 0 from cuts[mc-1]+1 to cuts[0] (wrapping), segment i (1..mc-1) from cuts[i-1]+1 to cuts[i]
    lens[0]= (cuts[0] - cuts[mc-1] + s) % s; if(mc==1) lens[0]=s;
    for(int i=1;i<mc;i++) lens[i]=cuts[i]-cuts[i-1];
    for(int i=0;i<mc;i++){ int x,y; if(i<mc-1){ split(t,lens[i],&x,&y); t=y; } else { x=t; } segT[order[i]]=x; segT[segother[order[i]]]=x; }
  }
  // update mflip
  for(int e=0;e<k;e++){ int a=cv[2*e],b=cv[2*e+1]; mflip[a]=cg[2*e]; mflip[b]=cg[2*e]; }
  // rebuild cycles
  memset(seen,0,len);
  for(int i=0;i<len;i++) if(!seen[i]){ int t=-1; int x=i;
    do{ seen[x]=1; int y=segother[x]; seen[y]=1; int seg=segT[x];
        // orientation: does seg sequence start at x?
        int f=seq_first(seg);
        if(f!=cv[x]){ RV[seg]^=1; }
        t=merge(t,seg);
        int z=(y&1)?(y+1)%len:(y-1+len)%len; x=z; } while(!seen[x]); }
  ncomp += ncyc-nc;
  return 1; }

static int gcd(int a,int b){ return b?gcd(b,a%b):a; }
// Walk the 2-factor from orbit 0. Returns the number of orbits on that cycle, and the order of
// the net relabelling in *order. Writes the flips to o if o is not NULL.
static int64_t walk(int *order,FILE *o){
  int p[16], q[16], off[16]={0}, u=0, in=-1; int64_t cnt=0; unrank_orbit(0,p);
  do{ int f=0; while(f==mflip[u]||f==in) f++; // the 2-factor flip we did not arrive by
      if(o) fputc('0'+f,o);
      flip(p,fl[f]); u=nb[3*(size_t)u+f]; in=f; cnt++; } while(u!=0);
  if(rank_orbit(p,off)!=0){ fprintf(stderr,"internal error: walk left its orbit\n"); exit(2); }
  // p must be a relabelling of the start: shift off[c] in class c
  unrank_orbit(0,q); *order=1;
  for(int i=0;i<n;i++){ int c=cls[q[i]]; if(p[i]!=base[c]+(q[i]-base[c]+off[c])%len_[c]){ fprintf(stderr,"internal error: not a relabelling\n"); exit(2); } }
  for(int c=0;c<m;c++) *order*=len_[c]/gcd(off[c],len_[c]); // lengths are pairwise coprime
  return cnt; }

int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: symsearch c1,c2,... seed max_passes out.txt\n"); return 2; }
  h=1; for(char *s=strtok(argv[1],",");s;s=strtok(NULL,",")){ int l=atoi(s); base[m]=n; len_[m]=l;
    if(l<1||n+l>14||gcd(h,l)!=1){ fprintf(stderr,"cycle lengths must be pairwise coprime, n <= 14\n"); return 2; }
    for(int i=0;i<l;i++) cls[n+i]=m;
    n+=l; h*=l; m++; }
  rs^=atoi(argv[2])*2654435761ULL; for(int i=0;i<10;i++) rnd();
  int maxpass=atoi(argv[3]);
  fact[0]=1; for(int i=1;i<21;i++) fact[i]=fact[i-1]*i;
  if(fact[n]/h>INT32_MAX/3){ fprintf(stderr,"too many orbits\n"); return 2; }
  N=fact[n]/h; size_t Z=N;
  for(int f=0;f<3;f++) fl[f]=n-f;
  nb=malloc(12*Z); mflip=malloc(Z);
  for(int r=0;r<N;r++){ int p[16],off[16]; unrank_orbit(r,p);
    for(int f=0;f<3;f++){ flip(p,fl[f]); int s=rank_orbit(p,off); flip(p,fl[f]);
      if(s==r){ fprintf(stderr,"flip %d maps orbit %d to itself: this symmetry is not supported\n",f,r); return 2; }
      nb[3*(size_t)r+f]=s; }
    mflip[r]=2; }
  for(int w=0;w<2;w++){ wl[w]=2*(n-1); for(int i=0;i<wl[w];i++) ws[w][i]=1+((i+w)&1); }
  L=malloc(4*Z);R=malloc(4*Z);P=malloc(4*Z);SZ=malloc(4*Z);PR=malloc(4*Z);RV=malloc(Z);
  int *ord=malloc(4*Z); for(int i=0;i<N;i++) ord[i]=i;
  build_all();
  fprintf(stderr,"n=%d h=%d orbits=%d initial cycles=%ld\n",n,h,N,ncomp);
  clock_t t0=clock(); int order=0;
  for(int pass=1;pass<=maxpass;pass++){
    long before=ncomp;
    for(int i=N-1;i>0;i--){ int j=rnd()%(i+1); int t=ord[i];ord[i]=ord[j];ord[j]=t; }
    for(int i=0;i<N && ncomp>1;i++) for(int w=0;w<2;w++) if(tryword(ord[i],w)) break;
    fprintf(stderr,"pass %d cycles %ld (%.1fs)\n",pass,ncomp,(double)(clock()-t0)/CLOCKS_PER_SEC);
    if(ncomp==1){ walk(&order,NULL); fprintf(stderr,"  one cycle on orbits, net relabelling has order %d of %d\n",order,h); if(order==h) break; }
    if(ncomp==1 || ncomp==before){ // sideways switches
      int done=0, want=ncomp==1?1:5+rnd()%20; slack=1;
      for(int t=0;t<100000 && done<want;t++) done+=tryword(rnd()%N,rnd()&1);
      slack=0; } }
  int64_t cnt=walk(&order,NULL); int ok=cnt==N&&order==h;
  printf("n=%d symmetry=%d orbits=%d final_cycles=%ld on_cycle=%ld net_order=%d lifts=%s\n",n,h,N,ncomp,(long)cnt,order,ok?"YES":"no");
  if(ok){ FILE *o=fopen(argv[4],"w"); if(!o){ perror(argv[4]); return 2; } fprintf(o,"%d %d\n",n,h); walk(&order,o); fputc('\n',o); if(fclose(o)){ perror(argv[4]); return 2; } }
  return !ok; }
