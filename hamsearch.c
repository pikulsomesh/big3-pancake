// Big-3 pancake network: Hamilton cycle search by exact 2-factor merging.
// Vertices: permutations of {0..n-1}; generators: reverse top n, n-1, n-2 (labels 0,1,2).
// State: a 2-factor F (each vertex has one "matching" edge label mflip[v], the other two are F).
// Moves: switch an alternating cycle (F,M,F,M,...) given by a relator word; accept if the
// number of cycles among the touched components strictly decreases (exactly evaluated using
// implicit treaps with reversal, which give each vertex's position along its cycle).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

static int n, N; static int initm=0;
static int *nb;          // nb[3*v+g]
static unsigned char *mflip;

// ---------- permutations ----------
static int fact[13];
static int rank_perm(const int *p){ int r=0; for(int i=0;i<n;i++){int c=0; for(int j=i+1;j<n;j++) if(p[j]<p[i]) c++; r+=c*fact[n-1-i];} return r; }
static void unrank(int r,int *p){ int used[16]={0}; for(int i=0;i<n;i++){int f=fact[n-1-i]; int c=r/f; r%=f; for(int j=0;j<n;j++) if(!used[j]){ if(c==0){p[i]=j;used[j]=1;break;} c--; } } }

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
static int seq_last(int t){ while(1){ push(t); if(R[t]<0) return t; t=R[t]; } }

// ---------- words ----------
static int nw; static int *wl; static unsigned char **ws;

static long ncomp;
// build initial treaps from current 2-factor
static void build_all(){
  char *vis=calloc(N,1); ncomp=0;
  for(int i=0;i<N;i++){L[i]=R[i]=P[i]=-1;SZ[i]=1;RV[i]=0;PR[i]=rnd();}
  for(int s=0;s<N;s++) if(!vis[s]){
    int prev=-1,u=s,t=-1;
    do{ vis[u]=1; t=merge(t,u); int nx=-1;
        for(int g=0;g<3;g++) if(g!=mflip[u]){ int w=nb[3*u+g]; if(w!=prev && !(prev<0 && nx>=0)){ nx=w; if(prev>=0) break; } }
        // choose next: the F-neighbour that is not prev
        { int a=-1,b=-1; for(int g=0;g<3;g++) if(g!=mflip[u]){ if(a<0)a=nb[3*u+g]; else b=nb[3*u+g]; } nx = (a!=prev)?a:b; }
        prev=u; u=nx; } while(u!=s);
    ncomp++; }
  free(vis); }


static int predmode=0;
static int allowed(int v){ if(!predmode) return 1; int p[16]; unrank(v,p); int x=p[n-1]; int m=n-1; // values 0..n-1, top circle p[0..n-2]
  int pos[16]; for(int i=0;i<m;i++) pos[p[i]]=i;
  if(predmode==1){ if(x==n-1) return 1; int a=pos[n-1]; int l=p[(a+m-1)%m], r=p[(a+1)%m]; return (l==n-2||r==n-2); }
  if(predmode==2){ // values > x form a contiguous block in the circle
    int cnt=0; for(int i=0;i<m;i++){ int u=p[i]>x, w=p[(i+1)%m]>x; if(u!=w) cnt++; } return cnt<=2; }
  if(predmode==3){ // values > x form a contiguous block in sorted (monotone) order
    int k=n-1-x; if(k<=1) return 1; int s=pos[x+1]; int dir= (p[(s+1)%m]==x+2)?1:((p[(s+m-1)%m]==x+2)?-1:0); if(!dir) return 0;
    for(int j=0;j<k;j++) if(p[((s+dir*j)%m+m)%m]!=x+1+j) return 0; return 1; }
  if(predmode==5){ // values > x form a contiguous block that is unimodal (peak at n-1 in 0-indexing)
    int k=n-1-x; if(k<=1) return 1; int cnt=0,start=-1; for(int i=0;i<m;i++){ int u=p[i]>x, w=p[(i+1)%m]>x; if(u!=w){ cnt++; if(w) start=(i+1)%m; } } if(cnt>2) return 0;
    int seq[16]; for(int j=0;j<k;j++) seq[j]=p[(start+j)%m];
    int j=0; while(j+1<k && seq[j+1]>seq[j]) j++; while(j+1<k && seq[j+1]<seq[j]) j++; return j==k-1; }
  return 1; }
// ---------- move evaluation ----------
#define MAXK 32
static int cv[2*MAXK+2], cg[2*MAXK+2];
static int tryword(int v,int w){
  int len=wl[w]; unsigned char *g=ws[w]; int u=v;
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
  if(ncyc>=nc) return 0;
  // ---- apply ----
  // split each comp into segments (treaps) keyed by endpoints
  int segT[2*MAXK]; // treap for segment starting (in sequence order) at endpoint idx
  int segEnd[2*MAXK];
  for(int c=0;c<nc;c++){
    int t=comps[c]; int s=SZ[t];
    // gather endpoints of this comp with positions
    int ids[2*MAXK], m=0; for(int i=0;i<len;i++) if(root[i]==t) ids[m++]=i;
    // rotate so sequence starts at some segment start: pick endpoint r = right end of max cut.
    // simpler: find max position among "right ends" -> compute cut list again
    int cuts[MAXK], cr[MAXK], mc=0;
    for(int e=0;e<k;e++){ int a=2*e,b=2*e+1; if(root[a]!=t) continue; int pa=pos[a],pb=pos[b],cpos,ri;
      if(pb==pa+1){cpos=pa;ri=b;} else if(pa==pb+1){cpos=pb;ri=a;} else if(pa==s-1&&pb==0){cpos=s-1;ri=b;} else {cpos=s-1;ri=a;}
      cuts[mc]=cpos; cr[mc]=ri; mc++; }
    for(int i=1;i<mc;i++){ int j=i; while(j>0&&cuts[j-1]>cuts[j]){ int x; x=cuts[j];cuts[j]=cuts[j-1];cuts[j-1]=x; x=cr[j];cr[j]=cr[j-1];cr[j-1]=x; j--; } }
    int a,b; int off=(cuts[mc-1]+1)%s; split(t,off,&a,&b); t=merge(b,a);
    // new cut positions shifted
    int prevc=-1;
    for(int i=0;i<mc;i++){ int ci=(i+mc-1)%mc; } // no-op
    // segments in order: start at cr[mc-1], then cr[0], cr[1], ...
    int order[MAXK]; order[0]=cr[mc-1]; for(int i=0;i<mc-1;i++) order[i+1]=cr[i];
    int lens[MAXK];
    for(int i=0;i<mc;i++){ int nextcut = (i<mc-1)? cuts[i] : cuts[mc-1]; // segment i ends at cut index
      int start = (i==0)? (cuts[mc-1]+1)%s : (cuts[i-1]+1)%s; int end = (i==0)? cuts[0] : (i<mc-1? cuts[i] : cuts[mc-1]);
      (void)nextcut; (void)start; (void)end; }
    // compute lengths: segment 0 from cuts[mc-1]+1 to cuts[0] (wrapping), segment i (1..mc-1) from cuts[i-1]+1 to cuts[i]
    lens[0]= (cuts[0] - cuts[mc-1] + s) % s; if(mc==1) lens[0]=s;
    for(int i=1;i<mc;i++) lens[i]=cuts[i]-cuts[i-1];
    for(int i=0;i<mc;i++){ int x,y; if(i<mc-1){ split(t,lens[i],&x,&y); t=y; } else { x=t; } segT[order[i]]=x; segEnd[order[i]]=segother[order[i]]; segT[segother[order[i]]]=x; }
    (void)prevc; (void)ids;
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
  ncomp -= (nc-ncyc);
  return 1; }

int main(int argc,char**argv){
  n=atoi(argv[1]); const char *wf=argv[2]; unsigned seed=argc>3?atoi(argv[3]):1; double tlimit=argc>4?atof(argv[4]):1e9;
  const char *outf=argc>5?argv[5]:NULL;
  rs^=seed*2654435761ULL; if(getenv("INITM")) initm=atoi(getenv("INITM")); if(getenv("PRED")) predmode=atoi(getenv("PRED")); for(int i=0;i<10;i++) rnd();
  fact[0]=1; for(int i=1;i<13;i++) fact[i]=fact[i-1]*i; N=fact[n];
  nb=malloc(sizeof(int)*3*N); mflip=malloc(N);
  int p[16],q[16]; int fl[3]={n,n-1,n-2};
  for(int r=0;r<N;r++){ unrank(r,p); for(int g=0;g<3;g++){ memcpy(q,p,sizeof(int)*n); for(int i=0;i<fl[g]/2;i++){int t=q[i];q[i]=q[fl[g]-1-i];q[fl[g]-1-i]=t;} nb[3*r+g]=rank_perm(q);} mflip[r]=initm; }
  FILE *f=fopen(wf,"r"); fscanf(f,"%d",&nw); wl=malloc(sizeof(int)*nw); ws=malloc(sizeof(void*)*nw);
  for(int i=0;i<nw;i++){ fscanf(f,"%d",&wl[i]); ws[i]=malloc(wl[i]); for(int j=0;j<wl[i];j++){int x; fscanf(f,"%d",&x); ws[i][j]=x;} } fclose(f);
  L=malloc(4*N);R=malloc(4*N);P=malloc(4*N);SZ=malloc(4*N);PR=malloc(4*N);RV=malloc(N);
  build_all();
  fprintf(stderr,"n=%d N=%d words=%d initial cycles=%ld\n",n,N,nw,ncomp);
  int *ord=malloc(4*N); for(int i=0;i<N;i++) ord[i]=i;
  if(getenv("FORCEMAX")){ int pp[16]; for(int v=0;v<N;v++){ unrank(v,pp); if(pp[n-1]==n-1){ for(int w=0;w<nw;w++) if(tryword(v,w)) break; } } fprintf(stderr,"after forcing max-bottom gluings: cycles %ld\n",ncomp); }
  clock_t t0=clock(); int pass=0;
  while(ncomp>1){
    long before=ncomp; pass++;
    if(!getenv("ORDER")) for(int i=N-1;i>0;i--){ int j=rnd()%(i+1); int t=ord[i];ord[i]=ord[j];ord[j]=t; } else if(atoi(getenv("ORDER"))==1 && pass==1) for(int i=0;i<N/2;i++){int t=ord[i];ord[i]=ord[N-1-i];ord[N-1-i]=t;}
    for(int ii=0;ii<N && ncomp>1;ii++){ int v=ord[ii]; if(!allowed(v)) continue; for(int w=0;w<nw;w++) if(tryword(v,w)) break; }
    double el=(double)(clock()-t0)/CLOCKS_PER_SEC;
    fprintf(stderr,"pass %d cycles %ld (%.1fs)\n",pass,ncomp,el);
    if(ncomp==before || el>tlimit) break;
  }
  // verify
  int prev=-1,u=0; long cnt=0; char *vis=calloc(N,1);
  do{ if(vis[u]){cnt=-1;break;} vis[u]=1; cnt++; int a=-1,b=-1; for(int g=0;g<3;g++) if(g!=mflip[u]){ if(a<0)a=nb[3*u+g]; else b=nb[3*u+g]; } int nx=(a!=prev)?a:b; prev=u; u=nx; } while(u!=0);
  printf("n=%d final_cycles=%ld cycle_through_identity=%ld hamiltonian=%s\n",n,ncomp,cnt,cnt==N?"YES":"no");
  if(cnt==N && outf){ FILE *o=fopen(outf,"w"); prev=-1;u=0;
    do{ int a=-1,b=-1,ga=-1,gb=-1; for(int g=0;g<3;g++) if(g!=mflip[u]){ if(a<0){a=nb[3*u+g];ga=g;} else {b=nb[3*u+g];gb=g;} } int nx,gg; if(a!=prev){nx=a;gg=ga;}else{nx=b;gg=gb;} fputc('0'+gg,o); prev=u;u=nx; } while(u!=0);
    fputc('\n',o); fclose(o); }
  return 0; }
