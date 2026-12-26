// Checks for NONBIPARTITE.md. Random involutions a,b,c in S_n with (ab)^3=1.
// For v even and X not bipartite: (1) signed parity rank = v, (2) forest avoiding a point has v-2,
// (3) for small v extract the v/2 hexagons, switch them, and walk the cycle through all of G.
// For v even and X bipartite the signed rank must be v-2 (control).
// usage: check_signed degree maxorder maxv seconds seed
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; typedef unsigned short F;
static F ex[131072]; static int lg[65536];
static F mul(F x,F y){return x&&y?ex[lg[x]+lg[y]]:0;} static F inv(F x){return ex[(65535-lg[x])%65535];}
static mt19937 R;
P comp(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int ord(const P&p){P x=p;int k=1;for(;;){bool id=true;for(size_t i=0;i<x.size();i++)if(x[i]!=i)id=false;if(id)return k;x=comp(x,p);k++;}}
struct T{int p[3];int s[3];int g;};
int rnk(vector<vector<F>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=-1;for(int i=r;i<n;i++)if(A[i][c]){p=i;break;}if(p<0)continue;swap(A[p],A[r]);F iv=inv(A[r][c]);
  for(int i=r+1;i<n;i++)if(A[i][c]){F f=mul(A[i][c],iv);int lf=lg[f];for(int j=c;j<n;j++)if(A[r][j])A[i][j]^=ex[lf+lg[A[r][j]]];}r++;}return r;}
// rank of sum t (u^w), u=e_x+e_y+(s)w, w=e_x+e_z+(s')w ; sgn=false: graphic; avoid: skip triples at that point
int prank(const vector<T>&H,int v,bool sgn,int avoid,const vector<char>*use=0){
  int best=0;for(int tr=0;tr<2;tr++){vector<vector<F>>A(v+1,vector<F>(v+1,0));
  for(size_t h=0;h<H.size();h++){if(use&&!(*use)[h])continue;auto&t=H[h];if(avoid>=0&&(t.p[0]==avoid||t.p[1]==avoid||t.p[2]==avoid))continue;
    F r=1+R()%65535;int u[3]={t.p[0],t.p[1],v},w[3]={t.p[0],t.p[2],v};int nu=(sgn&&(t.s[0]^t.s[1]))?3:2,nw=(sgn&&(t.s[0]^t.s[2]))?3:2;
    for(int i=0;i<nu;i++)for(int j=0;j<nw;j++)if(u[i]!=w[j]){A[u[i]][w[j]]^=r;A[w[j]][u[i]]^=r;}}
  best=max(best,rnk(A));}return best;}
int main(int c_,char**V){int n=atoi(V[1]),mx=atoi(V[2]),mv=atoi(V[3]),sec=atoi(V[4]);R.seed(atoi(V[5]));
  {int x=1;for(int i=0;i<65535;i++){ex[i]=ex[i+65535]=x;lg[x]=i;x<<=1;if(x&65536)x^=0x1100B;}}
  map<array<int,5>,int>seen;long nb=0,bad=0,badA=0,bi=0,badB=0,walk=0,badW=0,hardodd=0;map<int,int>dd;auto t0=time(0);
  auto ri=[&](){P p(n);vector<int>q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),R);for(int i=0;i<n;i++)p[i]=i;int k=1+R()%(n/2);for(int i=0;i<k;i++){p[q[2*i]]=q[2*i+1];p[q[2*i+1]]=q[2*i];}return p;};
  while(time(0)-t0<sec){P a=ri(),b=ri(),c=ri();if(a==b||a==c||b==c||ord(comp(a,b))!=3)continue;int m=ord(comp(b,c)),l=ord(comp(a,c));
    map<P,int>id;vector<P>el;vector<array<int,3>>nx;P e(n);iota(e.begin(),e.end(),0);id[e]=0;el.push_back(e);P g[3]={a,b,c};bool big=false;
    for(size_t i=0;i<el.size()&&!big;i++){array<int,3>r;for(int k=0;k<3;k++){P y=comp(el[i],g[k]);auto it=id.emplace(y,(int)el.size());if(it.second)el.push_back(y);r[k]=it.first->second;}nx.push_back(r);if((int)el.size()>mx)big=true;}
    if(big)continue;int N=el.size(),v=N/(2*m);if(v%2||v>mv||v<2)continue;
    vector<int>sd(N,-1);sd[0]=0;vector<int>q{0};bool bip=true;for(size_t i=0;i<q.size();i++)for(int y:nx[q[i]]){if(sd[y]<0){sd[y]=1-sd[q[i]];q.push_back(y);}else if(sd[y]==sd[q[i]])bip=false;}
    vector<int>pt(N,-1),co(N);int pc=0;for(int i=0;i<N;i++)if(pt[i]<0){int x=i;do{pt[x]=pc;co[x]=0;x=nx[x][1];pt[x]=pc;co[x]=1;x=nx[x][2];}while(x!=i);pc++;}
    vector<int>hx(N,-1);vector<T>H;for(int i=0;i<N;i++)if(hx[i]<0){T t;t.g=i;int x=i;for(int k=0;k<3;k++){hx[x]=H.size();t.p[k]=pt[x];t.s[k]=co[x];x=nx[x][1];hx[x]=H.size();x=nx[x][0];}H.push_back(t);}
    set<int>ne;for(auto&t:H)for(int k=0;k<3;k++)if(t.p[k]==0){ne.insert(t.p[(k+1)%3]);ne.insert(t.p[(k+2)%3]);}int d=ne.size();
    if(seen[{N,m,l,d,bip}]++>=2)continue;
    if(prank(H,v,false,0)!=v-2){badA++;printf("AVOID FAIL N=%d m=%d l=%d v=%d d=%d\n",N,m,l,v,d);}
    int r=prank(H,v,true,-1);
    if(bip){bi++;if(r!=v-2)badB++;continue;}
    nb++;dd[min(d,6)]++;if(m%2&&l%2)hardodd++;if(r!=v){bad++;printf("SIGNED FAIL N=%d m=%d l=%d v=%d d=%d r=%d\n",N,m,l,v,d,r);continue;}
    if(v>40)continue;
    vector<char>use(H.size(),1);vector<int>o(H.size());iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);int left=H.size();
    for(int ch=max(1,left/4);;ch=max(1,ch/2)){for(size_t i=0;i<o.size()&&left>v/2;){vector<int>rm;for(;i<o.size()&&(int)rm.size()<ch;i++)if(use[o[i]])rm.push_back(o[i]);if(rm.empty())break;for(int x:rm)use[x]=0;if(prank(H,v,true,-1,&use)==v)left-=rm.size();else for(int x:rm)use[x]=1;}if(ch==1)break;}
    int x=0,L=0;do{x=nx[x][use[hx[x]]?0:1];x=nx[x][2];L+=2;}while(x);
    walk++;if(L!=N||left!=v/2){badW++;printf("WALK FAIL N=%d L=%d left=%d v=%d\n",N,L,left,v);}
  }
  printf("deg %d: not bipartite %ld (l,m both odd %ld) signed-rank failures %ld; bipartite controls %ld odd ones %ld; avoid-point failures %ld; walked %ld bad %ld; by d(6=6+):",n,nb,hardodd,bad,bi,badB,badA,walk,badW);for(auto&x:dd)printf(" %d:%d",x.first,x.second);puts("");}
