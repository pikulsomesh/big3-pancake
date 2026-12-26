// Third test of CONNECTED.md, section 7: chords of shortest rings with aba, by a second session.
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;mt19937 R;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int ord(const P&x){P y=x;int k=1;auto id=[&]{for(size_t i=0;i<y.size();i++)if(y[i]!=i)return false;return true;};while(!id()){y=mul(y,x);k++;}return k;}
struct H{size_t operator()(const P&x)const{size_t h=1469598103934665603ull;for(auto c:x)h=(h^c)*1099511628211ull;return h;}};
P inv(int n){vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);P x(n);iota(x.begin(),x.end(),0);int k=1+rnd(n/2);for(int i=0;i<k;i++){x[o[2*i]]=o[2*i+1];x[o[2*i+1]]=o[2*i];}return x;}
int main(int C,char**V){int cap=atoi(V[1]);double T0=atof(V[2]);R.seed(atoi(V[3]));int mode=atoi(V[4]);long budget=atol(V[5]);int lo=atoi(V[6]);auto t0=chrono::steady_clock::now();set<array<int,4>>seen;map<string,long>st;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){
  int dg=5+rnd(6);P a=inv(dg),b,c=inv(dg);int tr=0;do b=inv(dg);while(ord(mul(a,b))!=3&&++tr<2000);if(tr>=2000||a==c||b==c)continue;
  P g[3]={a,b,c};for(auto&x:g){x.push_back(dg+1);x.push_back(dg);}
  int l=ord(mul(a,c)),m=ord(mul(b,c));P e(dg+2);iota(e.begin(),e.end(),0);unordered_map<P,int,H>id;id[e]=0;vector<P>el{e};vector<array<int,3>>t;vector<int>par{0};bool ov=false;
  for(size_t i=0;i<el.size();i++){t.push_back({});for(int r=0;r<3;r++){P z=mul(el[i],g[r]);auto it=id.find(z);if(it==id.end()){it=id.emplace(z,el.size()).first;el.push_back(z);par.push_back(!par[i]);}t[i][r]=it->second;}if((int)el.size()>cap){ov=true;break;}}
  if(ov)continue;int N=el.size(),n=N/6;if(n<max(7,lo))continue;
  vector<int>hx(N,-1);int w=0;for(int x=0;x<N;x++)if(hx[x]<0){int y=x;for(int i=0;i<3;i++){hx[y]=w;y=t[y][0];hx[y]=w;y=t[y][1];}w++;}
  int k=0;{int x=0;do{x=t[t[t[t[x][0]][1]][0]][2];k++;}while(x);}
  if(!seen.insert({N,m,l,k}).second)continue;
  auto nx=[&](int e,int L){int o=L==0?t[e][0]:L==1?t[e][1]:t[t[t[e][0]][1]][0];return t[o][2];}; // arc = even arrival vertex
  vector<array<int,3>>su(n),pr(n);vector<int>cs(n,0),cp(n,0);for(int o=0;o<N;o++)if(par[o]){int h=hx[o],q=hx[t[o][2]];su[h][cs[h]++]=q;pr[q][cp[q]++]=h;}
  bool S=true;string why;for(auto&x:su)sort(x.begin(),x.end());for(auto&x:pr)sort(x.begin(),x.end());
  if(su[0][0]==su[0][1]||su[0][1]==su[0][2]){S=false;why="double";}
  for(int q:su[0])for(int r:su[q])if(r==0||q==0){S=false;why="2cyc";}
  {set<array<int,3>>s1(su.begin(),su.end()),s2(pr.begin(),pr.end());if((int)s1.size()<n||(int)s2.size()<n){S=false;why="twins";}}
  {vector<int>x;int e=0;int o=t[0][2];int h=hx[o];int kk=hx[nx(0,2)];for(int q:su[h])if(q==kk){S=false;why="triangle";}
   for(int y:{t[t[o][0]][1],t[t[o][1]][0]}){int e2=t[y][2];if(hx[e2]!=hx[0]&&hx[nx(e2,2)]==kk){S=false;why="square";}}}
  st[S?"groups S":"groups not S: "+why]++;

  if(!S&&mode<2)continue;
  // in-arcs: arrival even vertices of a hexagon; exits via nx(e,L)
  auto let=[&](int e,int e2){for(int L=0;L<3;L++)if(nx(e,L)==e2)return L;return -1;};
  int lastT_=0;
  auto analyse=[&](const vector<int>&A)->int{ // A = arcs of ring, letters derived. 0 = not (U empty and (*)), else classification bits
    int r=A.size();vector<int>pos(n,-1),Le(r);for(int i=0;i<r;i++)pos[hx[A[i]]]=i;vector<int>T;for(int i=0;i<r;i++){Le[i]=let(A[i],A[(i+1)%r]);if(Le[i]==2)T.push_back(i);}
    if(r==n){return 0;}
    vector<char>vi(n,0);int s0=0;while(pos[s0]>=0)s0++;vector<int>q{s0};vi[s0]=1;for(size_t i=0;i<q.size();i++)for(auto*z:{&su[q[i]],&pr[q[i]]})for(int y:*z)if(pos[y]<0&&!vi[y]){vi[y]=1;q.push_back(y);}
    if((int)q.size()!=n-r)return 0; // U not empty
    vector<int>jk(r,0),pj(2*r+1,0),pre(2*r+1,0);for(int i=0;i<r;i++){int h=hx[A[i]];for(auto*z:{&su[h],&pr[h]})for(int y:*z)if(pos[y]<0)jk[i]=1;}for(int i=0;i<2*r;i++){pj[i+1]=pj[i]+jk[i%r];pre[i+1]=pre[i]+(Le[i%r]==2);}
    int chords=0,goodc=0;bool star=true;
    for(int i=0;i<r;i++)for(int L=0;L<3;L++)if(L!=Le[i]){int f=nx(A[i],L),h=hx[f];if(pos[h]<0)continue;chords++;int j=pos[h],d=(j-i+r)%r;if(d==0){st["loop chord"]++;continue;}
      bool good=L==2||let(f,A[(j+1)%r])==2;int rest=r-d-1;if(rest>0&&pre[j+1+rest]-pre[j+1]>0)good=true;if(good){goodc++;if(d>1&&pj[i+d]-pj[i+1]>0)star=false;}}
    if(!star)return 0;
    int res=1;if(chords)res|=2;if(goodc)res|=4; // Lemma 7 violated
    // toggled graph on c-edges: pairing at hexagons of R
    auto arcout=[&](int o){return t[o][2];}; // arc id leaving odd vertex o
    auto cross=[&](int arc,int h,bool in)->pair<int,bool>{ // c-edge arc met at ring hexagon h, 'in' if it arrives there; returns next c-edge and whether we travel along it forwards
      int i=pos[h],e=A[i];int x=in?arc:t[arc][2];int ea=t[e][0],eb=t[e][1],eab=t[ea][1],eaba=t[eab][0],eba=t[eb][0];int y=-1;
      if(Le[i]==2){if(x==ea)y=eb;else if(x==eb)y=ea;else if(x==eab)y=eba;else if(x==eba)y=eab;}
      else if(Le[i]==0){if(x==eb)y=eab;else if(x==eab)y=eb;else if(x==eaba)y=eba;else if(x==eba)y=eaba;}
      else {if(x==ea)y=eba;else if(x==eba)y=ea;else if(x==eab)y=eaba;else if(x==eaba)y=eab;}
      if(y<0){st["BUG"]++;return{-1,false};}
      if(par[y])return{arcout(y),true};return{y,false};};
    // leftover: cycles through chords only
    vector<char>ring(N,0);for(int e:A)ring[e]=1;set<int>done;bool left=false;
    for(int e=0;e<N;e++)if(!par[e]&&!ring[e]&&pos[hx[e]]>=0&&pos[hx[t[e][2]]]>=0&&!done.count(e)){int c0=e;bool f=true,closed=false;while(1){done.insert(c0);int h=f?hx[c0]:hx[t[c0][2]];if(pos[h]<0)break;auto z=cross(c0,h,f);if(z.first<0)break;c0=z.first;f=z.second;if(c0==e){closed=true;break;}}if(closed)left=true;}
    if(left)res|=8;
    // arms per gap
    int arms=0,longarm=0;for(int i:T){int e=A[i];bool has=false;for(int o:{t[e][0],t[e][1]}){int c0=arcout(o);int st0=0;while(1){int h=hx[c0];if(pos[h]<0)break;if(Le[pos[h]]==2){has=true;if(st0)longarm=1;break;}auto z=cross(c0,h,true);if(z.first<0||!z.second)break;c0=z.first;if(++st0>r)break;}}arms+=has;}
    lastT_=T.size();if(arms)res|=16;if(arms==(int)T.size())res|=32;if(longarm)res|=64;
    return res;};
  int*gp0,*gp1,*gpT,*gpL;int lastT=0;
  string kind=S?"S ":"notS ";
  auto record=[&](const string&w,int res,int r){if(!res)return;if(res&32){(*gp1)++;*gpT=lastT_;if(res&64)*gpL=1;}else (*gp0)++;st[kind+w+" rings (U empty, *)"]++;if(res&2)st[kind+w+" with chord"]++;if(res&4)st[kind+w+" GOOD CHORD"]++;if(res&8){st[kind+w+" LEFTOVER"]++;static int pc=0;if(S&&pc++<10)printf("LEFT %s N=%d m=%d l=%d k=%d r=%d res=%d\n",w.c_str(),N,m,l,k,r,res);}if(res&16)st[kind+w+" some arm"]++;if(res&64)st[kind+w+" arm with inner hexagon"]++;if(res&32)st[kind+w+" every gap has arm"]++;};
  // distance (arcs) from an arc to arc 0
  vector<int>ds(N,999);{vector<vector<int>>rev(N);for(int e=0;e<N;e++)if(!par[e])for(int L=0;L<3;L++)rev[nx(e,L)].push_back(e);vector<int>q{0};ds[0]=0;for(size_t i=0;i<q.size();i++)for(int y:rev[q[i]])if(ds[y]>900){ds[y]=ds[q[i]]+1;q.push_back(y);}}
  st[kind+"groups used"]++;
  vector<char>us(n,0);vector<int>A;int got=0,mx=mode==1?n:0;long bud=budget;int target;bool exact;
  function<void(int)>go=[&](int e){ // e current arc, extend
    if(--bud<0)return;int d=A.size();for(int LL=0,L0=rnd(3);LL<3;LL++){int L=(LL+L0)%3;if(d==1&&L!=2)continue;int f=nx(e,L);if(f==0){if(!exact||d==target){got++;record(exact?"shortest":"any",analyse(A),d);}continue;}
      int h=hx[f];if(us[h]||(exact&&d+ds[f]>target))continue;us[h]=1;A.push_back(f);go(f);A.pop_back();us[h]=0;if(bud<0)return;}};
  us[hx[0]]=1;A={0};
  int g0=0,g1=0,gT=0,gL=0,gr=0;gp0=&g0;gp1=&g1;gpT=&gT;gpL=&gL;exact=true;for(target=2;target<=n&&!got&&bud>0;target++)go(0);if(g1)printf("ALLARMS N=%d n=%d m=%d l=%d k=%d r=%d |T|=%d inner=%d: %d rings all arms, %d rings with a free gap, complete=%d\n",N,n,m,l,k,target-1,gT,gL,g1,g0,bud>0);
  if(mode==1){exact=false;bud=budget;go(0);if(bud>=0)st[kind+"all rings enumerated"]++;}
 }
 for(auto&x:st)printf("## %s: %ld\n",x.first.c_str(),x.second);}
