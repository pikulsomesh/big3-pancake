// Tests for NORMAL_LIFTS.md.
// Random groups G = <a,b,c>, involutions with (ab)^3 = 1, as permutation groups. For every minimal
// normal subgroup N of odd prime power order that keeps the images of a, b, c different, take random
// Hamilton cycles of Cay(G/N) and look at the cycles above them in Cay(G):
//   direct  : a single cycle
//   hexagon : the alternating hexagons that meet three cycles connect them (the lifting theorem)
// "open" marks the groups that no theorem of this folder covers: Cay(G) bipartite and
// |G|/(2|bc|), |G|/(2|ac|) both even, |ab| = 3, and |ac|, |bc| >= 5.
// Every hexagon success is also checked: a spanning tree of hexagons is switched and walked.
// Usage: check_normal_lift SEED SECONDS MAXORDER
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> P;
mt19937 rng;
static P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=y[x[i]];return z;} // x then y
struct DSU{vector<int>p;DSU(int n):p(n){iota(p.begin(),p.end(),0);}int f(int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}
 bool u(int a,int b){a=f(a);b=f(b);if(a==b)return false;p[a]=b;return true;}};
// random Hamilton cycle of a cubic graph by rotations; returns successor list or empty
static vector<int> ham(const vector<array<int,3>>&A,int tries){
  int n=A.size();vector<int>path(n),pos(n);
  for(int t=0;t<tries;t++){
    fill(pos.begin(),pos.end(),-1);int len=1;path[0]=rng()%n;pos[path[0]]=0;
    for(long s=0;s<200L*n;s++){
      int e=path[len-1];int k=rng()%3,nx=-1;
      for(int i=0;i<3;i++){int v=A[e][(k+i)%3];if(pos[v]<0){nx=v;break;}}
      if(nx>=0){pos[nx]=len;path[len++]=nx;continue;}
      if(len==n){for(int i=0;i<3;i++)if(A[e][i]==path[0]&&n>2)return path;}
      int v=A[e][k];int i=pos[v];if(i==len-2){if(rng()%20==0){reverse(path.begin(),path.begin()+len);for(int j=0;j<len;j++)pos[path[j]]=j;}continue;}
      reverse(path.begin()+i+1,path.begin()+len);for(int j=i+1;j<len;j++)pos[path[j]]=j;
    }
  }
  return {};
}
int main(int argc,char**argv){
  int seed=atoi(argv[1]);double secs=atof(argv[2]);int maxo=atoi(argv[3]);rng.seed(seed);
  auto t0=chrono::steady_clock::now();
  auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  set<vector<int>> seen;long cnt[2][4]={};long bad=0,wrong=0;
  while(el()<secs){
    int n=5+rng()%14;
    auto inv=[&](){P x(n);iota(x.begin(),x.end(),0);vector<int>q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),rng);
      int m=1+rng()%(n/2);for(int i=0;i<m;i++){x[q[2*i]]=q[2*i+1];x[q[2*i+1]]=q[2*i];}return x;};
    P id(n);iota(id.begin(),id.end(),0);
    // a, b: blocks of S3 (natural or regular), sign, or fixed points
    P a=id,b=id;vector<int>q(n);iota(q.begin(),q.end(),0);shuffle(q.begin(),q.end(),rng);
    {size_t i=0;while(i<q.size()){int r=rng()%4;auto sw=[&](P&x,int u,int v){x[q[i+u]]=q[i+v];x[q[i+v]]=q[i+u];};
      if(r==0&&i+6<=q.size()){sw(a,0,1);sw(a,2,3);sw(a,4,5);sw(b,1,2);sw(b,3,4);sw(b,5,0);i+=6;}
      else if(r<=1&&i+3<=q.size()){sw(a,0,1);sw(b,1,2);i+=3;}
      else if(r==2&&i+2<=q.size()){sw(a,0,1);sw(b,0,1);i+=2;} else i++;}}
    P c=inv();P ab=mul(a,b);if(ab==id||a==id)continue;
    P g3[3]={a,b,c};
    if(c==a||c==b)continue;
    unordered_map<string,int> ix;vector<P>E;auto key=[](const P&x){return string(x.begin(),x.end());};
    E.push_back(id);ix[key(id)]=0;vector<array<int,3>>R;bool big=false;
    for(size_t i=0;i<E.size()&&!big;i++){array<int,3>r;for(int s=0;s<3;s++){P y=mul(E[i],g3[s]);auto it=ix.find(key(y));
        if(it==ix.end()){if((int)E.size()>=maxo){big=true;break;}ix[key(y)]=E.size();r[s]=E.size();E.push_back(y);}else r[s]=it->second;}R.push_back(r);}
    if(big)continue;int N=E.size();if(N<24)continue;
    auto ord=[&](P x){P y=x;int k=1;while(y!=id){y=mul(y,x);k++;}return k;};
    int obc=ord(mul(b,c)),oac=ord(mul(a,c));
    // bipartite?
    vector<int>col(N,-1);col[0]=0;bool bip=true;for(int i=0;i<N;i++)for(int s=0;s<3;s++){int j=R[i][s];if(col[j]<0)col[j]=1-col[i];else if(col[j]==col[i])bip=false;}
    bool open=bip&&(N/(2*obc))%2==0&&(N/(2*oac))%2==0&&obc>=5&&oac>=5;
    int oo=ord(mul(mul(mul(a,b),a),c));
    vector<int> sig={N,min(obc,oac),max(obc,oac),oo,bip};if(!seen.insert(sig).second)continue;
    // minimal normal subgroups of odd order: normal closures of elements of odd prime order
    vector<int> primes;{int m=N;for(int p=2;p<=m;p++)if(m%p==0){if(p>2)primes.push_back(p);while(m%p==0)m/=p;}}
    auto idx=[&](const P&x){return ix[key(x)];};
    set<vector<int>> Ns;vector<char>done(N,0);
    for(int i=1;i<N&&el()<secs;i++){if(done[i])continue;int o=ord(E[i]);if(find(primes.begin(),primes.end(),o)==primes.end())continue;
      // conjugacy class
      vector<int>cl={i};done[i]=1;for(size_t j=0;j<cl.size();j++)for(int s=0;s<3;s++){int k=idx(mul(mul(g3[s],E[cl[j]]),g3[s]));if(!done[k]){done[k]=1;cl.push_back(k);}}
      if(cl.size()>2000)continue;
      vector<char>in(N,0);vector<int>H={0};in[0]=1;bool ok=true;
      for(size_t j=0;j<H.size()&&ok;j++)for(int k:cl){int m=idx(mul(E[H[j]],E[k]));if(!in[m]){in[m]=1;H.push_back(m);if(H.size()>5000||(int)H.size()>N/12){ok=false;break;}}}
      if(!ok||H.size()%2==0)continue;{int m=H.size();while(m%o==0)m/=o;if(m>1)continue;}
      sort(H.begin(),H.end());Ns.insert(H);}
    for(auto&H:Ns){
      if(el()>=secs)break;
      vector<int>q(N,-1);int M=0;vector<int>rep;for(int i=0;i<N;i++)if(q[i]<0){for(int h:H)q[idx(mul(E[h],E[i]))]=M;rep.push_back(i);M++;}
      vector<array<int,3>>Q(M);bool cub=true;for(int i=0;i<M;i++){for(int s=0;s<3;s++)Q[i][s]=q[R[rep[i]][s]];
        if(Q[i][0]==Q[i][1]||Q[i][0]==Q[i][2]||Q[i][1]==Q[i][2]||Q[i][0]==i||Q[i][1]==i||Q[i][2]==i)cub=false;}
      if(!cub||M>600)continue;
      int res=3;bool any=false;
      for(int t=0;t<300&&el()<secs;t++){
        vector<int>p=ham(Q,t?1:20);if(p.empty()){if(t>40&&!any)break;continue;}any=true;
        vector<int>om(M,7);for(int i=0;i<M;i++){int u=p[i],v=p[(i+1)%M];for(int s=0;s<3;s++){if(Q[u][s]==v)om[u]&=~(1<<s);if(Q[v][s]==u)om[v]&=~(1<<s);}}
        vector<int>o(N);for(int i=0;i<N;i++)o[i]=__builtin_ctz(om[q[i]]);
        auto comps=[&](const vector<int>&o,DSU&D){int k=N;for(int i=0;i<N;i++)for(int s=0;s<3;s++)if(s!=o[i]&&D.u(i,R[i][s]))k--;return k;};
        DSU D(N);int k=comps(o,D);if((int)H.size()%k)wrong++;
        if(k==1){res=0;break;}
        // hexagons
        DSU F=D;vector<vector<int>>hex;vector<char>vis(N,0);
        for(int i=0;i<N;i++){if(vis[i])continue;vector<int>h;int x=i;for(int j=0;j<6;j++){h.push_back(x);vis[x]=1;x=R[x][j&1];}
          bool alt=o[h[0]]<2;for(int y:h)if(o[y]!=o[h[0]])alt=false;if(!alt)continue;
          set<int>S;for(int y:h)S.insert(D.f(y));if(S.size()<3)continue;hex.push_back(h);F.u(h[0],*S.begin());for(int y:h)F.u(h[0],y);}
        bool con=true;for(int i=0;i<N;i++)if(F.f(i)!=F.f(0)){con=false;break;}
        if(!con)continue;
        res=1;
        // find a tree by random greedy, switch and walk (the theorem says that a tree exists)
        bool okk=false;for(int r=0;r<200&&!okk;r++){shuffle(hex.begin(),hex.end(),rng);DSU T=D;vector<int>o2=o;int kk=k;
          for(auto&h:hex){set<int>S;for(int y:h)S.insert(T.f(y));if(S.size()<3)continue;for(int y:h){T.u(h[0],y);o2[y]=1-o2[y];}kk-=2;}
          if(kk==1){DSU W(N);if(comps(o2,W)==1)okk=true;else{wrong++;break;}}}
        if(!okk)bad++;
        break;
      }
      if(!any)res=2;
      cnt[open][res]++;
      if(res==3){bool h=!ham(R,30).empty();printf("next line: Cay(G) itself has a Hamilton cycle: %s\n",h?"yes":"not found");}
      if(open||res>=2)printf("%s |G|=%d |ac|=%d |bc|=%d bip=%d |N|=%zu |G/N|=%d : %s\n",open?"OPEN":"    ",N,oac,obc,(int)bip,H.size(),M,
        res==0?"direct":res==1?"hexagon":res==2?"no cycle found below":"neither");
    }
  }
  for(int i=0;i<2;i++)printf("%s: direct %ld, hexagon %ld, no cycle found %ld, neither %ld\n",i?"open cases":"other cases",cnt[i][0],cnt[i][1],cnt[i][2],cnt[i][3]);
  printf("connected but greedy found no tree: %ld; contradictions: %ld\n",bad,wrong);
}
