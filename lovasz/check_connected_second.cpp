// Second test of CONNECTED.md, section 6: reroutes of random separating rings. Arguments: max group order, seconds, seed, most hexagons for the flow test, rings per group, fewest hexagons.
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;mt19937 R;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int ord(const P&x){P y=x;int k=1;auto id=[&]{for(size_t i=0;i<y.size();i++)if(y[i]!=i)return false;return true;};while(!id()){y=mul(y,x);k++;}return k;}
struct H{size_t operator()(const P&x)const{size_t h=1469598103934665603ull;for(auto c:x)h=(h^c)*1099511628211ull;return h;}};
P inv(int n){vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);P x(n);iota(x.begin(),x.end(),0);int k=1+rnd(n/2);for(int i=0;i<k;i++){x[o[2*i]]=o[2*i+1];x[o[2*i+1]]=o[2*i];}return x;}
int main(int C,char**V){int cap=atoi(V[1]);double T0=atof(V[2]);R.seed(atoi(V[3]));int fl=atoi(V[4]),rings=atoi(V[5]),lo=atoi(V[6]);auto t0=chrono::steady_clock::now();set<array<int,4>>seen;map<string,long>st;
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
  // flows: least vertex cut between source set and sink set
  auto cut=[&](vector<int>A,vector<int>Z,int lim){ // unit vertex capacities outside A and Z
    vector<int>nxp(n,-1),pvp(n,-1);vector<char>ia(n,0),iz(n,0);for(int x:A)ia[x]=1;for(int x:Z)iz[x]=1;for(int x:A)for(int y:su[x])if(iz[y])return 99;
    int f=0;while(f<lim){ // states: (v,0)=in,(v,1)=out
      vector<int>pa(2*n,-2);vector<int>q;for(int x:A){pa[2*x+1]=-1;q.push_back(2*x+1);}int end=-1;
      for(size_t i=0;i<q.size()&&end<0;i++){int x=q[i]/2,s=q[i]&1;auto push=[&](int z){if(pa[z]==-2){pa[z]=q[i];q.push_back(z);}};
        if(s){for(int y:su[x]){if(iz[y]){if(!(nxp[x]==-3&&0)){end=2*y;pa[end]=q[i];break;}}else if(!ia[y]&&nxp[x]!=y)push(2*y);}if(!ia[x]&&pvp[x]!=-1)push(2*x);}
        else{if(pvp[x]==-1)push(2*x+1);else{int y=pvp[x];if(y>=0)push(2*y+1);}}}
      if(end<0)return f;
      // augment by rebuilding edge set
      set<array<int,2>>E;for(int x=0;x<n;x++)if(!ia[x]&&pvp[x]!=-1){if(pvp[x]>=0)E.insert({pvp[x],x});if(nxp[x]>=0)E.insert({x,nxp[x]});}
      int z=end;while(pa[z]!=-1){int y=pa[z];int zv=z/2,yv=y/2;if(zv!=yv){if((y&1)&&!(z&1)){E.insert({yv,zv});}else E.erase({zv,yv});}z=y;}
      fill(nxp.begin(),nxp.end(),-1);fill(pvp.begin(),pvp.end(),-1);for(auto&x:E){if(!ia[x[0]])nxp[x[0]]=x[1];if(!iz[x[1]])pvp[x[1]]=x[0];}
      f++;}
    return f;};
  if(n<=fl&&why!="double"){bool ok=true;for(int z=1;z<n&&ok;z++)if(cut({0},{z},3)<3)ok=false;st[ok?"kappa ok":"kappa FAIL"]++;
   if(why!="twins"&&S){bool ok2=true;for(int u=1;u<n&&ok2;u++)for(int y=1;y<n&&ok2;y++)if(y!=u)for(int z=y+1;z<n&&ok2;z++)if(z!=u&&cut({0,u},{y,z},4)<4)ok2=false;st[ok2?"kappa' ok":"kappa' FAIL"]++;if(!ok2)printf("kp fail N=%d m=%d l=%d k=%d\n",N,m,l,k);}}
  if(S)printf("S N=%d n=%d m=%d l=%d k=%d\n",N,n,m,l,k),fflush(stdout);
  // rings: any ring with aba and U nonempty (K any component) must have a good path that frees a hexagon joined to K
  if(S||rings<0)for(int it=0;it<abs(rings);it++){
    vector<int>at(n,-1);vector<int>ar,le;int ex=0;int bias=rnd(4);while(at[hx[ex]]<0){at[hx[ex]]=ar.size();ar.push_back(ex);int L=rnd(3);if(bias==0)L=rnd(4)?rnd(2):2;
        // prefer long rings: avoid closing when possible
        if(bias>1)for(int q=0;q<6&&at[hx[nx(ex,L)]]>=0;q++)L=rnd(3);
        le.push_back(L);ex=nx(ex,L);}
    int s0=at[hx[ex]];vector<int>A(ar.begin()+s0,ar.end()),Le(le.begin()+s0,le.end());int r=A.size();A[0]=ex;
    // recompute letters
    auto let=[&](int e,int e2){for(int L=0;L<3;L++)if(nx(e,L)==e2)return L;return -1;};
    vector<int>pos(n,-1);int cnt=0;for(int i=0;i<r;i++){pos[hx[A[i]]]=i;Le[i]=let(A[i],A[(i+1)%r]);if(Le[i]<0){st["BUG"]++;}cnt+=Le[i]==2;}
    if(!cnt||r<2)continue;
    vector<int>co(n,-1);int nc=0;vector<int>sz;for(int x=0;x<n;x++)if(pos[x]<0&&co[x]<0){vector<int>q{x};co[x]=nc;for(size_t i=0;i<q.size();i++)for(auto*z:{&su[q[i]],&pr[q[i]]})for(int y:*z)if(pos[y]<0&&co[y]<0){co[y]=nc;q.push_back(y);}sz.push_back(q.size());nc++;}
    if(nc<2){st["rings connected"]++;continue;}
    int big=max_element(sz.begin(),sz.end())-sz.begin();
    for(int K:{big,rnd(nc)}){
     vector<int>jk(r,0);for(int i=0;i<r;i++){int h=hx[A[i]];for(auto*z:{&su[h],&pr[h]})for(int y:*z)if(co[y]==K)jk[i]=1;}
     vector<int>pre(2*r+1,0),pj(2*r+1,0);for(int i=0;i<2*r;i++){pre[i+1]=pre[i]+(Le[i%r]==2);pj[i+1]=pj[i]+jk[i%r];}
     bool found=false;long bud=3000000;vector<char>us(n,0);
     for(int i=0;i<r&&!found;i++){
       function<void(int,int,int)>go=[&](int e,int abas,int first){ // e = current arc
         if(found||--bud<0)return;int h=hx[e];if(pos[h]>=0){int j=pos[h];int d=(j-i+r)%r;if(d==0)d=r;if(d<2)return; // strictly between: i+1..i+d-1
             if(pj[i+d]-pj[i+1]==0)return;bool good=abas>0;
             if(d==r){if(let(e,first)==2)good=true;}else{ // letters: at i (R entry), at j (P entry), strictly between j and i
               if(let(A[i],first)==2)good=true;if(let(e,A[(j+1)%r])==2)good=true;int rest=r-d-1;if(pre[j+1+rest]-pre[j+1]>0)good=true;}
             if(good)found=true;return;}
         if(co[h]==K||us[h])return;us[h]=1;for(int L=0;L<3;L++)go(nx(e,L),abas+(L==2),first);us[h]=0;};
       for(int L=0;L<3;L++)if(L!=Le[i]){int f=nx(A[i],L);go(f,0,f);}}
     if(found)st["separating rings: good reroute"]++;else if(bud<0)st["budget"]++;else{st["separating rings: NONE"]++;printf("NONE N=%d m=%d l=%d k=%d r=%d S=%d\n",N,m,l,k,r,(int)S);}}}
 }
 for(auto&x:st)printf("## %s: %ld\n",x.first.c_str(),x.second);}
