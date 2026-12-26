// Builds and walks whole Hamilton cycles for the explicit families of WIDER.md.
// g++ -O3 -march=native -o walk_mod walk_mod.cpp && ./walk_mod 2 41 41 60      # matrix size (2 or 3), first q, last q, seconds per q
// Steps: list G = <a,b,c> mod q; find an even closed word a x1 .. a xr with distinct points; toggle it; find a forest of
// hexagons on the contracted points; switch it; walk the result through every element. If v is odd no word is needed.
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef vector<int> V;
int main(int,char**arg){int d=atoi(arg[1]);double lim=atof(arg[4]);for(int q=atoi(arg[2]);q<=atoi(arg[3]);q++){mt19937 R(q);auto t0=clock();auto el=[&]{return double(clock()-t0)/1e6;};
 vector<V>g=d==2?vector<V>{{0,1,1,0},{1,-1,0,-1},{1,2,0,-1}}:vector<V>{{-1,1,1,0,1,0,0,0,1},{1,0,0,1,-1,2,0,0,1},{1,0,0,0,1,0,4,2,-1}};
 for(auto&m:g)for(int&x:m)x=((x%q)+q)%q;int D=d*d;V I(D);for(int i=0;i<d;i++)I[i*d+i]=1%q;
 if(g[0]==g[1]||g[1]==g[2]||g[0]==g[2]||g[0]==I||g[1]==I||g[2]==I){printf("q=%d degenerate\n",q);continue;}
 int B=d==2?16:7;auto pk=[&](const int*x){u k=0;for(int i=0;i<D;i++)k=k<<B|(u)x[i];return k;};
 vector<u>E{pk(I.data())};vector<int>N[3];size_t cap=1<<16;vector<int>H(cap,-1);auto slot=[&](u k){size_t p=(k*0x9E3779B97F4A7C15ull)>>24&(cap-1);while(H[p]>=0&&E[H[p]]!=k)p=(p+1)&(cap-1);return p;};H[slot(E[0])]=0;
 for(size_t i=0;i<E.size();i++){int x[9],y[9];u k=E[i];for(int j=D-1;j>=0;j--){x[j]=k&((1<<B)-1);k>>=B;}
  for(int s=0;s<3;s++){for(int r=0;r<d;r++)for(int c=0;c<d;c++){int t=0;for(int j=0;j<d;j++)t+=x[r*d+j]*g[s][j*d+c];y[r*d+c]=t%q;}
   u z=pk(y);size_t p=slot(z);if(H[p]<0){H[p]=E.size();E.push_back(z);if(E.size()*2>cap){int id=E.size()-1;cap*=4;H.assign(cap,-1);for(size_t e=0;e<E.size();e++)H[slot(E[e])]=e;N[s].push_back(id);continue;}}N[s].push_back(H[p]);}}
 vector<int>().swap(H);int n=E.size();vector<u>().swap(E);
 vector<int>pt(n,-1);int v=0;for(int i=0;i<n;i++)if(pt[i]<0){int x=i;do{pt[x]=v;x=N[1][x];pt[x]=v;x=N[2][x];}while(x!=i);v++;}int m=n/v/2;
 int l=0;{int x=0;do{x=N[2][N[0][x]];l++;}while(x);}bool bip=true;{vector<char>c(n,-1);c[0]=0;vector<int>Q{0};for(size_t h=0;h<Q.size();h++)for(int s=0;s<3;s++){int y=N[s][Q[h]];if(c[y]<0){c[y]=!c[Q[h]];Q.push_back(y);}else if(c[y]==c[Q[h]])bip=false;}}
 printf("q=%d |G|=%d |bc|=%d |ac|=%d v=%d %s: ",q,n,m,l,v,(bip&&m%2&&l%2&&n%4==0)?"hard case":"not hard case");
 vector<int>mark(v,0);int stamp=0;bool done=false;string note="no word";
 int hmax=min(60,v/2);for(int round=0;round<4&&!done&&el()<lim;round++)for(int h=v%2?0:2;h<=(v%2?0:hmax)&&!done&&el()<lim;h++){
  vector<int>wd;if(h){unordered_map<int,u>T;long c=min<long>(h<30?1L<<h:1L<<30,long(6*sqrt((double)n))+2000);
   for(long k=0;k<c&&wd.empty();k++){u w=0;int x=0;stamp++;bool ok=true;for(int i=0;i<h&&ok;i++){int b=(i<1||!(w>>(i-1)&1))&&R()%2;w|=(u)b<<i;x=N[b?1:2][N[0][x]];ok=mark[pt[x]]!=stamp;mark[pt[x]]=stamp;}if(!ok)continue;T[x]=w;
    int y=0;for(int i=h-1;i>=0;i--)y=N[0][N[w>>i&1?1:2][y]];auto it=T.find(y);if(it==T.end())continue;
    vector<int>s;for(int i=0;i<h;i++)s.push_back(it->second>>i&1?1:2);for(int i=0;i<h;i++)s.push_back(w>>i&1?1:2);stamp++;int z=0;ok=true;for(int e:s){z=N[e][N[0][z]];ok&=mark[pt[z]]!=stamp;mark[pt[z]]=stamp;}if(ok&&z==0)wd=s;}
   if(wd.empty())continue;}
  int r=wd.size();vector<unsigned char>F(n,1|2<<2);auto rep=[&](int e,int f,int t){int a=F[e]&3,b=F[e]>>2;if(a==f)a=t;else if(b==f)b=t;else puts("BAD");F[e]=a|b<<2;};
  vector<char>inZ(v);int y=0;for(int c:wd){int p=N[0][y],w=N[c][p];rep(p,c,0);rep(w,c,0);inZ[pt[w]]=1;y=w;}
  vector<int>id(v);int W=r?1:0;for(int i=0;i<v;i++)id[i]=inZ[i]?0:W++;vector<array<int,4>>C;{vector<char>s(n);for(int i=0;i<n;i++)if(!s[i]){int x=i,P[3];for(int k=0;k<3;k++){P[k]=id[pt[x]];s[x]=1;x=N[0][x];s[x]=1;x=N[1][x];}if(P[0]!=P[1]&&P[1]!=P[2]&&P[0]!=P[2])C.push_back({P[0],P[1],P[2],i});}}
  vector<vector<int>>at(W);for(int i=0;i<(int)C.size();i++)for(int k=0;k<3;k++)at[C[i][k]].push_back(i);
  vector<char>in(W),us(C.size());vector<int>dg(W);auto add=[&](int i){us[i]=1;for(int k=0;k<3;k++){in[C[i][k]]=1;dg[C[i][k]]++;}};auto del=[&](int i){us[i]=0;for(int k=0;k<3;k++)dg[C[i][k]]--;};
  vector<int>Q{0};in[0]=1;for(size_t f=0;f<Q.size();f++){int x=Q[f];shuffle(at[x].begin(),at[x].end(),R);for(int i:at[x]){int o[2],c=0;for(int k=0;k<3;k++)if(C[i][k]!=x)o[c++]=C[i][k];if(!in[o[0]]&&!in[o[1]]){add(i);Q.push_back(o[0]);Q.push_back(o[1]);}}}
  vector<int>S;for(int i=0;i<W;i++)if(!in[i])S.push_back(i);vector<int>pos(W,-1);for(size_t i=0;i<S.size();i++)pos[S[i]]=i;auto rem=[&](int x){int p=pos[x];S[p]=S.back();pos[S[p]]=p;S.pop_back();pos[x]=-1;};
  // hyperforest with pendant swaps; only points near a change need a new try
  long tries=0;double tl=el()+lim/3;auto tryu=[&](int x){for(int i:at[x]){int o=0,w=0;for(int k=0;k<3;k++)if(!in[C[i][k]]){o++;if(C[i][k]!=x)w=C[i][k];}if(o==2){add(i);rem(x);rem(w);return true;}}return false;};
  for(size_t i=0;i<S.size();)if(!tryu(S[i]))i++;
  while(S.size()&&el()<tl){tries++;int x0=S[R()%S.size()];if(tryu(x0))continue;int i=at[x0][R()%at[x0].size()];for(int k=0;k<3;k++){int x=C[i][k];if(x==x0||(!x&&r)||!in[x]||dg[x]!=1)continue;int t=-1;for(int j:at[x])if(us[j])t=j;int xp=-1;for(int f=0;f<3;f++)if(C[t][f]!=x&&(C[t][f]||!r)&&dg[C[t][f]]==1)xp=C[t][f];if(xp<0)continue;int z=-1;for(int f=0;f<3;f++)if(C[i][f]!=x0&&C[i][f]!=x)z=C[i][f];if(z==xp||!in[z])continue;del(t);in[xp]=0;add(i);int p=pos[x0];S[p]=xp;pos[xp]=p;pos[x0]=-1;tryu(xp);break;}}
  if(S.size()){note="forest not found";continue;}
  for(int i=0;i<(int)C.size();i++)if(us[i]){int e=C[i][3];for(int k=0;k<6;k++){rep(e,1,0);e=N[k%2?1:0][e];}}
  long L=0;int x=0,k=0;do{int e=k?F[x]>>2:F[x]&3;x=N[e][x];k=(F[x]&3)==e;L++;}while(x&&L<=n);
  if(L==n){done=true;printf("HAMILTON cycle walked, r=%d, %.0fs\n",r,el());}else note="closed too early";}
 if(!done)printf("%s, %.0fs\n",note.c_str(),el());fflush(stdout);}}
