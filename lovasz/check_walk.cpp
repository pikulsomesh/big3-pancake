// Independent check of a Theorem E instance (written by the reviewing thread).
// g++ -O3 -march=native -o check_walk check_walk.cpp && ./check_walk 263 80 1     # p, time limit (s), seed; also 307 90 2
// Optional entries x y z of c = [[x, y], [z, -x]] with x^2 + yz = 1 mod p, for the groups of UNIFORM.md,
// then optionally the largest half length of the word (default m/4, so r <= m/2)
// Theorem E instance: PGL(2,p), explicit word, forest after contraction, cycle walked through all of G
#include <bits/stdc++.h>
using namespace std;typedef array<int,4>A;int p;vector<int>iv;
A mu(const A&x,const A&y){return{(x[0]*y[0]+x[1]*y[2])%p,(x[0]*y[1]+x[1]*y[3])%p,(x[2]*y[0]+x[3]*y[2])%p,(x[2]*y[1]+x[3]*y[3])%p};}
A nz(A x){int k=x[0]?0:1;int f=iv[x[k]];for(int&t:x)t=t*f%p;return x;}
int ix(const A&x0){A x=nz(x0);return x[0]?((x[1]*p+x[2])*p+x[3]):p*p*p+x[2]*p+x[3];}
A un(int i){int q=p*p*p;if(i<q)return{1,i/p/p,i/p%p,i%p};i-=q;return{0,1,i/p,i%p};}
int main(int c_,char**v_){p=atoi(v_[1]);double lim=atof(v_[2]);mt19937 R(atoi(v_[3]));iv.assign(p,0);iv[1]=1;for(int i=2;i<p;i++)iv[i]=(long)(p-p/i)*iv[p%i]%p;
 int h=(p+1)/2;auto rd=[&](int i,int d){int x=c_>i?atoi(v_[i]):d;return (x%p+p)%p;};A g[3]={{h,(int)(3ll*h*h%p),1,p-h},{1,0,0,p-1},{rd(4,5),rd(5,-12),rd(6,2),(p-rd(4,5))%p}};int sz=p*p*p+p*p;auto t0=clock();auto el=[&]{return double(clock()-t0)/1e6;};
 vector<char>val(sz);long n=0;for(int i=0;i<sz;i++){A x=un(i);val[i]=(x[0]*x[3]-x[1]*x[2])%p!=0;n+=val[i];}
 vector<int>N[3];for(int k=0;k<3;k++){N[k].assign(sz,-1);for(int i=0;i<sz;i++)if(val[i])N[k][i]=ix(mu(un(i),g[k]));}
 vector<int>pt(sz,-1);int v=0;for(int i=0;i<sz;i++)if(val[i]&&pt[i]<0){int x=i;do{pt[x]=v;x=N[1][x];pt[x]=v;x=N[2][x];}while(x!=i);v++;}int m=n/v/2;
 printf("p=%d |G|=%ld m=%d v=%d %.0fs\n",p,n,m,v,el());int I=ix({1,0,0,1});
 // word by meet in the middle: r even <= m/2, distinct points
 int hmax=c_>7?atoi(v_[7]):m/4;vector<int>wd;int r=0;for(int hl=6;hl<=hmax&&wd.empty();hl++){unordered_map<int,unsigned long>seen;int lim2=300000;for(int t=0;t<lim2&&wd.empty();t++){unsigned long w=0;int x=I;for(int i=0;i<hl;i++){int b=R()&1;w|=(unsigned long)b<<i;x=N[1+b][N[0][x]];}
    // x = product; want second half u with x*u=1: store by x; for u use inverse matrix
    A q=un(x);A in={q[3],(p-q[1])%p,(p-q[2])%p,q[0]};auto it=seen.find(ix(in));seen.emplace(x,w);
    if(it!=seen.end()){vector<int>s;for(int i=0;i<hl;i++)s.push_back(1+(it->second>>i&1));for(int i=0;i<hl;i++)s.push_back(1+(w>>i&1));set<int>Z;int y=I;for(int c:s){y=N[c][N[0][y]];Z.insert(pt[y]);}if(y==I&&Z.size()==s.size())wd=s;}}}
 if(wd.empty()){puts("no word");return 0;}r=wd.size();printf("word r=%d (r<=m/2: %d): ",r,2*r<=m);for(int c:wd)putchar("abc"[c]);printf(" %.0fs\n",el());
 vector<unsigned char>F(sz,1|2<<2);auto rep=[&](int e,int f,int t){int a=F[e]&3,b=F[e]>>2;if(a==f)a=t;else if(b==f)b=t;else puts("BAD REP");F[e]=a|b<<2;};
 vector<char>inZ(v);int y=I;for(int c:wd){int u=N[0][y],w=N[c][u];rep(u,c,0);rep(w,c,0);inZ[pt[w]]=1;y=w;}
 auto walk=[&](bool all){vector<char>s(all?sz:0);if(!all){long L=0;int x=I,k=0;do{int e=k?F[x]>>2:F[x]&3;x=N[e][x];k=(F[x]&3)==e;L++;}while(x!=I);return L;}long cy=0;for(int i=0;i<sz;i++)if(val[i]&&!s[i]){cy++;int x=i,k=0;do{s[x]=1;int e=k?F[x]>>2:F[x]&3;x=N[e][x];k=(F[x]&3)==e;}while(x!=i);}return cy;};
 printf("after toggle: %ld cycles, expected %d\n",walk(1),v-r+1);
 vector<int>id(v);int W=1;for(int i=0;i<v;i++)id[i]=inZ[i]?0:W++;vector<array<int,4>>C;{vector<char>s(sz);for(int i=0;i<sz;i++)if(val[i]&&!s[i]){int x=i,P[3];for(int k=0;k<3;k++){P[k]=id[pt[x]];s[x]=1;x=N[0][x];s[x]=1;x=N[1][x];}if(P[0]!=P[1]&&P[1]!=P[2]&&P[0]!=P[2])C.push_back({P[0],P[1],P[2],i});}}
 int want=(W-1)/2;printf("contracted points %d, usable triples %zu, need %d, %.0fs\n",W,C.size(),want,el());
 long it=0;vector<int>fo;{vector<vector<int>>at(W);for(int i=0;i<(int)C.size();i++)for(int k=0;k<3;k++)at[C[i][k]].push_back(i);
 vector<char>in(W),used(C.size());vector<int>dg(W);auto add=[&](int i){used[i]=1;for(int k=0;k<3;k++){in[C[i][k]]=1;dg[C[i][k]]++;}};auto del=[&](int i){used[i]=0;for(int k=0;k<3;k++)dg[C[i][k]]--;};
 vector<int>q{0};in[0]=1;for(size_t h=0;h<q.size();h++){int x=q[h];shuffle(at[x].begin(),at[x].end(),R);for(int i:at[x]){int o[2],c=0;for(int k=0;k<3;k++)if(C[i][k]!=x)o[c++]=C[i][k];if(!in[o[0]]&&!in[o[1]]){add(i);q.push_back(o[0]);q.push_back(o[1]);}}}
 vector<int>S;for(int i=0;i<W;i++)if(!in[i])S.push_back(i);printf("grown; %zu points left over\n",S.size());
 auto tryp=[&]{for(int u:S)for(int i:at[u]){int o=0,w=0;for(int k=0;k<3;k++)if(!in[C[i][k]]){o++;if(C[i][k]!=u)w=C[i][k];}if(o==2){add(i);vector<int>n2;for(int x:S)if(x!=u&&x!=w)n2.push_back(x);S=n2;return true;}}return false;};
 while(S.size()&&el()<lim){while(tryp());if(S.empty())break;it++;int si=R()%S.size(),u=S[si];
  // swap u with the partner of a pendant leaf
  int i=at[u][R()%at[u].size()];for(int k=0;k<3;k++){int x=C[i][k];if(x==u||!x||!in[x]||dg[x]!=1)continue;int t=-1;for(int j:at[x])if(used[j])t=j;int xp=-1;for(int l=0;l<3;l++)if(C[t][l]!=x&&C[t][l]&&dg[C[t][l]]==1)xp=C[t][l];if(xp<0)continue;int y=-1;for(int l=0;l<3;l++)if(C[i][l]!=u&&C[i][l]!=x)y=C[i][l];if(y==xp||!in[y])continue;del(t);in[xp]=0;add(i);S[si]=xp;break;}}
 for(int i=0;i<(int)C.size();i++)if(used[i])fo.push_back(i);
 // independent forest test
 vector<int>uf(W);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){while(uf[x]!=x)x=uf[x]=uf[uf[x]];return x;};for(int i:fo){int x=f(C[i][0]),y=f(C[i][1]),z=f(C[i][2]);if(x==y||y==z||x==z)puts("NOT A FOREST");uf[x]=y;uf[y]=z;}}
 printf("forest %zu of %d after %ld repairs, %.0fs\n",fo.size(),want,it,el());if((int)fo.size()<want)return 0;
 for(int i:fo){int e=C[i][3];for(int k=0;k<6;k++){rep(e,1,0);e=N[k%2?1:0][e];}}
 long L=walk(0);printf("cycle through identity has length %ld of %ld: %s  %.0fs\n",L,n,L==n?"HAMILTON":"no",el());}
