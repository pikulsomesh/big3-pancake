// Tests for ABAC_LIMITS.md (loop (abac)^k): distinct points, (Z1), components off the loop, divisor condition of
// Theorem 5, (Z2) by an exact minimum cut (v <= 420), forest by the rank of a random matrix mod 2^31-1 (v <= 800).
// Random permutation groups with (ab)^3 = 1, bipartite, overlap 1, |bc|, |ac| >= 5, v even.
// This version: only |ac| and |bc| both odd; each group is tested for (a,b,c) (side0) and (b,a,c) (side1).
// Build: g++ -O3 -march=native -o m2 m2.cpp
// Usage: ./m2 DEGREE MAXORDER SECONDS SEED MINORDER     (runs stop by the clock, so counts vary)
// Runs in the paper: ./m2 13 12000 75 11 0 ; ./m2 16 30000 75 12 0
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;for(int j=c;j<n;j++)A[k][j]=(A[k][j]+f*A[r][j])%M;}r++;}return r;}
int smin(int m){double g=0;for(int j=2;j<=m+1;j++){double q=1e9;for(int n=j;n<=2*j-2;n++)q=min(q,ceil(n*(2*m+1-n)/2.0));q=min(q,(double)j*m);g=max(g,q);}return (int)ceil(2*(g-m+1)/(2*m-3)-1e-9);}
bool crit(int m,int k){int s=smin(m),t=(s+1)/2;for(int q=max(t,2);q<=k;q++)if(k%q==0&&(q<=m-1||(q%3==0&&q<=3*(m-1))))return false;return true;}
int mincut(vector<vector<int>>w){int n=w.size(),best=1e9;vector<int>id(n);iota(id.begin(),id.end(),0);while(n>1){vector<int>s(n),u(n);int p=-1,q=-1;for(int i=0;i<n;i++){int b=-1;for(int j=0;j<n;j++)if(!u[j]&&(b<0||s[j]>s[b]))b=j;u[b]=1;p=q;q=b;if(i==n-1)best=min(best,s[b]);for(int j=0;j<n;j++)s[j]+=w[b][j];}
 for(int j=0;j<n;j++){w[p][j]+=w[q][j];w[j][p]=w[p][j];}w[p][p]=0;for(int j=0;j<n;j++){w[q][j]=w[n-1][j];}for(int j=0;j<n;j++)w[j][q]=w[j][n-1];w[q][q]=0;n--;}return best;}
int main(int C,char**V){int dg=atoi(V[1]),cap=atoi(V[2]);double T0=atof(V[3]);R.seed(atoi(V[4]));int lo=atoi(V[5]);auto t0=chrono::steady_clock::now();set<array<int,5>>seen;map<string,int>st;
 for(int m:{5,6,7,8,9,10,11,13,15})printf("m=%d smin=%d\n",m,smin(m));
 P pa,pb,pc;int pend=0,sd=0;while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<T0){int n=6+rnd(dg-5);P a(n),b,c;iota(a.begin(),a.end(),0);b=c=a;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}
  shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}
  if(pend){a=pa;b=pb;c=pc;n=a.size();pend=0;sd=1;}else{sd=0;if(a==b||a==c||b==c)continue;}P e(n);iota(e.begin(),e.end(),0);auto O=[&](P x){int k=1;P y=x;while(y!=e){y=mul(y,x);k++;}return k;};
  int m=O(mul(b,c)),l=O(mul(a,c)),k=O(mul(mul(a,b),mul(a,c)));if(m<5||l<5||!(l%2)||!(m%2)||O(mul(a,b))!=3)continue;
  map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<int>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  int N=el.size();if(!ok||N<lo)continue;int v=N/(2*m);
  vector<int>pt(N,-1),hx(N,-1);v=0;int H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(v%2)continue;set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);if((int)nbh.size()!=2*m||nbh.count(0))continue;
  if(!sd){if(!seen.insert({N,m,l,k,0}).second)continue;pend=1;pa=b;pb=a;pc=c;}string cl=l%2&&m%2?"bothodd ":l%2?"l odd   ":m%2?"m odd   ":"both even ";st[cl+"0 groups (overlap1,v even)"]++;
  vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  vector<int>Z(v);vector<char>ring(H);int g=0,cnt=0;for(int i=0;i<k;i++)for(int s=2;s>0;s--){/*a b a c*/int w[2]={0,0};(void)w;int x=nb[g][0];ring[hx[g]]=1;if(!Z[pt[g]]++)cnt++;g=nb[x][s==2?1:2];}
  bool dist=cnt==2*k;if(g)puts("ERR");if(!dist){st[cl+"1 NOT distinct"]++;if(l%2)printf("VIOLATION distinct N=%d m=%d l=%d k=%d\n",N,m,l,k);continue;}
  bool z1=true;for(int h=0;h<H;h++)if(!ring[h]){int q=0;for(int p:tr[h])q+=Z[p]>0;if(q>1)z1=false;}
  printf("N=%d m=%d l=%d k=%d side%d Z1=%d crit=%d\n",N,m,l,k,sd,z1,crit(m,k));if(!z1){st[cl+"1 distinct, Z1 fails"]++;continue;}st[cl+"1 Z1 holds"]++;
  vector<int>co(v,-1);int nc=0;vector<int>sz;vector<vector<int>>at(v);for(int h=0;h<H;h++)for(int p:tr[h])at[p].push_back(h);for(int i=0;i<v;i++)if(!Z[i]&&co[i]<0){vector<int>Q{i};co[i]=nc;for(size_t j=0;j<Q.size();j++)for(int h:at[Q[j]])for(int p:tr[h])if(!Z[p]&&co[p]<0){co[p]=nc;Q.push_back(p);}sz.push_back(Q.size());nc++;}
  bool ev=nc<2*m;for(int s:sz)if(s%2)ev=false;st[cl+(nc==1?"2 one comp":ev?"2 comps even":"2 ODD/many comps")]++;
  bool cr=crit(m,k);st[cl+(cr?"3 divisor criterion yes":"3 divisor criterion no")]++;if(cr&&ev)st[cl+"4 Theorem applies"]++;
  if(v<=420){int mn=1e9;for(int q=0;q<nc;q++){vector<int>ix(v,-1);int z=0;for(int i=0;i<v;i++)if(co[i]==q)ix[i]=z++;vector<vector<int>>w(z,vector<int>(z));for(int h=0;h<H;h++){vector<int>u;for(int p:tr[h])if(ix[p]>=0)u.push_back(ix[p]);for(int x:u)for(int y:u)if(x!=y)w[x][y]+=u.size()==3?1:2;}if(z>1)mn=min(mn,mincut(w)/2);}
   st[cl+(mn>=m?"5 Z2 holds by min cut":"5 Z2 FAILS")]++;if(cr)st[cl+(mn>=m?"6 criterion & Z2 holds":"6 CRITERION BUT Z2 FAILS")]++;}
  if(v<=800){vector<int>lab(v);int q=1;for(int i=0;i<v;i++)lab[i]=Z[i]?0:q++;int D=q-1;vector<vector<U>>A(D,vector<U>(D));for(int h=0;h<H;h++)if(!ring[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;U t=1+R()%(M-1);vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}
   bool good=rk(A)==D;st[cl+(good?"7 forest exists":"7 NO forest")]++;if(cr&&ev&&!good)puts("THEOREM VIOLATED");if(cr&&ev&&good)st[cl+"8 applies & forest exists"]++;}
  else st[cl+"7 too big"]++;
 }
 for(auto&x:st)printf("%s: %d\n",x.first.c_str(),x.second);}
