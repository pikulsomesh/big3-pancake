// Direct test of Theorem C and Corollary D (EXPANSION.md).
// Usage: ./local seconds seed mode     mode 0: groups (Z_M)^2:S3 (m = M, v = 3M); mode 1: random monomial groups over Z_M on 3 to 6 letters
// For each group with overlap 1, m >= 8, even v <= 1300: random sets S (even size), concentrated or spread, are kept if
// D: |S| <= m/4-11, or C: some R satisfies all conditions of Theorem C. Then the forest is tested by a rank mod 2^31-1.
#include <bits/stdc++.h>
using namespace std;typedef vector<short>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}int k,Mo;
P mul(const P&g,const P&h){P z(2*k);for(int i=0;i<k;i++){int j=h[i];z[i]=g[j];z[k+i]=(h[k+i]+g[k+j])%Mo;}return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;for(int j=c;j<n;j++)A[k][j]=(A[k][j]+f*A[r][j])%M;}r++;}return r;}
int main(int,char**V){double T0=atof(V[1]);R.seed(atoi(V[2]));int mode=atoi(V[3]);auto t0=chrono::steady_clock::now();auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 set<array<int,3>>seen;long nC=0,nD=0,bad=0,gr=0;map<int,int>Rs;
 while(el_()<T0){k=mode?3+rnd(4):3;Mo=mode?2+rnd(120):52+rnd(140);P e(2*k,0);for(int i=0;i<k;i++)e[i]=i;P a=e,b=e,c=e;
  auto sw=[&](P&x,int i,int j,int s){x[i]=j;x[j]=i;x[k+i]=s;x[k+j]=(Mo-s)%Mo;};
  if(!mode){sw(a,0,1,0);sw(b,1,2,0);sw(c,1,2,1);}
  else{if(k<6||rnd(2)){sw(a,0,1,0);sw(b,1,2,0);if(k==6&&rnd(2)){sw(a,3,4,0);sw(b,4,5,0);}else if(k>=5){sw(a,3,4,0);sw(b,3,4,0);}}else{sw(a,0,1,0);sw(a,2,3,0);sw(a,4,5,0);sw(b,1,2,0);sw(b,3,4,0);sw(b,5,0,0);}
   vector<int>o(k);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);int q=1+rnd(k/2);for(int i=0;i<q;i++)sw(c,o[2*i],o[2*i+1],rnd(Mo));}
  if(a==c||b==c)continue;map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<int>par{0};bool ok=1;P*g3[3]={&a,&b,&c};const size_t cap=150000;
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int t=0;t<3;t++){P y=mul(el[i],*g3[t]);auto it=id.find(y);if(it==id.end()){if(el.size()>=cap){ok=0;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=0;break;}r[t]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();auto ord=[&](int x,int y){int g=0,t=0;do{g=nb[nb[g][x]][y];t++;}while(g);return t;};if(ord(0,1)!=3)continue;int m=ord(1,2),l=ord(0,2);if(m<8||N/(2*m)%2||N/(2*m)>1300)continue;if(!seen.insert({N,m,l}).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(pt[0]==pt[nb[0][0]])continue;vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nh;for(int g=0;g<N;g++)if(pt[g]==0)nh.insert(pt[nb[g][0]]);if((int)nh.size()!=2*m)continue;
  vector<vector<int>>ad(v);for(auto&t:tr)for(int i=0;i<3;i++){ad[t[i]].push_back(t[(i+1)%3]);ad[t[i]].push_back(t[(i+2)%3]);}
  vector<int>ds(v,-1),q{0};ds[0]=0;for(size_t i=0;i<q.size();i++)for(int y:ad[q[i]])if(ds[y]<0)ds[y]=ds[q[i]]+1,q.push_back(y);int diam=ds[q.back()];vector<int>B(diam+1);for(int x:ds)for(int r=x;r<=diam;r++)B[r]++;
  int c0=0,d0=0,b0=0,ml=0;for(int rep=0;rep<30&&el_()<T0;rep++){int lam=2+2*rnd(max(2,m/8));if(lam>v/2)continue;vector<char>S(v);int have=0,w=rnd(v);vector<int>pool;int ty=rep%3;if(ty==0){pool.resize(v);iota(pool.begin(),pool.end(),0);}else if(ty==1)pool=ad[w];else for(int i=0;i<v;i++)if(ds[i]==0||ds[i]==diam)pool.push_back(i);
    shuffle(pool.begin(),pool.end(),R);for(int x:pool)if(have<lam)S[x]=1,have++;if(have%2||have<2)continue;lam=have;
    int n=2;for(int i=0;i<v;i++){int t=0;for(int y:ad[i])t+=S[y];n=max(n,t);}
    bool D=4*(lam+11)<=m,CC=0;int Rg=0;if(3*n<=m)for(int r=1;r*(n+6)<=m&&!CC;r++){bool g=1;for(int j=r;j<diam;j++)if(B[j]<2*(j+1)*(lam+11))g=0;if(g)CC=1,Rg=r;}
    if(D&&!CC){puts("D without C?");return 1;}if(!CC)continue;
    vector<int>lab(v,-1);int kk=1;for(int i=0;i<v;i++)lab[i]=S[i]?0:kk++;int Dm=kk-1;vector<vector<U>>A(Dm,vector<U>(Dm));
    for(auto&t:tr)if(S[t[0]]+S[t[1]]+S[t[2]]<2){int p=lab[t[0]],q=lab[t[1]],r=lab[t[2]];U co=1+R()%(M-1);vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U f=i.second*j.second>0?co:M-co;auto&x=A[i.first-1][j.first-1];x=(x+f)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-f)%M;}}
    int def=Dm-rk(A);c0++;if(D)d0++;if(def)b0++;ml=max(ml,lam);Rs[Rg]++;}
  if(c0){gr++;printf("m=%d l=%d v=%d diam=%d: C-sets %d, of these D-sets %d, largest %d, bad %d\n",m,l,v,diam,c0,d0,ml,b0);fflush(stdout);}nC+=c0;nD+=d0;bad+=b0;}
 printf("## groups %ld, sets with C %ld, with D %ld, BAD %ld; R used:",gr,nC,nD,bad);for(auto&x:Rs)printf(" %d:%d",x.first,x.second);puts("");}
