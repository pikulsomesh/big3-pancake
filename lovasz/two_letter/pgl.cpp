// Test of Corollary B of EXPANSION.md on three random involutions of PGL(2,p), 23 <= p <= degree.
// Usage: ./pgl degree maxorder seconds seed 0 0 mmin
// For each group with overlap 1 and |bc| >= mmin: h = max(m/avg distance, (2m - lam2)/2) is a lower bound for e(A)/|A|.
// nmax is the largest n for which the theorems apply (n <= m/3 and n+4 <= h for m >= 8; the constants of section 7 for m = 5, 6, 7).
// Then random sets S of even size with at most nmax neighbours at each point, and two-letter loops, are tested by a rank mod 2^31-1.
// "BAD" must be 0. "iso": smallest e(A) / (m|A|/avg distance) over greedy sets, must be >= 1.
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;for(int j=c;j<n;j++)A[k][j]=(A[k][j]+f*A[r][j])%M;}r++;}return r;}
int main(int C,char**V){int dg=atoi(V[1]),cap=atoi(V[2]);double T0=atof(V[3]);R.seed(atoi(V[4]));int minm=atoi(V[7]);int mf=atoi(V[5]),extra=atoi(V[6]);auto t0=chrono::steady_clock::now();set<array<int,3>>seen;map<string,int>st;
 auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el_()<T0){int p;{static const int pr[]={23,25,29,31,37,41,43};do p=pr[rnd(7)];while(p==25||p>dg);}int n=p+1;P a(n),b(n),c(n);
  auto inv=[&](P&z){ // random involution x->(ux+w)/(tx-u), odd (nonsquare det) => det=-(u^2+wt)
    while(1){long u=rnd(p),w=rnd(p),t=rnd(p);long D=((-(u*u+w*t))%p+p)%p;if(!D)continue;long r=1,e=(p-1)/2,bb=D;for(;e;e>>=1,bb=bb*bb%p)if(e&1)r=r*bb%p;if(r==1)continue;
     auto iv=[&](long x){long r=1,e=p-2;for(;e;e>>=1,x=x*x%p)if(e&1)r=r*x%p;return r;};
     for(long x=0;x<p;x++){long d=(t*x-u+p)%p,nu=(u*x+w)%p;z[x]=d?nu*iv(d)%p:p;}z[p]=t?u*iv(t)%p:p;break;}};
  inv(a);inv(b);inv(c);{P x=mul(a,b);P y=mul(x,mul(x,x));P x2=x;bool id3=1,id1=1;for(int i=0;i<n;i++){id3&=y[i]==i;id1&=x[i]==i;}if(!id3||id1)continue;}
  if(a==b||a==c||b==c)continue;P e(n);iota(e.begin(),e.end(),0);
  map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<int>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();auto ord=[&](int x,int y){int g=0,k=0;do{g=nb[nb[g][x]][y];k++;}while(g);return k;};
  if(ord(0,1)!=3)continue;int m=ord(1,2),l=ord(0,2);if(m<minm||l<3||(mf&&m!=mf)||N/(2*m)%2||N/(2*l)%2)continue;if(!seen.insert({N,m,l}).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(v>1700||pt[0]==pt[nb[0][0]])continue;
  vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);int d=nbh.size();if(d!=2*m)continue;

  vector<vector<int>>ad(v);for(auto&t:tr)for(int i=0;i<3;i++){ad[t[i]].push_back(t[(i+1)%3]);ad[t[i]].push_back(t[(i+2)%3]);}
  // average distance, ball sizes
  vector<int>ds(v,-1);vector<int>qq{0};ds[0]=0;double W=0;for(size_t i=0;i<qq.size();i++){W+=ds[qq[i]];for(int y:ad[qq[i]])if(ds[y]<0)ds[y]=ds[qq[i]]+1,qq.push_back(y);}
  double db=W/v;int diam=ds[qq.back()];
  // second eigenvalue via power iteration on A+2m
  vector<double>f(v),f2(v);for(auto&x:f)x=(double)(R()%1000)-500;double la=0;for(int it=0;it<1500;it++){double av=0;for(double x:f)av+=x;av/=v;double nn=0;for(auto&x:f)x-=av,nn+=x*x;nn=sqrt(nn);for(auto&x:f)x/=nn;la=0;for(int i=0;i<v;i++){f2[i]=2*m*f[i];for(int y:ad[i])f2[i]+=f[y];la+=f2[i]*f[i];}f.swap(f2);}
  la-=2*m;double h=max(m/db,(2*m-la)/2);
  // iso test: greedy sets
  int isoN=0;double isoR=1e9;for(int rep=0;rep<30;rep++){vector<char>A(v);vector<int>c(v);int k=0;double e=0;int x=rnd(v);while(k<v/2){A[x]=1;k++;e+=2*m-2*c[x];for(int y:ad[x])c[y]++;isoN++;isoR=min(isoR,e/(m*(double)k/db));int best=-1,bv=-1;for(int t=0;t<v;t++)if(!A[t]&&(c[t]>bv||(c[t]==bv&&R()%3==0)))bv=c[t],best=t;x=best;}}
  int nmax=m>=8?min((int)floor(h-4+1e-9),m/3):0;{double k2=m==7?4.728:m==6?6.0:6.601,k3=m==7?6.556:m==6?7.286:99;if(m<8)nmax=h+1e-6>=k3?3:h+1e-6>=k2?2:0;}
  int npass=0,nfail=0,nbad=0,npl=0,nblo=0,nbadlo=0,maxlam=0;
  auto test=[&](vector<char>&S,vector<char>*Zc){int k=Zc?2:1;vector<int>lab(v,-1);for(int i=0;i<v;i++)if(S[i])lab[i]=Zc?(*Zc)[i]:0;for(int i=0;i<v;i++)if(lab[i]<0)lab[i]=k++;int D=k-1;vector<vector<U>>A(D,vector<U>(D));
    for(int hh=0;hh<H;hh++)if(S[tr[hh][0]]+S[tr[hh][1]]+S[tr[hh][2]]<2){int p=lab[tr[hh][0]],q=lab[tr[hh][1]],r=lab[tr[hh][2]];U t=1+R()%(M-1);
      vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}
    return D-rk(A);};
  auto nn=[&](vector<char>&S){int b=0;for(int i=0;i<v;i++){int c=0;for(int y:ad[i])c+=S[y];b=max(b,c);}return b;};
  if(nmax>=2){
   // greedy random sets with every point having <= nmax neighbours in S (as large as possible, or random size), even size
   for(int rep=0;rep<12&&el_()<T0;rep++){vector<char>S(v);vector<int>c(v),o2(v);iota(o2.begin(),o2.end(),0);shuffle(o2.begin(),o2.end(),R);vector<int>in;int lim=rep%3?v:2+rnd(12);
     if(rep%2){int w=rnd(v);stable_sort(o2.begin(),o2.end(),[&](int x,int y){return (find(ad[w].begin(),ad[w].end(),x)!=ad[w].end())>(find(ad[w].begin(),ad[w].end(),y)!=ad[w].end());});}
     for(int x:o2){if((int)in.size()>=lim)break;bool ok=1;for(int y:ad[x])if(c[y]>=nmax){ok=0;break;}if(ok){S[x]=1;in.push_back(x);for(int y:ad[x])c[y]++;}}
     if(in.size()%2){S[in.back()]=0;in.pop_back();}if(in.size()<2)continue;maxlam=max(maxlam,(int)in.size());int def=test(S,0);npass++;if(def)nbad++;}
   // two-letter loops by random walk closing: dfs shortest
   vector<int>dist(N,99);{deque<int>Q{0};dist[0]=0;while(Q.size()){int y=Q.front();Q.pop_front();for(int s=1;s<3;s++){int x=nb[nb[y][s]][0];if(dist[x]>98){dist[x]=dist[y]+1;Q.push_back(x);}}}}
   vector<int>w;vector<char>us(v);long nodes=0;int cnt=0;
   function<void(int,int,int)>dfs=[&](int g,int left,int mk){if(cnt>=6||++nodes>300000)return;int x=nb[g][0];if(us[pt[x]])return;us[pt[x]]=1;for(int s=1;s<3;s++){int y=nb[x][s];w.push_back(s);if(left==1){if(y==0&&(mk|s)==3){cnt++;vector<char>S(v),Z(v);int g2=0;for(int t:w){int xx=nb[g2][0];S[pt[xx]]=1;if(t==2)Z[pt[xx]]=1;g2=nb[xx][t];}
       int n=nn(S),L=w.size();bool hyp=L%2?max(2*n+4,n+9)<=nmax:n<=nmax;int def=test(S,L%2?&Z:0);if(hyp){npl++;if(def)nbad++;}else{nblo++;if(def)nbadlo++;}}}else if(dist[y]<=left-1)dfs(y,left-1,mk|s);w.pop_back();}us[pt[x]]=0;};
   for(int L=3;L<=30&&nodes<300000&&el_()<T0;L++){cnt=0;dfs(0,L,0);}
  }
  printf("m=%d l=%d v=%d diam=%d avg=%.2f lam2=%.2f h=%.2f nmax=%d | iso sets %d min ratio %.3f | sets %d (largest %d) loops-in-hyp %d BAD %d | loops outside %d bad %d\n",m,l,v,diam,db,la,h,nmax,isoN,isoR,npass,maxlam,npl,nbad,nblo,nbadlo);fflush(stdout);
 }}
