// PGL(2,q): random a,b,c, |ab|=3. Contraction lemma by rank certificate (exact lower bound on the largest forest).
// mode 0: Z random or clustered, 4<=lambda<=d/12 , any mu.  mode 1: Z = points of <a,c>, l even, any l; then walk a cycle is NOT done here.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; const u M=2147483647ULL; typedef vector<short> P;
int q,n; mt19937_64 R;
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<unsigned>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;unsigned*x=A[i].data(),*y=A[r].data();for(int j=c;j<n;j++){u t=x[j]+f*y[j];t=(t&M)+(t>>31);t=(t&M)+(t>>31);x[j]=t>=M?t-M:t;}}r++;}return r;}
int inv(int x){int r=1,e=q-2,b=x;for(;e;e>>=1,b=b*b%q)if(e&1)r=r*b%q;return r;}
P mk(int a,int b,int c,int d){P p(q+1);for(int x=0;x<=q;x++){int s,t;if(x==q)s=a,t=c;else s=(a*x+b)%q,t=(c*x+d)%q;p[x]=t?s*inv(t)%q:q;}return p;}
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=y[x[i]];return r;}
int ord(P p){P x=p;for(int k=1;;k++){bool id=true;for(int i=0;i<n;i++)id&=x[i]==i;if(id)return k;x=mul(x,p);}}
P rinv(){for(;;){int a=R()%q,b=R()%q,c=R()%q;if((a*a+b*c)%q)return mk(a,b,c,(q-a)%q);}}
int main(int ac,char**av){q=atoi(av[1]);n=q+1;int mode=atoi(av[2]);double tl=atof(av[3]);int mmin=atoi(av[4]),vmax=atoi(av[5]);R.seed(q*7+mode);auto t0=clock();long T=0,F=0;set<array<int,3>> seen;
 while((clock()-t0)/1e6<tl){P a=rinv(),b=rinv();if(ord(mul(a,b))!=3)continue;P c=rinv();if(c==a||c==b)continue;int m=ord(mul(b,c)),l=ord(mul(a,c));if(m<mmin||l<3||(mode&&l%2))continue;if(mode&&seen.count({m,l,0}))continue;
  auto key=[&](const P&p){return ((int)p[0]*n+p[1])*n+p[2];};P id(n);iota(id.begin(),id.end(),0);vector<int> ix(n*n*n,-1);vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;const P*gs[3]={&a,&b,&c};
  int half=q*(q*q-1)/2; if((half)/(2*m)>vmax)continue;
  for(size_t i=0;i<el.size();i++){array<int,3> z;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);int&t=ix[key(r)];if(t<0){t=el.size();el.push_back(r);}z[s]=t;}nb.push_back(z);}
  int N=el.size(),v=0;vector<int> D(N,-1);for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;x=nb[x][1];D[x]=v;x=nb[x][2];}while(x!=i);v++;}
  if(v%2||v>vmax)continue;
  vector<array<int,3>> E;vector<char> dn(N);for(int i=0;i<N;i++)if(!dn[i]){int x=i;array<int,3>t;for(int k=0;k<3;k++){dn[x]=1;t[k]=D[x];x=nb[x][1];dn[x]=1;x=nb[x][0];}E.push_back(t);}
  vector<set<int>> adj(v);for(auto&t:E)for(int j=0;j<3;j++)for(int k=0;k<3;k++)if(j!=k)adj[t[j]].insert(t[k]);int d=adj[0].size();
  auto full=[&](const set<int>&Z){vector<int> id2(v,-1);for(int z:Z)id2[z]=0;int k=1;for(int i=0;i<v;i++)if(id2[i]<0)id2[i]=k++;vector<vector<unsigned>> A(k,vector<unsigned>(k));
    for(auto&t:E){u w=R()%M;for(int j=0;j<3;j++){int p=id2[t[j]],r=id2[t[(j+1)%3]];if(p==r)continue;A[p][r]=(A[p][r]+w)%M;A[r][p]=(A[r][p]+M-w)%M;}}return k-1-rnk(A);};
  if(mode==0){if(d/12<4)continue;for(int rep=0;rep<2;rep++){int lam=d/12&~1;if(rep==0&&lam>4)lam=4+2*(R()%((lam-2)/2));set<int> Z{(int)(R()%v)};while((int)Z.size()<lam){vector<int> nn;if(rep==0)Z.insert(R()%v);else{// clustered: maximise neighbours in Z
       int best=-1,bs=-1;for(int z:Z)for(int y:adj[z])if(!Z.count(y)){int s=0;for(int w:Z)s+=adj[y].count(w);if(s>bs)bs=s,best=y;}Z.insert(best);}}
     int f=full(Z);T++;F+=f>0;printf("q=%d v=%d m=%d l=%d d=%d lam=%d deficit=%d\n",q,v,m,l,d,lam,f);}}
  else{set<int> Z;int x=0,cnt=0;do{Z.insert(D[x]);cnt++;x=nb[nb[x][0]][2];}while(x);if((int)Z.size()<l){printf("overlap m=%d l=%d\n",m,l);seen.insert({m,l,0});continue;}
     int mx=0,ch=0;vector<int> meet(v);for(auto&t:E){int s=0;for(int w:t)s+=Z.count(w);if(s>=2)ch++;if(s)for(int w:t)if(!Z.count(w))mx=max(mx,++meet[w]);}
     int f=full(Z);T++;F+=f>0;seen.insert({m,l,0});printf("q=%d v=%d m=%d l=%d d=%d Efaces: two-in-Z triples=%d max meet=%d (m/6=%.1f) deficit=%d\n",q,v,m,l,d,ch,mx,m/6.,f);}
  fflush(stdout);}
 printf("# q=%d mode=%d tests=%ld fails=%ld\n",q,mode,T,F);}
