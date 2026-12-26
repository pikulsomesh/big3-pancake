// Test of the main theorem on ARBITRARY even sets S (not only faces), |S| even.  usage: any_set psl|sym q maxorder seconds seed maxv dmin dmax [largest |S|/d, default 0.5]
// S is grown in several ways: uniform, clustered in a neighbourhood, greedy maximal number p of blocked triples, greedy maximal max zeta,
// inside the neighbourhood of one or two points. One output line per (graph, |S|, class of p) with number of sets tested and of failures.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> Perm; typedef unsigned long long u64;
static const u64 P=2147483647ULL; mt19937_64 rng; int N; vector<int> R[3];
Perm mul(const Perm&g,const Perm&h){Perm r(g.size());for(size_t i=0;i<g.size();i++)r[i]=h[g[i]];return r;}
int ord(const Perm&g){Perm e(g.size()),h=g;iota(e.begin(),e.end(),0);int k=1;while(h!=e){h=mul(h,g);k++;}return k;}
u64 pw(u64 a,u64 e){u64 r=1;for(;e;e>>=1,a=a*a%P)if(e&1)r=r*a%P;return r;}
int rankMod(vector<vector<u64>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u64 iv=pw(A[r][c],P-2);
 for(int i=r+1;i<n;i++)if(A[i][c]){u64 f=P-A[i][c]*iv%P;u64*x=A[i].data();const u64*y=A[r].data();for(int j=c;j<n;j++)x[j]=(x[j]+f*y[j])%P;}r++;}return r;}
int Qp;
Perm mob(int A,int B,int C,int D){auto inv=[](int x){return (int)([&]{long long r=1,b=x;int e=Qp-2;for(;e;e>>=1,b=b*b%Qp)if(e&1)r=r*b%Qp;return r;}());};
 Perm p(Qp+1);for(int x=0;x<=Qp;x++){int n=x==Qp?A:(A*x+B)%Qp,d=x==Qp?C:(C*x+D)%Qp;p[x]=d?n*inv(d)%Qp:Qp;}return p;}
Perm invol(bool sym){if(!sym)for(;;){int a=rng()%Qp,b=rng()%Qp,c=rng()%Qp;if((a*a+b*c)%Qp)return mob(a,b,c,(Qp-a)%Qp);}
 Perm r(Qp),s(Qp);iota(r.begin(),r.end(),0);s=r;shuffle(s.begin(),s.end(),rng);int c=1+rng()%(Qp/2);for(int j=0;j<c;j++){r[s[2*j]]=s[2*j+1];r[s[2*j+1]]=s[2*j];}return r;}
bool build(const Perm*g,int maxo){Perm e(g[0].size());iota(e.begin(),e.end(),0);map<Perm,int>ix{{e,0}};vector<Perm>el{e};for(auto&r:R)r.clear();
 for(size_t i=0;i<el.size();i++)for(int j=0;j<3;j++){Perm w=mul(el[i],g[j]);auto z=ix.emplace(w,(int)el.size());if(z.second)el.push_back(w);R[j].push_back(z.first->second);if((int)el.size()>maxo)return false;}N=el.size();return true;}
int main(int argc,char**argv){bool sym=string(argv[1])=="sym";Qp=atoi(argv[2]);int maxo=atoi(argv[3]),secs=atoi(argv[4]);rng.seed(atoi(argv[5]));int maxv=atoi(argv[6]),dmin=atoi(argv[7]),dmax=atoi(argv[8]);double lf=argc>9?atof(argv[9]):0.5;
 map<vector<int>,int>seen;
 for(time_t t0=time(0);time(0)-t0<secs;){Perm g[3]={invol(sym),invol(sym),invol(sym)};if(g[0]==g[1]||ord(mul(g[0],g[1]))!=3||g[2]==g[0]||g[2]==g[1])continue;
  int l=ord(mul(g[0],g[2])),m=ord(mul(g[1],g[2])),k=ord(mul(mul(g[0],g[1]),mul(g[0],g[2])));
  if(rng()%2){swap(l,m);swap(g[0],g[1]);} if(2*m<dmin||m<3)continue;
  if(seen[{l,m,k}]>=3)continue;if(!build(g,maxo)){seen[{l,m,k}]++;continue;}if(seen[{l,m,k,N}]++>=2)continue;
  vector<int>pt(N,-1);int v=0;for(int x=0;x<N;x++)if(pt[x]<0){int u=x;do{pt[u]=v;u=R[2][u];pt[u]=v;u=R[1][u];}while(u!=x);v++;}
  vector<array<int,3>>tr;{vector<char>s(N,0);for(int x=0;x<N;x++)if(!s[x]){int u=x;for(int i=0;i<3;i++){s[u]=1;u=R[0][u];s[u]=1;u=R[1][u];}
    array<int,3>t={pt[x],pt[R[0][x]],pt[R[0][R[1][x]]]};if(t[0]==t[1]||t[1]==t[2]||t[0]==t[2]){tr.clear();break;}tr.push_back(t);}}
  if(tr.empty())continue;
  if(v%2||v>maxv)continue;vector<set<int>>nb(v);for(auto&t:tr)for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)nb[t[i]].insert(t[j]);
  int d=nb[0].size();if(d<dmin||d>dmax)continue;int mu=2*m/d;vector<vector<int>>at(v);for(int i=0;i<(int)tr.size();i++)for(int x:tr[i])at[x].push_back(i);
  int trials=v<=60?60:v<=200?20:6;
  for(int l=2;l<=lf*d;l+=2){map<int,array<int,2>>res;for(int it=0;it<trials;it++){int mode=it%5;vector<char>in(v,0);vector<int>S;auto add=[&](int x){in[x]=1;S.push_back(x);};
    int w=rng()%v;vector<int>Nw(nb[w].begin(),nb[w].end());
    if(mode==0)while((int)S.size()<l){int x=rng()%v;if(!in[x])add(x);}
    else if(mode==1||mode==4){vector<int>pool=Nw;if(mode==1)pool.push_back(w);shuffle(pool.begin(),pool.end(),rng);for(int i=0;i<l;i++)add(pool[i]);}
    else {add(w);while((int)S.size()<l){double best=-1;int bx=-1;for(int x=0;x<v;x++)if(!in[x]){double sc=0;
         if(mode==2){for(int i:at[x]){int c=0;for(int y:tr[i])c+=in[y];sc+=c==1?1:c==2?-1:0;}}
         else {for(int y:nb[x])if(!in[y]){int c=0;for(int s:S)c+=nb[y].count(s);sc=max(sc,(double)c);}}
         sc+=(rng()%1000)/ (it<10?1100.0:300.0);if(sc>best){best=sc;bx=x;}}add(bx);}}
    int p=0;for(auto&t:tr)p+=in[t[0]]+in[t[1]]+in[t[2]]==2;
    vector<int>id(v);int n=1;for(int x=0;x<v;x++)id[x]=in[x]?0:n++;int miss=1;for(int rep=0;rep<2&&miss;rep++){vector<vector<u64>>A(n,vector<u64>(n,0));
    for(auto&t:tr)if(in[t[0]]+in[t[1]]+in[t[2]]<2){u64 q=1+rng()%(P-1);for(int i=0;i<3;i++){int x=id[t[i]],y=id[t[(i+1)%3]];A[x][y]=(A[x][y]+q)%P;A[y][x]=(A[y][x]+P-q)%P;}}miss=n-1-rankMod(A);}
    int cl=d>=40?(p<mu*(d-1)?2:3):p<mu*(d-1)?0:1;res[cl][0]++;res[cl][1]+=miss>0;
    if(miss){printf("FAIL cl=%d d=%d l=%d v=%d mu=%d p=%d miss=%d mode=%d N=%d m=%d k=%d\n",cl,d,l,v,mu,p,miss,mode,N,m,k);}}
   for(auto&r:res)printf("N=%d m=%d mu=%d d=%d v=%d k=%d l=%d class=%s tested=%d fail=%d\n",N,m,mu,d,v,k,l,r.first==3?"p>=d-1,d>=40":r.first==2?"p<d-1,d>=40":r.first?"p>=d-1,d<40":"p<d-1",r.second[0],r.second[1]);}
  fflush(stdout);}
}
