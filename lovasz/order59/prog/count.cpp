// count l m < sets : the counts for (M2) (f <= m-1, e <= (2m-3)f, T <= min(f,n)), for every set of T3/T4 relations; own matrices mod p
#include <bits/stdc++.h>
using namespace std;typedef unsigned long long u;typedef __int128 L;typedef array<u,9> M;typedef array<u,3> V;
u p;u mu(u a,u b){return (L)a*b%p;}u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}
bool isp(u n){p=n;u d=n-1;int s=0;while(d%2==0)d/=2,s++;for(u a:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(a,d);if(x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s&&!ok;i++){x=mu(x,x);ok=x==n-1;}if(!ok)return false;}return true;}
u tc(int n){for(u g=2;;g++){u w=pw(g,(p-1)/(2*n));bool ok=true;for(int d=1;d<2*n;d++)if(pw(w,d)==1)ok=false;if(ok)return (w+pw(w,p-2))%p;}}
M G[3];int l,m;
M mm(const M&a,const M&b){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){u s=0;for(int k=0;k<3;k++)s=(s+mu(a[3*i+k],b[3*k+j]))%p;r[3*i+j]=s;}return r;}
V mv(const M&a,const V&b){V r;for(int i=0;i<3;i++){u s=0;for(int k=0;k<3;k++)s=(s+mu(a[3*i+k],b[k]))%p;r[i]=s;}return r;}
M ev(const string&w){M r={1,0,0,0,1,0,0,0,1};for(char c:w)r=mm(r,G[c-'a']);return r;}
string rv(string w){reverse(w.begin(),w.end());return w;}
int main(int c,char**v){l=atoi(v[1]);m=atoi(v[2]);u N=2*l*m;u q0=(1000000000000000000ULL/N)*N+1;while(!isp(q0))q0+=N;p=q0;u ql=tc(l),qm=tc(m);u Q[3][3]={{0,1,ql},{1,0,qm},{ql,qm,0}};
 for(int i=0;i<3;i++){for(int r=0;r<3;r++)for(int k=0;k<3;k++)G[i][3*r+k]=r!=i?r==k:(k==i?p-1:Q[i][k]);}
 vector<string> D;for(int i=0;i<m;i++)for(string b:{"","b"}){string s;for(int j=0;j<i;j++)s+="bc";D.push_back(s+b);}int d2=2*m;
 u iv=pw((4+p-mu(qm,qm))%p,p-2);V v0={1,mu((2+mu(qm,ql))%p,iv),mu((2*ql+qm)%p,iv)};assert(mv(G[1],v0)==v0&&mv(G[2],v0)==v0&&mv(G[0],v0)!=v0);
 vector<string> P={""};for(auto&d:D)P.push_back(d+"a");vector<vector<int>> two(d2);for(int i=0;i<d2;i++)for(auto&e:D)if(e!=""&&e!="b"){two[i].push_back(P.size());P.push_back(D[i]+"a"+e+"a");}
 int NP=P.size();vector<V> im;map<V,int> ix;for(int i=0;i<NP;i++){im.push_back(mv(ev(P[i]),v0));ix[im[i]]=i;}assert((int)ix.size()==NP);
 vector<int> mate(d2);{map<M,int> n;for(int i=0;i<d2;i++)n[ev(D[i])]=i;for(int i=0;i<d2;i++)mate[i]=n.at(ev(D[i]+"b"));}
 map<string,set<pair<int,int>>> memo;auto pr=[&](const string&r)->set<pair<int,int>>&{auto it=memo.find(r);if(it!=memo.end())return it->second;auto&S=memo[r];M R=ev(r);for(auto&x:P)for(auto&d:D){M C=mm(mm(ev(x+d),R),ev(rv(x+d)));for(int i=0;i<NP;i++){auto j=ix.find(mv(C,im[i]));if(j!=ix.end()&&j->second!=i)S.insert({min(i,j->second),max(i,j->second)});}}return S;};
 string ln;long tot=0,least=1e9;int mb=1e9,bad=0,ns=0,ng=0;while(getline(cin,ln)){ns++;vector<int> f(NP);iota(f.begin(),f.end(),0);function<int(int)> g=[&](int x){while(f[x]!=x)x=f[x];return x;};
  if(ln!="none"){string s=ln;for(size_t a;(a=s.find(" & "))!=string::npos;s=s.substr(a+3))for(auto&q:pr(s.substr(0,a)))f[g(q.first)]=g(q.second);for(auto&q:pr(s))f[g(q.first)]=g(q.second);}
  vector<int> cl(NP);set<int> cs;for(int i=0;i<NP;i++)cs.insert(cl[i]=g(i));int b2=cs.size();mb=min(mb,b2);set<int> near;for(int i=0;i<d2;i++)near.insert(cl[1+i]);if((int)near.size()!=d2){ng++;printf("NEAR|%s\n",ln.c_str());continue;}
  double qmax=8.0*(m-1)*(m-1)/m;if(qmax/b2>0.4){ng++;printf("FAIL|%s\n",ln.c_str());continue;}
  const int INF=1e9;vector<vector<int>> T(m+1,vector<int>(m+1,INF));vector<int> cnt(NP),isn(NP);for(int x:near)isn[x]=1;
  for(int S=0;S<1<<d2;S++){int z=0,b=0,ss=0;for(int i=0;i<d2;i++)if(i<mate[i]){int k=(S>>i&1)+(S>>mate[i]&1);z+=!k;b+=k==2;ss+=k*k;}int d=__builtin_popcount(S);if(z==m){T[m][0]=1;continue;}
   vector<int> tch;int loss=0;set<int> dummy;static vector<char> in;in.assign(NP,0);for(int i=0;i<d2;i++)if(S>>i&1)in[cl[1+i]]=1;
   for(int i=0;i<d2;i++)if(S>>i&1)for(int t:two[i]){int q=cl[t];if(!cnt[q]++)tch.push_back(q);}
   for(int q:tch){if(q==cl[0]||in[q])loss+=cnt[q];else if(!isn[q])loss+=cnt[q]-1;cnt[q]=0;}
   T[z][b]=min(T[z][b],1+d+d*d-ss-loss);}
  vector<int> nm(m);int NN=0;for(int f0=1;f0<m;f0++){for(int n=1;n<=400;n++){double N=2*n,s=0;for(int j=0;j<4000;j++){double b=j==0?1:j==1?2*m+1:j<5?b2:max(b2,b2*((j+1)/5+1));if(j>5&&b>=N)break;s+=max(0.0,N-b);}if(m*N*N<=4.0*(2*m-2)*f0*s+1e-6)nm[f0]=n;}NN=max(NN,nm[f0]);}
  int ZM=2*m,BM=NN*m+1;vector<vector<int>> cur(ZM,vector<int>(BM,INF));cur[0][0]=0;long bd0=bad;
  for(int n=1;n<=NN;n++){vector<vector<int>> nx(ZM,vector<int>(BM,INF));for(int z=0;z<ZM;z++)for(int b=0;b<=(n-1)*m;b++)if(cur[z][b]<INF)for(int y=0;y<=m&&z+y<ZM;y++)for(int e=0;e<=m;e++)if(T[y][e]<INF)nx[z+y][b+e]=min(nx[z+y][b+e],cur[z][b]+T[y][e]);cur=nx;if(n<2)continue;if(bad>bd0)break;
   for(int f0=1;f0<m;f0++)if(n<=nm[f0])for(int q1=0;q1<=f0;q1++)for(int t=0;t<=min(f0,n);t++)for(int e=0;e<=(2*m-(t?5:3))*f0;e++){int x=m*n-2*e-2*(f0-q1)-q1-t;if(x<0||x%3||x+e+f0-q1>n*(n-1)/2)continue;tot++;int w=q1+t<ZM?cur[q1+t][x]:INF;if(w<INF)least=min(least,(long)w-n*n);if(w<=n*n){if(bad-bd0<2)printf("not contradicted n=%d f=%d q1=%d T=%d e=%d sum=%d %s\n",n,f0,q1,t,e,w,ln.c_str());bad++;}}}
  if(bad>bd0)printf("FAIL|%s\n",ln.c_str());
 }
 printf("l=%d m=%d: %d sets, least b(2) %d, size estimate fails %d; %ld cases, least sum G - n^2: %ld, not contradicted %d\n",l,m,ns,mb,ng,tot,least,bad);}
