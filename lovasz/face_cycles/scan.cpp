// Random bipartite G=<a,b,c> (inside Q x Dih_n), (ab)^3=1. For both sides (a,b exchanged): go to R=G/N',
// print l=|ac|, d, eta=mu/|N|, f=gcd(j-1,m/|N|), J = # neighbours on the face of a face point, link word etc.
// usage: scan mode param maxorder seconds seed nmax
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937_64 R;
struct Grp{int N; V r[3];};
static bool gen(const V g[3],int n,int maxo,Grp&G){int k=g[0].size();unordered_map<string,int> id;vector<string> el;
 auto key=[&](const V&p,int t,int e){string s(k+3,0);for(int i=0;i<k;i++)s[i]=p[i];s[k]=t&255;s[k+1]=t>>8;s[k+2]=e;return s;};
 V p(k);iota(p.begin(),p.end(),0);el.push_back(key(p,0,0));id[el[0]]=0;for(int j=0;j<3;j++)G.r[j].clear();
 for(size_t i=0;i<el.size();i++){string s=el[i];int t=(unsigned char)s[k]|((unsigned char)s[k+1]<<8),e=s[k+2];
  for(int j=0;j<3;j++){V q(k);for(int x=0;x<k;x++)q[x]=(unsigned char)s[g[j][x]];int gt=j==2?1%n:0;int nt=e?((t-gt)%n+n)%n:(t+gt)%n;string u=key(q,nt,e^1);
   auto it=id.find(u);int w;if(it==id.end()){w=el.size();if(w>=maxo)return false;id[u]=w;el.push_back(u);}else w=it->second;G.r[j].push_back(w);}}
 G.N=el.size();return true;}
int W(const Grp&G,int x,int a,int b,int t){while(t--){x=G.r[a][x];x=G.r[b][x];}return x;} // x (ab)^t
int ord(const Grp&G,int a,int b){int x=0,i=0;do{x=W(G,x,a,b,1);i++;}while(x);return i;}
// least i | l with b tau^i b tau^i=1, tau=ac  => N' = <tau^i>
int npr(const Grp&G,int a,int b,int l){for(int i=1;i<=l;i++)if(l%i==0){int y=W(G,0,a,2,i);y=G.r[b][y];y=W(G,y,a,2,i);y=G.r[b][y];if(!y)return i;}return l;}
Grp quo(const Grp&G,int a,int i){// right cosets of central-ish normal <tau^i>: x ~ x tau^i
 Grp Q;V c(G.N,-1),rep;for(int x=0;x<G.N;x++)if(c[x]<0){int y=x;do{c[y]=rep.size();y=W(G,y,a,2,i);}while(y!=x);rep.push_back(x);}
 Q.N=rep.size();for(int j=0;j<3;j++)for(int x:rep)Q.r[j].push_back(c[G.r[j][x]]);return Q;}
int main(int c,char**v){string mode=v[1];int k=atoi(v[2]),maxo=atoi(v[3]);double secs=atof(v[4]);R.seed(atoi(v[5]));int nmax=atoi(v[6]);
 auto t0=chrono::steady_clock::now();set<V> seen;
 auto mul=[&](const V&a,const V&b){V r(a.size());for(size_t i=0;i<a.size();i++)r[i]=a[b[i]];return r;};
 auto oo=[&](V p){int n=p.size(),r=1;vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int L=0,x=i;while(!s[x]){s[x]=1;x=p[x];L++;}r=r/__gcd(r,L)*L;}return r;};
 auto rinv=[&](){V p;if(mode=="sym"){p.resize(k);iota(p.begin(),p.end(),0);V q=p;shuffle(q.begin(),q.end(),R);int t=1+R()%(k/2);for(int i=0;i<t;i++)swap(p[q[2*i]],p[q[2*i+1]]);return p;}
  int q=k;p.resize(q+1);while(1){int x=R()%q,y=R()%q,w=R()%q;int det=((-(x*x)-y*w)%q+q)%q;if(!det)continue;
   for(int i=0;i<=q;i++){int nu,de;if(i==q){nu=x;de=w;}else{nu=(x*i+y)%q;de=(w*i+q-x)%q;}if(de==0)p[i]=q;else{int iv=1;for(int e=q-2,b=de;e;e>>=1,b=b*b%q)if(e&1)iv=iv*b%q;p[i]=nu*iv%q;}}return p;}};
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<secs){V g[3];g[0]=rinv();do g[1]=rinv();while(oo(mul(g[0],g[1]))!=3);g[2]=rinv();
  int m0=oo(mul(g[1],g[2])),l0=oo(mul(g[0],g[2]));int n;switch(R()%3){case 0:n=2+R()%nmax;break;case 1:n=2;break;default:n=m0*(1+R()%2);}if(n>nmax)n=2;
  Grp G;if(!gen(g,n,maxo,G))continue;
  for(int s=0;s<2;s++){int A=s,B=1-s;int l=ord(G,A,2),m=ord(G,B,2);if(l%2||m%2||l<6||m<6)continue;
   int i=npr(G,A,B,l);Grp Q=quo(G,A,i);int lb=ord(Q,A,2),mb=ord(Q,B,2);
   V D;{int x=0;do{D.push_back(x);x=Q.r[B][x];D.push_back(x);x=Q.r[2][x];}while(x);}
   V pt(Q.N,-1);int vv=0;for(int x=0;x<Q.N;x++)if(pt[x]<0){int y=x;do{pt[y]=vv;y=Q.r[B][y];pt[y]=vv;y=Q.r[2][y];}while(y!=x);vv++;}
   set<int> nb;for(int x:D)nb.insert(pt[Q.r[A][x]]);int d=nb.size();if(nb.count(0))continue;
   int nN=npr(Q,B,A,mb);nN=mb/nN;int mu=2*mb/d,eta=mu/nN;if(mu%nN)eta=-mu;
   // face points
   V S;{int x=0;for(int t=0;t<lb;t++){S.push_back(pt[x]);x=W(Q,x,A,2,1);}}set<int> SS(S.begin(),S.end());int J=0;string ch;for(int t=1;t<lb;t++)if(nb.count(S[t])){J++;ch+=to_string(t)+",";}
   int f=0,j=-1;if(eta==2){ // reflection r=(bc)^j c in D with ara in D
     for(int t=0;t<mb;t++){int y=Q.r[A][0];y=W(Q,y,B,2,t);y=Q.r[2][y];y=Q.r[A][y];if(pt[y]==0){j=t;break;}}
     f=__gcd(abs(j-1),mb/nN);}
   set<int> ns;for(int x=0;x<Q.N;x++)if(SS.count(pt[x]))ns.insert(pt[Q.r[A][x]]);
   int zm=0;{map<int,set<int>> q;for(int x=0;x<Q.N;x++)if(SS.count(pt[x]))q[pt[Q.r[A][x]]].insert(pt[x]);for(auto&u:q)if(!SS.count(u.first))zm=max(zm,(int)u.second.size());}
   V key{Q.N,lb,mb,d,eta,f,J,zm,j};if(!seen.insert(key).second)continue;
   printf("R=%d l=%d m=%d N=%d d=%d eta=%d f=%d j=%d J=%d zm=%d v=%d S=%d nu=%d ch=%s\n",Q.N,lb,mb,nN,d,eta,f,j,J,zm,vv,(int)SS.size(),(l/lb),ch.c_str());fflush(stdout);}
 }}
