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
