// own coset enumeration in the even subgroup of <a,b,c>: generators p=ab, q=ac, r=bc (r = p^-1 q). Columns p,P,q,Q,r,R. Felsch-like first pass with HLT filling, queue of coincidences.
// ./even rows index|word   stdin: name | rel;rel;.. | word      (relators without the base ones)
#include <bits/stdc++.h>
using namespace std;typedef unsigned char u8;typedef vector<u8> W;
static int iv(int g){return g^1;}
static W conv(const string&s){W r;for(size_t i=0;i+1<s.size();i+=2){char x=s[i],y=s[i+1];if(x==y)continue;int g;if(x=='a')g=y=='b'?0:2;else if(x=='b')g=y=='a'?1:4;else g=y=='a'?3:5;if(r.size()&&r.back()==iv(g))r.pop_back();else r.push_back(g);}return r;}
struct Tab{vector<array<int,6>> t;vector<int> p;size_t dead=0;vector<pair<int,int>> q;
 int rep(int x){int r=x;while(p[r]!=r)r=p[r];while(p[x]!=r){int y=p[x];p[x]=r;x=y;}return r;}
 int neu(){t.push_back({-1,-1,-1,-1,-1,-1});p.push_back(p.size());return p.size()-1;}
 void link(int x,int g,int y){x=rep(x);y=rep(y);int u=t[x][g],v=t[y][iv(g)];if(u<0&&v<0){t[x][g]=y;t[y][iv(g)]=x;return;}if(u>=0&&rep(u)!=y)q.push_back({u,y});if(v>=0&&rep(v)!=x)q.push_back({v,x});if(u<0)t[x][g]=y;if(v<0)t[y][iv(g)]=x;}
 void work(){while(q.size()){auto [a,b]=q.back();q.pop_back();a=rep(a);b=rep(b);if(a==b)continue;if(a>b)swap(a,b);p[b]=a;dead++;auto row=t[b];for(int g=0;g<6;g++)if(row[g]>=0)link(a,g,row[g]);}}
 int at(int x,int g){int y=t[x][g];return y<0?-1:rep(y);}
 void trace(int x,const W&w,bool fill){int i=0,j=w.size(),f=x,b=x,y;while(1){while(i<j&&(y=at(f,w[i]))>=0){f=y;i++;}while(j>i&&(y=at(b,iv(w[j-1])))>=0){b=y;j--;}
   if(i==j){if(f!=b){q.push_back({f,b});work();}return;}if(j==i+1){link(f,w[i],b);work();return;}if(!fill)return;int n=neu();link(f,w[i],n);}}
 long run(const vector<W>&R,const vector<W>&S,size_t L){neu();for(auto&s:S)trace(0,s,1);for(size_t x=0;x<p.size();x++){for(auto&r:R){if(p[x]!=(int)x)break;trace(x,r,1);if(p.size()>L)return -1;}if(p[x]==(int)x)for(int g=0;g<6;g++)if(t[x][g]<0)link(x,g,neu());}return p.size()-dead;}};
int main(int c,char**v){size_t L=atol(v[1]);string K=v[2],ln;int l=atoi(v[3]),m=atoi(v[4]);while(getline(cin,ln)){vector<string> f;string x;stringstream s(ln);while(getline(s,x,'|'))f.push_back(x);vector<W> R;R.push_back({0,4,3});auto pw=[](int g,int n){return W(n,(u8)g);};R.push_back(pw(0,3));R.push_back(pw(2,l));R.push_back(pw(4,m));
  stringstream z(f[1]);while(getline(z,x,';'))if(x.size()){assert(x.size()%2==0);for(string y:{x,"a"+x+"a"}){W w=conv(y);while(w.size()>1&&w[0]==iv(w.back()))w=W(w.begin()+1,w.end()-1);if(w.size())R.push_back(w);}}
  stable_sort(R.begin(),R.end(),[](const W&a,const W&b){return a.size()<b.size();});Tab T;
  if(K=="v"){string ver;for(size_t N:{(size_t)3000,(size_t)30000,(size_t)300000,(size_t)3000000,(size_t)30000000}){N=min(N,L);{Tab A;long k=A.run(R,{},N);int z=A.rep(0);auto go=[&](int g,int n){int x=z;while(n--&&x>=0)x=A.at(x,g);return x;};
    if(A.at(z,0)==z)ver="excluded a=b";for(int i=1;i<l;i++)if(go(2,i)==z)ver="excluded ac";vector<int> e(m);for(int i=0;i<m;i++){e[i]=go(4,i);if(i&&e[i]==z)ver="excluded bc";}
    if(ver.empty())for(int j=1;j<m;j++){W w=conv("a"+[&]{string s;for(int i=0;i<j;i++)s+="bc";return s;}()+"a");int x=z;for(int g:w){x=A.at(x,g);if(x<0)break;}if(x>=0)for(int i=0;i<m;i++)if(e[i]==x)ver="excluded overlap";}
    if(ver.empty()&&k>=0)ver="finite order "+to_string(2*k);}
    if(ver.empty()){Tab B;long k=B.run(R,{{4}},N);if(k>=0)ver=(k<2*m+1?"excluded points ":"finite points ")+to_string(k);}
    if(ver.size()||N==L)break;}printf("%s|%s\n",f[0].c_str(),ver.size()?ver.c_str():"open");fflush(stdout);continue;}
  if(K=="index"){long k=T.run(R,{{4}},L);printf("%s : %ld points, rows %zu\n",f[0].c_str(),k,T.p.size());}
  else{long k=T.run(R,{},L);W w=conv(f[2]);bool ok=false;for(size_t i=0;i<w.size()&&!ok;i++){int y=T.rep(0);for(int g:w){y=T.at(y,g);if(y<0)break;}ok=y==T.rep(0);rotate(w.begin(),w.begin()+1,w.end());}printf("%s : %s, rows %zu live %zu%s\n",f[0].c_str(),ok?"proved":"NOT PROVED",T.p.size(),T.p.size()-T.dead,k>=0?" (complete)":"");}fflush(stdout);}}
