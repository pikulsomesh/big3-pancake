// check_groups.cpp: ./check_groups cycles < in/finite.in     second program for the finite groups, no shared code with groups.cpp or tc.h.
// Every group in in/finite.in is enumerated; all its quotients of at least 2m(2m+1) elements are formed by normal closures of single elements,
// repeated, by congruence closure on the finished table (no new enumeration). The list of all qualifying marked groups found (|ac|=l, |bc|=m,
// bipartite, D and aDa meet in 1, order at least 2m(2m+1)) is compared with the file `cycles`, and every Hamilton cycle is walked.
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <sstream>
#include <set>
#include <map>
#include <vector>
#include <string>
#include <array>
#include <algorithm>
using namespace std; typedef vector<array<int,3>> Tab;
const int l=5,m=9;const long MIN=2*m*(2*m+1);
static int root(vector<int>&p,int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
static int go(const Tab&t,const string&w,int x=0){for(char c:w)x=t[x][c-'a'];return x;}
static string rep(string s,int k){string r;while(k-->0)r+=s;return r;}
static Tab norm(const Tab&t){                       // breadth-first numbering from 1: equal tables = equal marked groups
  vector<int> ix(t.size(),-1),q={0};ix[0]=0;for(size_t i=0;i<q.size();i++)for(int y:t[q[i]])if(ix[y]<0){ix[y]=q.size();q.push_back(y);}
  Tab r(q.size());for(size_t i=0;i<q.size();i++)for(int g=0;g<3;g++)r[i][g]=ix[t[q[i]][g]];return r;}
static Tab factor(const Tab&t,const vector<int>&cl){ // the elements of cl become 1
  vector<int> p(t.size());for(size_t i=0;i<p.size();i++)p[i]=i;vector<pair<int,int>> q;for(int x:cl)q.push_back({0,x});
  while(!q.empty()){auto [x,y]=q.back();q.pop_back();x=root(p,x);y=root(p,y);if(x==y)continue;p[max(x,y)]=min(x,y);for(int g=0;g<3;g++)q.push_back({t[x][g],t[y][g]});}
  vector<int> ix(t.size(),-1);int k=0;for(size_t i=0;i<p.size();i++)if(p[i]==(int)i)ix[i]=k++;Tab r(k);
  for(size_t i=0;i<p.size();i++)if(ix[i]>=0)for(int g=0;g<3;g++)r[ix[i]][g]=ix[root(p,t[i][g])];return norm(r);}
static Tab enumerate(const vector<string>&R){        // relator by relator, new cosets defined at the first gap
  const size_t LIM=60000000;vector<array<int,3>> t(1,{-1,-1,-1});vector<int> p(1,0);
  auto same=[&](int x,int y){vector<pair<int,int>> q={{x,y}};while(!q.empty()){auto [u,v]=q.back();q.pop_back();u=root(p,u);v=root(p,v);if(u==v)continue;if(u>v)swap(u,v);p[v]=u;
    for(int g=0;g<3;g++){int e=t[v][g];if(e<0)continue;t[v][g]=-1;if(t[e][g]==v)t[e][g]=-1;int a=root(p,u),b=root(p,e);if(t[a][g]>=0)q.push_back({b,t[a][g]});else if(t[b][g]>=0)q.push_back({a,t[b][g]});else{t[a][g]=b;t[b][g]=a;}}}};
  auto add=[&](int f,int g){int n=t.size();if(t.size()>=LIM){puts("LIMIT");exit(1);}t.push_back({-1,-1,-1});p.push_back(n);t[f][g]=n;t[n][g]=f;};
  for(size_t c=0;c<t.size();c++){
    for(auto&w:R){if(p[c]!=(int)c)break;int f=c,b=c,i=0,j=(int)w.size()-1;
      for(;;){while(i<=j&&t[f][w[i]-'a']>=0)f=t[f][w[i++]-'a'];if(i>j){if(f!=b)same(f,b);break;}
        while(j>=i&&t[b][w[j]-'a']>=0)b=t[b][w[j--]-'a'];if(j<i){same(f,b);break;}
        if(i==j){t[f][w[i]-'a']=b;t[b][w[i]-'a']=f;break;}add(f,w[i]-'a');}}
    if(p[c]==(int)c)for(int g=0;g<3;g++)if(t[c][g]<0)add(c,g);}
  vector<int> ix(t.size(),-1);int k=0;for(size_t i=0;i<t.size();i++)if(p[i]==(int)i)ix[i]=k++;Tab r(k);
  for(size_t i=0;i<t.size();i++)if(ix[i]>=0)for(int g=0;g<3;g++)r[ix[i]][g]=ix[root(p,t[i][g])];return norm(r);}
static bool good(const Tab&t){
  if((long)t.size()<MIN)return false;for(int j=1;j<l;j++)if(!go(t,rep("ac",j)))return false;for(int j=1;j<m;j++)if(!go(t,rep("bc",j)))return false;
  vector<int> par(t.size(),-1);par[0]=0;for(size_t x=0;x<t.size();x++)for(int y:t[x]){if(par[y]<0)par[y]=1-par[x];else if(par[y]==par[x])return false;}
  vector<string> D;for(int k=0;k<m;k++){D.push_back(rep("bc",k));D.push_back(rep("bc",k)+"b");}set<int> d;for(auto&y:D)d.insert(go(t,y));
  for(auto&y:D)if(y.size()&&d.count(go(t,"a"+y+"a")))return false;return true;}
map<Tab,string> found;
static void rec(const Tab&t,const string&nm){
  if(!good(t)||found.count(t))return;found[t]=nm;long N=t.size();
  vector<int> up(N,-1);vector<char> lt(N);for(int x=0;x<N;x++)for(int g=0;g<3;g++){int y=t[x][g];if(y&&up[y]<0){up[y]=x;lt[y]=g;}}
  auto word=[&](int x){string w;while(x){w+=char('a'+lt[x]);x=up[x];}reverse(w.begin(),w.end());return w;};
  vector<char> done(N,0);done[0]=1;for(int x=1;x<N;x++){if(done[x])continue;vector<int> c={x};done[x]=1;
    for(size_t i=0;i<c.size();i++){string w=word(c[i]);for(int g=0;g<3;g++){int z=t[go(t,w,t[0][g])][g];if(!done[z]){done[z]=1;c.push_back(z);}}}   // conjugacy class of x
    if(((long)c.size()+1)*MIN<=N)rec(factor(t,c),nm+" / "+word(x));}}
static vector<string> cut(const string&s){vector<string> r={rep("ab",3),rep("ac",l),rep("bc",m)};stringstream q(s);string u;while(getline(q,u,';'))r.push_back(u);return r;}
int main(int n,char**v){string ln;int k=0;while(getline(cin,ln)){size_t b=ln.find('|');rec(enumerate(cut(ln.substr(b+1))),ln.substr(0,b));k++;}
  map<size_t,int> o;for(auto&x:found)o[x.first.size()]++;printf("%d groups enumerated, %zu qualifying marked groups; orders (number of marked groups):",k,found.size());for(auto&x:o)printf(" %zu(%d)",x.first,x.second);puts("");
  ifstream f(v[1]);string nm,r,N,h;set<Tab> S;int ok=0,bad=0;while(getline(f,nm)&&getline(f,r)&&getline(f,N)&&getline(f,h)){Tab t;if(r[0]=='='){string q=r.substr(r.find(" / ")+3);for(auto&y:found)if(y.second.size()>q.size()&&y.second.compare(y.second.size()-q.size(),q.size(),q)==0)t=y.first;}else t=enumerate(cut(r));int x=0;if(t.empty()){bad++;continue;}vector<char> seen(t.size(),0);size_t c=0;for(char q:h){c+=!seen[x];seen[x]=1;x=t[x][q-'a'];}
    if(!x&&c==h.size()&&c==t.size()&&(long)c==atol(N.c_str())&&found.count(t)&&S.insert(t).second)ok++;else{bad++;printf("BAD %s\n",nm.c_str());}}
  bool eq=S.size()==found.size();printf("%d Hamilton cycles walked and correct, %d not; the two lists of groups are %s\n",ok,bad,eq?"equal":"DIFFERENT");if(!eq)for(auto&x:found)if(!S.count(x.first))printf("  no cycle: %zu %s\n",x.first.size(),x.second.c_str());return bad||!eq;}
