// check2.cpp: second program for coset enumeration. No shared code with tc.h / relations.cpp; a Felsch type method (every new entry is
// followed by a scan of all cyclic shifts of all relators and their inverses that start with it), where tc.h uses the HLT method.
//   ./check2 ONE L < in    ./check2 PROVE L < in    same input as relations.cpp
#include <cstdio>
#include <iostream>
#include <sstream>
#include <vector>
#include <string>
#include <set>
#include <map>
using namespace std;
struct Fel{ vector<int> tab,par; vector<string> by[3]; vector<pair<int,int>> ded; size_t lim; long alive;
 int root(int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;}
 int&at(int c,int g){return tab[3*(size_t)c+g];}
 void link(int c,int g,int d){at(c,g)=d;at(d,g)=c;ded.push_back({c,g});}
 void merge(int x,int y){vector<pair<int,int>> st={{x,y}};while(!st.empty()){auto [u,v]=st.back();st.pop_back();u=root(u);v=root(v);if(u==v)continue;if(u>v)swap(u,v);par[v]=u;alive--;
   for(int g=0;g<3;g++){int e=at(v,g);if(e<0)continue;at(v,g)=-1;if(at(e,g)==v)at(e,g)=-1;int a=root(u),b=root(e);
     int ta=at(a,g),tb=at(b,g);if(ta>=0){st.push_back({ta,b});}else if(tb>=0){st.push_back({tb,a});}else link(a,g,b);}}}
 void scan(int c,const string&w){int f=c,b=c;int i=0,j=w.size();while(i<j){int y=at(f,w[i]);if(y<0)break;f=y;i++;}if(i==j){if(f!=c)merge(f,c);return;}while(j>i){int y=at(b,w[j-1]);if(y<0)break;b=y;j--;}
   if(i==j){if(f!=b)merge(f,b);}else if(j==i+1)link(f,w[i],b);}
 void work(){while(!ded.empty()){auto [c,g]=ded.back();ded.pop_back();for(int e=0;e<2;e++){for(auto&w:by[g]){c=root(c);if(at(c,g)<0)break;scan(c,w);}c=root(c);int d=at(c,g);if(d<0)break;c=root(d);}}}
 void rels(const vector<string>&R){for(auto&r:R){string w=r;for(int s=0;s<2;s++){for(size_t i=0;i<w.size();i++){by[(int)w[0]].push_back(w);w=w.substr(1)+w[0];}w=string(w.rbegin(),w.rend());}}for(auto&b:by){set<string> s(b.begin(),b.end());b.assign(s.begin(),s.end());}}
 // returns number of cosets or -1; sub: generators that are single letters
 long run(const vector<string>&R,const vector<int>&sub,size_t L){lim=L;tab.assign(3,-1);par={0};alive=1;rels(R);for(int g:sub)link(0,g,0);work();
   for(size_t c=0;c<par.size();c++)for(int g=0;g<3;g++){if(par[c]!=(int)c)break;if(at(c,g)<0){if(par.size()>=lim)return -1;par.push_back(par.size());tab.insert(tab.end(),3,-1);alive++;link(c,g,par.size()-1);work();}}
   return alive;}
 int go(const string&w,int x=0){x=root(x);for(char g:w){int y=at(x,g);if(y<0)return -1;x=root(y);}return x;}
};
string cv(const string&s){string w;for(char c:s)w+=char(c-'a');return w;}
vector<string> sp(const string&s,char d){vector<string> r;stringstream q(s);string t;while(getline(q,t,d))r.push_back(t);return r;}
string rp(string s,int k){string r;while(k--)r+=s;return r;}
int main(int n,char**v){int l=atoi(v[1]),m=atoi(v[2]);v+=2;string K=v[1];size_t L=atol(v[2]);string ln;map<string,int> cnt;vector<string> D;for(int k=0;k<m;k++){D.push_back(rp("bc",k));D.push_back(rp("bc",k)+"b");}
 while(getline(cin,ln)){auto q=sp(ln,'|');vector<string> R={cv(rp("ab",3)),cv(rp("ac",l)),cv(rp("bc",m))};if(q.size()>1)for(auto&s:sp(q[1],';'))R.push_back(cv(s));
  if(K=="ONE"){string ver;for(size_t lim:{size_t(2000),size_t(40000),L}){Fel F;long N=F.run(R,{},lim);auto one=[&](string w){return F.go(cv(w))==F.root(0);};
     for(int j=1;j<max(l,m)&&ver.empty();j++)if((j<l&&one(rp("ac",j)))||(j<m&&one(rp("bc",j))))ver="excluded";if(one("ab"))ver="excluded";for(auto&d:D)if(ver.empty()&&d.size()){int x=F.go(cv("a"+d+"a"));if(x>=0)for(auto&e:D)if(F.go(cv(e))==x)ver="excluded";}
     if(!ver.empty())break;if(N>=0){ver="finite, order "+to_string(N);break;}}
   if(ver.empty()){Fel F;long N=F.run(R,{1,2},L);ver=N<0?"open":N<2*m+1?"excluded":"finite, "+to_string(N)+" points";}
   cnt[ver.substr(0,4)]++;printf("%s\t%s\n",q[0].c_str(),ver.c_str());fflush(stdout);}
  if(K=="PROVE"){Fel F;F.run(R,{},L);for(auto&w:sp(q[2],';')){string u=cv(w);bool ok=false;for(size_t i=0;i<u.size()&&!ok;i++){ok=F.go(u)==F.root(0);u=u.substr(1)+u[0];}printf("%s\t%s = 1\t%s\n",q[0].c_str(),w.c_str(),ok?"proved":"NOT PROVED");fflush(stdout);}}}
 if(K=="ONE"){printf("#");for(auto&c:cnt)printf(" %s: %d",c.first.c_str(),c.second);puts("");}}
