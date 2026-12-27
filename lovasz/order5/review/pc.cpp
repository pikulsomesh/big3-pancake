// own partial Todd-Coxeter over the trivial subgroup, involutory generators. stdin: rels ; targets  -> which targets are proved
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; vector<array<int,3>> T; V P; 
int f(int x){while(P[x]!=x){P[x]=P[P[x]];x=P[x];}return x;}
bool ch; void join(int a,int b){vector<pair<int,int>> s{{a,b}};while(s.size()){auto [x,y]=s.back();s.pop_back();x=f(x);y=f(y);if(x==y)continue;ch=true;if(y<x)swap(x,y);P[y]=x;for(int g=0;g<3;g++)if(T[y][g]>=0){int z=f(T[y][g]);if(T[x][g]<0)T[x][g]=z;else s.push_back({T[x][g],z});if(T[z][g]<0)T[z][g]=x;else s.push_back({T[z][g],x});}}}
int go(int x,const V&w){for(int g:w){if(T[x][g]<0)return -1;x=f(T[x][g]);}return x;}
int main(int c,char**v){int lim=atoi(v[1]);string l;while(getline(cin,l)){stringstream ss(l.substr(0,l.find(';')));string w;set<V> R;auto en=[](string s){V r;for(char q:s)r.push_back(q-'a');return r;};
 while(ss>>w){for(int k=0;k<2;k++){V r=en(w);for(size_t i=0;i<r.size();i++){R.insert(r);rotate(r.begin(),r.begin()+1,r.end());}reverse(w.begin(),w.end());}}
 vector<pair<string,V>> G;stringstream s2(l.substr(l.find(';')+1));while(s2>>w)G.push_back({w,en(w)});
 T.assign(1,{-1,-1,-1});P={0};size_t i=0,nx=2000;set<string> done;
 while(done.size()<G.size()){while(i<T.size()&&i<nx){if(P[i]==(int)i)for(int g=0;g<3;g++)if(T[i][g]<0){int n=T.size();T.push_back({-1,-1,-1});P.push_back(n);T[i][g]=n;T[n][g]=i;}i++;}
  do{ch=false;for(size_t x0=0;x0<T.size();x0++)for(auto&r:R){int x=x0;if(P[x]!=x)break;int a=0,b=r.size(),u=x,z=x;while(a<b&&T[u][r[a]]>=0)u=f(T[u][r[a++]]);while(b>a&&T[z][r[b-1]]>=0)z=f(T[z][r[--b]]);
    if(a==b){if(u!=z)join(u,z);}else if(b==a+1){ch=true;int g=r[a];T[u][g]=z;if(T[z][g]<0)T[z][g]=u;else join(T[z][g],u);}}}while(ch);
  for(auto&g:G)if(go(f(0),g.second)==f(0))done.insert(g.first);
  if(i>=T.size()||(int)T.size()>lim)break;nx=nx*3/2;}
 long live=0;for(size_t x=0;x<P.size();x++)live+=P[x]==(int)x;
 printf("%zu of %zu proved, rows %zu live %ld\n",done.size(),G.size(),T.size(),live);for(auto&g:G)if(!done.count(g.first))printf("  NOT %s\n",g.first.c_str());fflush(stdout);}}
