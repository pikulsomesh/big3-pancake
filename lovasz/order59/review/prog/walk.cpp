// cosets of <a,c> in <a,b,c | base, rels>; canonical table; distinct tables written to tabs/N.txt
#include <bits/stdc++.h>
using namespace std;typedef array<int,3> R3;
int main(int c,char**v){size_t L=atol(v[1]);string ln;map<vector<R3>,int> seen;while(getline(cin,ln)){stringstream s(ln);string k,n,r;getline(s,k,'|');getline(s,n,'|');getline(s,r,'|');string cy;getline(s,cy,(char)124);vector<string> R={"aa","bb","cc","ababab","acacacacac","bcbcbcbcbcbcbcbcbc"};stringstream z(r);string x;while(getline(z,x,';'))R.push_back(x);stable_sort(R.begin(),R.end(),[](const string&a,const string&b){return a.size()<b.size();});
 vector<R3> t{{-1,-1,-1}};vector<int> p{0};vector<pair<int,int>> q;auto f=[&](int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;};
 auto link=[&](int x,int g,int y){x=f(x);y=f(y);int u=t[x][g],w=t[y][g];if(u>=0&&f(u)!=y)q.push_back({u,y});if(w>=0&&f(w)!=x)q.push_back({w,x});if(u<0)t[x][g]=y;if(w<0)t[y][g]=x;};
 auto work=[&]{while(q.size()){auto [a,b]=q.back();q.pop_back();a=f(a);b=f(b);if(a==b)continue;if(a>b)swap(a,b);p[b]=a;auto w=t[b];for(int g=0;g<3;g++)if(w[g]>=0)link(a,g,w[g]);}};
 auto nx=[&](int x,int g){int y=t[x][g];return y<0?-1:f(y);};
 bool ok=true;
 for(size_t i=0;i<t.size()&&ok;i++){for(auto&w:R){if(p[i]!=(int)i)break;int a=i,b=i,lo=0,hi=w.size(),y;while(1){while(lo<hi&&(y=nx(a,w[lo]-'a'))>=0)a=y,lo++;while(hi>lo&&(y=nx(b,w[hi-1]-'a'))>=0)b=y,hi--;if(lo==hi){if(a!=b){q.push_back({a,b});work();}break;}if(hi==lo+1){link(a,w[lo]-'a',b);work();break;}int m=t.size();t.push_back({-1,-1,-1});p.push_back(m);link(a,w[lo]-'a',m);}}if(t.size()>L)ok=false;}
 if(!ok){printf("OPEN %s\n",n.c_str());fflush(stdout);continue;}
 long live=0;for(size_t i=0;i<p.size();i++)live+=p[i]==(int)i;vector<char> vis(t.size());int X=0;long cnt=0;bool good=true;for(char ch:cy){X=nx(X,ch-97);if(vis[X])good=false;vis[X]=1;cnt++;}good=good&&X==0&&cnt==live;
 int e=0,o9=0;{auto go=[&](string w){int x=0;for(char c:w)x=nx(x,c-97);return x;};string w;int oa=0;do{w+="ac";oa++;}while(go(w));w="";do{w+="bc";o9++;}while(go(w));e=oa;}
 printf("%s %s live=%ld orders %d %d hamilton=%d\n",k.c_str(),n.c_str(),live,e,o9,good);fflush(stdout);}}
