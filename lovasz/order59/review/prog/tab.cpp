// cosets of <a,c> in <a,b,c | base, rels>; canonical table; distinct tables written to tabs/N.txt
#include <bits/stdc++.h>
using namespace std;typedef array<int,3> R3;
int main(int c,char**v){size_t L=atol(v[1]);string ln;map<vector<R3>,int> seen;while(getline(cin,ln)){stringstream s(ln);string k,n,r;getline(s,k,'|');getline(s,n,'|');getline(s,r,'|');vector<string> R={"aa","bb","cc","ababab","acacacacac","bcbcbcbcbcbcbcbcbc"};stringstream z(r);string x;while(getline(z,x,';'))R.push_back(x);stable_sort(R.begin(),R.end(),[](const string&a,const string&b){return a.size()<b.size();});
 vector<R3> t{{-1,-1,-1}};vector<int> p{0};vector<pair<int,int>> q;auto f=[&](int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;};
 auto link=[&](int x,int g,int y){x=f(x);y=f(y);int u=t[x][g],w=t[y][g];if(u>=0&&f(u)!=y)q.push_back({u,y});if(w>=0&&f(w)!=x)q.push_back({w,x});if(u<0)t[x][g]=y;if(w<0)t[y][g]=x;};
 auto work=[&]{while(q.size()){auto [a,b]=q.back();q.pop_back();a=f(a);b=f(b);if(a==b)continue;if(a>b)swap(a,b);p[b]=a;auto w=t[b];for(int g=0;g<3;g++)if(w[g]>=0)link(a,g,w[g]);}};
 auto nx=[&](int x,int g){int y=t[x][g];return y<0?-1:f(y);};
 link(0,0,0);link(0,2,0);work();bool ok=true;
 for(size_t i=0;i<t.size()&&ok;i++){for(auto&w:R){if(p[i]!=(int)i)break;int a=i,b=i,lo=0,hi=w.size(),y;while(1){while(lo<hi&&(y=nx(a,w[lo]-'a'))>=0)a=y,lo++;while(hi>lo&&(y=nx(b,w[hi-1]-'a'))>=0)b=y,hi--;if(lo==hi){if(a!=b){q.push_back({a,b});work();}break;}if(hi==lo+1){link(a,w[lo]-'a',b);work();break;}int m=t.size();t.push_back({-1,-1,-1});p.push_back(m);link(a,w[lo]-'a',m);}}if(t.size()>L)ok=false;}
 if(!ok){printf("OPEN %s\n",n.c_str());fflush(stdout);continue;}
 vector<int> ix(t.size(),-1),Q{0};ix[0]=0;for(size_t i=0;i<Q.size();i++)for(int g=0;g<3;g++){int y=nx(Q[i],g);if(ix[y]<0){ix[y]=Q.size();Q.push_back(y);}}
 vector<R3> T(Q.size());for(size_t i=0;i<Q.size();i++)for(int g=0;g<3;g++)T[i][g]=ix[nx(Q[i],g)];
 auto it=seen.find(T);bool nw=it==seen.end();if(nw){int id=seen.size()+1;it=seen.insert({T,id}).first;ofstream o("tabs/"+to_string(id)+".g");for(int g=0;g<3;g++){o<<"g"<<g<<":=PermList([";for(size_t i=0;i<T.size();i++)o<<(i?",":"")<<T[i][g]+1;o<<"]);;\n";}}
 printf("%s %s n=%zu id=%d\n",k.c_str(),n.c_str(),T.size(),it->second);fflush(stdout);}}
