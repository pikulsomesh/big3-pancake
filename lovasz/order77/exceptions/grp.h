// grp.h: coset enumeration and Cayley tables, words in a, b, c. x.g = table[x][g].
#pragma once
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,3>> Tab;
static int root(vector<int>&p,int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
static int go(const Tab&t,const string&w,int x=0){for(char c:w)x=t[x][c-'a'];return x;}
static string rep(string s,int k){string r;if(k<0){reverse(s.begin(),s.end());k=-k;}while(k-->0)r+=s;return r;}
static string sw(string s){for(char&c:s)c=c=='a'?'b':c=='b'?'a':c;return s;}
static Tab norm(const Tab&t){vector<int> ix(t.size(),-1),q={0};ix[0]=0;for(size_t i=0;i<q.size();i++)for(int y:t[q[i]])if(ix[y]<0){ix[y]=q.size();q.push_back(y);}
  Tab r(q.size());for(size_t i=0;i<q.size();i++)for(int g=0;g<3;g++)r[i][g]=ix[t[q[i]][g]];return r;}
static Tab enumerate(const vector<string>&R,size_t LIM){   // empty table if LIM rows are not enough
  vector<array<int,3>> t(1,{-1,-1,-1});vector<int> p(1,0);bool over=false;
  auto same=[&](int x,int y){vector<pair<int,int>> q={{x,y}};while(!q.empty()){auto [u,v]=q.back();q.pop_back();u=root(p,u);v=root(p,v);if(u==v)continue;if(u>v)swap(u,v);p[v]=u;
    for(int g=0;g<3;g++){int e=t[v][g];if(e<0)continue;t[v][g]=-1;if(t[e][g]==v)t[e][g]=-1;int a=root(p,u),b=root(p,e);if(t[a][g]>=0)q.push_back({b,t[a][g]});else if(t[b][g]>=0)q.push_back({a,t[b][g]});else{t[a][g]=b;t[b][g]=a;}}}};
  auto add=[&](int f,int g){if(t.size()>=LIM){over=true;return;}int n=t.size();t.push_back({-1,-1,-1});p.push_back(n);t[f][g]=n;t[n][g]=f;};
  for(size_t c=0;c<t.size();c++){
    for(auto&w:R){if(p[c]!=(int)c)break;int f=c,b=c,i=0,j=(int)w.size()-1;
      for(;;){while(i<=j&&t[f][w[i]-'a']>=0)f=t[f][w[i++]-'a'];if(i>j){if(f!=b)same(f,b);break;}
        while(j>=i&&t[b][w[j]-'a']>=0)b=t[b][w[j--]-'a'];if(j<i){same(f,b);break;}
        if(i==j){t[f][w[i]-'a']=b;t[b][w[i]-'a']=f;break;}add(f,w[i]-'a');if(over)return {};}}
    if(p[c]==(int)c)for(int g=0;g<3;g++)if(t[c][g]<0){add(c,g);if(over)return {};}}
  vector<int> ix(t.size(),-1);int k=0;for(size_t i=0;i<t.size();i++)if(p[i]==(int)i)ix[i]=k++;Tab r(k);
  for(size_t i=0;i<t.size();i++)if(ix[i]>=0)for(int g=0;g<3;g++)r[ix[i]][g]=ix[root(p,t[i][g])];return norm(r);}
static vector<string> cut(const string&s,char d=';'){vector<string> r;stringstream q(s);string u;while(getline(q,u,d))if(u.size())r.push_back(u);return r;}
static int ord(const Tab&t,const string&w){int x=0,k=0;do{x=go(t,w,x);k++;}while(x);return k;}
// orbits of right multiplication by two generators
static int cosets(const Tab&t,int g,int h,vector<int>&id){id.assign(t.size(),-1);int k=0;for(size_t s=0;s<t.size();s++)if(id[s]<0){int x=s;do{id[x]=k;x=t[x][g];id[x]=k;x=t[x][h];}while(x!=(int)s);k++;}return k;}
// hypergraph with unit edges: max flow between s and u, stopped at cap (augmenting paths, breadth first)
struct Flow{int n;vector<vector<int>> at;const vector<vector<int>>&E;vector<int> in,out,seenV,seenI,seenO,preV,preI,preO;int st=0;
  Flow(int n_,const vector<vector<int>>&E_):n(n_),at(n_),E(E_),in(E_.size(),-1),out(E_.size(),-1),seenV(n_),seenI(E_.size()),seenO(E_.size()),preV(n_),preI(E_.size()),preO(E_.size()){for(size_t e=0;e<E.size();e++)for(int x:E[e])at[x].push_back(e);}
  int run(int s,int u,int cap,vector<int>*side=nullptr){vector<int> used;int f=0;while(f<cap){st++;vector<array<int,2>> q={{0,s}};seenV[s]=st;preV[s]=-1;bool hit=false;
      auto pV=[&](int x,int from){if(seenV[x]!=st){seenV[x]=st;preV[x]=from;q.push_back({0,x});if(x==u)hit=true;}};   // from: 2e = from out side, 2e+1 = from in side (undo)
      auto pI=[&](int e,int from){if(seenI[e]!=st){seenI[e]=st;preI[e]=from;q.push_back({1,e});}};   // from: point, or -1 = from out side (undo)
      auto pO=[&](int e,int from){if(seenO[e]!=st){seenO[e]=st;preO[e]=from;q.push_back({2,e});}};   // from: point (undo), or -1 = from in side
      for(size_t h=0;h<q.size()&&!hit;h++){auto [k,x]=q[h];
        if(k==0){for(int e:at[x]){pI(e,x);if(in[e]>=0&&out[e]==x)pO(e,x);}}
        else if(k==1){if(in[x]<0)pO(x,-1);else pV(in[x],2*x+1);}
        else{for(int y:E[x])pV(y,2*x);if(in[x]>=0)pI(x,-1);}}
      if(!hit){if(side)*side=vector<int>(seenV);break;}
      // walk back
      vector<array<int,3>> ops;int k=0,x=u;while(!(k==0&&x==s)){if(k==0){int c=preV[x],e=c/2;if(c%2){ops.push_back({3,e,x});k=1;x=e;}else{ops.push_back({1,e,x});k=2;x=e;}}
        else if(k==1){if(preI[x]<0){k=2;}else{ops.push_back({0,x,preI[x]});x=preI[x];k=0;}}
        else{if(preO[x]<0){k=1;}else{ops.push_back({2,x,preO[x]});x=preO[x];k=0;}}}
      map<int,vector<int>> inn;for(auto&o:ops)used.push_back(o[1]);
      // apply: counts of arcs point->in and out->point for each edge
      map<int,map<int,int>> A,B;for(auto&o:ops){int e=o[1];if(!A.count(e)){A[e];B[e];if(in[e]>=0){A[e][in[e]]++;B[e][out[e]]++;}}}
      for(auto&o:ops){int e=o[1],y=o[2];if(o[0]==0)A[e][y]++;if(o[0]==3)A[e][y]--;if(o[0]==1)B[e][y]++;if(o[0]==2)B[e][y]--;}
      for(auto&z:A){int e=z.first,i=-1,o=-1;for(auto&w:z.second)if(w.second>0)i=w.first;for(auto&w:B[e])if(w.second>0)o=w.first;in[e]=i;out[e]=i<0?-1:o;if(i>=0&&i==o)in[e]=out[e]=-1;}
      f++;}
    for(int e:used)in[e]=out[e]=-1;return f;}
};
