// proof-producing Todd-Coxeter, from OrderSix/certificates/gen.cpp. nodes never vanish; facts (x,g,y), g=3 means equality.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W;
struct Fact{int x,g,y; int kind; // 0 def, 1 relator
  int rel,c; vector<int> p1,p2;}; // path codes: 2*fact+dir
struct PF{
 vector<Fact> F; vector<W> R; vector<int> up; vector<array<int,3>> t; // t[rep][g]= code of fact leading out (2*f+dir), -1
 vector<vector<pair<int,int>>> idadj; long live=0;
 int fd(int x){while(up[x]!=x){up[x]=up[up[x]];x=up[x];}return x;}
 int src(int c){return c&1?F[c/2].y:F[c/2].x;} int dst(int c){return c&1?F[c/2].x:F[c/2].y;}
 int nw(){up.push_back(up.size());t.push_back({-1,-1,-1});idadj.push_back({});par.push_back(-1);sz.push_back(1);live++;return up.size()-1;}
 // spanning forest of the facts x = y: par[x] is the code of a fact that leads from x towards the root
 vector<int> par,sz;
 void link(int f){ int x=F[f].x,y=F[f].y; if(sz[fd(x)]>sz[fd(y)]){ // hang the smaller tree on the larger one
    int c=2*f+1,v=y; while(1){int o=par[v];par[v]=c;if(o<0)break;c=o^1;v=dst(o);} }
   else {int c=2*f,v=x; while(1){int o=par[v];par[v]=c;if(o<0)break;c=o^1;v=dst(o);} } }
 vector<int> tpath(int x,int y){ vector<int> a,b; unordered_map<int,int> at; int v=x; at[v]=0; while(par[v]>=0){a.push_back(par[v]);v=dst(par[v]);at[v]=a.size();}
   v=y; while(!at.count(v)){ if(par[v]<0){fprintf(stderr,"tpath fail\n");exit(1);} b.push_back(par[v]^1);v=dst(par[v]);} a.resize(at[v]); reverse(b.begin(),b.end()); a.insert(a.end(),b.begin(),b.end()); return a; }
 // shortest path by breadth-first search; the path in the forest if the class is large
 vector<int> stamp,from; int now=0;
 vector<int> expl(int x,int y){ if(x==y)return {}; stamp.resize(up.size(),0);from.resize(up.size()); now++; vector<int> q{x}; stamp[x]=now;
  for(size_t h=0;h<q.size();h++){int u=q[h]; if(h>300)return tpath(x,y); for(auto&e:idadj[u])if(stamp[e.first]!=now){stamp[e.first]=now;from[e.first]=e.second; if(e.first==y){vector<int> r;int v=y;while(v!=x){int c=from[v];r.push_back(c);v=src(c);}reverse(r.begin(),r.end());return r;}q.push_back(e.first);}}
  fprintf(stderr,"expl fail\n");exit(1);}
 struct Pos{int node; vector<int> path;};
 deque<int> coinq; // fact ids of id facts pending
 void addid(int f){ idadj[F[f].x].push_back({F[f].y,2*f}); idadj[F[f].y].push_back({F[f].x,2*f+1});}
 // merge via id fact
 function<bool()> early; bool stop=false; long merged=0; // look for the target during a long collapse
 void merge(int f0){ deque<int> q{f0}; while(!q.empty()){ if(stop)return; if(++merged%500==0&&early&&early()){stop=true;return;} int f=q.front();q.pop_front(); int p=fd(F[f].x),r=fd(F[f].y); addid(f); if(p==r)continue; link(f); if(p>r)swap(p,r); up[r]=p;sz[p]+=sz[r];live--;
   for(int g=0;g<3;g++){int e=t[r][g]; if(e<0)continue; if(t[p][g]<0){t[p][g]=e;continue;}
     int e1=t[p][g]; int y1=dst(e1),y2=dst(e); if(fd(y1)==fd(y2))continue;
     Fact n; n.kind=1;n.rel=-1-g;n.c=y1;n.x=y2;n.g=3;n.y=y1; n.p1.push_back(e1^1); for(int c:expl(src(e1),src(e)))n.p1.push_back(c); n.p1.push_back(e); F.push_back(n); q.push_back(F.size()-1);} } }
 bool idc(int x,int y){unordered_set<int> s{x};deque<int>q{x};while(!q.empty()){int u=q.front();q.pop_front();if(u==y)return true;for(auto&e:idadj[u])if(s.insert(e.first).second)q.push_back(e.first);}return false;}
 bool stp(int&node,int g,vector<int>&path){int e=t[fd(node)][g];if(e<0)return false;for(int c:expl(node,src(e)))path.push_back(c);path.push_back(e);node=dst(e);return true;}
 void sete(int f){int x=F[f].x,g=F[f].g,y=F[f].y; int a=fd(x),b=fd(y); if(t[a][g]<0)t[a][g]=2*f; if(t[b][g]<0)t[b][g]=2*f+1;}
 void def(int x,int g){int n=nw();Fact f;f.kind=0;f.x=x;f.g=g;f.y=n;F.push_back(f);sete(F.size()-1);}
 size_t lim;
 bool scan(int c,int ri,bool fill){const W&w=R[ri];int f=c,b=c;vector<int>p1,p2;int i=0,j=w.size();
  while(1){while(i<j&&stp(f,w[i],p1))i++; vector<int> back; while(i<j){vector<int> q;int bb=b; if(!stp(bb,w[j-1],q))break; b=bb; for(int z:q)p2.push_back(z); j--;}
   if(i==j){ if(fd(f)!=fd(b)){Fact n;n.kind=1;n.rel=ri;n.c=c;n.x=f;n.g=3;n.y=b;n.p1=p1;n.p2=rev(p2);F.push_back(n);merge(F.size()-1);}return true;}
   if(j-i==1){Fact n;n.kind=1;n.rel=ri;n.c=c;n.x=f;n.g=w[i];n.y=b;n.p1=p1;n.p2=rev(p2);F.push_back(n);sete(F.size()-1);return true;}
   if(!fill)return true; if(up.size()>=lim)return false; def(f,w[i]);} }
 vector<int> rev(vector<int> p){reverse(p.begin(),p.end());for(int&z:p)z^=1;return p;}
 // follow word from 0; returns code path closing at 0
 bool closed(const W&w,vector<int>&path){int x=0;for(int g:w)if(!stp(x,g,path))return false; if(fd(x)!=0)return false; for(int c:expl(x,0))path.push_back(c);return true;}
};
int l,m; W pw(W w,int k){W r;while(k--)r.insert(r.end(),w.begin(),w.end());return r;}
W cat(W a,const W&b){a.insert(a.end(),b.begin(),b.end());return a;}
struct Cert{int code=0;int nd=0;vector<Fact> F;vector<int> fin;W target;long cost=1e18;};
Cert trim(PF&P,vector<int> fin,W tg){ vector<char> nf(P.F.size(),0); vector<int> defof(P.up.size(),-1); for(size_t i=0;i<P.F.size();i++)if(P.F[i].kind==0)defof[P.F[i].y]=i;
 vector<char> nn(P.up.size(),0); auto node=[&](int x){while(x&&!nn[x]){nn[x]=1;int f=defof[x];nf[f]=1;x=P.F[f].x;}}; for(int c:fin)nf[c/2]=1;
 for(int i=P.F.size()-1;i>=0;i--)if(nf[i]){auto&f=P.F[i];node(f.x);node(f.y);if(f.kind){node(f.c);for(int c:f.p1)nf[c/2]=1;for(int c:f.p2)nf[c/2]=1;}}
 for(int i=P.F.size()-1;i>=0;i--)if(nf[i]){auto&f=P.F[i];node(f.x);node(f.y);}
 Cert C;vector<int> id(P.up.size(),-1),fi(P.F.size(),-1);id[0]=0;int k=1; for(size_t i=0;i<P.F.size();i++)if(nf[i]&&P.F[i].kind==0){fi[i]=C.F.size();Fact f=P.F[i];id[f.y]=k++;f.x=id[f.x];f.y=id[f.y];C.F.push_back(f);C.nd++;}
 long cost=C.nd; for(size_t i=0;i<P.F.size();i++)if(nf[i]&&P.F[i].kind){fi[i]=C.F.size();Fact f=P.F[i];f.x=id[f.x];f.y=id[f.y];f.c=id[f.c];for(int&c:f.p1)c=2*fi[c/2]+(c&1);for(int&c:f.p2)c=2*fi[c/2]+(c&1);cost+=3+f.p1.size()+f.p2.size();C.F.push_back(f);}
 for(int c:fin)C.fin.push_back(2*fi[c/2]+(c&1)); C.target=tg;C.cost=cost+fin.size();return C;}
vector<W> Dn; vector<W> targets; vector<int> tcode;
bool sub=false; vector<W> HS; // rows are cosets: the words of HS fix the first row
int n_ord0=0,n_ord1=4;
Cert best(vector<W> rels,size_t lim,long until){ Cert B; 
 for(int ord=n_ord0;ord<n_ord1;ord++){ PF P;P.R=rels;P.lim=lim;P.nw(); for(auto&h:HS)P.R.push_back(h); for(size_t i=0;i<HS.size();i++)P.scan(0,rels.size()+i,true); vector<int> o; for(size_t i=0;i<rels.size();i++)o.push_back(i); if(ord&1)reverse(o.begin(),o.end());
  bool fill=true; auto chk=[&](){bool ok=false;for(size_t ti=0;ti<targets.size();ti++){auto&w=targets[ti];vector<int>p;if(P.closed(w,p)){Cert C=trim(P,p,w);C.code=tcode[ti];ok=true;if(C.cost<B.cost)B=C;}}return ok;};
  P.early=chk; size_t next=64; bool done=false;
  for(size_t c=0;c<P.up.size()&&!done;c++){ if(P.up[c]!=(int)c)continue; bool ov=false;
    if(ord&2){ // lookahead first without fill over existing nodes occasionally
      if(c%8==0)for(size_t d=0;d<P.up.size()&&d<400;d++)if(P.up[d]==(int)d)for(int r:o){if(P.up[d]!=(int)d)break;P.scan(d,r,false);} }
    for(int r:o){if(P.up[c]!=(int)c)break;if(!P.scan(c,r,fill)){ov=true;break;} if(P.stop)break;}
    if(P.up[c]==(int)c)for(int g=0;g<3;g++)if(P.t[c][g]<0)P.def(c,g);
    if(c<20||P.up.size()>next){ if(P.up.size()>next)next=next*3/2; if(chk()){done=true;}} if(P.stop)done=true; if(ov)break; }
  if(!done)chk(); }
 return B;}
template<class I>string hexof(vector<I>&f,int b){ // little endian fields
 vector<char> bits; for(auto x:f)for(int i=0;i<b;i++)bits.push_back(x>>i&1); while(bits.size()%4)bits.push_back(0); string r;for(int i=bits.size()/4-1;i>=0;i--){int d=bits[4*i]+2*bits[4*i+1]+4*bits[4*i+2]+8*bits[4*i+3];if(r.empty()&&!d)continue;r+="0123456789abcdef"[d];} return r.empty()?"0":"0x"+r;}
int nb(int x){int b=1;while(x>>b)b++;return b;}
string emit(Cert&C,int nr){ int r=nb(C.nd); vector<long long> T; vector<int> S;
 string t; // T fields of 2r+2 bits: x<<(r+2)|y<<2|g
 vector<int> one; for(auto&f:C.F){long long v=((long long)f.x<<(r+2))|(f.y<<2)|f.g;T.push_back(v);}
 int ns=0; for(auto&f:C.F)if(f.kind){ns++;S.push_back(f.rel<0?-1-f.rel:3+f.rel);S.push_back(f.c);S.push_back(f.p1.size());S.push_back(f.p2.size());for(int c:f.p1)S.push_back(c);for(int c:f.p2)S.push_back(c);}
 S.push_back(C.fin.size());for(int c:C.fin)S.push_back(c); int b=1;for(int x:S)b=max(b,nb(x));
 return "⟨"+to_string(r)+","+to_string(b)+","+to_string(C.nd)+","+to_string(ns)+","+hexof(T,2*r+2)+","+hexof(S,b)+","+to_string(C.code)+"⟩";}
// gen LIMIT e|d : one certificate for each line "rel , rel , ... > target" of the input.
// e: rows are elements, d: rows are cosets of <b,c>, s (rel , ... > target >> h , ...): rows are cosets of the subgroup generated by the words h. Without a target the first of (ac)^j, (bc)^j, a y a z (e) or a y a (d) is used.
int main(int n,char**v){ if(n>5){n_ord0=atoi(v[5]);n_ord1=n_ord0+1;} string line; size_t lim=atol(v[1]); sub=v[2][0]=='d'; if(sub)HS={{1},{2}}; l=n>3?atol(v[3]):5; m=n>4?atol(v[4]):5;
 while(getline(cin,line)){ istringstream is(line);vector<W> rels={pw({0,1},3),pw({1,2},m),pw({0,2},l)};string s;bool t=false,h=false;if(v[2][0]=='s')HS.clear();targets.clear();tcode.clear();
  while(is>>s){if(s==">"){t=true;continue;}if(s==">>"){h=true;continue;}if(s==",")continue;W w;for(char c:s)w.push_back(c-'a');if(h)HS.push_back(w);else if(t)targets.push_back(w),tcode.push_back(0);else rels.push_back(w);}
  if(!t){ if(!sub){targets.push_back({0,2});tcode.push_back(4);targets.push_back({1,2});tcode.push_back(5);}
   for(int k=0;k<m;k++)for(int e=0;e<2;e++){W y=pw({1,2},k);if(e)y.push_back(1);if(y.empty())continue;
    if(sub){targets.push_back(cat(cat({0},y),{0}));tcode.push_back(2*k+e);continue;}
    for(int k2=0;k2<m;k2++)for(int e2=0;e2<2;e2++){W z=pw({1,2},k2);if(e2)z.push_back(1);W w=cat(cat(cat({0},y),{0}),z);if(w.size()%2)continue;targets.push_back(w);tcode.push_back(4*((2*k+e)*64+2*k2+e2)+2);}}}
  Cert C=best(rels,lim,0); if(C.cost>1e17)puts("FAIL");else puts(emit(C,rels.size()).c_str()); fflush(stdout);} }
