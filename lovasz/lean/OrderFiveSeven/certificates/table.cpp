// proof-producing Todd-Coxeter. nodes never vanish; facts (x,g,y), g=3 means equality.
#include <bits/stdc++.h>
using namespace std; typedef vector<int> W;
struct Fact{int x,g,y; int kind; // 0 def, 1 relator
  int rel,c; vector<int> p1,p2;}; // path codes: 2*fact+dir
struct PF{
 vector<Fact> F; vector<W> R; vector<int> up; vector<array<int,3>> t; // t[rep][g]= code of fact leading out (2*f+dir), -1
 vector<vector<pair<int,int>>> idadj; long live=0;
 int fd(int x){while(up[x]!=x){up[x]=up[up[x]];x=up[x];}return x;}
 int src(int c){return c&1?F[c/2].y:F[c/2].x;} int dst(int c){return c&1?F[c/2].x:F[c/2].y;}
 int nw(){up.push_back(up.size());t.push_back({-1,-1,-1});idadj.push_back({});live++;return up.size()-1;}
 vector<int> expl(int x,int y){ if(x==y)return {}; unordered_map<int,int> pr; deque<int>q{x}; pr[x]=-1;
  while(!q.empty()){int u=q.front();q.pop_front(); for(auto&e:idadj[u])if(!pr.count(e.first)){pr[e.first]=e.second; if(e.first==y){vector<int> r;int v=y;while(v!=x){int c=pr[v];r.push_back(c);v=src(c);}reverse(r.begin(),r.end());return r;}q.push_back(e.first);}}
  fprintf(stderr,"expl fail\n");exit(1);}
 struct Pos{int node; vector<int> path;};
 deque<int> coinq; // fact ids of id facts pending
 void addid(int f){ idadj[F[f].x].push_back({F[f].y,2*f}); idadj[F[f].y].push_back({F[f].x,2*f+1});}
 // merge via id fact
 void merge(int f0){ deque<int> q{f0}; while(!q.empty()){int f=q.front();q.pop_front(); int p=fd(F[f].x),r=fd(F[f].y); addid(f); if(p==r)continue; if(p>r)swap(p,r); up[r]=p;live--;
   for(int g=0;g<3;g++){int e=t[r][g]; if(e<0)continue; if(t[p][g]<0){t[p][g]=e;continue;}
     int e1=t[p][g]; int y1=dst(e1),y2=dst(e); if(fd(y1)==fd(y2)&&0)continue; if(y1==y2)continue; if(fd(y1)==fd(y2)&&idc(y1,y2))continue;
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
Cert best(vector<W> rels,size_t lim,long until){ Cert B; 
 for(int ord=0;ord<4;ord++){ PF P;P.R=rels;P.lim=lim;P.nw(); vector<int> o; for(size_t i=0;i<rels.size();i++)o.push_back(i); if(ord&1)reverse(o.begin(),o.end());
  bool fill=true; auto chk=[&](){bool ok=false;for(size_t ti=0;ti<targets.size();ti++){auto&w=targets[ti];vector<int>p;if(P.closed(w,p)){Cert C=trim(P,p,w);C.code=tcode[ti];ok=true;if(C.cost<B.cost)B=C;}}return ok;};
  size_t next=64; bool done=false;
  for(size_t c=0;c<P.up.size()&&!done;c++){ if(P.up[c]!=(int)c)continue; bool ov=false;
    if(ord&2){ // lookahead first without fill over existing nodes occasionally
      if(c%8==0)for(size_t d=0;d<P.up.size()&&d<400;d++)if(P.up[d]==(int)d)for(int r:o){if(P.up[d]!=(int)d)break;P.scan(d,r,false);} }
    for(int r:o){if(P.up[c]!=(int)c)break;if(!P.scan(c,r,fill)){ov=true;break;}}
    if(P.up[c]==(int)c)for(int g=0;g<3;g++)if(P.t[c][g]<0)P.def(c,g);
    if(c<20||P.up.size()>next){ if(P.up.size()>next)next=next*3/2; if(chk()){done=true;}} if(ov)break; }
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

// table e|d rel rel ... : a table of the elements (e) or of the cosets of <b,c> (d), with the reasons
int main(int n,char**v){
 l=atoi(v[1]);m=atoi(v[2]); PF P;P.R={pw({0,1},3),pw({1,2},m),pw({0,2},l)}; for(int q=4;q<n;q++){W z;for(char*c=v[q];*c;c++)z.push_back(*c-'a');P.R.push_back(z);};P.lim=2000000;P.nw(); vector<int> od={2};for(int q=3;q<(int)P.R.size();q++)od.push_back(q);od.push_back(1);od.push_back(0);
 {int k=P.R.size();istringstream is(v[3]);string u;while(getline(is,u,',')){W z;for(char c:u)z.push_back(c-'a');P.R.push_back(z);}int e=P.R.size();for(int q=k;q<e;q++)P.scan(0,q,true);}
 for(size_t c=0;c<P.up.size();c++){if(P.up[c]!=(int)c)continue;for(int r:od){if(P.up[c]!=(int)c)break;P.scan(c,r,true);}if(P.up[c]==(int)c)for(int g=0;g<3;g++)if(P.t[c][g]<0)P.def(c,g);}
 // breadth-first numbering of the live rows
 vector<int> nr(P.up.size(),-1),rows{0};nr[0]=0;for(size_t i=0;i<rows.size();i++)for(int g=0;g<3;g++){int y=P.fd(P.dst(P.t[rows[i]][g]));if(nr[y]<0){nr[y]=rows.size();rows.push_back(y);}}
 int N=rows.size(); vector<int> fin,cnt; vector<int> tab;
 for(int x:rows)for(int g=0;g<3;g++){int e=P.t[x][g];vector<int> p=P.expl(x,P.src(e));p.push_back(e);int y=P.fd(P.dst(e));for(int q:P.expl(P.dst(e),y))p.push_back(q);tab.push_back(nr[y]);cnt.push_back(p.size());for(int q:p)fin.push_back(q);}
 // keep the numbers of the rows through the trimming: definitions keep their order
 vector<char> dummy; Cert C=trim(P,fin,{});
 // recover the new numbers of the rows from the paths
 vector<int> rho(N,-1); size_t k=0; for(int i=0;i<N;i++)for(int g=0;g<3;g++){int c=C.fin[k];const Fact&f=C.F[c/2];rho[i]=(c&1)?f.y:f.x;k+=cnt[3*i+g];}
 int r=nb(C.nd); vector<long long> T; vector<int> S;for(auto&f:C.F)T.push_back(((long long)f.x<<(r+2))|(f.y<<2)|f.g); int ns=0;
 for(auto&f:C.F)if(f.kind){ns++;S.push_back(f.rel<0?-1-f.rel:3+f.rel);S.push_back(f.c);S.push_back(f.p1.size());S.push_back(f.p2.size());for(int c:f.p1)S.push_back(c);for(int c:f.p2)S.push_back(c);}
 k=0;for(int i=0;i<3*N;i++){S.push_back(cnt[i]);for(int j=0;j<cnt[i];j++)S.push_back(C.fin[k++]);}
 int b=1;for(int x:S)b=max(b,nb(x)); int q=nb(N);
 // T needs more than 31 bits for a field
 auto hexl=[&](auto&f,int b2){return hexof(f,b2);};
 printf("%d\n%d\n%d %d %d %d\n%s\n%s\n%s\n%s\n",N,q,r,b,C.nd,ns,hexl(T,2*r+2).c_str(),hexl(S,b).c_str(),hexl(rho,r).c_str(),hexl(tab,q).c_str());
 for(int t:tab)printf("%d ",t);puts("");}
