// relations.cpp: first program for the relations of ORDER5.md. Here |ac| = |bc| = 5, D = <b,c>.
//   ./relations T k        extra relations with k letters a, up to rotation and inversion (k = 2,3,4); prints words
//   ./relations W          the orbits of elements p of section 5; prints a word and the places where it occurs
//   ./relations ONE [L]    stdin: name|rel;rel;...    verdict for the group <a,b,c | a2,b2,c2,(ab)3,(ac)5,(bc)5, rels>
//   ./relations PROVE L    stdin: name|rels|word;...  proves word = 1 in that group by a partial coset table with at most L rows
// Words in the group with only (ab)3,(ac)5,(bc)5 are compared by exact matrices over Z[phi], phi^2 = phi + 1.
#include "tc.h"
typedef pair<long,long> R; R operator*(R x,R y){return {x.first*y.first+x.second*y.second,x.first*y.second+x.second*y.first+x.second*y.second};}
typedef array<R,9> M; const M I={R{1,0},{0,0},{0,0},{0,0},{1,0},{0,0},{0,0},{0,0},{1,0}}; M gen[3];
M mm(const M&a,const M&b){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){R s={0,0};for(int k=0;k<3;k++){R u=a[3*i+k]*b[3*k+j];s.first+=u.first;s.second+=u.second;}r[3*i+j]=s;}return r;}
M ev(const W&w){M r=I;for(int g:w)r=mm(r,gen[g]);return r;}
const int l=5,m=5; vector<W> Dn; W rd(string t){W w;for(char c:t)w.push_back(c-'a');return w;}
vector<W> rs(string s){vector<W> r;stringstream q(s);string t;while(getline(q,t,';'))if(!t.empty())r.push_back(rd(t));return r;}
int tr(TC&T,const W&w){int x=T.fd(0);for(int g:w){int y=T.t[x][g];if(y<0)return -1;x=T.fd(y);}return x;}
string shown(TC&T){int z=T.fd(0);for(int j=1;j<5;j++){if(tr(T,pw({0,2},j))==z)return "(ac)^"+to_string(j)+"=1";if(tr(T,pw({1,2},j))==z)return "(bc)^"+to_string(j)+"=1";}
 if(tr(T,{0,1})==z)return "a=b"; // then a is in D
 for(auto&y:Dn)if(!y.empty()){int x=tr(T,cat(cat({0},y),{0}));if(x<0)continue;for(auto&w:Dn)if(tr(T,w)==x)return "a("+str(y)+")a="+(w.empty()?"1":str(w));}return "";}
int main(int n,char**v){string K=v[1];R z={0,0},o={1,0},f={0,1};R q[3][3]={{z,o,f},{o,z,f},{f,f,z}};for(int s=0;s<3;s++){gen[s]=I;for(int j=0;j<3;j++)gen[s][3*s+j]=j==s?R{-1,0}:q[s][j];}Dn=dih(m);
 if(K=="T"){int k=atoi(v[2]),d=Dn.size();map<M,int> id;for(int i=0;i<d;i++)id[ev(Dn[i])]=i;vector<int> iv(d),y(k,1);for(int i=0;i<d;i++)iv[i]=id[ev(inv(Dn[i]))];
  while(1){int par=k;bool red=true;for(int i:y){par+=Dn[i].size();if(Dn[i]==W{1})red=false;}
   if(par%2==0&&red){vector<int> best=y,u=y;for(int s=0;s<2;s++){for(int r=0;r<k;r++){rotate(u.begin(),u.begin()+1,u.end());best=min(best,u);}reverse(u.begin(),u.end());for(int&i:u)i=iv[i];}
    if(best==y){W w;for(int i:y){w.push_back(0);w.insert(w.end(),Dn[i].begin(),Dn[i].end());}if(ev(w)==I)printf("TRIVIAL %s\n",str(w).c_str());else puts(str(w).c_str());}}
   int i=0;while(i<k&&++y[i]==d)y[i++]=1;if(i==k)break;}}
 if(K=="W"){W t={0,1,0,2},aba={0,1,0};set<M> tau;for(int i=0;i<12;i++){tau.insert(ev(pw(t,i)));tau.insert(ev(pw(inv(t),i)));}
  vector<W> H;for(int g:{1,2})for(auto w:dih(g==1?3:l)){for(int&x:w)x=x==1?0:g;H.push_back(w);}
  map<M,W> S;map<M,set<string>> ty;for(int al=0;al<2;al++)for(int be=0;be<2;be++)for(auto&y:Dn)for(auto&h:H)for(auto&x:Dn){W w;if(al)w={0};w=cat(cat(cat(w,y),h),x);if(be)w.push_back(0);if(w.size()%2)continue;M e=ev(w);if(tau.count(e))continue;
    bool c=count(h.begin(),h.end(),2),b=count(h.begin(),h.end(),1),a=count(h.begin(),h.end(),0);string where=(al&&be)?"yy":(al||be)?"xy":"xx";where+=(!a)?":equal":(!b&&!c)?":edge":b?":triple":":pentagon";ty[e].insert(where);if(!S.count(e)||S[e].size()>w.size())S[e]=w;}
  set<M> done;int orb=0;for(auto&kv:S)if(!done.count(kv.first)){orb++;done.insert(kv.first);W bw=kv.second;set<string> al;vector<W> st={bw};while(st.size()){W w=st.back();st.pop_back();if(w.size()<bw.size())bw=w;for(auto&s:ty[ev(w)])al.insert(s);for(W x:{inv(w),cat(cat({2},w),{2}),cat(cat(aba,w),aba)}){M e=ev(x);if(S.count(e)&&done.insert(e).second)st.push_back(S[e]);}}
    printf("%s",str(bw).c_str());for(auto&s:al)printf(" %s",s.c_str());puts("");}
  fprintf(stderr,"%zu elements p, %d orbits\n",S.size(),orb);}
 if(K=="ONE"){size_t L=n>2?atol(v[2]):1000000;string ln;map<string,int> cnt;while(getline(cin,ln)){auto b=ln.find('|');auto X=base(l,m);for(auto&w:rs(ln.substr(b+1)))X.push_back(w);string ver;long N=-1;
   for(size_t lim:{size_t(3000),size_t(30000),size_t(300000),L}){TC U;N=U.run(X,{},lim);string s=shown(U);if(!s.empty()){ver="excluded: "+s;break;}if(N>=0){ver="finite, order "+to_string(N);break;}}
   if(ver.empty()){TC U;long k=U.run(X,{{1},{2}},L);if(k>=0&&k<11)ver="excluded: only "+to_string(k)+" point(s)";else if(k>=0)ver="finite, "+to_string(k)+" points";else ver="open";}
   cnt[ver.substr(0,4)]++;printf("%s\t%s\t%s\n",ln.substr(0,b).c_str(),ln.substr(b+1).c_str(),ver.c_str());fflush(stdout);}
  printf("#");for(auto&c:cnt)printf(" %s: %d",c.first.c_str(),c.second);puts("");}
 if(K=="PROVE"){size_t L=atol(v[2]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ws;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ws,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);auto Q=rs(ws);vector<long> ok(Q.size(),0);
   for(size_t lim=100000;lim<=L;lim*=(lim*20<=L?4:lim<L?max<size_t>(2,L/lim):2)){TC U;U.run(X,{},lim);int z=U.fd(0);bool all=true;for(size_t i=0;i<Q.size();i++)if(!ok[i]){W w=Q[i];for(size_t r=0;r<w.size()&&!ok[i];r++){if(tr(U,w)==z)ok[i]=lim;rotate(w.begin(),w.begin()+1,w.end());}all&=ok[i]>0;}if(all)break;}
   for(size_t i=0;i<Q.size();i++)printf("%s\t%s = 1\t%s\n",nm.c_str(),str(Q[i]).c_str(),ok[i]?("proved, table of "+to_string(ok[i])+" rows").c_str():"NOT PROVED");fflush(stdout);}}
}
