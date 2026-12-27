#include <unordered_map>
#include <queue>
// relations.cpp: first program for the relations of ORDER57.md. Here l = |ac|, m = |bc|, D = <b,c>.
//   ./rel l m T k        extra relations with k letters a, up to rotation and inversion (k = 2,3,4); prints words
//   ./rel l m W          the orbits of elements p of section 5; prints a word and the places where it occurs
//   ./rel l m ONE L      stdin: name|rel;rel;...    verdict for the group <a,b,c | a2,b2,c2,(ab)3,(ac)l,(bc)m, rels>
//   ./rel l m PROVE L    stdin: name|rels|word;...  proves word = 1 in that group by a partial coset table with at most L rows
//   NORM, CONN, LGON     searches for normalisers of <t> and for paths outside Z; not used by run_all.sh (their results are proved by PROVE)
// Words in the group with only (ab)3,(ac)l,(bc)m are compared by exact matrices over Z[2cos(pi/5), 2cos(pi/7)].
#include "tc.h"
#include <cstring>
// ring Z[f,s], f=2cos(pi/5): f^2=f+1, s=2cos(pi/7): s^3=s^2+2s-1. element = sum c[2j+i] f^i s^j
typedef array<long,6> R; R operator*(const R&x,const R&y){long t[2][5]={};for(int i=0;i<2;i++)for(int j=0;j<3;j++){long a=x[2*j+i];if(a)for(int k=0;k<2;k++)for(int h=0;h<3;h++){long c=a*y[2*h+k];if(i+k<2)t[i+k][j+h]+=c;else{t[0][j+h]+=c;t[1][j+h]+=c;}}}
 R r;for(int i=0;i<2;i++){for(int e=4;e>2;e--){long c=t[i][e];t[i][e-1]+=c;t[i][e-2]+=2*c;t[i][e-3]-=c;}for(int j=0;j<3;j++)r[2*j+i]=t[i][j];}return r;}
typedef array<R,9> M; const R r0={},r1={1}; const M I={r1,r0,r0,r0,r1,r0,r0,r0,r1}; M gen[3];
M mm(const M&a,const M&b){M r;for(int i=0;i<3;i++)for(int j=0;j<3;j++){R s={};for(int k=0;k<3;k++){R u=a[3*i+k]*b[3*k+j];for(int e=0;e<6;e++)s[e]+=u[e];}r[3*i+j]=s;}return r;}
M ev(const W&w){M r=I;for(int g:w)r=mm(r,gen[g]);return r;}
int l=5,m=5; vector<W> Dn; W rd(string t){W w;for(char c:t)w.push_back(c-'a');return w;}
vector<W> rs(string s){vector<W> r;stringstream q(s);string t;while(getline(q,t,';'))if(!t.empty())r.push_back(rd(t));return r;}
int tr(TC&T,const W&w){int x=T.fd(0);for(int g:w){int y=T.t[x][g];if(y<0)return -1;x=T.fd(y);}return x;}
string shown(TC&T){int z=T.fd(0);for(int j=1;j<max(l,m);j++){if(j<l&&tr(T,pw({0,2},j))==z)return "(ac)^"+to_string(j)+"=1";if(j<m&&tr(T,pw({1,2},j))==z)return "(bc)^"+to_string(j)+"=1";}
 if(tr(T,{0,1})==z)return "a=b"; // then a is in D
 for(auto&y:Dn)if(!y.empty()){int x=tr(T,cat(cat({0},y),{0}));if(x<0)continue;for(auto&w:Dn)if(tr(T,w)==x)return "a("+str(y)+")a="+(w.empty()?"1":str(w));}return "";}
int main(int n,char**v){l=atoi(v[1]);m=atoi(v[2]);v+=2;n-=2;string K=v[1];R z={},o={1},co[8];co[5]=R{0,1};co[7]=R{0,0,1};R q[3][3]={{z,o,co[l]},{o,z,co[m]},{co[l],co[m],z}};for(int s=0;s<3;s++){gen[s]=I;for(int j=0;j<3;j++)gen[s][3*s+j]=j==s?R{-1}:q[s][j];}Dn=dih(m);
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
   if(ver.empty()){TC U;long k=U.run(X,{{1},{2}},L);if(k>=0&&k<2*m+1)ver="excluded: only "+to_string(k)+" point(s)";else if(k>=0)ver="finite, "+to_string(k)+" points";else ver="open";}
   cnt[ver.substr(0,4)]++;printf("%s\t%s\t%s\n",ln.substr(0,b).c_str(),ln.substr(b+1).c_str(),ver.c_str());fflush(stdout);}
  printf("#");for(auto&c:cnt)printf(" %s: %d",c.first.c_str(),c.second);puts("");}
 if(K=="PROVE"){size_t L=atol(v[2]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ws;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ws,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);auto Q=rs(ws);vector<long> ok(Q.size(),0);
   for(size_t lim=100000;lim<=L;lim*=(lim*20<=L?4:lim<L?max<size_t>(2,L/lim):2)){TC U;U.run(X,{},lim);int z=U.fd(0);bool all=true;for(size_t i=0;i<Q.size();i++)if(!ok[i]){W w=Q[i];for(size_t r=0;r<w.size()&&!ok[i];r++){if(tr(U,w)==z)ok[i]=lim;rotate(w.begin(),w.begin()+1,w.end());}all&=ok[i]>0;}if(all)break;}
   for(size_t i=0;i<Q.size();i++)printf("%s\t%s = 1\t%s\n",nm.c_str(),str(Q[i]).c_str(),ok[i]?("proved, table of "+to_string(ok[i])+" rows").c_str():"NOT PROVED");fflush(stdout);}}
 if(K=="NORM"){ // stdin: name|rels|p ; short g (at most mx letters) that normalise <t> if p is in <t>: g p g^-1 = t^+-1 or p^+-1, g t g^-1 = t^+-1 or p^+-1, from a partial table with L rows
  size_t L=atol(v[2]);int mx=atoi(v[3]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);int z=U.fd(0);W p=rd(ps),t={0,1,0,2};
   printf("%s",nm.c_str());set<int> seen;vector<pair<W,int>> q={{W{},z}};seen.insert(z);vector<pair<string,W>> im={{"t",t},{"T",inv(t)},{"p",p},{"P",inv(p)}};
   for(size_t i=0;i<q.size();i++){W w=q[i].first;int e=q[i].second;if(w.size()){string o;for(int s=0;s<2;s++){int A=tr(U,cat(w,s?p:t));if(A<0)continue;for(auto&x:im)if(tr(U,cat(x.second,w))==A){o=string(s?"p":"t")+x.first;break;}if(o.size())break;}if(o.size())printf(" %s:%s",str(w).c_str(),o.c_str());}
    if((int)w.size()<mx)for(int g=0;g<3;g++){int y=U.t[e][g];if(y<0)continue;y=U.fd(y);if(seen.insert(y).second)q.push_back({cat(w,{g}),y});}}
   puts("");fflush(stdout);}}
 if(K=="NORM2"){ // stdin: name|rels|p;p'..  : g and A in {t,p,p',..} with g A g^-1 = t^i p^j p'^j' (small exponents); prints g:A:word
  size_t L=atol(v[2]);int mx=atoi(v[3]);size_t cap=atol(v[4]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);int z=U.fd(0);auto P=rs(ps);W t={0,1,0,2};
   auto pp=[&](const W&w,int i){return i<0?pw(inv(w),-i):pw(w,i);};vector<pair<W,int>> B;set<int> sb;
   for(int c=0;c<=9;c++)for(int i=-7;i<=7;i++)for(int j=-3;j<=3;j++)for(int k=(P.size()>1?-3:0);k<=(P.size()>1?3:0);k++)if(abs(i)+2*abs(j)+2*abs(k)==c&&c){W w=cat(pp(t,i),pp(P[0],j));if(k)w=cat(w,pp(P[1],k));int e=tr(U,w);if(e>=0&&sb.insert(e).second)B.push_back({w,e});}
   printf("%s",nm.c_str());set<int> seen;vector<pair<W,int>> q={{W{},z}};seen.insert(z);size_t cnt=0;vector<W> A={t};for(auto&p:P)A.push_back(p);
   for(size_t i=0;i<q.size()&&cnt<cap;i++){W w=q[i].first;int e=q[i].second;if(w.size())for(size_t s=0;s<A.size();s++){int a=U.fd(e);for(int g:A[s]){if(a<0)break;a=U.t[a][g];if(a>=0)a=U.fd(a);}if(a<0)continue;bool hit=false;for(auto&b:B){int x=b.second;for(int g:w){if(x<0)break;x=U.t[x][g];if(x>=0)x=U.fd(x);}if(x==a){printf(" %s:%s:%s",str(w).c_str(),s?to_string(s).c_str():"t",str(b.first).c_str());cnt++;hit=true;break;}}if(hit&&s==0)break;}
    if((int)w.size()<mx)for(int g=0;g<3;g++){int y=U.t[e][g];if(y<0)continue;y=U.fd(y);if(seen.insert(y).second)q.push_back({cat(w,{g}),y});}}
   puts("");fflush(stdout);}}
 if(K=="VAL"){ // stdin: name|rels|w;w'..  : which words w are t^i, |i|<=12, in the partial table
  size_t L=atol(v[2]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);W t={0,1,0,2};printf("%s",nm.c_str());for(auto&w:rs(ps)){int e=tr(U,w);if(e<0)continue;for(int i=-12;i<=12;i++){int f=tr(U,i<0?pw(inv(t),-i):pw(t,i));if(f==e){printf(" %s=%d",str(w).c_str(),i);break;}}}puts("");fflush(stdout);}}
 if(K=="SIZE"){ // stdin: name|rels : number of cosets of <b,c>, or -1; no test for exclusion
  size_t L=atol(v[2]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re;getline(s0,nm,'|');getline(s0,re,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;long N=U.run(X,{{1},{2}},L);printf("%s %ld\n",nm.c_str(),N);fflush(stdout);}}
 if(K=="BIDIR"){ // stdin: name|rels|p;p'..  best paths (fewest unproved points) from the arc given in env ARC to other arcs; args: rows, max depth, LT, max cost
  size_t L=atol(v[2]);int maxd=atoi(v[3]);size_t LT=atol(v[4]);int MC=atoi(v[5]);string ARC=getenv("ARC");set<string> skip;{stringstream s0(getenv("SKIP")?getenv("SKIP"):"");string x;while(getline(s0,x,','))skip.insert(x);}
  string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);int z=U.fd(0);auto P=rs(ps);W t={0,1,0,2};
   auto go=[&](int x,const W&w){for(int g:w){if(x<0)return -1;int y=U.t[x][g];if(y<0)return -1;x=U.fd(y);}return x;};
   struct Zp{int i,j,pi,al,d;};map<int,Zp> Z;for(int s=0;s<14;s++){int ii=s%2?-(s+1)/2:s/2;for(int q=0;q<(int)P.size();q++)for(int u=0;u<9;u++){int j=u%2?-(u+1)/2:u/2;if(q&&!j)continue;W w=cat(ii<0?pw(inv(t),-ii):pw(t,ii),j<0?pw(inv(P[q]),-j):pw(P[q],j));int e=go(z,w);for(int al=0;al<2&&e>=0;al++){int f=al?go(e,{0}):e;for(int d=0;d<(int)Dn.size();d++){int r=go(f,Dn[d]);if(r>=0&&!Z.count(r))Z[r]={ii,j,q,al,d};}}}}
   auto isfree=[&](int al,int d){string s=str(Dn[d]);if(s==""||s=="b")return false;if(!al){M e=ev(Dn[d]);if(e==ev({2})||e==ev({2,1}))return false;}return true;};
   auto pid=[&](int x){int y=x,b=x;for(int k=0;k<2*m;k++){y=go(y,{k%2?2:1});if(y<0)return -1;b=min(b,y);}return b;};
   map<int,vector<string>> memo;int tests=0;
   auto test=[&](const W&w,int id)->const vector<string>&{auto it=memo.find(id);if(it!=memo.end())return it->second;vector<string> r;for(auto&d:Dn){W q=cat(w,d);if(q.size()%2)q.push_back(0);auto Y=X;Y.push_back(pw(cat({2},q),2));Y.push_back(pw(cat({0,1,0},q),2));for(auto&pp:P)Y.push_back(cat(cat(q,pp),cat(inv(q),inv(pp))));string ver;for(size_t lim:{size_t(3000),size_t(20000),LT}){TC V;long N=V.run(Y,{},lim);if(!shown(V).empty()){ver="x";break;}if(N>=0){ver="F"+to_string(N)+":";break;}}
       if(ver.empty()){TC V;long k=V.run(Y,{{1},{2}},LT);if(k>=0&&k<2*m+1)ver="x";else if(k>=0)ver="f"+to_string(k)+":";}tests++;if(ver!="x"){W e=q;string s;for(char c:str(q)){if(s.size()&&s.back()==c)s.pop_back();else s+=c;}r.push_back(ver+s);if((int)r.size()>MC)break;}}return memo[id]=r;};
   printf("%s\n",nm.c_str());struct N0{int c,dep,x;W w;vector<string> o;int g;};auto cmp=[](const N0&a,const N0&b){return a.c*10+a.dep>b.c*10+b.dep;};priority_queue<N0,vector<N0>,decltype(cmp)> q(cmp);map<int,int> done;struct H{W w;int c,g,i,j,pi;vector<string> o;};unordered_map<int,H> seen;
   auto num_=[&](int d){return (int)str(Dn[d]).size()/2;};set<string> G1;{stringstream s0(ARC);string x;while(getline(s0,x,','))G1.insert(x);}
   vector<tuple<W,int,int,int>> tr;for(int s=0;s<30;s++){int ii=s%2?-(s+1)/2:s/2;for(int qq=0;qq<(int)P.size();qq++)for(int u=0;u<5;u++){int j=u%2?-(u+1)/2:u/2;if(qq&&!j)continue;tr.push_back({cat(ii<0?pw(inv(t),-ii):pw(t,ii),j<0?pw(inv(P[qq]),-j):pw(P[qq],j)),ii,j,qq});}}
   vector<int> trs;for(auto&x:tr)trs.push_back(go(z,get<0>(x)));int cnt[2]={0,0};int best=99;
   for(int al=0;al<2;al++)for(int d=0;d<(int)Dn.size();d++)if(isfree(al,d)){int g=G1.count(string(al?"y":"x")+to_string(num_(d)));W w=al?W{0}:W{};w=cat(cat(w,Dn[d]),{0});int x=go(z,w);if(x>=0&&!Z.count(x))q.push({0,0,x,w,{},g});}
   while(!q.empty()){auto a=q.top();q.pop();int id=pid(a.x);if(id<0)continue;{auto it=done.find(id);if(it!=done.end())continue;}done[id]=a.g;cnt[a.g]++;
     for(size_t k=0;k<tr.size();k++){if(trs[k]<0)continue;int x=go(trs[k],a.w);if(x<0)continue;int y=pid(x);if(y<0)continue;auto it=seen.find(y);if(it==seen.end())seen[y]={a.w,a.c,a.g,get<1>(tr[k]),get<2>(tr[k]),get<3>(tr[k]),a.o};else if(it->second.g!=a.g&&it->second.c+a.c<best){best=it->second.c+a.c;auto&h=it->second;printf(" MEET cost %d: %s t%d p%d%s ~ %s t%d p%d%s open",best,str(h.w).c_str(),h.i,h.j,h.pi?"'":"",str(a.w).c_str(),get<1>(tr[k]),get<2>(tr[k]),get<3>(tr[k])?"'":"");for(auto&o:h.o)printf(" %s",o.c_str());printf(" |");for(auto&o:a.o)printf(" %s",o.c_str());puts("");fflush(stdout);if(!best)return 0;}}
     if((cnt[0]+cnt[1])%500==0){printf("  .. %d %d cost %d dep %d tests %d\n",cnt[0],cnt[1],a.c,a.dep,tests);fflush(stdout);}
     if(a.dep>=maxd)continue;for(auto&d2:Dn){int e=go(a.x,cat(d2,{0}));if(e<0||Z.count(e))continue;int i2=pid(e);if(i2<0||done.count(i2))continue;W w2=cat(cat(a.w,d2),{0});bool nb=false;for(auto&d3:Dn){int e3=go(e,cat(d3,{0}));if(e3>=0){auto it=Z.find(e3);if(it!=Z.end()&&isfree(it->second.al,it->second.d))nb=true;}}
       if(nb){q.push({a.c,a.dep+1,e,w2,a.o,a.g});continue;}if(getenv("ONLY1")&&!a.g)continue;auto&r=test(w2,i2);if(getenv("SHOW")&&a.g){printf("   pt d%d c%d %s:",a.dep+1,(int)r.size(),str(w2).c_str());for(auto&o:r)printf(" %s",o.c_str());puts("");}if(a.c+(int)r.size()>MC)continue;auto o=a.o;o.insert(o.end(),r.begin(),r.end());q.push({a.c+(int)r.size(),a.dep+1,e,w2,o,a.g});}}
   printf("  # %d points tested, reached %d %d\n",tests,cnt[0],cnt[1]);fflush(stdout);}}
 if(K=="CONQ"){ // stdin: name|rels|p;p'..  best paths (fewest unproved points) from the arc given in env ARC to other arcs; args: rows, max depth, LT, max cost
  size_t L=atol(v[2]);int maxd=atoi(v[3]);size_t LT=atol(v[4]);int MC=atoi(v[5]);string ARC=getenv("ARC");set<string> skip;{stringstream s0(getenv("SKIP")?getenv("SKIP"):"");string x;while(getline(s0,x,','))skip.insert(x);}
  string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);int z=U.fd(0);auto P=rs(ps);W t={0,1,0,2};
   auto go=[&](int x,const W&w){for(int g:w){if(x<0)return -1;int y=U.t[x][g];if(y<0)return -1;x=U.fd(y);}return x;};
   struct Zp{int i,j,pi,al,d;};map<int,Zp> Z;for(int s=0;s<14;s++){int ii=s%2?-(s+1)/2:s/2;for(int q=0;q<(int)P.size();q++)for(int u=0;u<9;u++){int j=u%2?-(u+1)/2:u/2;if(q&&!j)continue;W w=cat(ii<0?pw(inv(t),-ii):pw(t,ii),j<0?pw(inv(P[q]),-j):pw(P[q],j));int e=go(z,w);for(int al=0;al<2&&e>=0;al++){int f=al?go(e,{0}):e;for(int d=0;d<(int)Dn.size();d++){int r=go(f,Dn[d]);if(r>=0&&!Z.count(r))Z[r]={ii,j,q,al,d};}}}}
   auto isfree=[&](int al,int d){string s=str(Dn[d]);if(s==""||s=="b")return false;if(!al){M e=ev(Dn[d]);if(e==ev({2})||e==ev({2,1}))return false;}return true;};
   auto pid=[&](int x){int y=x,b=x;for(int k=0;k<2*m;k++){y=go(y,{k%2?2:1});if(y<0)return -1;b=min(b,y);}return b;};
   map<int,vector<string>> memo;int tests=0;
   auto test=[&](const W&w,int id)->const vector<string>&{auto it=memo.find(id);if(it!=memo.end())return it->second;vector<string> r;for(auto&d:Dn){W q=cat(w,d);if(q.size()%2)q.push_back(0);auto Y=X;Y.push_back(pw(cat({2},q),2));Y.push_back(pw(cat({0,1,0},q),2));for(auto&pp:P)Y.push_back(cat(cat(q,pp),cat(inv(q),inv(pp))));string ver;for(size_t lim:{size_t(3000),size_t(20000),LT}){TC V;long N=V.run(Y,{},lim);if(!shown(V).empty()){ver="x";break;}if(N>=0){ver="F"+to_string(N)+":";break;}}
       if(ver.empty()){TC V;long k=V.run(Y,{{1},{2}},LT);if(k>=0&&k<2*m+1)ver="x";else if(k>=0)ver="f"+to_string(k)+":";}tests++;if(ver!="x"){W e=q;string s;for(char c:str(q)){if(s.size()&&s.back()==c)s.pop_back();else s+=c;}r.push_back(ver+s);if((int)r.size()>MC)break;}}return memo[id]=r;};
   printf("%s\n",nm.c_str());int al=ARC[0]=='y',num=atoi(ARC.c_str()+1);struct N0{int c,dep,x;W w;vector<string> o;};auto cmp=[](const N0&a,const N0&b){return a.c*10+a.dep>b.c*10+b.dep;};priority_queue<N0,vector<N0>,decltype(cmp)> q(cmp);map<int,int> done;set<string> links;
   auto num_=[&](int d){return (int)str(Dn[d]).size()/2;};
   for(int d=0;d<(int)Dn.size();d++)if(isfree(al,d)&&num_(d)==num){W w=al?W{0}:W{};w=cat(cat(w,Dn[d]),{0});int x=go(z,w);if(x>=0&&!Z.count(x))q.push({0,0,x,w,{}});}
   while(!q.empty()){auto a=q.top();q.pop();int id=pid(a.x);if(done.count(id))continue;done[id]=1;
     for(auto&d2:Dn){int e=go(a.x,cat(d2,{0}));if(e<0)continue;auto it=Z.find(e);if(it!=Z.end()){auto&k=it->second;if(isfree(k.al,k.d)){string arc=string(k.al?"y":"x")+to_string(num_(k.d));string s=arc+"("+to_string(k.i)+","+to_string(k.j)+(k.pi?"'":"")+")";if(!skip.count(arc)||getenv("ALL"))if(links.insert(s).second){printf("  %s -> %s cost %d via %s open",ARC.c_str(),s.c_str(),a.c,str(a.w).c_str());for(auto&o:a.o)printf(" %s",o.c_str());puts("");fflush(stdout);}}continue;}
       if(a.dep>=maxd)continue;int i2=pid(e);if(i2<0||done.count(i2))continue;W w2=cat(cat(a.w,d2),{0});bool nb=false;for(auto&d3:Dn){int e3=go(e,cat(d3,{0}));if(e3>=0){auto it=Z.find(e3);if(it!=Z.end()&&isfree(it->second.al,it->second.d))nb=true;}}
       if(nb){q.push({a.c,a.dep+1,e,w2,a.o});continue;}auto&r=test(w2,i2);if(a.c+(int)r.size()>MC)continue;auto o=a.o;o.insert(o.end(),r.begin(),r.end());q.push({a.c+(int)r.size(),a.dep+1,e,w2,o});}}
   printf("  # %d points tested\n",tests);fflush(stdout);}}
 if(K=="CONN"){ // stdin: name|rels|p;p'..  links between the arcs of free exits at x0, y0 and those at t^i p^j x0, t^i p^j y0 (section on connectivity)
  size_t L=atol(v[2]);int maxd=atoi(v[3]);size_t LT=atol(v[4]);string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto X=base(l,m);for(auto&w:rs(re))X.push_back(w);TC U;U.run(X,{},L);int z=U.fd(0);auto P=rs(ps);W t={0,1,0,2};
   auto go=[&](int x,const W&w){for(int g:w){if(x<0)return -1;int y=U.t[x][g];if(y<0)return -1;x=U.fd(y);}return x;};
   struct Zp{int i,j,pi,al,d;};map<int,Zp> Z;for(int s=0;s<14;s++){int ii=s%2?-(s+1)/2:s/2;for(int q=0;q<(int)P.size();q++)for(int u=0;u<9;u++){int j=u%2?-(u+1)/2:u/2;if(q&&!j)continue;W w=cat(ii<0?pw(inv(t),-ii):pw(t,ii),j<0?pw(inv(P[q]),-j):pw(P[q],j));int e=go(z,w);for(int al=0;al<2&&e>=0;al++){int f=al?go(e,{0}):e;for(int d=0;d<(int)Dn.size();d++){int r=go(f,Dn[d]);if(r>=0&&!Z.count(r))Z[r]={ii,j,q,al,d};}}}}
   auto isfree=[&](int al,int d){string s=str(Dn[d]);if(s==""||s=="b")return false;if(!al){M e=ev(Dn[d]);if(e==ev({2})||e==ev({2,1}))return false;}return true;};
   auto pid=[&](int x){int y=x,b=x;for(int k=0;k<2*m;k++){y=go(y,{k%2?2:1});if(y<0)return -1;b=min(b,y);}return b;};
   map<int,pair<int,string>> inU;int tests=0;set<string> fins;
   auto test=[&](const W&w,int id)->bool{auto it=inU.find(id);if(it!=inU.end())return it->second.first;bool ok=true;for(auto&d:Dn){W q=cat(w,d);if(q.size()%2)q.push_back(0);auto Y=X;Y.push_back(pw(cat({2},q),2));Y.push_back(pw(cat({0,1,0},q),2));string ver;for(size_t lim:{size_t(3000),LT}){TC V;long N=V.run(Y,{},lim);if(!shown(V).empty()){ver="x";break;}if(N>=0){ver="f";break;}}
       if(ver.empty()){TC V;long k=V.run(Y,{{1},{2}},LT);if(k>=0&&k<2*m+1)ver="x";}tests++;if(ver!="x"){ok=false;break;}}inU[id]={ok,str(w)};return ok;};
   printf("%s\n",nm.c_str());map<string,int> mt;
   for(int al=0;al<2;al++){int done=0;for(int d=0;d<(int)Dn.size();d++){if(!isfree(al,d))continue;int mate=-1;for(int e=0;e<(int)Dn.size();e++)if(ev(cat(Dn[d],{1}))==ev(Dn[e]))mate=e;if(mate<d)continue;if(getenv("ARC")&&!strstr(getenv("ARC"),((al?"y":"x")+to_string(str(Dn[d]).size()/2)+",").c_str()))continue;done++;
     set<string> links;set<int> seen;vector<tuple<int,W,int>> q;for(int e:{d,mate}){W w=al?W{0}:W{};w=cat(cat(w,Dn[e]),{0});int x=go(z,w);if(x<0)continue;q.push_back({x,w,0});seen.insert(pid(x));}
     for(size_t h=0;h<q.size();h++){auto [x,w,dep]=q[h];for(auto&d2:Dn){int e=go(x,cat(d2,{0}));if(e<0)continue;auto it=Z.find(e);if(it!=Z.end()){auto&k=it->second;if(isfree(k.al,k.d)){int e2=-1;for(int f=0;f<(int)Dn.size();f++)if(ev(cat(Dn[k.d],{1}))==ev(Dn[f]))e2=f;string s=string(k.al?"y":"x")+"("+to_string(k.i)+","+to_string(k.j)+(k.pi?"'":"")+")"+str(Dn[min(k.d,e2)]);if(links.insert(s).second){printf("  %s0 %s -> %s via %s\n",al?"y":"x",str(Dn[d]).c_str(),s.c_str(),str(w).c_str());fflush(stdout);}}}}
       if(dep<maxd)for(auto&d2:Dn){int e=go(x,cat(d2,{0}));if(e<0)continue;int id=pid(e);if(id<0||Z.count(e)||seen.count(id))continue;W w2=cat(cat(w,d2),{0});
          bool nb=false;for(auto&d3:Dn){int e3=go(e,cat(d3,{0}));if(e3>=0){auto it=Z.find(e3);if(it!=Z.end()&&isfree(it->second.al,it->second.d))nb=true;}}
          seen.insert(id);if(nb||test(w2,id))q.push_back({e,w2,dep+1});}}}}
   printf("  # %d enumerations\n",tests);fflush(stdout);}}
 if(K=="LGON"){ // stdin: name|rels|p;p'..  exact links along the l-gons at x0 and y0, if the only elements of P in <t> are those in the orbits of p, p', ..
  W t={0,1,0,2},aba={0,1,0};map<M,int> tau;for(int i=0;i<14;i++){tau[ev(pw(inv(t),i))]=-i;tau[ev(pw(t,i))]=i;}
  set<M> PS;for(int g:{1,2})for(auto h:dih(g==1?3:l)){for(int&x:h)x=x==1?0:g;for(int al=0;al<2;al++)for(int be=0;be<2;be++)for(auto&y:Dn)for(auto&x:Dn){W w;if(al)w={0};w=cat(cat(cat(w,y),h),x);if(be)w.push_back(0);if(w.size()%2==0)PS.insert(ev(w));}}
  string ln;while(getline(cin,ln)){stringstream s0(ln);string nm,re,ps;getline(s0,nm,'|');getline(s0,re,'|');getline(s0,ps,'|');auto P=rs(ps);printf("%s\n",nm.c_str());
   map<M,pair<int,int>> om;for(int q=0;q<(int)P.size();q++){vector<pair<W,int>> st={{P[q],1}};om[ev(P[q])]={q,1};while(st.size()){auto [w,sg]=st.back();st.pop_back();for(W x:{inv(w),cat(cat({2},w),{2}),cat(cat(aba,w),aba)}){M e=ev(x);if(PS.count(e)&&!om.count(e)){om[e]={q,-sg};st.push_back({x,-sg});}}}}
   auto arc=[&](const W&w){M e=ev(w),f=ev(cat(w,{1}));for(auto&d:Dn){M g=ev(d);if(g==e||g==f)return str(d);}return string("?");};
   for(int al=0;al<2;al++)for(auto&d:Dn){string sd=str(d);M ed=ev(d);if(sd==""||sd=="b"||(!al&&(ed==ev({2})||ed==ev({2,1}))))continue;
     W g=al?W{0}:W{};g=cat(g,d);string from=string(al?"y":"x")+arc(d);
     for(int i=1;i<=l;i++){g.push_back(0);g.push_back(2);bool hit=false;for(int be=0;be<2&&!hit;be++)for(auto&e:Dn){W q=cat(g,inv(e));if(be)q.push_back(0);if(q.size()%2)continue;M x=ev(q);int a=0,b=0,pi=0;if(tau.count(x))a=tau[x];else if(om.count(x)){pi=om[x].first;b=om[x].second;}else continue;
         hit=true;string to=arc(cat(e,{2}));printf("  %s0 %s -> %s(%d,%d%s)%s via lgon%d\n",al?"y":"x",from.substr(1).c_str(),be?"y":"x",a,b,pi?"'":"",to.c_str(),i);break;}
       if(hit)break;}}}}
}
