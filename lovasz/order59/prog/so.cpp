// so.cpp l m MODE ... : groups <a,b,c | a2,b2,c2,(ab)3,(ac)^l,(bc)^m, extra>; coset enumeration (HLT) in the even subgroup <x,y>, x=ab, y=ac.
//   T r            all words a y1 a y2 .. a yr, yi in D minus {1,b}, even, up to rotation and inversion; without those that hold in the triangle group
//   EXCL rows      stdin name|rel;rel;..  : excluded (|ac|<l, |bc|<m, a=b, D cap aDa != 1, fewer than 2m+1 points) / finite / open
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <iostream>
#include <sstream>
#include <algorithm>
#include <ctime>
#include <map>
#include <set>
using namespace std;typedef vector<int> W;typedef unsigned long long u64;typedef __uint128_t u128;int l,m;
W sub(const string&w){W r;auto h=[&](char c,bool inv){if(c=='b')r.push_back(inv?1:0);if(c=='c')r.push_back(inv?3:2);};
 for(size_t i=0;i+1<w.size();i+=2){h(w[i],1);h(w[i+1],0);}W s;for(int g:r)if(!s.empty()&&s.back()==(g^1))s.pop_back();else s.push_back(g);return s;}
struct T{vector<int> t[4];vector<int> f;size_t dead=0,lim;vector<pair<int,int>> q;
 int fd(int x){while(f[x]!=x){f[x]=f[f[x]];x=f[x];}return x;}
 int add(){int n=f.size();f.push_back(n);for(auto&c:t)c.push_back(-1);return n;}
 void merge(int a,int b){q.push_back({a,b});while(!q.empty()){auto [x,y]=q.back();q.pop_back();x=fd(x);y=fd(y);if(x==y)continue;if(x>y)swap(x,y);f[y]=x;dead++;
   for(int g=0;g<4;g++){int z=t[g][y];if(z<0)continue;t[g][y]=-1;if(t[g^1][z]==y)t[g^1][z]=-1;z=fd(z);int u=fd(x);if(t[g][u]>=0)q.push_back({t[g][u],z});else if(t[g^1][z]>=0)q.push_back({t[g^1][z],u});else{t[g][u]=z;t[g^1][z]=u;}}}}
 int go(int x,int g){int y=t[g][x];return y<0?-1:fd(y);}
 void scan(int x,const W&w,bool fill){int i=0,j=w.size(),a=x,b=x;while(1){while(i<j){int y=go(a,w[i]);if(y<0)break;a=y;i++;}if(i==j){if(a!=b)merge(a,b);return;}while(j>i){int y=go(b,w[j-1]^1);if(y<0)break;b=y;j--;}if(i==j){if(a!=b)merge(a,b);return;}
   if(j==i+1){t[w[i]][a]=b;t[w[i]^1][b]=a;return;}if(!fill)return;int n=add();t[w[i]][a]=n;t[w[i]^1][n]=a;}}
 long run(const vector<W>&R,const vector<W>&S,size_t L){lim=L;add();for(auto&s:S)scan(0,s,true);
  for(size_t x=0;x<f.size();x++){if(f[x]!=(int)x)continue;for(auto&r:R){if(f[x]!=(int)x)break;scan(x,r,true);if(f.size()>=lim)return -1;}if(f[x]==(int)x)for(int g=0;g<4;g++)if(t[g][x]<0){int n=add();t[g][x]=n;t[g^1][n]=x;}}
  return (long)f.size()-dead;}};
u64 p;u64 mu(u64 a,u64 b){return (u128)a*b%p;}u64 pw(u64 a,u64 e){u64 r=1;while(e){if(e&1)r=mu(r,a);a=mu(a,a);e/=2;}return r;}
bool prime(u64 n){p=n;u64 d=n-1;int s=0;while(d%2==0)d/=2,s++;for(u64 a:{2,3,5,7,11,13,17,19,23,29,31,37}){u64 x=pw(a,d);if(x==1||x==n-1)continue;bool ok=false;for(int i=1;i<s;i++){x=mu(x,x);if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
typedef vector<u64> M;M G[3];M mm(const M&A,const M&B){M r(9);for(int i=0;i<3;i++)for(int j=0;j<3;j++){u64 s=0;for(int k=0;k<3;k++)s=(s+mu(A[3*i+k],B[3*k+j]))%p;r[3*i+j]=s;}return r;}
u64 tc(int n){for(u64 g=2;;g++){u64 w=pw(g,(p-1)/(2*n));bool ok=true;for(int d=1;d<2*n;d++)if(pw(w,d)==1){ok=false;break;}if(ok)return (w+pw(w,p-2))%p;}}
void init(){u64 L=2*l*m;u64 n=((u64)1<<58)/L*L+1;while(!prime(n))n+=L;p=n;u64 Q[3][3]={{0,1,tc(l)},{1,0,tc(m)},{0,0,0}};Q[2][0]=Q[0][2];Q[2][1]=Q[1][2];for(int i=0;i<3;i++){G[i]=M(9);for(int r=0;r<3;r++)for(int c=0;c<3;c++)G[i][3*r+c]=r==i?(c==i?p-1:Q[i][c]):(r==c);}}
M ev(const string&w){M r(9);r[0]=r[4]=r[8]=1;for(char c:w)r=mm(r,G[c-'a']);return r;}
string rep(const string&s,int k){string r;while(k-->0)r+=s;return r;}
vector<W> rel(const string&re){vector<W> R;auto rp=[](W u,int k){W r;while(k--)r.insert(r.end(),u.begin(),u.end());return r;};R.push_back(rp({0},3));R.push_back(rp({2},l));R.push_back(rp({1,2},m));
  {stringstream q(re);string r;while(getline(q,r,';'))if(!r.empty()){if(r.size()%2){puts("odd relator");exit(1);}for(string u:{r,"a"+r+"a"}){W a=sub(u);while(a.size()>1&&a[0]==(a.back()^1))a=W(a.begin()+1,a.end()-1);if(!a.empty())R.push_back(a);}}}
  sort(R.begin(),R.end(),[](const W&a,const W&b){return a.size()<b.size();});R.erase(unique(R.begin(),R.end()),R.end());return R;}
string verdict(const vector<W>&R,size_t L){string ver;for(size_t N:{size_t(4000),size_t(40000),size_t(400000),size_t(4000000),size_t(40000000)}){N=min(N,L);
    {T A;long k=A.run(R,{},N);int z=A.fd(0);auto tr=[&](const string&s0,int x){for(int g:sub(s0)){x=A.go(x,g);if(x<0)return -1;}return x;};if(tr("ab",z)==z)return "excluded: a=b";
      vector<int> e(m);for(int j=0;j<m;j++)e[j]=tr(rep("bc",j),z);
      for(int j=1;j<l;j++)if(tr(rep("ac",j),z)==z)return "excluded: |ac|";
      for(int j=1;j<m;j++){if(e[j]==z)return "excluded: |bc|";int x=tr("a"+rep("bc",j)+"a",z);if(x>=0)for(int i=0;i<m;i++)if(e[i]==x)return "excluded: overlap";}
      if(k>=0)return "finite, "+to_string(2*k)+" order";}
    {T B;long k=B.run(R,{{1,2}},N);if(k>=0)return k<2*m+1?"excluded: few points":"finite, "+to_string(k)+" points";}
    if(N==L)break;}return "open";}
int main(int n,char**v){l=atoi(v[1]);m=atoi(v[2]);string K=v[3];init();vector<string> D;for(int i=0;i<m;i++)for(string b:{"","b"})D.push_back(rep("bc",i)+b);
 if(K=="T"){int k=atoi(v[4]),d=2*m;map<M,int> id;for(int i=0;i<d;i++)id[ev(D[i])]=i;vector<int> iv(d),y(k,2);for(int i=0;i<d;i++){string r(D[i].rbegin(),D[i].rend());iv[i]=id[ev(r)];}M I=ev("");
  while(1){int par=k;for(int i:y)par+=D[i].size();if(par%2==0){vector<int> best=y,u=y;for(int s=0;s<2;s++){for(int r=0;r<k;r++){rotate(u.begin(),u.begin()+1,u.end());best=min(best,u);}reverse(u.begin(),u.end());for(int&i:u)i=iv[i];}
    if(best==y){string w;for(int i:y)w+="a"+D[i];if(ev(w)!=I)puts(w.c_str());}}
   int i=0;while(i<k&&++y[i]==d)y[i++]=2;if(i==k)break;}return 0;}
 if(K=="HOLD"){size_t L=atol(v[4]);vector<string> cand;{FILE*f=fopen(v[5],"r");char b[999];while(fscanf(f,"%998s",b)==1)cand.push_back(b);fclose(f);}string ln;while(getline(cin,ln)){stringstream s(ln);string nm,re;getline(s,nm,'|');getline(s,re,'|');vector<W> R=rel(re);T A;long k=A.run(R,{},L);int z=A.fd(0);printf("%s\t%ld\t",nm.c_str(),k);
   for(auto&c:cand){W a=sub(c);bool ok=false;for(size_t i=0;i<a.size()&&!ok;i++){int x=z;for(int g:a){x=A.go(x,g);if(x<0)break;}ok=x==z;rotate(a.begin(),a.begin()+1,a.end());}if(ok)printf(" %s",c.c_str());}puts("");fflush(stdout);}return 0;}
 if(K=="LOOPS"){size_t L=atol(v[4]);int mx=atoi(v[5]),show=n>6?atoi(v[6]):6;string ln;while(getline(cin,ln)){stringstream s(ln);string nm,re;getline(s,nm,'|');getline(s,re,'|');vector<W> R=rel(re);T A;A.run(R,{},L);int z=A.fd(0);
   auto tr=[&](const string&s0,int x){for(int g:sub(s0)){x=A.go(x,g);if(x<0)return -1;}return x;};
   // point of coset gD (g even): least of g(bc)^j ; g odd: use gb
   auto pt=[&](string w){if(w.size()%2)w+="b";int x=tr(w,z);if(x<0)return -1;int b=x;for(int j=1;j<m;j++){x=A.go(x,1);if(x<0)return -1;x=A.go(x,2);if(x<0)return -1;b=min(b,x);}return b;};
   printf("%s\t",nm.c_str());int found=0;map<vector<int>,int> seen;M I=ev("");
   for(int len=4;len<=mx&&found<show;len+=2){int h=len/2;map<int,vector<int>> F;auto word=[&](int x,int k){string w;for(int i=0;i<k;i++){w+='a';w+=(x>>i&1)?'c':'b';}return w;};
     for(int x=0;x<1<<h;x++){int e=tr(word(x,h),z);if(e>=0)F[e].push_back(x);}
     for(int y=0;y<1<<h&&found<show;y++){string r=word(y,h);reverse(r.begin(),r.end());int e=tr(r,z);auto it=F.find(e);if(e<0||it==F.end())continue;for(int x:it->second){int u=x|(y<<h);vector<int> c(len),best;for(int i=0;i<len;i++)c[i]=u>>i&1;bool bb=false;int cc=0;for(int i=0;i<len;i++){cc+=c[i];if(!c[i]&&!c[(i+1)%len])bb=true;}if(bb)continue;for(int s0=0;s0<2;s0++){for(int i=0;i<len;i++){rotate(c.begin(),c.begin()+1,c.end());if(best.empty()||c<best)best=c;}reverse(c.begin(),c.end());}if(seen.count(best))continue;seen[best]=1;
         string w;for(int q:best){w+='a';w+=q?'c':'b';}if(ev(w)==I)continue;vector<int> P;bool ok=true;for(int i=0;i<len;i++){int q=pt(w.substr(0,2*i));if(q<0)ok=false;P.push_back(q);}sort(P.begin(),P.end());int dist=unique(P.begin(),P.end())-P.begin();if(ok&&dist<len)continue;printf(" %d%s:%s",len,ok?"":"?",w.c_str());if(++found>=show)break;}}}
   puts("");fflush(stdout);}return 0;}
 if(K=="W"){map<M,int> tau;for(int i=0;i<40;i++){tau[ev(rep("abac",i))]=1;tau[ev(rep("caba",i))]=1;}vector<string> H;for(string c:{"b","c"}){int q=c=="b"?3:l;for(int i=0;i<q;i++)for(string e:{"","a"})H.push_back(rep("a"+c,i)+e);}
  auto R=[](string w){string r;for(char c:w)if(!r.empty()&&r.back()==c)r.pop_back();else r+=c;return r;};auto iv=[](string w){return string(w.rbegin(),w.rend());};
  vector<M> eD;for(auto&d:D)eD.push_back(ev(d));map<M,string> S;map<M,set<string>> ty;
  for(string al:{"","a"})for(size_t i=0;i<D.size();i++)for(auto&h:H){M A=ev(al+D[i]+h);for(size_t j=0;j<D.size();j++){M B=mm(A,eD[j]);for(string be:{"","a"}){string w=al+D[i]+h+D[j]+be;if(w.size()%2)continue;M e=be.empty()?B:mm(B,G[0]);if(tau.count(e))continue;w=R(w);
     bool c=h.find('c')!=string::npos,b=h.find('b')!=string::npos,a=h.find('a')!=string::npos;string t=(al.size()&&be.size())?"yy":(al.size()||be.size())?"xy":"xx";t+=!a?":equal":(!b&&!c)?":edge":b?":triple":":face";ty[e].insert(t);auto it=S.find(e);if(it==S.end()||it->second.size()>w.size())S[e]=w;}}}
  set<M> done;for(auto&kv:S)if(!done.count(kv.first)){done.insert(kv.first);string bw=kv.second;set<string> al;vector<string> st={bw};while(st.size()){string w=st.back();st.pop_back();if(w.size()<bw.size()||(w.size()==bw.size()&&w<bw))bw=w;for(auto&t:ty[ev(w)])al.insert(t);for(string x:{iv(w),"c"+w+"c","aba"+w+"aba"}){M e=ev(x);if(S.count(e)&&done.insert(e).second)st.push_back(S[e]);}}
    printf("%s",bw.c_str());for(auto&t:al)printf(" %s",t.c_str());puts("");}return 0;}
 if(K=="LINK"){ // LINK rows testrows seconds maxdepth ; stdin: rel;rel..|p;p2..(all known elements of <t>)|exit;exit.. (words: xD-word or yD-word, e.g. xbcb)
  size_t L=atol(v[4]),LT=atol(v[5]);double sec=atof(v[6]);int md=atoi(v[7]);string ln,re,ps,es;getline(cin,ln);{stringstream s(ln);getline(s,re,'|');getline(s,ps,'|');getline(s,es,'|');}
  auto split=[](string q){vector<string> r;stringstream s(q);string t;while(getline(s,t,';'))if(!t.empty())r.push_back(t);return r;};auto P=split(ps),X=split(es);vector<W> R=rel(re);
  auto iv=[](string w){return string(w.rbegin(),w.rend());};auto rd=[](string w){string r;for(char c:w)if(!r.empty()&&r.back()==c)r.pop_back();else r+=c;return r;};
  T A;A.run(R,{},L);int z=A.fd(0);for(size_t i=0;i<A.f.size();i++)A.fd(i);
  auto tr=[&](const W&w,int x){for(int g:w){x=A.t[g][x];if(x<0)return -1;x=A.f[x];}return x;};
  auto mn=[&](int x){if(x<0)return -1;int b=x;for(int j=1;j<m;j++){x=A.t[1][x];if(x<0)return -1;x=A.t[2][A.f[x]];if(x<0)return -1;x=A.f[x];b=min(b,x);}return b;};
  auto ew=[&](string w){if(w.size()%2)w+="b";return sub(w);};
  struct Tr{int i,j,q,e;};vector<Tr> Z;for(int i=-12;i<=12;i++)for(int q=0;q<(int)max<size_t>(1,P.size());q++)for(int j=-3;j<=3;j++){if(q&&!j)continue;if(P.empty()&&j)continue;string w=i<0?rep("caba",-i):rep("abac",i);if(j)w+=j<0?rep(iv(P[q]),-j):rep(P[q],j);int e=tr(sub(w),z);if(e>=0)Z.push_back({i,j,q,e});}
  struct N{string w;int src,dep;};vector<N> nd;map<int,pair<int,int>> seen;clock_t t0=clock();set<string> out;int tests=0,passed=0;
  map<int,int> zpt;for(size_t k=0;k<Z.size();k++)for(string al:{"","ab"}){int y=mn(tr(sub(al),Z[k].e));if(y>=0)zpt[y]=1;}   // points of Z that are visible
  auto reg=[&](int id){W w=ew(nd[id].w);for(size_t k=0;k<Z.size();k++){int y=mn(tr(w,Z[k].e));if(y>=0&&!seen.count(y))seen[y]={id,(int)k};}};
  auto meet=[&](const string&w,int src,int y){auto it=seen.find(y);if(it==seen.end())return false;auto&u=nd[it->second.first];auto&q=Z[it->second.second];stringstream s;s<<X[src]<<"|"<<X[u.src]<<"|"<<q.i<<","<<q.j<<","<<q.q;if(src!=u.src||q.i||q.j)if(out.insert(s.str()).second){printf("%s|%s|%s\n",s.str().c_str(),w.c_str(),u.w.c_str());fflush(stdout);}return true;};
  for(size_t i=0;i<X.size();i++){string w=(X[i][0]=='y'?"a":"")+X[i].substr(1)+"a";w=rd(w);int y=mn(tr(ew(w),z));if(y<0)continue;if(!meet(w,i,y)){nd.push_back({w,(int)i,0});reg(nd.size()-1);}}
  for(size_t h=0;h<nd.size();h++){if((clock()-t0)/(double)CLOCKS_PER_SEC>sec)break;if(nd[h].dep>=md)break;for(auto&d:D){if((clock()-t0)/(double)CLOCKS_PER_SEC>sec)break;string w=rd(nd[h].w+d+"a");int y=mn(tr(ew(w),z));if(y<0||zpt.count(y))continue;if(meet(w,nd[h].src,y))continue;
      bool ok=true;for(auto&e:D){string q=rd(w+e);if(q.size()%2)q=rd(q+"a");string r=re+";"+rd("c"+q+"c"+q)+";"+rd("aba"+q+"aba"+q);for(auto&p0:P)r+=";"+rd(q+p0+iv(q)+iv(p0));tests++;if(verdict(rel(r),LT).substr(0,4)!="excl"){ok=false;break;}}
      if(!ok){seen[y]={-1,0};seen.erase(y);zpt[y]=1;continue;}passed++;nd.push_back({w,nd[h].src,nd[h].dep+1});reg(nd.size()-1);}}
  printf("# %d tests, %d points passed, depth %d, translations %zu\n",tests,passed,nd.empty()?0:nd.back().dep,Z.size());return 0;}
 if(K=="EXCL"){size_t L=atol(v[4]);string ln;map<string,int> cnt;while(getline(cin,ln)){stringstream s(ln);string nm,re;getline(s,nm,'|');getline(s,re,'|');
  vector<W> R=rel(re);string ver;
  for(size_t N:{size_t(4000),size_t(40000),size_t(400000),size_t(4000000),size_t(40000000)}){N=min(N,L);
    {T A;long k=A.run(R,{},N);int z=A.fd(0);auto tr=[&](const string&s0,int x){for(int g:sub(s0)){x=A.go(x,g);if(x<0)return -1;}return x;};string bc,ac;if(tr("ab",z)==z)ver="excluded: a=b";
      vector<int> e(m);for(int j=0;j<m;j++)e[j]=tr(rep("bc",j),z);
      for(int j=1;j<l&&ver.empty();j++)if(tr(rep("ac",j),z)==z)ver="excluded: |ac|";
      for(int j=1;j<m&&ver.empty();j++){if(e[j]==z)ver="excluded: |bc|";int x=tr("a"+rep("bc",j)+"a",z);if(x>=0)for(int i=0;i<m;i++)if(e[i]==x)ver="excluded: overlap";}
      if(ver.empty()&&k>=0)ver="finite, "+to_string(2*k)+" order";}
    if(ver.empty()){T B;long k=B.run(R,{{1,2}},N);if(k>=0)ver=k<2*m+1?"excluded: few points":"finite, "+to_string(k)+" points";}
    if(!ver.empty()||N==L)break;}
  if(ver.empty())ver="open";cnt[ver.substr(0,4)]++;printf("%s\t%s\t%s\n",nm.c_str(),re.c_str(),ver.c_str());fflush(stdout);}
  printf("#");for(auto&c:cnt)printf(" %s %d",c.first.c_str(),c.second);puts("");}
}
