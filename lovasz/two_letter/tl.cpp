// Tests shortest two-letter loops a s1 a s2 ... = 1 (s in {b,c}, both letters, distinct points). See EXISTENCE.md.
// Build: g++ -O3 -march=native -std=c++17 -o tl tl.cpp
// Usage: ./tl mode deg cap secs seed mfilter ovfilter lmin maxv maxcls verbose [file]
//   mode     0 random permutations on 6..deg points; 1 triples of involutions in PGL(2,deg), deg prime, with a sign added;
//            2 covers of random triples by Z_p, p <= 7; 3 generators from file (three lines a, b, c per triple, as printed here)
//   cap      largest |G|;  secs  run time;  seed  random seed (runs stop by the clock, so counts vary)
//   mfilter  only this |bc| (0 = any);  ovfilter  0 any, 1 overlap 1, 2 overlap 2, 3 overlap > 2, 4 only K = 1
//   lmin     smallest |ac|; if lmin >= 5 then |bc| >= 5, otherwise |bc| >= 3
//   maxv     most points;  maxcls  most loops per side (up to rotation and reversal);  verbose 1 prints every side
// Environment: BOTH=1 tests (a,b,c) and then (b,a,c), lines PRI and SEC.
//              EXTRA=n: for K = 1, if every shortest loop is bad, also try loops up to n steps longer.
// Full rank mod 2^31-1 is a certificate; a bad loop is evaluated twice. "NO LOOP AT ALL" is an exhaustive search.
// Example: BOTH=1 ./tl 0 13 6000 80 401 0 0 5 700 12 1 > c1.txt
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned short>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
struct H_{size_t operator()(const P&p)const{U h=1469598103934665603ULL;for(auto x:p)h=(h^x)*1099511628211ULL;return h^(h>>29);}};
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);U*ar=A[r].data();for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;U*ak=A[k].data();for(int j=c;j<n;j++){U t=ak[j]+f*ar[j];t=(t&M)+(t>>31);t=(t&M)+(t>>31);ak[j]=t>=M?t-M:t;}}r++;}return r;}
void rpair(P&a,P&b,int n,vector<int>&o){a.resize(n);iota(a.begin(),a.end(),0);b=a;shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}}
P rinv(int n,vector<int>&o){P c(n);iota(c.begin(),c.end(),0);shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}return c;}
int pp;P mob(int a,int b,int c,int d){int p=pp;auto inv=[&](int x){int r=1,e=p-2;x%=p;while(e){if(e&1)r=r*x%p;x=x*x%p;e/=2;}return r;};P z(p+3);for(int x=0;x<=p;x++){int u,w;if(x==p)u=a,w=c;else u=(a*x+b)%p,w=(c*x+d)%p;z[x]=w?u*inv(w)%p:p;}z[p+1]=p+2;z[p+2]=p+1;return z;}
P minv(){int p=pp;for(;;){int a=rnd(p),b=rnd(p),c=rnd(p);if((a*a+b*c)%p)return mob(a,b,c,(p-a)%p);}}
int main(int C,char**V){int mode=atoi(V[1]),dg=atoi(V[2]),cap=atoi(V[3]);double T0=atof(V[4]);R.seed(atoi(V[5]));int mf=atoi(V[6]),of=atoi(V[7]),lmin=atoi(V[8]),maxv=atoi(V[9]),maxc=atoi(V[10]),vb=atoi(V[11]);auto t0=chrono::steady_clock::now();
 set<vector<int>>seen;bool cbc=false;map<string,long>st;map<int,int>mh,lh;int Nm=0,vm=0;
 auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 ifstream gf;if(mode==3)gf.open(V[12]);bool both=getenv("BOTH"),second=false,runsec=false;P sa,sb,sc;while(el_()<T0||runsec){P a,b,c;int n;second=runsec;runsec=false;if(second){a=sb;b=sa;c=sc;n=a.size();}else if(mode==3){string ln;P*q[3]={&a,&b,&c};bool g=true;for(int i=0;i<3;i++){if(!getline(gf,ln)){g=false;break;}for(char&ch:ln)if(!isdigit(ch))ch=' ';stringstream ss(ln);int x;while(ss>>x)q[i]->push_back(x);}if(!g)break;n=a.size();}else 
  if(mode==0){n=6+rnd(dg-5);vector<int>o(n);iota(o.begin(),o.end(),0);rpair(a,b,n,o);c=rinv(n,o);}
  else if(mode==1){pp=dg;a=minv();do b=minv();while([&]{P u=mul(a,b),w=mul(u,mul(u,u));for(size_t i=0;i<w.size();i++)if(w[i]!=i)return true;return a==b;}());c=minv();n=pp+3;}
  else{int p=2+rnd(6),k=4+rnd(dg-3);if(p==6)p=7;vector<int>o(k);iota(o.begin(),o.end(),0);P A,B;rpair(A,B,k,o);P Cc=rinv(k,o);n=k*p+2;a.resize(n);b=c=a;int s=rnd(2),nz=1+rnd(2);
   vector<int>t(k,0);while(nz--){int i=rnd(k);if(Cc[i]!=i){int x=rnd(p);t[i]=x;t[Cc[i]]=s?x:(p-x)%p;}else if(s)t[i]=rnd(p);}
   for(int i=0;i<k;i++)for(int x=0;x<p;x++){a[i*p+x]=A[i]*p+x;b[i*p+x]=B[i]*p+x;c[i*p+x]=Cc[i]*p+(s?(p+t[i]-x)%p:(x+t[i])%p);}
   a[n-2]=b[n-2]=c[n-2]=n-1;a[n-1]=b[n-1]=c[n-1]=n-2;}
  if(a==b||a==c||b==c)continue;P e(n);iota(e.begin(),e.end(),0);
  auto po=[&](const P&x){P y=x;int k=1;while(y!=e){y=mul(y,x);k++;if(k>5000)break;}return k;};
  P ab=mul(a,b),bc=mul(b,c),ac=mul(a,c);if(po(ab)!=3)continue;int m=po(bc),l=po(ac);if(m<(lmin<5?3:5)||l<lmin||(mf&&m!=mf))continue;
  unordered_map<P,int,H_>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<char>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();if(N/(2*m)%2||N/(2*l)%2||N/(2*m)>maxv)continue;
  auto wo=[&](const char*w){int g=0,k=0;do{for(const char*q=w;*q;q++)g=nb[g][*q-'a'];k++;}while(g);return k;};
  vector<int>sg{N,m,l};for(auto w:{"abac","acbc","abacac","abcbcb","abacacac","acacbc","abacbc","abacabacac","abcbcbcb","abcbacbcbc"})sg.push_back(wo(w));if(!second&&!seen.insert(sg).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(pt[0]==pt[nb[0][0]])continue;
  vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);int d=nbh.size();int ov=d==2*m?1:d==m?2:3;int K=0;{int r=0;for(int i=0;i<m;i++){int y=nb[0][0],q=0;/* a r^i a */ y=nb[0][0];for(int j=0;j<i;j++)y=nb[nb[y][1]][2];y=nb[y][0];if(pt[y]==pt[0])K++;}}if(of==4&&K>1&&!second)continue;if(of&&of<4&&ov!=of&&!second)continue;if(both&&!second){runsec=true;sa=a;sb=b;sc=c;}
  st["groups"]++;{int g=0;for(char ch:string("acabaca"))g=nb[g][ch-'a'];cbc=pt[g]==pt[0];}mh[m]++;lh[l]++;Nm=max(Nm,N);vm=max(vm,v);
  vector<int>dist(N,999);{deque<int>Q{0};dist[0]=0;while(Q.size()){int y=Q.front();Q.pop_front();for(int s=1;s<3;s++){int x=nb[nb[y][s]][0];if(dist[x]>998){dist[x]=dist[y]+1;Q.push_back(x);}}}}
  int cnt=0,good=0;long nodes=0;const long NL=20000000;vector<int>w;vector<char>us(v);string out;set<string>done;
  auto test=[&](string&info){vector<int>lab(v,-1);vector<char>bl(H);int g=0,L=w.size();for(int s:w){int x=nb[g][0];bl[hx[g]]=1;lab[pt[x]]=(L%2&&s==2)?1:0;int y=nb[x][s];bl[hx[x]]=bl[hx[y]]=1;g=y;}
    vector<char>S(v);for(int i=0;i<v;i++)S[i]=lab[i]>=0;
    int k=L%2?2:1;for(int i=0;i<v;i++)if(lab[i]<0)lab[i]=k++;int D=k-1;int def=0;
    for(int rep=0;rep<2;rep++){vector<vector<U>>A(D,vector<U>(D));
    for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;U t=1+R()%(M-1);
      vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}
    def=D-rk(A);if(!def)return 0;info+=" def"+to_string(def);}
    // deficit forced by blocks (2-connected pieces) of the merged triple system: D - sum 2*floor((n_i-1)/2)
    {vector<set<int>>ad(k);for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;ad[p].insert(q);ad[q].insert(p);ad[p].insert(r);ad[r].insert(p);ad[q].insert(r);ad[r].insert(q);}
     vector<int>dn(k,0),lo(k,0),stv;int tm=0,cap2=0;map<pair<int,int>,int>bs;function<void(int,int)>go=[&](int x,int p){dn[x]=lo[x]=++tm;stv.push_back(x);for(int y:ad[x])if(y!=p){if(dn[y])lo[x]=min(lo[x],dn[y]);else{go(y,x);lo[x]=min(lo[x],lo[y]);if(lo[y]>=dn[x]){int c=1,z;do{z=stv.back();stv.pop_back();c++;}while(z!=y);bs[{c,0}]++;cap2+=2*((c-1)/2);}}}};int nc=0;for(int i=0;i<k;i++)if(!dn[i]){stv.clear();go(i,-1);nc++;}
     info+=" blocks{";for(auto&x:bs)info+=to_string(x.first.first)+"^"+to_string(x.second)+" ";info+="}";info+=(D-cap2==def)?" BLOCKS-EXPLAIN":" forced"+to_string(D-cap2);st[string(K==1?"K1 ":"K>1 ")+(D-cap2==def?"bad: deficit = that forced by blocks":"bad: deficit > blocks")]++;}
    // components outside S
    vector<int>uf(v);iota(uf.begin(),uf.end(),0);function<int(int)>f=[&](int x){return uf[x]==x?x:uf[x]=f(uf[x]);};
    for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;int z=-1;for(int x:tr[h])if(!S[x]){if(z<0)z=x;else uf[f(x)]=f(z);}}
    map<int,int>cs;for(int i=0;i<v;i++)if(!S[i])cs[f(i)]++;map<int,int>sz;int od=0;for(auto&x:cs)sz[x.second]++,od+=x.second%2;info+=" out"+to_string(v-L)+" comps{";for(auto&x:sz)info+=to_string(x.first)+"^"+to_string(x.second)+" ";info+="} odd"+to_string(od);int ex=max(0,od-(L%2));st[def==ex?"bad: deficit == odd comps (minus 1 if L odd)":"bad: deficit > odd comps"]++;if(def!=ex)info+=" UNEXPLAINED";
    return def;};
  function<void(int,int,int)>dfs=[&](int g,int left,int mk){if(cnt>=maxc||++nodes>NL)return;int x=nb[g][0];if(us[pt[x]])return;us[pt[x]]=1;for(int s=1;s<3;s++){int y=nb[x][s];w.push_back(s);if(left==1){if(y==0&&(mk|s)==3){string z;for(int i:w)z+="abc"[i];string t=z,bs=z;for(int q=0;q<2;q++){for(size_t i=0;i<z.size();i++){rotate(t.begin(),t.begin()+1,t.end());bs=min(bs,t);}reverse(t.begin(),t.end());}
      if(done.insert(bs).second){cnt++;string inf;int def=test(inf);if(!def)good++;else out+="   BAD "+z+inf+"\n";}}}else if(dist[y]<=left-1)dfs(y,left-1,mk|s);w.pop_back();}us[pt[x]]=0;};
  int L=3;for(;L<=v&&nodes<NL&&!cnt;L++)dfs(0,L,0);L--;int gx=good,cx=cnt;if(getenv("EXTRA")&&cnt&&!good&&K==1){int e=atoi(getenv("EXTRA")),L2=L+1;for(;L2<=L+e&&!good&&nodes<NL&&L2<=v;L2++)dfs(0,L2,0);out+="   longer: tested "+to_string(cnt-cx)+" up to L="+to_string(L2-1)+", good "+to_string(good)+"\n";good=gx;cnt=cx;}if(cbc&&cnt)st["acabaca in D and loop, L="+to_string(L)]++;
  bool none=!cnt;string key=none?(nodes>=NL?"no loop (step limit)":"NO LOOP AT ALL (exhaustive)"):good==cnt?"all good":good?"some bad":"all bad";st[key]++;if(cbc)st["acabaca in D: "+key]++;if(none){st["none, with acabaca in D"]+=cbc;st["none, max 100v/d so far"]=max(st["none, max 100v/d so far"],100L*v/d);}st["loop classes"]+=cnt;st["good classes"]+=good;st[cnt&&L%2?"L odd":"L even"]+=cnt>0;
  if(none||good<cnt||vb){if(both)printf(second?"SEC ":"PRI ");printf("N=%d m=%d l=%d K=%d v=%d d=%d L=%d classes %d good %d %s sig",N,m,l,K,v,d,L,cnt,good,key.c_str());for(int x:sg)printf(" %d",x);puts("");if(none||good<cnt){for(P*g:g3){printf("  [");for(auto x:*g)printf("%d,",x);puts("]");}fputs(out.substr(0,900).c_str(),stdout);}fflush(stdout);}
 }
 for(auto&x:st)printf("## %s: %ld\n",x.first.c_str(),x.second);printf("## maxN %d maxv %d; m:",Nm,vm);for(auto&x:mh)printf(" %d^%d",x.first,x.second);printf(" ; l:");for(auto&x:lh)printf(" %d^%d",x.first,x.second);puts("");}
