// own test program. stdin: n, then n lines "xa xb xc" (right multiplication by a, b, c; element 0 = 1). args: loop word, order-7 = m, seed
// optional second table (big group G covering it): file argv[4]; then the lifted word is walked in it.
#include <bits/stdc++.h>
using namespace std;typedef vector<int> V;typedef array<int,3> A3;
struct UF{V p;UF(int n):p(n){iota(p.begin(),p.end(),0);}int f(int x){while(p[x]!=x)x=p[x]=p[p[x]];return x;}};
vector<A3> rd(istream&s){int n;s>>n;vector<A3> t(n);for(auto&x:t)s>>x[0]>>x[1]>>x[2];return t;}
V cos(const vector<A3>&t,int g,int h,int&c){V q(t.size(),-1);c=0;for(size_t i=0;i<t.size();i++)if(q[i]<0){V st{(int)i};q[i]=c;while(st.size()){int x=st.back();st.pop_back();for(int k:{g,h})if(q[t[x][k]]<0){q[t[x][k]]=c;st.push_back(t[x][k]);}}c++;}return q;}
int main(int ac,char**av){auto t=rd(cin);string w=av[1];int n=t.size();mt19937 rg(atoi(av[2]));int v,T,L;V pt=cos(t,1,2,v),tr=cos(t,0,1,T),lg=cos(t,0,2,L);
 // loop
 vector<char> Z(v,0),inW(n,0);int x=0,nz=0;V path{0};for(char c:w){x=t[x][c-'a'];path.push_back(x);}if(x){puts("loop not closed");return 1;}
 set<array<int,2>> tog;for(size_t i=0;i<w.size();i++)tog.insert({path[i],w[i]-'a'}),tog.insert({path[i+1],w[i]-'a'});
 int steps=0;bool dist=true;for(size_t i=0;i<w.size();i++)if(w[i]=='a'){steps++;int p=pt[path[i+1]];if(Z[p])dist=false;else nz++;Z[p]=1;}
 vector<V> E(T);for(int g=0;g<n;g++){auto&e=E[tr[g]];if(find(e.begin(),e.end(),pt[g])==e.end())e.push_back(pt[g]);}
 int c0=0,c1=0,c2=0,c3=0,dg=0;UF u(v);map<int,int> T2;for(auto&e:E){if(e.size()!=3)dg++;V k;for(int p:e)if(!Z[p])k.push_back(p);int z=e.size()-k.size();(z==0?c0:z==1?c1:z==2?c2:c3)++;if(z==2)T2[k[0]]++;for(size_t i=1;i<k.size();i++)u.p[u.f(k[i])]=u.f(k[0]);}
 map<int,int> sz;for(int p=0;p<v;p++)if(!Z[p])sz[u.f(p)]++;map<int,int> t2c;for(auto&q:T2)t2c[u.f(q.first)]+=q.second;
 printf("order %d v %d loop points %d of %d distinct %d degenerate %d | triples with 0,1,2,3 points in Z: %d %d %d %d | components of U:",n,v,nz,steps,dist,dg,c0,c1,c2,c3);map<pair<int,int>,int> h;for(auto&q:sz)h[{q.second,t2c[q.first]}]++;for(auto&q:h)printf(" %d x (size %d, T2 %d)",q.second,q.first.first,q.first.second);puts("");
 // parity statement (b): a + c + beta even for each component (only if no triple has two points in Z)
 if(c2==0){map<int,int> a,c,b;for(auto&e:E){V k;int z=0;for(int p:e)if(Z[p])z++;else k.push_back(p);if(z==1)a[u.f(k[0])]++;}
  // directed crossing edges g -> ga with pt[g] in Z, pt[ga] in U. partner through the triangle, partner through the l-gon
  V arc(n,-1),pie(n,-1);auto cr=[&](int g){return Z[pt[g]]&&!Z[pt[t[g][0]]];};
  for(int g=0;g<n;g++)if(cr(g)){int y=t[g][1];arc[g]=y;/* other a-edge of the triangle at the same point: g b */ int s=t[g][0],cnt=0;while(true){cnt++;s=t[s][2];int s2=t[s][0];if(Z[pt[s2]]){pie[g]=s2;break;}s=s2;}c[u.f(pt[t[g][0]])]+=cnt;}
  // each piece counted twice (once from each end)
  vector<char> dn(n,0);bool ok=true;for(int g=0;g<n;g++)if(cr(g)&&!dn[g]){int y=g;b[u.f(pt[t[g][0]])]++;do{dn[y]=1;int z=arc[y];if(!cr(z))ok=false;dn[z]=1;y=pie[z];if(!cr(y))ok=false;}while(y!=g&&ok);}
  int bad=0;for(auto&q:sz){int r=q.first;if(c[r]%2){bad++;continue;}if((a[r]+c[r]/2+b[r])%2)bad++;}printf("parity (b): pieces consistent %d, components violating it %d\n",ok,bad);}
 int lim0=ac>3?atoi(av[3]):60;bool odd=false;for(auto&q:sz)odd|=q.second%2;if(odd){puts("odd component");}
 if(!dist)return 0;
 // forest: triples with <=1 point in Z, spanning U+*, random local search
 vector<V> F;V fid;for(int i=0;i<T;i++){V k;bool z=false;for(int p:E[i])if(Z[p])z=true;else k.push_back(p);if(E[i].size()!=3)continue;if(z)k.push_back(v);if(k.size()==3){F.push_back(k);fid.push_back(i);}}
 int need=(v-nz)/2,m=F.size();vector<char> in(m,0);vector<V> inc(v+1);auto add=[&](int f){in[f]=1;for(int p:F[f])inc[p].push_back(f);};auto rem=[&](int f){in[f]=0;for(int p:F[f]){auto&q=inc[p];q.erase(find(q.begin(),q.end(),f));}};
 // path between two points in the forest (bfs over triples); returns triples
 V mk(v+1,0),pr(v+1);int stamp=0;auto conn=[&](int a,int b,V&out){stamp++;out.clear();V q{a};mk[a]=stamp;pr[a]=-1;V via;for(size_t i=0;i<q.size();i++){int y=q[i];if(y==b){while(y!=a){int f=pr[y]/(v+1),z=pr[y]%(v+1);out.push_back(f);y=z;}return true;}for(int f:inc[y])for(int p:F[f])if(mk[p]!=stamp){mk[p]=stamp;pr[p]=f*(v+1)+y;q.push_back(p);}}return false;};
 if(lim0==0)return 0;if((long long)m*(v+1)>2000000000LL){puts("too large for the simple search");return 0;}
 int cnt=0;{V o(m);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),rg);UF q(v+1);for(int f:o){int a=q.f(F[f][0]),b=q.f(F[f][1]),c=q.f(F[f][2]);if(a!=b&&b!=c&&a!=c){add(f);cnt++;q.p[a]=c;q.p[b]=c;}}}
 long it=0;auto t0=time(0);V small;auto relab=[&](){V lb(v+1,-1);map<int,int> z;int c=0;for(int p=0;p<=v;p++)if(lb[p]<0&&!(p<v&&Z[p])){V q{p};lb[p]=c;for(size_t i=0;i<q.size();i++)for(int f:inc[q[i]])for(int y:F[f])if(lb[y]<0){lb[y]=c;q.push_back(y);}z[c++]=q.size();}int g=0;for(auto&y:z)if(y.second>z[g])g=y.first;small.clear();for(int p=0;p<=v;p++)if(lb[p]>=0&&lb[p]!=g)small.push_back(p);};vector<V> at(v+1);for(int f=0;f<m;f++)for(int p:F[f])at[p].push_back(f);relab();int lim=ac>3?atoi(av[3]):60;V p1,p2,p3;while(cnt<need&&time(0)-t0<lim){if(++it%50==0)relab();int f;if(small.empty())relab();{int p=small[rg()%small.size()];f=at[p][rg()%at[p].size()];}if(in[f])continue;bool a=conn(F[f][0],F[f][1],p1),b=conn(F[f][1],F[f][2],p2),c=conn(F[f][0],F[f][2],p3);
   if(!a&&!b&&!c){add(f);cnt++;continue;}
   // one removal must break all present connections: candidate triples on all paths
   V cand;if(a+b+c==1){V&P=a?p1:b?p2:p3;cand=P;}else{map<int,int> q;for(int y:p1)q[y]++;for(int y:p2)q[y]++;for(int y:p3)q[y]++;for(auto&y:q)if(y.second>=2)cand.push_back(y.first);}
   if(cand.empty())continue;int g=cand[rg()%cand.size()];rem(g);if(!conn(F[f][0],F[f][1],p1)&&!conn(F[f][1],F[f][2],p2)&&!conn(F[f][0],F[f][2],p3))add(f);else add(g);}
 printf("forest %d of %d (%ld steps)\n",cnt,need,it);if(cnt<need)return 0;
 // 2-factor
 vector<array<char,3>> on(n,{0,1,1});for(auto&q:tog)on[q[0]][q[1]]^=1;for(int i=0;i<m;i++)if(in[i])for(int g=0;g<n;g++){break;}
 vector<char> sw(T,0);for(int i=0;i<m;i++)if(in[i])sw[fid[i]]=1;for(int g=0;g<n;g++)if(sw[tr[g]]){on[g][0]^=1;on[g][1]^=1;}
 for(int g=0;g<n;g++)if(on[g][0]+on[g][1]+on[g][2]!=2){puts("not a 2-factor");return 1;}
 string c;int g=0,last=-1;do{int e=-1;for(int k=0;k<3;k++)if(on[g][k]&&k!=last){e=k;break;}c+=char('a'+e);g=t[g][e];last=e;}while(g||0);
 // walk independently
 vector<char> seen(n,0);int y=0;long k=0;for(char q:c){y=t[y][q-'a'];if(!seen[y]){seen[y]=1;k++;}}printf("closed walk of length %zu, visits %ld of %d, Hamilton cycle: %s\n",c.size(),k,n,(int)c.size()==n&&k==n&&y==0?"YES":"no");
 if(ac>4){ifstream s(av[4]);auto G=rd(s);int N=G.size();vector<char> sn(N,0);y=0;k=0;long len=0;do{for(char q:c){y=G[y][q-'a'];len++;if(!sn[y]){sn[y]=1;k++;}}}while(y&&len<=N);printf("  lifted to order %d: closes after %ld steps, visits %ld: Hamilton cycle of G: %s\n",N,len,k,len==N&&k==N&&y==0?"YES":"no");}
 if(ac>5){ofstream o(av[5]);o<<c<<"\n";}
}
