// For G=<a,b,c>, |ab|=3: build hyperforest of size floor((v-1)/2) by local search, switch hexagons, walk the resulting cycles/path. Also checks symmetry facts and small cuts.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<unsigned char,16> P;
int d; P mul(const P&x,const P&y){P r{};for(int i=0;i<d;i++)r[i]=y[x[i]];return r;}
u key(const P&p){u k=0;for(int i=0;i<d;i++)k=k*16+p[i];return k;}
int main(int ac,char**av){d=atoi(av[1]);size_t cap=atoi(av[2]);int per=atoi(av[3]);mt19937_64 R(7);
 vector<P> inv;P id{};for(int i=0;i<d;i++)id[i]=i;
 function<void(int,P)> g=[&](int i,P p){while(i<d&&p[i]!=i)i++;if(i>=d){inv.push_back(p);return;}g(i+1,p);for(int j=i+1;j<d;j++)if(p[j]==j){P q=p;q[i]=j;q[j]=i;g(i+1,q);}};g(0,id);
 map<array<int,4>,int> seen;long tot=0,cyc=0,path=0,fail=0;map<int,int> degs;
 for(int n6=0;n6*6<=d;n6++)for(int n3=0;6*n6+3*n3<=d;n3++)for(int n2=0;6*n6+3*n3+2*n2<=d;n2++){if(n6+n3==0)continue;P a=id,b=id;int o=0;
  auto sw=[&](P&p,int i,int j){p[(o+i)&15]=o+j;p[(o+j)&15]=o+i;};
  for(int t=0;t<n6;t++,o+=6){sw(a,0,1);sw(b,1,2);sw(a,2,3);sw(b,3,4);sw(a,4,5);sw(b,5,0);}
  for(int t=0;t<n3;t++,o+=3){sw(a,0,1);sw(b,1,2);} for(int t=0;t<n2;t++,o+=2){sw(a,0,1);sw(b,0,1);}
  for(auto&c:inv){if(c==id||c==a||c==b)continue;
   unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;bool ok=true;
   for(size_t i=0;i<el.size()&&ok;i++){array<int,3> q;const P*gs[3]={&a,&b,&c};for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto k=key(r);auto it=ix.find(k);if(it==ix.end()){if(el.size()>=cap){ok=false;break;}it=ix.emplace(k,el.size()).first;el.push_back(r);}q[s]=it->second;}nb.push_back(q);}
   if(!ok)continue;int N=el.size();const int A=0,B=1,C=2;
   vector<int> D(N,-1);int v=0;for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;x=nb[x][B];D[x]=v;x=nb[x][C];}while(x!=i);v++;}
   if(v<2)continue;int m=N/v/2;
   vector<array<int,3>> E;vector<int> hx(N,-1);
   for(int i=0;i<N;i++)if(hx[i]<0){int x=i;array<int,3>t;for(int k=0;k<3;k++){hx[x]=E.size();t[k]=D[x];x=nb[x][B];hx[x]=E.size();x=nb[x][A];}if(x!=i||t[0]==t[1]||t[1]==t[2]||t[0]==t[2]){printf("BAD hexagon\n");return 1;}E.push_back(t);}
   map<pair<int,int>,int> mu;vector<set<int>> G(v);for(auto&t:E)for(int k=0;k<3;k++){int p=t[k],q=t[(k+1)%3];mu[{min(p,q),max(p,q)}]++;G[p].insert(q);G[q].insert(p);}
   int dg=G[0].size(),m0=mu.begin()->second;for(auto&x:G)if((int)x.size()!=dg){printf("BAD deg\n");return 1;}for(auto&x:mu)if(x.second!=m0){printf("BAD mu\n");return 1;}if(dg*m0!=2*m){printf("BAD d*mu\n");return 1;}
   if(seen[{N,m,dg,0}]++>=per)continue;
   // cut check on grown connected sets for d>=6
   if(dg>=6)for(int rep=0;rep<5;rep++){vector<char> in(v);vector<int> X{(int)(R()%v)};in[X[0]]=1;int cut=dg;while((int)X.size()<v-3){int best=-1,bs=-1;for(int tr=0;tr<40;tr++){int x=X[R()%X.size()];auto it=G[x].begin();advance(it,R()%dg);int y=*it;if(in[y])continue;int s=0;for(int z:G[y])s+=in[z];if(s>bs)bs=s,best=y;}if(best<0)break;in[best]=1;X.push_back(best);cut+=dg-2*bs;if(X.size()>=3&&cut<2*dg){printf("CUT VIOLATION v=%d d=%d |X|=%zu cut=%d\n",v,dg,X.size(),cut);return 1;}}}
   // forest local search
   int want=(v-1)/2;vector<char> on(E.size());int cnt=0;vector<int> par(v);function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
   vector<int> cur;auto build=[&](vector<int> ord,int skip){iota(par.begin(),par.end(),0);vector<int> r;for(int e:ord){if(e==skip)continue;int p=f(E[e][0]),q=f(E[e][1]),s=f(E[e][2]);if(p!=q&&q!=s&&p!=s){par[p]=q;par[q]=s;r.push_back(e);}}return r;};
   vector<int> all(E.size());iota(all.begin(),all.end(),0);
   long it=0,lim=20000;while((int)cur.size()<want&&it++<lim){vector<int> ord;int e=R()%E.size();ord.push_back(e);shuffle(cur.begin(),cur.end(),R);for(int x:cur)if(x!=e)ord.push_back(x);
     auto r=build(ord,-1);if(r.size()+ (it%7?0:1)<cur.size())continue; for(int k=0;k<(int)E.size();k++){int h=(k+e)%E.size();int p=f(E[h][0]),q=f(E[h][1]),s=f(E[h][2]);if(p!=q&&q!=s&&p!=s){par[p]=q;par[q]=s;r.push_back(h);}}cur=r;}
   tot++;degs[dg]++;if((int)cur.size()<want){fail++;printf("not found v=%d m=%d d=%d got %zu want %d\n",v,m,dg,cur.size(),want);continue;}
   for(int e:cur)on[e]=1;
   // walk
   vector<int> id2(N,-1);int cy=0;for(int i=0;i<N;i++)if(id2[i]<0){int x=i;do{id2[x]=cy;x=nb[x][on[hx[x]]?A:B];id2[x]=cy;x=nb[x][C];}while(x!=i);cy++;}
   if(cy!=(v%2?1:2)){printf("BAD cycles %d\n",cy);return 1;}
   if(cy==1)cyc++;else{bool j=false;for(int i=0;i<N&&!j;i++)for(int s=0;s<2;s++)if(id2[i]!=id2[nb[i][s]])j=true;if(!j){printf("BAD join\n");return 1;}path++;}
  }}
 printf("deg %d: tested %ld  cycle %ld  path %ld  not found %ld | d:",d,tot,cyc,path,fail);for(auto&x:degs)printf(" %d:%d",x.first,x.second);puts("");}
