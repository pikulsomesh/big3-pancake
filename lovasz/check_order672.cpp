// The exceptional group of LOOP.md: |G| = 672, |ac| = |bc| = |abac| = 8. Finds a Hamilton cycle by
// path rotations and walks it through all of G. Generators are found by random search in S_d (d = 10 is enough).
#include <bits/stdc++.h>
using namespace std; typedef vector<char> P; int d=10; mt19937_64 R(5);
P mul(const P&x,const P&y){P r(d);for(int i=0;i<d;i++)r[i]=y[x[i]];return r;}
int ord(const P&p){P id(d);iota(id.begin(),id.end(),0);P x=p;int k=1;while(x!=id)x=mul(x,p),k++;return k;}
int main(int ac,char**av){double tl=ac>1?atof(av[1]):50;auto t0=clock();P id(d);iota(id.begin(),id.end(),0);set<array<int,3>> done;
 while((clock()-t0)/1e6<tl){auto inv=[&](){P p=id;vector<int> o(d);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);int k=1+R()%(d/2);for(int i=0;i<k;i++)p[o[2*i]]=o[2*i+1],p[o[2*i+1]]=o[2*i];return p;};
  P a=inv(),b=inv();if(ord(mul(a,b))!=3)continue;P c=inv();if(ord(mul(b,c))!=8||ord(mul(a,c))!=8||ord(mul(mul(a,b),mul(a,c)))!=8)continue;
  map<P,int> ix;vector<P> el{id};ix[id]=0;vector<array<int,3>> nb;bool ok=true;const P*gs[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3> q;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(r,el.size());if(it.second){el.push_back(r);if(el.size()>672)ok=false;}q[s]=it.first->second;}nb.push_back(q);}
  if(!ok||el.size()!=672)continue;int N=672;
  vector<int> col(N,-1),q{0};col[0]=0;bool bip=true;for(size_t i=0;i<q.size();i++)for(int y:nb[q[i]]){if(col[y]<0)col[y]=1-col[q[i]],q.push_back(y);else if(col[y]==col[q[i]])bip=false;}if(!bip)continue;
  // invariants to tell generating triples apart
  int o1=ord(mul(mul(a,c),mul(b,c))),o2=ord(mul(mul(mul(a,b),c),mul(mul(a,b),c))),o3=ord(mul(mul(a,mul(c,b)),c));if(done.count({o1,o2,o3}))continue;
  // Posa rotations, with random restarts of the end
  vector<int> path{0},pos(N,-1);pos[0]=0;bool found=false;
  for(long it=0;it<60000000&&!found&&(clock()-t0)/1e6<tl;it++){int e=path.back();vector<int> fr;for(int y:nb[e])if(pos[y]<0)fr.push_back(y);
    if(!fr.empty()){int y=fr[R()%fr.size()];pos[y]=path.size();path.push_back(y);continue;}
    if((int)path.size()==N){for(int y:nb[e])if(y==path[0])found=true;if(found)break;}
    if(R()%64==0){reverse(path.begin(),path.end());for(int i=0;i<(int)path.size();i++)pos[path[i]]=i;continue;}
    int y=nb[e][R()%3];int j=pos[y]+1;if(j>=(int)path.size()-1)continue;reverse(path.begin()+j,path.end());for(int i=j;i<(int)path.size();i++)pos[path[i]]=i;}
  if(!found){printf("not found for (%d,%d,%d)\n",o1,o2,o3);continue;}
  set<int> S(path.begin(),path.end());bool good=(int)S.size()==N;string w;for(int i=0;i<N;i++){int y=path[(i+1)%N],g=-1;for(int s=0;s<3;s++)if(nb[path[i]][s]==y)g=s;if(g<0)good=false;w+="abc?"[g<0?3:g];}
  P x=id;set<P> seen;for(char ch:w){seen.insert(x);x=mul(x,ch=='a'?a:ch=='b'?b:c);}good=good&&x==id&&(int)seen.size()==N;
  printf("invariants %d %d %d: %s, %zu different elements\n",o1,o2,o3,good?"HAMILTON CYCLE WALKED":"BAD",seen.size());
  auto pr=[&](const char*n,const P&p){printf(" %s =",n);for(char z:p)printf(" %d",z);puts("");};pr("a",a);pr("b",b);pr("c",c);printf(" word %s\n",w.c_str());done.insert({o1,o2,o3});fflush(stdout);}
}
