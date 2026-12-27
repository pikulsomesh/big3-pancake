// loops.cpp: ./loops l m rows half < in (name|relators). Closed walks a x1 a x2 ... a xr = 1, xi in {b,c}, with different points, found in a partial coset table (so they are true consequences).
#include "tc.h"
int main(int n,char**v){int l=atoi(v[1]),m=atoi(v[2]);size_t L=atol(v[3]);int H=atoi(v[4]);string ln;while(getline(cin,ln)){size_t b=ln.find('|');auto X=base(l,m);stringstream q(ln.substr(b+1));string t;while(getline(q,t,';'))if(t.size()){W w;for(char c:t)w.push_back(c-'a');X.push_back(w);}
  TC U;long N=U.run(X,{},L);auto st=[&](int x,int g){int y=U.t[x][g];return y<0?-1:U.fd(y);};
  auto pid=[&](int x){int y=x,b=x;for(int k=0;k<2*m;k++){y=st(y,k%2?2:1);if(y<0)return -1;b=min(b,y);}return b;};
  int z=U.fd(0);struct R{int x;unsigned w;int j;};vector<R> A={{z,0,0}},B={{z,0,0}};size_t a0=0,b0=0;unordered_multimap<int,pair<unsigned,int>> MB;
  for(int j=1;j<=H;j++){size_t e=A.size();for(size_t i=a0;i<e;i++){int y=st(A[i].x,0);if(y<0)continue;for(int g:{1,2}){int u=st(y,g);if(u>=0)A.push_back({u,A[i].w|(unsigned)(g-1)<<(j-1),j});}}a0=e;
    e=B.size();for(size_t i=b0;i<e;i++)for(int g:{1,2}){int y=st(B[i].x,g);if(y<0)continue;y=st(y,0);if(y>=0)B.push_back({y,B[i].w|(unsigned)(g-1)<<(j-1),j});}b0=e;}
  for(auto&r:B)MB.insert({r.x,{r.w,r.j}});
  map<pair<int,string>,int> out;for(auto&r:A){if(!r.j)continue;auto rg=MB.equal_range(r.x);for(auto it=rg.first;it!=rg.second;++it){int j=it->second.second;if(!(j==r.j||j==r.j-1)||r.j+j<4)continue;
      // word: x1..xi then inverse of y1 a ... yj a  = a yj a ... y1 ; letters: x1..xi, yj..y1
      string s;for(int i=0;i<r.j;i++)s+=r.w>>i&1?'c':'b';for(int i=j-1;i>=0;i--)s+=it->second.first>>i&1?'c':'b';int R_=s.size();
      string best=s;for(int d=0;d<2;d++){string u=s;if(d)reverse(u.begin(),u.end());for(int i=0;i<R_;i++){rotate(u.begin(),u.begin()+1,u.end());best=min(best,u);}}if(out.count({R_,best}))continue;
      set<int> P;int x=z;bool ok=true;vector<int> pts;for(char ch:s){x=st(x,0);int p=x<0?-1:pid(x);if(p<0||!P.insert(p).second){ok=false;break;}pts.push_back(x);x=st(x,ch-'a');}
      if(!ok){out[{R_,best}]=-1;continue;}
      // triples with exactly two points in the set
      int two=0;set<pair<int,int>> seen;auto in=[&](int y){if(y<0)return 0;int p=pid(y);return p>=0&&P.count(p)?1:0;};for(int y:pts){int g=y;for(int k=0;k<2*m;k++){int e1=st(g,0),e2=st(st(g,1),0);if(e1>=0&&e2>=0){int c=in(e1)+in(e2);if(c==1)two++;}g=st(g,k%2?2:1);}}
      out[{R_,best}]=two/4;}}
  printf("%s size %ld:",ln.substr(0,b).c_str(),N);int c=0;for(auto&o:out)if(o.second>=0&&c++<14)printf(" %d%s(%d)",o.first.first,o.first.second.c_str(),o.second);puts("");fflush(stdout);}}
