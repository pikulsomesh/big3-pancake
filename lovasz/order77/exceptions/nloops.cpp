// nloops.cpp: ./nloops l m rows H < in (name|relators). Words w = a x1 ... a xr (r <= H, xi in {b,c}) with g w g = w or w^-1 for g = a, b, c, from a partial coset table.
#include "tc.h"
int main(int n,char**v){int l=atoi(v[1]),m=atoi(v[2]);size_t L=atol(v[3]);int H=atoi(v[4]);string ln;while(getline(cin,ln)){size_t b=ln.find('|');auto X=base(l,m);stringstream q(ln.substr(b+1));string t;while(getline(q,t,';'))if(t.size()){W w;for(char c:t)w.push_back(c-'a');X.push_back(w);}
  TC U;U.run(X,{},L);int z=U.fd(0);auto go=[&](int x,const W&w){for(int g:w){if(x<0)return -1;x=U.t[x][g];if(x>=0)x=U.fd(x);}return x;};
  printf("%s:",ln.substr(0,b).c_str());int c=0;set<string> seen;for(int r=1;r<=H;r++)for(unsigned k=0;k<1u<<r;k++){W w;string s;for(int i=0;i<r;i++){w.push_back(0);w.push_back(k>>i&1?2:1);s+=k>>i&1?'c':'b';}
    bool sk=false;for(int i=1;i<r&&!sk;i++)if(s.substr(i)+s.substr(0,i)<s)sk=true;if(sk)continue;int e=go(z,w),f=go(z,inv(w));if(e<0||f<0||e==z)continue;bool ok=true;string sg;for(int g=0;g<3&&ok;g++){int x=go(z,cat(cat({g},w),{g}));if(x>=0&&x==e)sg+='+';else if(x>=0&&x==f)sg+='-';else ok=false;}
    if(ok&&c++<12)printf(" %d%s[%s]",r,s.c_str(),sg.c_str());}
  puts("");fflush(stdout);}}
