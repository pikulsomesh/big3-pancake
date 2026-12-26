// EXPLICIT_LENGTH.md: which groups have no extra relation with at most 14 letters a?
// G = image mod p of the triangle group (3, l, m) in its 3-dimensional reflection representation.
// The root of 2, 3 or 5 mod p that is used is printed as (2cos(pi/l), 2cos(pi/m)); other roots give other groups.
// Counts the points gD whose distance from D is at most r. If the count for r = 7 is that of the tiling, there is no such relation.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <unordered_set>
#include <algorithm>
using namespace std; typedef unsigned long long u; typedef __uint128_t U; typedef array<u,9> M;
u p;
u mu(u a,u b){return (U)a*b%p;} u ad(u a,u b){a+=b;return a>=p||a<b?a-p:a;} u ne(u a){return a?p-a:0;}
u pw(u a,u e){u r=1;for(;e;e>>=1,a=mu(a,a))if(e&1)r=mu(r,a);return r;}
bool prime(u n){if(n<4)return n>1;for(u q:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n%q==0)return n==q;}
  u s=p;p=n;u d=n-1;int k=0;while(d%2==0)d/=2,k++;bool ok=true;
  for(u q:{2,3,5,7,11,13,17,19,23,29,31,37}){u x=pw(q,d);if(x==1||x==n-1)continue;bool c=true;for(int i=1;i<k&&c;i++){x=mu(x,x);if(x==n-1)c=false;}if(c){ok=false;break;}}
  p=s;return ok;}
bool root(u a,u&r){ // Tonelli and Shanks
  a%=p;if(!a){r=0;return true;}if(pw(a,(p-1)/2)!=1)return false;
  u q=p-1;int s=0;while(q%2==0)q/=2,s++;u z=2;while(pw(z,(p-1)/2)==1)z++;
  u c=pw(z,q),x=pw(a,(q+1)/2),t=pw(a,q);int m=s;
  while(t!=1){int i=0;u y=t;while(y!=1)y=mu(y,y),i++;u b=c;for(int j=0;j<m-i-1;j++)b=mu(b,b);x=mu(x,b);c=mu(b,b);t=mu(t,c);m=i;}
  r=x;return true;}
bool two_cos(int n,u&v){u r;if(n==3){v=1;return true;}if(n==4)return root(2,v);if(n==6)return root(3,v);
  if(n==5){if(!root(5,r))return false;v=mu(ad(1,r),(p+1)/2);return true;}return false;}
M mul(const M&x,const M&y){M z;for(int i=0;i<3;i++)for(int j=0;j<3;j++){u s=0;for(int k=0;k<3;k++)s=ad(s,mu(x[3*i+k],y[3*k+j]));z[3*i+j]=s;}return z;}
// Counts points at distance <= r for r = 0..R; stops at the first r where the count differs from T (if T is given).
// Key of gD: the set of the vectors g d e, d in D, e the root of a. Two different points with one key would lower the count,
// so a count equal to that of the tiling proves that nothing collapses.
vector<size_t> balls(int l,int m,int R,const vector<size_t>*T){
  u cl,cm;if(!two_cos(l,cl)||!two_cos(m,cm))return {};
  u G[3][3]={{2,ne(1),ne(cl)},{ne(1),2,ne(cm)},{ne(cl),ne(cm),2}};M s[3];
  for(int i=0;i<3;i++){for(int j=0;j<9;j++)s[i][j]=j%4==0;for(int j=0;j<3;j++)s[i][3*i+j]=ad(s[i][3*i+j],ne(G[i][j]));}
  vector<M> D,N;M I{1,0,0,0,1,0,0,0,1},x=I;for(int i=0;i<m;i++){D.push_back(x);D.push_back(mul(x,s[2]));x=mul(x,mul(s[1],s[2]));}
  if(x!=I)return {};
  for(auto&d:D)N.push_back(mul(d,s[0]));
  auto key=[&](const M&g){u sum=0;for(auto&d:D){u v=0x9e3779b97f4a7c15ull;for(int i=0;i<3;i++){u e=0;for(int k=0;k<3;k++)e=ad(e,mu(g[3*i+k],d[3*k]));
      v=(v^e)*0xbf58476d1ce4e5b9ull;v^=v>>29;}sum+=v*0x94d049bb133111ebull^(v>>31);}return sum;};
  unordered_set<u> seen;seen.reserve(T?2*(*T)[R]:1<<20);seen.insert(key(I));vector<M> cur{I};vector<size_t> out{1};
  for(int r=1;r<=R;r++){vector<M> nx;for(auto&g:cur)for(auto&d:N){M h=mul(g,d);if(seen.insert(key(h)).second){if(r<R)nx.push_back(h);}}cur.swap(nx);
    out.push_back(seen.size());if(T&&out[r]!=(*T)[r])return out;}
  return out;}
int main(int c,char**v){int l=atoi(v[1]),m=atoi(v[2]),R=atoi(v[3]);u from=strtoull(v[4],0,10);int want=atoi(v[5]);
  vector<size_t> T;p=(1ull<<61)+1;while(T.empty()){if(prime(p))T=balls(l,m,R,0);p+=2;}
  printf("l=%d m=%d tiling:",l,m);for(auto x:T)printf(" %zu",x);puts("");fflush(stdout);
  int got=0;for(p=from|1;got<want;p+=2){if(!prime(p)||p<7)continue;auto t=balls(l,m,R,&T);
    if(t==T){u x,y;two_cos(l,x);two_cos(m,y);printf("  p=%llu, 2cos = (%llu, %llu): no extra relation with at most %d letters a\n",p,x,y,2*R);fflush(stdout);got++;}}
}
