// own check: points = orbit of the fundamental weight fixed by D=<b,c>; exact ring arithmetic for the tiling, mod p for G
#include <bits/stdc++.h>
using namespace std; typedef long long ll; typedef __int128 I;
// ring element x0+x1*s+x2*f+x3*s*f ; s^2=S (2 cos pi/l has square S for l=4,6; s unused for l=5), f^2=f+1
ll S;typedef array<ll,4> E;
E add(E a,E b){for(int i=0;i<4;i++)if(__builtin_add_overflow(a[i],b[i],&a[i]))abort();return a;}
E neg(E a){for(auto&x:a)x=-x;return a;}
ll chk(I x){if(x>(I)LLONG_MAX||x<(I)LLONG_MIN)abort();return x;}
E ms(E a){return {chk((I)S*a[1]),a[0],chk((I)S*a[3]),a[2]};}
E mf(E a){return {a[2],a[3],chk((I)a[0]+a[2]),chk((I)a[1]+a[3])};}
template<class T>struct H{size_t operator()(const T&v)const{unsigned long long h=1469598103934665603ull;const ll*p=(const ll*)&v;for(size_t i=0;i<sizeof(T)/8;i++){h=(h^(unsigned long long)p[i])*0x9E3779B97F4A7C15ull;h^=h>>29;}return h;}};
template<class R,class Ad,class Ne,class Ml,class Mm> vector<size_t> balls(R one,R zero,int Rr,Ad ad,Ne ne,Ml ml,Mm mm,const vector<size_t>*T){
  typedef array<R,3> V;unordered_set<V,H<V>> seen;V w{one,zero,zero};seen.insert(w);vector<V>cur{w};vector<size_t>out{1};
  auto s=[&](V v,int i){R x=v[i];if(i==0){v[1]=ad(v[1],x);v[2]=ad(v[2],ml(x));}else if(i==1){v[0]=ad(v[0],x);v[2]=ad(v[2],mm(x));}else{v[0]=ad(v[0],ml(x));v[1]=ad(v[1],mm(x));}v[i]=ne(x);return v;};
  for(int r=1;r<=Rr;r++){vector<V>nx;for(auto&v:cur){V u=s(v,0);if(seen.insert(u).second)nx.push_back(u);}
    for(size_t i=0;i<nx.size();i++)for(int g=1;g<3;g++){V u=s(nx[i],g);if(seen.insert(u).second)nx.push_back(u);}
    cur.swap(nx);out.push_back(seen.size());if(T&&out[r]!=(*T)[r])return out;}
  return out;}
int main(int c,char**v){int l=atoi(v[1]),R=atoi(v[2]);S=l==4?2:3;
  auto T=balls<E>({1,0,0,0},{0,0,0,0},R,add,neg,[&](E x){return l==5?mf(x):ms(x);},mf,nullptr);
  printf("l=%d m=5 exact:",l);for(auto x:T)printf(" %zu",x);puts("");
  for(int i=3;i<c;i++){ll p=atoll(v[i]);vector<ll>ss,ff;for(ll x=0;x<p;x++){if(x*x%p==S)ss.push_back(x);if((x*x-x-1)%p==0)ff.push_back(x);}
   if(l==5)ss={0};for(ll s:ss)for(ll f:ff)for(ll f2:ff){if(l!=5&&f2!=f)continue;ll q=l==5?f2:s;
    auto B=balls<ll>(1,0,R,[&](ll a,ll b){return(a+b)%p;},[&](ll a){return a?p-a:0;},[&](ll a){return a*q%p;},[&](ll a){return a*f%p;},&T);
    printf(" p=%lld 2cos(l)=%lld 2cos(m)=%lld: %s (r reached %zu, last count %zu)\n",p,q,f,B==T?"EQUAL":"differs",B.size()-1,B.back());}}
}
