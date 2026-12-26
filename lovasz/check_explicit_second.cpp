// own check for G mod p: a point gD is stored as the least matrix among g d, d in D (exact, no hashing of keys)
#include <bits/stdc++.h>
using namespace std;typedef long long ll;typedef array<int,9> M;ll p;
M mul(const M&x,const M&y){M z;for(int i=0;i<3;i++)for(int j=0;j<3;j++){ll s=0;for(int k=0;k<3;k++)s+=(ll)x[3*i+k]*y[3*k+j];z[3*i+j]=s%p;}return z;}
struct H{size_t operator()(const M&v)const{unsigned long long h=1469598103934665603ull;for(int x:v){h=(h^x)*0x9E3779B97F4A7C15ull;h^=h>>31;}return h;}};
int main(int c,char**v){int l=atoi(v[1]),R=atoi(v[2]);vector<size_t>T;int a=3;for(int i=0;i<=R;i++)T.push_back(atoll(v[a++]));
 for(;a<c;a++){p=atoll(v[a]);vector<ll>ss,ff;ll S=l==4?2:3;for(ll x=0;x<p;x++){if(x*x%p==S)ss.push_back(x);if((x*x-x-1+p)%p==0)ff.push_back(x);}if(l==5)ss=ff;
  bool any=false;for(ll q:ss)for(ll f:ff){int C[3][3]={{2,(int)p-1,(int)(p-q)},{(int)p-1,2,(int)(p-f)},{(int)(p-q),(int)(p-f),2}};M I{1,0,0,0,1,0,0,0,1},s[3];
   for(int i=0;i<3;i++){s[i]=I;for(int j=0;j<3;j++)s[i][3*i+j]=((s[i][3*i+j]-C[i][j])%p+p)%p;}
   auto od=[&](M x){M y=x;int k=1;while(y!=I){y=mul(y,x);k++;}return k;};if(od(mul(s[1],s[2]))!=5||od(mul(s[0],s[2]))!=l||od(mul(s[0],s[1]))!=3){printf(" p=%lld q=%lld f=%lld wrong orders\n",p,q,f);continue;}
   vector<M>D;M x=I;for(int i=0;i<5;i++){D.push_back(x);D.push_back(mul(x,s[2]));x=mul(x,mul(s[1],s[2]));}vector<M>N;for(auto&d:D)N.push_back(mul(d,s[0]));
   auto can=[&](const M&g){M b=g;for(int i=1;i<10;i++)b=min(b,mul(g,D[i]));return b;};
   unordered_set<M,H>seen;seen.reserve(2*T[R]);seen.insert(can(I));vector<M>cur{I};int r=1;bool ok=true;size_t last=1;
   for(;r<=R&&ok;r++){vector<M>nx;for(auto&g:cur)for(auto&d:N){M h=can(mul(g,d));if(seen.insert(h).second)nx.push_back(h);}cur.swap(nx);last=seen.size();if(last!=T[r])ok=false;}
   printf(" l=%d p=%lld 2cos=%lld,%lld: %s at r=%d (%zu)\n",l,p,q,f,ok?"EQUAL":"differs",r-1,last);fflush(stdout);any|=ok;}}
}
