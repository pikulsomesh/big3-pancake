// random generators: mode sym n | pgl q ; output lines "m n a b r" with ar=ra,(ab)^3=1. args: mode par count seed [dih]
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; mt19937_64 rng;
V mul(const V&a,const V&b){V c(a.size());for(size_t i=0;i<a.size();i++)c[i]=b[a[i]];return c;} // a then b
int ord(const V&a){int n=a.size();long l=1;vector<char>s(n,0);for(int i=0;i<n;i++)if(!s[i]){int k=0,j=i;while(!s[j]){s[j]=1;j=a[j];k++;}l=l/__gcd(l,(long)k)*k;}return l;}
int main(int c,char**v){string md=v[1];int N=atoi(v[2]);long cnt=atol(v[3]);rng.seed(atoi(v[4]));int n=md=="sym"?N:N+1; vector<V> inv;
 if(md=="pgl"){int q=N; for(int a=0;a<q;a++)for(int b=0;b<q;b++)for(int e=0;e<q;e++){ // [[a,b],[e,-a]] projective: normalise
    if(e>1||(e==0&&a!=1))continue; int det=(q*q*2-a*a-b*e)%q; if(!det)continue; V p(q+1); auto iv=[&](int x){int r=1;for(int i=0;i<q-2;i++)r=r*x%q;return r;};
    for(int x=0;x<=q;x++){int X=x<q?x:1,Y=x<q?1:0;int u=(a*X+b*Y)%q,w=(e*X+(q-a)*Y)%q;p[x]=w?u*iv(w)%q:q;} inv.push_back(p);} }
 V id(n);iota(id.begin(),id.end(),0);
 auto ri=[&](){ if(md=="pgl")return inv[rng()%inv.size()]; V p=id;V s=id;shuffle(s.begin(),s.end(),rng);int k=rng()%(n/2)+1;for(int i=0;i<k;i++)swap(p[s[2*i]],p[s[2*i+1]]);return p;};
 set<vector<int>> seen;
 for(long t=0;t<cnt;t++){ V a=ri(),r=ri(); if(a==r||mul(a,r)!=mul(r,a))continue; for(int z=0;z<200;z++){V b=ri(); if(ord(mul(a,b))!=3)continue; int m=ord(mul(b,r)); if(m%2||m%3==0||m<8)continue; V sg{m,ord(mul(mul(a,b),r)),ord(mul(mul(mul(a,b),r),mul(b,r)))}; if(!seen.insert(sg).second)continue; printf("%d %d",m,n);for(auto&p:{a,b,r})for(int x:p)printf(" %d",x);puts("");}}
}
