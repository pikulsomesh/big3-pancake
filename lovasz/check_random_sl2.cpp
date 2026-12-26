// Random Cayley graphs of SL(2,p): second eigenvalue and a verified Hamilton cycle.
// Usage: check_random_sl2 p k seed
// Prints: p, d = 2k, largest |eigenvalue|/d on sum-zero functions (power iteration, a lower
// estimate), the comparison value 2 sqrt(d-1)/d, and whether a Hamilton cycle was found (by
// rotations, then checked edge by edge).
#include <bits/stdc++.h>
using namespace std;
typedef array<int,4> Mat;
int p;
Mat mul(const Mat&a,const Mat&b){return {(a[0]*b[0]+a[1]*b[2])%p,(a[0]*b[1]+a[1]*b[3])%p,(a[2]*b[0]+a[3]*b[2])%p,(a[2]*b[1]+a[3]*b[3])%p};}
int main(int c,char**v){
  p=atoi(v[1]);int k=atoi(v[2]);mt19937_64 r(atoi(v[3]));
  vector<Mat> G;vector<int> id(p*p*p*p,-1);
  auto key=[&](const Mat&m){return ((m[0]*p+m[1])*p+m[2])*p+m[3];};
  for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int e=0;e<p;e++)for(int f=0;f<p;f++)
    if(((a*f-b*e)%p+p)%p==1){Mat m={a,b,e,f};id[key(m)]=G.size();G.push_back(m);}
  int n=G.size(),d=2*k;
  vector<Mat> S;
  for(int i=0;i<k;i++){Mat m=G[r()%n];S.push_back(m);S.push_back({m[3],(p-m[1])%p,(p-m[2])%p,m[0]});}
  vector<vector<int>> A(n,vector<int>(d));
  for(int u=0;u<n;u++)for(int j=0;j<d;j++)A[u][j]=id[key(mul(G[u],S[j]))];
  vector<double> x(n),y(n);normal_distribution<double> N;for(auto&t:x)t=N(r);
  double lam=0;
  for(int it=0;it<400;it++){
    double s=accumulate(x.begin(),x.end(),0.0)/n,q=0;for(auto&t:x)t-=s;for(double t:x)q+=t*t;q=sqrt(q);for(auto&t:x)t/=q;
    double z=0;for(int u=0;u<n;u++){y[u]=0;for(int w:A[u])y[u]+=x[w];z+=y[u]*y[u];}lam=sqrt(z)/d;x=y;}
  // rotation-extension path search
  vector<int> P={0},pos(n,-1);pos[0]=0;bool ok=false;
  for(long st=0;st<400L*n&&!ok;st++){
    int e=P.back();
    if((int)P.size()==n){for(int w:A[e])if(w==P[0])ok=true;if(ok)break;}
    vector<int> fr;for(int w:A[e])if(pos[w]<0)fr.push_back(w);
    if(!fr.empty()){int b=fr[0],bd=99;for(int w:fr){int q=0;for(int z:A[w])q+=pos[z]<0;if(q<bd)bd=q,b=w;}pos[b]=P.size();P.push_back(b);continue;}
    if(r()%2){reverse(P.begin(),P.end());for(int i=0;i<(int)P.size();i++)pos[P[i]]=i;e=P.back();}
    int w=A[e][r()%d],i=pos[w];if(i<0||w==e)continue;
    reverse(P.begin()+i+1,P.end());for(int j=i+1;j<(int)P.size();j++)pos[P[j]]=j;
  }
  if(ok){vector<char> s(n,0);for(int i=0;i<n;i++){int u=P[i],w=P[(i+1)%n];if(s[u]++)ok=false;ok=ok&&count(A[u].begin(),A[u].end(),w);}}
  printf("p=%d d=%d n=%d lambda/d=%.4f 2sqrt(d-1)/d=%.4f cycle=%s\n",p,d,n,lam,2*sqrt(d-1.0)/d,ok?"yes":"not found");
}
