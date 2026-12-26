// Exact data for sorting with flips n, n-1, n-2, by breadth-first search.
//   d = fewest flips, M = fewest circular neighbour swaps to a rotation/reflection of sorted,
//   c = fewest (n-2)-flips among all shortest flip sequences.
// Prints the range of d - 2M and how many stacks have c > M (extra swaps needed for speed).
// Build: g++ -O2 -o swaps_vs_flips swaps_vs_flips.cpp    Run: ./swaps_vs_flips N   (N <= 10)
#include <bits/stdc++.h>
using namespace std;
int n; long F[13];
long enc(const int*p){long r=0;unsigned u=0;for(int i=0;i<n;i++){r+=(p[i]-__builtin_popcount(u&((1u<<p[i])-1)))*F[n-1-i];u|=1u<<p[i];}return r;}
void dec(long r,int*p){int a[13];iota(a,a+n,0);for(int i=0;i<n;i++){int c=r/F[n-1-i];r%=F[n-1-i];p[i]=a[c];for(int j=c;j<n-1-i;j++)a[j]=a[j+1];}}
int main(int argc,char**argv){
  n=atoi(argv[1]);F[0]=1;for(int i=1;i<13;i++)F[i]=F[i-1]*i;
  long N=F[n];vector<signed char>d(N,-1),c(N,127),m(N,-1);vector<int>q;q.reserve(N);int p[13],w[13];
  iota(p,p+n,0);long s=enc(p);d[s]=c[s]=0;q.push_back(s);
  for(size_t h=0;h<q.size();h++){long k=q[h];dec(k,p);
    for(int L=n-2;L<=n;L++){for(int i=0;i<n;i++)w[i]=i<L?p[L-1-i]:p[i];long z=enc(w);
      if(d[z]<0){d[z]=d[k]+1;q.push_back(z);}
      if(d[z]==d[k]+1)c[z]=min<int>(c[z],c[k]+(L==n-2));}}
  q.clear();
  for(int r=0;r<n;r++)for(int o=0;o<2;o++){for(int i=0;i<n;i++)p[i]=o?(r+n-i)%n:(r+i)%n;long z=enc(p);m[z]=0;q.push_back(z);}
  for(size_t h=0;h<q.size();h++){long k=q[h];dec(k,p);
    for(int g=0;g<n;g++){swap(p[g],p[(g+1)%n]);long z=enc(p);if(m[z]<0){m[z]=m[k]+1;q.push_back(z);}swap(p[g],p[(g+1)%n]);}}
  long more=0,ex=-1;int lo=99,hi=-99,D=0,mm=0;
  for(long k=0;k<N;k++){int e=d[k]-2*m[k];lo=min(lo,e);hi=max(hi,e);D=max<int>(D,d[k]);mm=max<int>(mm,m[k]);if(c[k]>m[k]){more++;if(ex<0||d[k]<d[ex])ex=k;}}
  printf("n=%d max d=%d max M=%d d-2M in [%d,%d] stacks with c>M: %ld of %ld",n,D,mm,lo,hi,more,N);
  if(ex>=0){dec(ex,p);printf("  e.g.");for(int i=0;i<n;i++)printf(" %d",p[i]+1);printf(" (d=%d M=%d c=%d)",d[ex],m[ex],c[ex]);}puts("");}
