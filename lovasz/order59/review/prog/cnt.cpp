// own (M2) count. for each set: least (sum G - n^2) with exact losses and with losses that also bound every subset of the relations
#include <bits/stdc++.h>
using namespace std;const int W=1e9;
int main(){int m;int tot=0;while(cin>>m){int n2=2*m,w=n2-2,mx=1+n2+n2*w;vector<int> mate(n2);for(auto&x:mate)cin>>x;vector<int> c(mx);for(auto&x:c)cin>>x;string nam;cin>>nam;
 int b2=set<int>(c.begin(),c.end()).size();set<int> nr(c.begin(),c.begin()+1+n2);if((int)nr.size()<1+n2){printf("NEAR %s\n",nam.c_str());continue;}
 vector<int> isn(mx,-1);for(int i=0;i<n2;i++)isn[c[1+i]]=i;
 vector<int> nm(m);int NN=0;for(int f=1;f<m;f++){for(int n=1;n<600;n++){double N=2*n,S=N+max(0.,N-2*m-1)+3*max(0.,N-b2);for(int j=5;j<4000&&5*N>b2*(j+2.);j++)S+=N-b2*(j+2.)/5;if(m*N*N<=4*(2*m-2)*f*S+1e-6)nm[f]=n;}NN=max(NN,nm[f]);}
 int res[2];long cas=0;string wit[2];
 for(int mode=0;mode<2;mode++){vector<vector<int>> G(m+1,vector<int>(m+1,W));vector<int> st(mx,-1);
  for(int A=0;A<1<<n2;A++){int z=0,b=0,d=0;for(int h=0;h<n2;h++)if(h<mate[h]){int k=(A>>h&1)+(A>>mate[h]&1);z+=k==0;b+=k==2;}
   int full=0,nw=0;for(int h=0;h<n2;h++)if(A>>h&1){d++;for(int q=0;q<w;q++){int x=c[1+n2+h*w+q];bool out=isn[x]>=0&&!(A>>isn[x]&1);if(!mode&&out)continue;full++;if(x==c[0]||(isn[x]>=0&&!out))continue;if(st[x]!=A){st[x]=A;nw++;}}}
   G[z][b]=min(G[z][b],1+d*d-2*b-(full-nw));}
  // d*d - sum k^2 = d*d - d - 2b ; 1 + d + that
  int Z=2*m,B=NN*m+1;vector<vector<int>> cur(Z,vector<int>(B,W));cur[0][0]=0;int best=W;
  for(int n=1;n<=NN;n++){vector<vector<int>> nx(Z,vector<int>(B,W));for(int z=0;z<Z;z++)for(int b=0;b<=(n-1)*m;b++)if(cur[z][b]<W)for(int y=0;y<=m&&y+z<Z;y++)for(int e=0;e<=m;e++)if(G[y][e]<W)nx[z+y][b+e]=min(nx[z+y][b+e],cur[z][b]+G[y][e]);cur=nx;if(n<2)continue;
   for(int f=1;f<m;f++)if(n<=nm[f])for(int q=0;q<=f;q++)for(int t=0;t<=min(f,n);t++)for(int e=0;e<=(2*m-(t?5:3))*f;e++){int x=m*n-2*e-2*(f-q)-q-t;if(x<0||x%3||x+e+f-q>n*(n-1)/2)continue;cas++;if(q+t<Z&&cur[q+t][x]<W&&cur[q+t][x]-n*n<best)best=cur[q+t][x]-n*n;}}
  res[mode]=best;}
 printf("%d %d b2=%d n<=%d cases=%ld %s\n",res[0],res[1],b2,NN,cas/2,nam.c_str());fflush(stdout);}}
