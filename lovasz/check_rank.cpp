// enumerate <a,b,c>, ab order 3; compute v, m, max hyperforest via skew rank mod p
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<unsigned char,16> P; const u M=2147483647ULL;
int d; P mul(const P&x,const P&y){P r{};for(int i=0;i<d;i++)r[i]=y[x[i]];return r;}
u key(const P&p){u k=0;for(int i=0;i<d;i++)k=k*16+p[i];return k;}
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<u>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%M;}r++;}return r;}
int main(int ac,char**av){d=atoi(av[1]);size_t cap=atoi(av[2]);int vmax=atoi(av[3]);mt19937_64 R(1);
 vector<P> inv;P id{};for(int i=0;i<d;i++)id[i]=i;
 function<void(int,P)> g=[&](int i,P p){while(i<d&&p[i]!=i)i++;if(i>=d){inv.push_back(p);return;}g(i+1,p);for(int j=i+1;j<d;j++)if(p[j]==j){P q=p;q[i]=j;q[j]=i;g(i+1,q);}};g(0,id);
 // S3 orbit types: n6,n3,n2 ; 
 set<tuple<int,int,int,int>> seen;long bad=0,tot=0;
 for(int n6=0;n6*6<=d;n6++)for(int n3=0;6*n6+3*n3<=d;n3++)for(int n2=0;6*n6+3*n3+2*n2<=d;n2++){if(n6+n3==0)continue;P a=id,b=id;int o=0;
  auto sw=[&](P&p,int i,int j){p[(o+i)&15]=o+j;p[(o+j)&15]=o+i;};
  for(int t=0;t<n6;t++,o+=6){sw(a,0,1);sw(b,1,2);sw(a,2,3);sw(b,3,4);sw(a,4,5);sw(b,5,0);}
  for(int t=0;t<n3;t++,o+=3){sw(a,0,1);sw(b,1,2);} for(int t=0;t<n2;t++,o+=2){sw(a,0,1);sw(b,0,1);}
  for(auto&c:inv){if(c==id||c==a||c==b)continue;
   unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;bool ok=true;
   for(size_t i=0;i<el.size()&&ok;i++){array<int,3> q;const P*gs[3]={&a,&b,&c};for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto k=key(r);auto it=ix.find(k);if(it==ix.end()){if(el.size()>=cap){ok=false;break;}it=ix.emplace(k,el.size()).first;el.push_back(r);}q[s]=it->second;}nb.push_back(q);}
   if(!ok)continue;int N=el.size();
   for(int sw2=0;sw2<2;sw2++){int B=sw2?0:1;vector<int> D(N,-1);int v=0;for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=v;x=nb[x][B];D[x]=v;x=nb[x][2];}while(x!=i);v++;}
   int m=N/v/2; if(v<3||v>vmax)continue; int mo=0;{int x=0;do{x=nb[nb[x][1-B]][2];mo++;}while(x);}
   if(m==2)continue; if(!seen.insert({N,m,mo,1}).second && R()%20)continue;
   vector<vector<u>> A(v,vector<u>(v));vector<char> dn(N);for(int i=0;i<N;i++)if(!dn[i]){int x=i,t[3];for(int k=0;k<3;k++){dn[x]=1;t[k]=D[x];x=nb[x][B];dn[x]=1;x=nb[x][1-B];}
     u w=R()%M;for(int k=0;k<3;k++){int p=t[k],q=t[(k+1)%3];A[p][q]=(A[p][q]+w)%M;A[q][p]=(A[q][p]+M-w)%M;}}
   int r=rnk(A);tot++;int want=2*((v-1)/2);if(r!=want){bad++;printf("DEFICIT N=%d v=%d m=%d mo=%d rank=%d want=%d\n",N,v,m,mo,r,want);}
  }}}
 printf("d=%d tested %ld bad %ld distinct types %zu\n",d,tot,bad,seen.size());}
