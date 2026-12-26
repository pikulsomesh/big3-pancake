// for l=|ac| even: start 2-factor = b,c edges, toggle one <a,c> coset; points=cycles; hexagons with all b edges present; rank test
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<unsigned char,16> P; const u M=2147483647ULL;
int d; P mul(const P&x,const P&y){P r{};for(int i=0;i<d;i++)r[i]=y[x[i]];return r;}
u key(const P&p){u k=0;for(int i=0;i<d;i++)k=k*16+p[i];return k;}
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<u>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%M;}r++;}return r;}
int main(int ac,char**av){d=atoi(av[1]);int cap=atoi(av[2]);double tl=atof(av[3]);mt19937_64 R(atoi(av[4]));int vmax=700;auto t0=clock();
 P id{};for(int i=0;i<d;i++)id[i]=i;set<array<int,7>> seen;map<string,int> out;
 while((clock()-t0)/1e6<tl){
  P a=id,b=id,c=id;int o=0;auto sw=[&](P&p,int i,int j){p[o+i]=o+j;p[o+j]=o+i;};bool three=false;
  while(o<d){int k=R()%4,s[]={6,3,2,1};if(o+s[k]>d)continue;if(k<2)three=true;
   if(k==0){sw(a,0,1);sw(b,1,2);sw(a,2,3);sw(b,3,4);sw(a,4,5);sw(b,5,0);}if(k==1){sw(a,0,1);sw(b,1,2);}if(k==2){sw(a,0,1);sw(b,0,1);}o+=s[k];}
  if(!three)continue;
  vector<int> pr(d);iota(pr.begin(),pr.end(),0);shuffle(pr.begin(),pr.end(),R);int k=1+R()%(d/2);for(int i=0;i<k;i++){c[pr[2*i]]=pr[2*i+1];c[pr[2*i+1]]=pr[2*i];}
  if(c==a||c==b)continue;auto ord=[&](P p){P x=p;int k=1;while(x!=id)x=mul(x,p),k++;return k;};
  int m=ord(mul(b,c)),l=ord(mul(a,c));if(m<3||l<3||l%2)continue;
  unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;bool ok=true;const P*gs[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3> q;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(key(r),el.size());if(it.second){if((int)el.size()>=cap){ok=false;break;}el.push_back(r);}q[s]=it.first->second;}nb.push_back(q);}
  if(!ok)continue;int N=el.size(),v=N/2/m;if(v%2||v<4||v>vmax)continue;
  // extra invariants: order of abc, abac
  int o1=ord(mul(mul(a,b),c)),o2=ord(mul(mul(a,c),mul(b,c)));
  if(!seen.insert({N,m,l,o1,o2,0,0}).second)continue;
  // D0
  vector<char> inD(N),inE(N);{int x=0;do{inD[x]=1;x=nb[x][1];inD[x]=1;x=nb[x][2];}while(x);do{inE[x]=1;x=nb[x][0];inE[x]=1;x=nb[x][2];}while(x);}
  int cap2=0,mu;for(int i=0;i<N;i++)cap2+=inD[i]&&inE[i];cap2/=2; // = |D∩E|/2
  {int k=0;P ai=a;for(int i=0;i<N;i++)if(inD[i]){auto r=mul(mul(a,el[i]),a);if(inD[ix[key(r)]])k++;}mu=k;}
  auto test=[&](bool tog){vector<int> cy(N,-1);int n=0;for(int i=0;i<N;i++)if(cy[i]<0){int x=i;bool f=false;do{cy[x]=n;if(!f)x=(inE[x]&&tog)?nb[x][0]:nb[x][2];else x=nb[x][1];f=!f;}while(x!=i||f);n++;}
   vector<vector<u>> A(n,vector<u>(n));vector<char> dn(N);
   for(int i=0;i<N;i++)if(!dn[i]){int x=i,t[3];bool bad=false;for(int k=0;k<3;k++){dn[x]=1;bad|=tog&&inE[x];t[k]=cy[x];x=nb[x][1];dn[x]=1;bad|=tog&&inE[x];x=nb[x][0];}
     if(bad)continue;u w=R()%M;for(int k=0;k<3;k++){int p=t[k],q=t[(k+1)%3];if(p==q)continue;A[p][q]=(A[p][q]+w)%M;A[q][p]=(A[q][p]+M-w)%M;}}
   return make_pair(n,rnk(A));};
  auto r=test(true);bool good=r.first%2==1&&r.second==r.first-1;int dg=2*m/mu;
  string t=string(good?"ok  ":"FAIL")+(cap2>1?" overlapE":" cleanE")+(l<dg?" l<d":" l>=d");out[t]++;
  printf("%s N=%d v=%d m=%d l=%d mu=%d d=%d DE=%d cycles=%d def=%d\n",good?"ok":"FAIL",N,v,m,l,mu,dg,cap2,r.first,r.first-1-r.second);}
 for(auto&x:out)printf("# %s: %d\n",x.first.c_str(),x.second);}
