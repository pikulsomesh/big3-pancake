// for l=|ac| even: start 2-factor = b,c edges, toggle one <a,c> coset; points=cycles; hexagons with all b edges present; rank test
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u; typedef array<unsigned char,16> P; const u M=2147483647ULL;
int d; P mul(const P&x,const P&y){P r{};for(int i=0;i<d;i++)r[i]=y[x[i]];return r;}
u key(const P&p){u k=0;for(int i=0;i<d;i++)k=k*16+p[i];return k;}
u pw(u b,u e){u r=1;for(;e;e>>=1,b=b*b%M)if(e&1)r=r*b%M;return r;}
int rnk(vector<vector<u>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);u iv=pw(A[r][c],M-2);for(int i=r+1;i<n;i++)if(A[i][c]){u f=M-A[i][c]*iv%M;for(int j=c;j<n;j++)A[i][j]=(A[i][j]+f*A[r][j])%M;}r++;}return r;}
const int NW=2;
int main(int ac,char**av){d=atoi(av[1]);int cap=atoi(av[2]);double tl=atof(av[3]);mt19937_64 R(atoi(av[4]));int vmax=700;auto t0=clock();
 P id{};for(int i=0;i<d;i++)id[i]=i;set<array<int,7>> seen;map<string,int> out;
 while((clock()-t0)/1e6<tl){
  P a=id,b=id,c=id;int o=0;auto sw=[&](P&p,int i,int j){p[o+i]=o+j;p[o+j]=o+i;};bool three=false;
  while(o<d){int k=R()%4,s[]={6,3,2,1};if(o+s[k]>d)continue;if(k<2)three=true;
   if(k==0){sw(a,0,1);sw(b,1,2);sw(a,2,3);sw(b,3,4);sw(a,4,5);sw(b,5,0);}if(k==1){sw(a,0,1);sw(b,1,2);}if(k==2){sw(a,0,1);sw(b,0,1);}o+=s[k];}
  if(!three)continue;
  vector<int> pr(d);iota(pr.begin(),pr.end(),0);shuffle(pr.begin(),pr.end(),R);int k=1+R()%(d/2);for(int i=0;i<k;i++){c[pr[2*i]]=pr[2*i+1];c[pr[2*i+1]]=pr[2*i];}
  if(c==a||c==b)continue;auto ord=[&](P p){P x=p;int k=1;while(x!=id)x=mul(x,p),k++;return k;};
  int m=ord(mul(b,c)),l=ord(mul(a,c));if(m<3||l<3||0)continue;
  unordered_map<u,int> ix;vector<P> el{id};ix[key(id)]=0;vector<array<int,3>> nb;bool ok=true;const P*gs[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3> q;for(int s=0;s<3;s++){P r=mul(el[i],*gs[s]);auto it=ix.emplace(key(r),el.size());if(it.second){if((int)el.size()>=cap){ok=false;break;}el.push_back(r);}q[s]=it.first->second;}nb.push_back(q);}
  if(!ok)continue;int N=el.size(),v=N/2/m;if(v%2||v<4||v>vmax)continue;
  // extra invariants: order of abc, abac
  int o1=ord(mul(mul(a,b),c)),o2=ord(mul(mul(a,c),mul(b,c)));
  if(!seen.insert({N,m,l,o1,o2,0,0}).second)continue;

  // bipartite?
  vector<int> col(N,-1);col[0]=0;bool bip=true;{vector<int> q{0};for(size_t i=0;i<q.size();i++)for(int s=0;s<3;s++){int y=nb[q[i]][s];if(col[y]<0)col[y]=1-col[q[i]],q.push_back(y);else if(col[y]==col[q[i]])bip=false;}}
  if(!bip)continue; int kk=o2=ord(mul(mul(a,b),mul(a,c)));
  for(int A0=0;A0<2;A0++){int B0=1-A0;int mm=A0?l:m,vv=N/2/mm;if(vv%2)continue;
   vector<int> D(N,-1);int n=0;for(int i=0;i<N;i++)if(D[i]<0){int x=i;do{D[x]=n;x=nb[x][B0];D[x]=n;x=nb[x][2];}while(x!=i);n++;}
   vector<char> inZ(n);int x=0;do{inZ[D[x]]=1;x=nb[x][A0];inZ[D[x]]=1;x=nb[x][B0];x=nb[x][A0];x=nb[x][2];}while(x);
   int z=0;for(char q:inZ)z+=q;vector<int> def(n),meet(n),par(n);iota(par.begin(),par.end(),0);function<int(int)> f=[&](int x){while(par[x]!=x)x=par[x]=par[par[x]];return x;};
   if(n>450)continue;
   vector<char> dn(N);int in3=0,in2=0;vector<int> id(n,-1);int K=0;for(int i=0;i<n;i++)if(!inZ[i])id[i]=K++;vector<vector<int>> w(K,vector<int>(K));
   for(int i=0;i<N;i++)if(!dn[i]){int x=i,t[3],c=0;for(int j=0;j<3;j++){dn[x]=1;t[j]=D[x];c+=inZ[t[j]];x=nb[x][B0];dn[x]=1;x=nb[x][A0];}
     if(c==3)in3++;if(c==2)in2++;if(c<2)for(int j=0;j<3;j++){int p=t[j],q=t[(j+1)%3];if(inZ[p]||inZ[q])continue;w[id[p]][id[q]]+=c?2:1;w[id[q]][id[p]]+=c?2:1;}if(c<2)for(int j=0;j<3;j++)if(!inZ[t[j]]&&!inZ[t[(j+1)%3]])f(0),par[f(t[j])]=f(t[(j+1)%3]);}
   // faces <a0,c>: how often do they meet Z
   int fbad=0;{int ll=A0?m:l;vector<char> s2(N);map<int,int> h;for(int i=0;i<N;i++)if(!s2[i]){set<int> S;int x=i,c=0;do{s2[x]=1;c+=inZ[D[x]];x=nb[x][A0];s2[x]=1;x=nb[x][2];}while(x!=i);h[c]++;}
     // forced: k faces with 3, k with 2, everything else <=1  (ll>3)
     for(auto&q:h)if(q.first>3||(q.first==3&&q.second!=kk)||(q.first==2&&q.second!=kk))fbad=1;}
   map<int,int> comp;for(int i=0;i<n;i++)if(!inZ[i])comp[f(i)]++;
   bool c12=z==2*kk&&in3==kk&&in2==0;
   // Stoer-Wagner per component
   int mc=1e9;if(c12){for(auto&cc:comp){vector<int> vs;for(int i=0;i<n;i++)if(!inZ[i]&&f(i)==cc.first)vs.push_back(id[i]);auto g=w;while(vs.size()>1){vector<int> we(K),ad(K);int pr=-1,la=-1;for(size_t s=0;s<vs.size();s++){int b=-1;for(int q:vs)if(!ad[q]&&(b<0||we[q]>we[b]))b=q;ad[b]=1;pr=la;la=b;if(s+1==vs.size())mc=min(mc,we[b]);for(int q:vs)if(!ad[q])we[q]+=g[b][q];}
        for(int q:vs){g[pr][q]+=g[la][q];g[q][pr]=g[pr][q];}g[pr][pr]=0;vs.erase(find(vs.begin(),vs.end(),la));}}}
   int df=-1;if(c12){vector<vector<u>> A(K+1,vector<u>(K+1));vector<char> d2(N);for(int i=0;i<N;i++)if(!d2[i]){int x=i,t[3],c=0;for(int j=0;j<3;j++){d2[x]=1;c+=inZ[D[x]];t[j]=inZ[D[x]]?K:id[D[x]];x=nb[x][B0];d2[x]=1;x=nb[x][A0];}if(c>1)continue;u wt=R()%M;for(int j=0;j<3;j++){int p=t[j],q=t[(j+1)%3];A[p][q]=(A[p][q]+wt)%M;A[q][p]=(A[q][p]+M-wt)%M;}}df=K-rnk(A);}
   set<int> nbs;{vector<char> d2(N);for(int i=0;i<N;i++)if(D[i]==0)for(int g:{A0,B0}){(void)g;}int x=0;do{int y=nb[x][A0];nbs.insert(D[y]);nbs.insert(D[nb[nb[y][B0]][A0]]);x=nb[x][B0];y=nb[x][A0];nbs.insert(D[y]);x=nb[x][2];}while(x);}
   string cs;for(auto&c:comp)if(comp.size()<5)cs+=to_string(c.second)+",";
   printf("ST N=%d v=%d m=%d l=%d k=%d C12=%d C3=%d comps=%d:%s mincut=%d/%d d=%d def=%d\n",N,vv,mm,A0?m:l,kk,c12,!fbad,(int)comp.size(),cs.c_str(),c12?mc/2:-1,mm,(int)nbs.size(),df);}
  string res;bool any=false;
  for(int opt=0;opt<NW;opt++){int A0=opt&1?1:0,B0=1-A0;// letters: A0 plays a
   if(N/2/(A0?l:m)%2){res+=" odd";any=true;continue;}
   static const char*W[]={"bc","bcc","bbc","bccc","bbcc","bbbc"};const char*w=W[opt/2];int L=strlen(w);
   // walk
   vector<char> rem(N,-1);int x=0;bool ok=true;int r=0;vector<char> tg(N,0);do{for(int t=0;t<L&&ok;t++){if(tg[x])ok=false;tg[x]=1;x=nb[x][A0];if(tg[x])ok=false;tg[x]=1;int g=w[t]=='b'?B0:2;rem[x]=g;x=nb[x][g];rem[x]=g;r++;}}while(x&&ok);
   if(!ok){res+=" selfx";continue;}
   vector<int> cy(N,-1);int n=0;
   auto deg=[&](int x,int g){return g==A0?tg[x]!=0:(!tg[x]||rem[x]!=g);};
   for(int i=0;i<N;i++)if(cy[i]<0){int x=i,pg=-1;do{cy[x]=n;int g=0;while(g==pg||!deg(x,g))g++;x=nb[x][g];pg=g;}while(x!=i);n++;}
   vector<vector<u>> A(n,vector<u>(n));vector<char> dn(N);
   for(int i=0;i<N;i++)if(!dn[i]){int x=i,t[3];bool bad=false;for(int z=0;z<3;z++){dn[x]=1;bad|=tg[x]&&1;t[z]=cy[x];x=nb[x][B0];dn[x]=1;bad|=tg[x]!=0;x=nb[x][A0];}
     if(bad)continue;u wt=R()%M;for(int z=0;z<3;z++){int p=t[z],q=t[(z+1)%3];if(p==q)continue;A[p][q]=(A[p][q]+wt)%M;A[q][p]=(A[q][p]+M-wt)%M;}}
   int df=n-1-rnk(A);bool good=n%2&&df==0;any|=good;res+=" r"+to_string(r)+"/n"+to_string(n)+(good?"ok":"def"+to_string(df));}
  string t=string(any?"ok  ":"FAIL")+(m%2?" modd":" meven")+(l%2?" lodd":" leven");out[t]++;
  printf("%s N=%d v=%d m=%d l=%d k=%d :%s\n",any?"ok":"FAIL",N,v,m,l,kk,res.c_str());}
 for(auto&x:out)printf("# %s: %d\n",x.first.c_str(),x.second);}
