// Are the 2|ac| + 2 points of TWO_FACES.md different? Random groups with |ac| odd and 4|ac| + 4 <= d.
// Usage: ./check_two_faces_points 0 seconds seed maxDegree 0, e.g. 0 40 1 60 0
// (the first two modes of an earlier version are not used)
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; mt19937_64 rng;
P mul(const P&x,const P&y){P r(x.size());for(size_t i=0;i<x.size();i++)r[i]=y[x[i]];return r;}
const uint64_t Q=2147483647ULL;
uint64_t pw(uint64_t a,uint64_t e){uint64_t r=1;for(;e;e>>=1,a=a*a%Q)if(e&1)r=r*a%Q;return r;}
int rankm(vector<vector<uint32_t>>&M){int n=M.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=-1;for(int i=r;i<n;i++)if(M[i][c]){p=i;break;}if(p<0)continue;swap(M[p],M[r]);uint64_t iv=pw(M[r][c],Q-2);for(int j=c;j<n;j++)M[r][j]=M[r][j]*iv%Q;for(int i=r+1;i<n;i++)if(M[i][c]){uint64_t f=Q-M[i][c];for(int j=c;j<n;j++)M[i][j]=(M[i][j]+f*M[r][j])%Q;}r++;}return r;}
int main(int argc,char**argv){size_t maxOrder=atoi(argv[1]);double secs=atof(argv[2]);rng.seed(atoi(argv[3]));int nmax=atoi(argv[4]);int vmax=atoi(argv[5]);
 auto t0=chrono::steady_clock::now();auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};set<array<int,4>>seen;
 while(el_()<secs){int n=9+rng()%(nmax-8);P id(n),u,c,t;iota(id.begin(),id.end(),0);u=c=t=id;vector<int>p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);int i=0;
 while(i<n){int k=rng()%6;int*q=&p[i];if(k==0)i++;else if(k==1&&i+2<=n){c[q[0]]=q[1];c[q[1]]=q[0];i+=2;}else if(k==2&&i+3<=n){for(int j=0;j<3;j++)u[q[j]]=q[(j+1)%3];if(rng()%2){c[q[0]]=q[1];c[q[1]]=q[0];}i+=3;}
 else if((k==3||k==4)&&i+6<=n){int z=rng()%3;for(int j=0;j<3;j++){u[q[j]]=q[(j+1)%3];if(z)u[q[3+j]]=q[3+(j+z)%3];c[q[j]]=q[3+j];c[q[3+j]]=q[j];}i+=6;}
 else if(k==5&&i+9<=n){for(int x=0;x<3;x++)for(int y=0;y<3;y++){u[q[3*x+y]]=q[3*((x+1)%3)+y];c[q[3*x+y]]=q[3*y+x];}i+=9;}}
 vector<array<int,3>>cyc;vector<int>fix;for(int x=0;x<n;x++){if(u[x]==x)fix.push_back(x);else if(x<u[x]&&x<u[u[x]])cyc.push_back({x,u[x],u[u[x]]});}
 shuffle(cyc.begin(),cyc.end(),rng);shuffle(fix.begin(),fix.end(),rng);
 for(size_t j=0;j<cyc.size();){int r=rng()%3;if(j+1<cyc.size()&&rng()%4){for(int e=0;e<3;e++){int x=cyc[j][e],y=cyc[j+1][(r+3-e)%3];t[x]=y;t[y]=x;}j+=2;}else{for(int e=0;e<3;e++)t[cyc[j][e]]=cyc[j][(r+3-e)%3];j++;}}
 for(size_t j=0;j+1<fix.size();j+=2)if(rng()%4){t[fix[j]]=fix[j+1];t[fix[j+1]]=fix[j];}
 P v=mul(mul(c,u),c);if(u==id||c==id||t==id||mul(u,v)!=mul(v,u)||mul(mul(t,u),t)!=mul(u,u))continue;
 P a=mul(t,u),b=mul(a,u);if(mul(a,b)!=u||mul(a,a)!=id||mul(b,b)!=id||a==c||b==c)continue;

 auto inv=[&](const P&x){P r(x.size());for(size_t i=0;i<x.size();i++)r[x[i]]=i;return r;};
 auto oo=[&](const P&x){long r=1;vector<char>sn(n,0);for(int i=0;i<n;i++)if(!sn[i]){int k=0,y=i;while(!sn[y]){sn[y]=1;y=x[y];k++;}r=r/__gcd(r,(long)k)*k;if(r>200000)return 200001L;}return r;};
 for(int sw=0;sw<2;sw++){if(sw)swap(a,b);long l=oo(mul(a,c)),m=oo(mul(b,c));
 if(l%2==0||l<5||m<2*l+2||m>5000||l>400)continue;

 set<P>D;{P s=mul(b,c),y=id;for(int i=0;i<m;i++){D.insert(y);D.insert(mul(y,b));y=mul(y,s);}}
 int kk=0;for(auto&y:D)if(D.count(mul(mul(a,y),a)))kk++;
 long d=2*m/kk;if(d<4*l+4)continue;
 P w=mul(a,c),ba=mul(b,a),x=mul(mul(a,b),mul(mul(c,ba),c));vector<P>pp;P y=id;for(int i=0;i<l;i++){pp.push_back(y);y=mul(y,w);}y=x;for(int i=0;i<l-1;i++){pp.push_back(y);y=mul(y,w);}pp.push_back(ba);pp.push_back(mul(c,ba));pp.push_back(mul(mul(x,c),ba));
 int bad=0;for(size_t i=0;i<pp.size();i++){P q=inv(pp[i]);for(size_t j=i+1;j<pp.size();j++)if(D.count(mul(q,pp[j])))bad++;}
 printf("l=%ld m=%ld K=%d %s n=%d\n",l,m,kk,bad?"COINCIDE":"distinct",n);fflush(stdout);
 }}}
