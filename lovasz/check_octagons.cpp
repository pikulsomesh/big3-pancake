// Search for OCTAGON section of TWO_POWER.md. Usage: ./check_octagons K cap seconds seed
// Random involutions with |ab| = K; exhaustive (up to 18 faces) or annealed search over switch sets for one cycle.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; mt19937 R;
P mul(const P&p,const P&q){P r(p.size());for(size_t i=0;i<p.size();i++)r[i]=q[p[i]];return r;}
int ord(P p){P x=p,e(p.size());iota(e.begin(),e.end(),0);int k=1;while(x!=e){x=mul(x,p);k++;}return k;}
P inv(int n){P p(n);iota(p.begin(),p.end(),0);P s=p;shuffle(s.begin(),s.end(),R);int m=1+R()%(n/2);for(int i=0;i<m;i++){p[s[2*i]]=s[2*i+1];p[s[2*i+1]]=s[2*i];}return p;}
int main(int c,char**v){int K=atoi(v[1]),cap=atoi(v[2]);double secs=atof(v[3]);R.seed(atoi(v[4]));auto t0=chrono::steady_clock::now();
auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
set<vector<int>> seen;int ok=0,bad=0;
while(el()<secs){int n=5+R()%8;P g[3]={inv(n),inv(n),inv(n)};if(ord(mul(g[0],g[1]))!=K)continue;
 map<P,int> id;vector<P> E;P e(n);iota(e.begin(),e.end(),0);id[e]=0;E.push_back(e);vector<array<int,3>> r;bool big=false;
 for(size_t i=0;i<E.size()&&!big;i++){array<int,3> z;for(int j=0;j<3;j++){P y=mul(E[i],g[j]);auto it=id.find(y);if(it==id.end()){if((int)E.size()>=cap){big=true;break;}id[y]=E.size();z[j]=E.size();E.push_back(y);}else z[j]=it->second;}r.push_back(z);}
 if(big)continue;int N=E.size();int bc=ord(mul(g[1],g[2])),ac=ord(mul(g[0],g[2]));
 if(g[1]==g[2]||g[0]==g[2])continue;
 vector<int> f(N,-1);int F=0;for(int s=0;s<N;s++)if(f[s]<0){int x=s;for(int i=0;i<K;i++){f[x]=F;x=r[x][0];f[x]=F;x=r[x][1];}F++;}
 vector<int> col(N,-1);col[0]=0;bool bip=true;{vector<int>q{0};while(q.size()){int x=q.back();q.pop_back();for(int j=0;j<3;j++){int y=r[x][j];if(col[y]<0){col[y]=!col[x];q.push_back(y);}else if(col[y]==col[x])bip=false;}}}
 int I=0;{int x=0;set<int>D;for(int i=0;i<bc;i++){D.insert(x);x=r[x][1];D.insert(x);x=r[x][2];}for(int y:D)I+=f[y]==0;}
 int abac=ord(mul(mul(g[0],g[1]),mul(g[0],g[2])));
 vector<int> key{N,min(bc,ac),max(bc,ac),I,abac,bip};if(!seen.insert(key).second)continue;
 vector<char> S(F,0);vector<int> mark(N,0);int st=0;
 auto cyc=[&]{st++;int k=0;for(int s=0;s<N;s++)if(mark[s]!=st){k++;int x=s;do{mark[x]=st;x=S[f[x]]?r[x][0]:r[x][1];mark[x]=st;x=r[x][2];}while(x!=s);}return k;};
 int best=1e9;long steps=0;double lim=el()+6;
 if(F<=18){for(long m=0;m<(1l<<F)&&best>1;m++){for(int i=0;i<F;i++)S[i]=m>>i&1;best=min(best,cyc());steps++;}}
 else while(best>1&&el()<lim){for(int i=0;i<F;i++)S[i]=R()&1;int cur=cyc();double T=1.0;for(int it=0;it<60*F&&cur>1&&el()<lim;it++){T=1.2*(1-it/(60.0*F))+.05;int i=R()%F;S[i]^=1;int k=cyc();steps++;if(k<=cur||exp((cur-k)/T)>(R()%100000)/1e5)cur=k;else S[i]^=1;best=min(best,cur);}best=min(best,cur);}
 if(best==1)ok++;else bad++;
 if(best>1)printf("FAIL N=%d bc=%d ac=%d F%%=%d faces=%d abac=%d bip=%d best=%d %s steps=%ld\n",N,bc,ac,I,F,abac,bip,best,F<=18?"EXACT":"",steps),fflush(stdout);
}
printf("K=%d ok=%d bad=%d\n",K,ok,bad);}
