// any three distinct involutions: for each colour kept (3 ways) can switching faces of the other two colours give one cycle?
// Usage: ./any_order CAP SECONDS SEED. Prints BAD for each pair of colours where no single cycle was found, with a reason if one is known.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P; mt19937 R;
P mul(const P&p,const P&q){P r(p.size());for(size_t i=0;i<p.size();i++)r[i]=q[p[i]];return r;}
int ord(P p){P x=p,e(p.size());iota(e.begin(),e.end(),0);int k=1;while(x!=e){x=mul(x,p);k++;}return k;}
P inv(int n){P p(n);iota(p.begin(),p.end(),0);P s=p;shuffle(s.begin(),s.end(),R);int m=1+R()%(n/2);for(int i=0;i<m;i++){p[s[2*i]]=s[2*i+1];p[s[2*i+1]]=s[2*i];}return p;}
int main(int c,char**v){int cap=atoi(v[1]);double secs=atof(v[2]);R.seed(atoi(v[3]));auto t0=chrono::steady_clock::now();
auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
set<vector<int>> seen;long tot=0,all3=0,some=0,none=0;map<array<int,3>,array<int,2>> st;
while(el()<secs){int n=4+R()%9;P g[3]={inv(n),inv(n),inv(n)};if(g[0]==g[1]||g[1]==g[2]||g[0]==g[2])continue;
 map<P,int> id;vector<P> E;P e(n);iota(e.begin(),e.end(),0);id[e]=0;E.push_back(e);vector<array<int,3>> r;bool big=false;
 for(size_t i=0;i<E.size()&&!big;i++){array<int,3> z;for(int j=0;j<3;j++){P y=mul(E[i],g[j]);auto it=id.find(y);if(it==id.end()){if((int)E.size()>=cap){big=true;break;}id[y]=E.size();z[j]=E.size();E.push_back(y);}else z[j]=it->second;}r.push_back(z);}
 if(big)continue;int N=E.size();int o[3];for(int j=0;j<3;j++)o[j]=ord(mul(g[(j+1)%3],g[(j+2)%3]));
 vector<int> so{o[0],o[1],o[2]};sort(so.begin(),so.end());if(so[0]<3)continue; // a commuting pair is easy
 vector<int> cc;for(int j=0;j<3;j++)cc.push_back(ord(mul(mul(g[j],g[(j+1)%3]),mul(g[j],g[(j+2)%3]))));sort(cc.begin(),cc.end());
 vector<int> key{N};key.insert(key.end(),so.begin(),so.end());key.insert(key.end(),cc.begin(),cc.end());if(!seen.insert(key).second)continue;
 vector<int> col(N,-1);col[0]=0;bool bip=true;{vector<int>q{0};while(q.size()){int x=q.back();q.pop_back();for(int j=0;j<3;j++){int y=r[x][j];if(col[y]<0){col[y]=!col[x];q.push_back(y);}else if(col[y]==col[x])bip=false;}}}
 int res[3];
 for(int k=0;k<3;k++){int A=(k+1)%3,B=(k+2)%3,K=o[k];vector<int> f(N,-1);int F=0;for(int s=0;s<N;s++)if(f[s]<0){int x=s;for(int i=0;i<K;i++){f[x]=F;x=r[x][A];f[x]=F;x=r[x][B];}F++;}
  vector<char> S(F,0);vector<int> mark(N,0);int stt=0;auto cyc=[&]{stt++;int q=0;for(int s=0;s<N;s++)if(mark[s]!=stt){q++;int x=s;do{mark[x]=stt;x=S[f[x]]?r[x][A]:r[x][B];mark[x]=stt;x=r[x][k];}while(x!=s);}return q;};
  int best=1e9;
  if(F<=14){for(long m=0;m<(1l<<F)&&best>1;m++){for(int i=0;i<F;i++)S[i]=m>>i&1;best=min(best,cyc());}}
  else{if(bip&&K%2){int p=cyc();if(p%2==0)best=2;} double lim=el()+8;double TT=.5;while(best>1&&el()<lim&&!(bip&&K%2&&best==2)){for(int i=0;i<F;i++)S[i]=R()&1;int cur=cyc();TT=.4+(R()%30)/10.;for(int it=0;it<60*F&&cur>1;it++){double T=TT*(1-it/(60.0*F))+.05;int i=R()%F;S[i]^=1;int q=cyc();if(q<=cur||exp((cur-q)/T)>(R()%100000)/1e5)cur=q;else S[i]^=1;}best=min(best,cur);}}
  res[k]=best;
  if(best>1){string why="?";P ab=mul(g[A],g[B]),bc=mul(g[B],g[k]);
   auto pw=[&](P p,int m){P x(n);iota(x.begin(),x.end(),0);while(m--)x=mul(x,p);return x;};
   for(int q=1;q<=K;q++)if(K%q==0){int K1=K/q;P t=pw(ab,K1);set<P> C;P x=pw(ab,0);for(int i=0;i<q;i++){C.insert(x);x=mul(x,t);}
     bool nor=true;for(int j=0;j<3;j++)if(!C.count(mul(mul(g[j],t),g[j])))nor=false;if(!nor)continue;
     int m=ord(bc);int in=0;P y=pw(ab,0);for(int i=0;i<m;i++){if(C.count(y))in++;y=mul(y,bc);}
     int n1=(N/q)/(2*m/in); if(bip&&K1%2&&n1%2==0&&K1>=1)why="parity q="+to_string(q);
     else if(why=="?"&&q>1)why="?normal q="+to_string(q)+" DC="+to_string(in)+" n'="+to_string(n1);}
   printf("BAD K=%d N=%d others %d %d bip=%d faces=%d best=%d %s\n",K,N,o[A],o[B],bip,F,best,why.c_str());fflush(stdout);}
auto&z=st[{K,bip,(F<=14)}];z[best>1]++;}
 tot++;int g1=(res[0]==1)+(res[1]==1)+(res[2]==1);if(g1==3)all3++;if(g1)some++;else{none++;if(0)printf("NONE N=%d orders %d %d %d best %d %d %d bip=%d\n",N,o[0],o[1],o[2],res[0],res[1],res[2],bip);fflush(stdout);}
}
printf("groups %ld some %ld all3 %ld none %ld\n",tot,some,all3,none);
for(auto&p:st)printf("|xy|=%d bip=%d small=%d ok=%d bad=%d\n",p.first[0],p.first[1],p.first[2],p.second[0],p.second[1]);}
