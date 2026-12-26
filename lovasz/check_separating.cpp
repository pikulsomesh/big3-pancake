// Notes: FOREST_STEPS.md. For the loop (abac)^k: number of regions of the surface cut along the loop (sep), distinct points
// (simple), no triple with exactly two points on the loop (z1), and the components of the points off the loop.
// Usage: [ODD=1] check_separating degree max_order seconds seed 0|1   (ODD=1: only |ac| and |bc| both odd)
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> P;
mt19937_64 R; int n; bool sg;
P mul(const P&x,const P&y){P r(n);for(int i=0;i<n;i++)r[i]=x[y[i]];return r;}
P one(){P r(n);iota(r.begin(),r.end(),0);return r;}
int ord(const P&p){P x=p;int k=1;while(x!=one())x=mul(x,p),k++;return k;}
P rinv(){
  int h=sg?n/2:n;P s(h),t(h);iota(s.begin(),s.end(),0);iota(t.begin(),t.end(),0);shuffle(s.begin(),s.end(),R);
  int k=R()%(h/2+1);for(int i=0;i<k;i++)swap(t[s[2*i]],t[s[2*i+1]]);
  if(!sg)return t;
  P r(n);for(int i=0;i<h;i++)if(t[i]>=i){int f=R()&1,j=t[i];r[i]=j+f*h;r[j+f*h]=i;r[i+h]=j+(1-f)*h;r[j+(1-f)*h]=i+h;}
  return r;
}
int main(int,char**v){
  n=atoi(v[1]);size_t mx=atoi(v[2]);double lim=atof(v[3]);R.seed(atoi(v[4]));sg=atoi(v[5]);
  set<vector<int>>seen;map<string,long>T;auto t0=clock();
  while((clock()-t0)/1e6<lim){
    P a=rinv(),b=rinv(),c=rinv();
    if(a==one()||b==one()||c==one()||c==a||c==b||a==b||ord(mul(a,b))!=3)continue;
    if(getenv("ODD")&&(ord(mul(b,c))%2==0||ord(mul(a,c))%2==0))continue;
    map<P,int>ix{{one(),0}};vector<P>el{one()};vector<array<int,3>>nb;bool big=false;
    for(size_t i=0;i<el.size()&&!big;i++){array<int,3>z;int s=0;
      for(const P*g:{&a,&b,&c}){P r=mul(el[i],*g);auto it=ix.emplace(r,el.size());if(it.second)el.push_back(r);z[s++]=it.first->second;}
      nb.push_back(z);big=el.size()>mx;}
    if(big)continue;
    int N=el.size();vector<int>side(N,-1),Q{0};side[0]=0;bool bip=true;
    for(size_t i=0;i<Q.size();i++)for(int y:nb[Q[i]]){if(side[y]<0)side[y]=1-side[Q[i]],Q.push_back(y);else if(side[y]==side[Q[i]])bip=false;}
    if(!bip)continue;
    for(int A=0;A<2;A++){
      int B=1-A;const P&aa=A?b:a,&bb=A?a:b;
      int m=ord(mul(bb,c)),l=ord(mul(aa,c));if(N/2/m%2)continue;
      P t=mul(mul(aa,bb),mul(aa,c));int k=ord(t);if(!seen.insert({N,m,l,k}).second)continue;
      vector<int>D(N,-1);int pts=0;for(int i=0;i<N;i++)if(D[i]<0){int y=i;do{D[y]=pts;y=nb[y][B];D[y]=pts;y=nb[y][2];}while(y!=i);pts++;}
      vector<array<int,2>>F(N,{B,2});set<int>Z1,Z2;int y=0,touched=0;bool ok=true;
      for(int i=0;i<2*k;i++){int s=i%2?2:B,q=nb[y][A],w=nb[q][s];for(int e:{q,w}){int&f=F[e][s==B?0:1];if(f==A||F[e][0]==A||F[e][1]==A)ok=false;f=A;touched++;}(s==2?Z1:Z2).insert(D[w]);y=w;}

      set<int>Z=Z1;Z.insert(Z2.begin(),Z2.end());vector<int>f(pts);iota(f.begin(),f.end(),0);function<int(int)>g=[&](int x){while(f[x]!=x)x=f[x]=f[f[x]];return x;};
      for(int i=0;i<N;i++){int p=D[i],q=D[nb[i][A]];if(!Z.count(p)&&!Z.count(q))f[g(p)]=g(q);}
      // does the closed curve W separate the surface? two halves of each chamber, cut along the edges of W
      vector<char>onW(N,0);{int y=0;for(int i=0;i<2*k;i++){int q=nb[y][A];onW[y]=onW[q]=1;y=nb[q][i%2?2:B];}}
      vector<int>ff(2*N);iota(ff.begin(),ff.end(),0);function<int(int)>gg=[&](int x){while(ff[x]!=x)x=ff[x]=ff[ff[x]];return x;};
      auto un=[&](int x,int y){ff[gg(x)]=gg(y);};
      for(int i=0;i<N;i++){un(2*i,2*nb[i][A]);un(2*i,2*nb[i][B]);un(2*i+1,2*nb[i][A]+1);un(2*i+1,2*nb[i][2]+1);if(!onW[i])un(2*i,2*i+1);}
      int reg=0;for(int i=0;i<2*N;i++)reg+=gg(i)==i;
      bool simple=(int)Z.size()==2*k;map<int,int>tz;bool z1=true;for(int i=0;i<N;i++){set<int>q{D[i],D[nb[i][A]],D[nb[nb[i][B]][A]]};int c=0;for(int x:q)c+=Z.count(x);if(c==2)z1=false;}
      map<int,int>sz;for(int i=0;i<pts;i++)if(!Z.count(i))sz[g(i)]++;map<int,int>h;int odd=0;for(auto&q:sz)h[q.second]++,odd+=q.second&1;
      string ds;for(auto&q:h)ds+=" "+to_string(q.first)+"x"+to_string(q.second);
      printf("R sep=%d simple=%d z1=%d N=%d m=%d l=%d k=%d v=%d Z=%d A=%d oddcomps=%d par=%d%d comps:%s\n",reg,simple,z1,N,m,l,k,pts,(int)Z.size(),A,odd,m&1,l&1,ds.c_str());
    }
  }
  for(auto&t:T)printf("SUM %-60s %ld\n",t.first.c_str(),t.second);
}
