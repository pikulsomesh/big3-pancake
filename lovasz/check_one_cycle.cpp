// Check of ONE_CYCLE.md: random groups with (ab)^3 = 1 and bipartite X, in both roles of a and b, whenever |G|/2|bc| is even.
// Compares the number of cycles left by toggling (abac)^k, counted by walking, with the formula gcd(k, 1 + u' - u),
// and checks that it is 1 when |ac| is odd, that no point is of both kinds, and that the points number 2k/h.
// Usage: check_one_cycle degree max_order seconds seed 0|1   (0 = permutations, 1 = signed permutations)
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
      map<P,int>pw;P x=one();for(int i=0;i<k;i++)pw[x]=i,x=mul(x,t);
      // least j, j' with (bc)^j in <t>, a(cb)^j' a in <t>
      int u=0,u2=0,h=0,h2=0;P z=one();for(int j=1;j<=m;j++){z=mul(z,mul(bb,c));if(pw.count(z)){u=pw[z];h=m/j;break;}}
      z=one();for(int j=1;j<=m;j++){z=mul(z,mul(c,bb));P y=mul(mul(aa,z),aa);if(pw.count(y)){u2=pw[y];h2=m/j;break;}}
      int want=__gcd(k,abs(1+u2-u));
      vector<int>D(N,-1);int pts=0;for(int i=0;i<N;i++)if(D[i]<0){int y=i;do{D[y]=pts;y=nb[y][B];D[y]=pts;y=nb[y][2];}while(y!=i);pts++;}
      vector<array<int,2>>F(N,{B,2});set<int>Z1,Z2;int y=0,touched=0;bool ok=true;
      for(int i=0;i<2*k;i++){int s=i%2?2:B,q=nb[y][A],w=nb[q][s];for(int e:{q,w}){int&f=F[e][s==B?0:1];if(f==A||F[e][0]==A||F[e][1]==A)ok=false;f=A;touched++;}(s==2?Z1:Z2).insert(D[w]);y=w;}
      bool both=false;for(int p:Z1)both|=Z2.count(p);
      vector<char>vis(N);int cyc=0;for(int i=0;i<N;i++)if(!vis[i]&&(Z1.count(D[i])||Z2.count(D[i]))){cyc++;int y=i,s=0;do{vis[y]=1;int e=F[y][s];y=nb[y][e];s=F[y][0]==e;}while(y!=i);}
      bool good=ok&&y==0&&!both&&cyc==want&&(int)Z1.size()==k/h&&(int)Z2.size()==k/h2&&h2%h==0&&(l%2==0||(cyc==1&&h==h2));
      string key=string(good?"agrees":"DISAGREES")+", |ac| "+(l%2?"odd":"even")+", "+(cyc==1?"one cycle":"several cycles")+(h2>1?", repeated points":", distinct points");
      T[key]++;if(!good||cyc>1)printf("%d m=%d l=%d k=%d h=%d h'=%d cycles=%d formula=%d both=%d\n",N,m,l,k,h,h2,cyc,want,both);
    }
  }
  for(auto&t:T)printf("SUM %-60s %ld\n",t.first.c_str(),t.second);
}
