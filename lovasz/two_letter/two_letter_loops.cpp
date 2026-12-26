// Usage: degree, max order, seconds, seed, only this |bc| (0 = any), extra steps. Prints cases where some loop found is bad or none is found.
// Loops a s1 a s2 ..., s in {b,c}, with distinct points and both letters. Does the forest of untouched triples exist
// after contracting Z1 (b-points) and Z2 (c-points) to two points (length odd) or all to one (length even)?
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char>P;typedef unsigned long long U;mt19937_64 R;const U M=2147483647;int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
U pw(U a,U e){U r=1;for(;e;e>>=1,a=a*a%M)if(e&1)r=r*a%M;return r;}
int rk(vector<vector<U>>&A){int n=A.size(),r=0;for(int c=0;c<n&&r<n;c++){int p=r;while(p<n&&!A[p][c])p++;if(p==n)continue;swap(A[p],A[r]);U i=pw(A[r][c],M-2);for(int k=r+1;k<n;k++)if(A[k][c]){U f=M-A[k][c]*i%M;for(int j=c;j<n;j++)A[k][j]=(A[k][j]+f*A[r][j])%M;}r++;}return r;}
int main(int C,char**V){int dg=atoi(V[1]),cap=atoi(V[2]);double T0=atof(V[3]);R.seed(atoi(V[4]));int mf=atoi(V[5]),extra=atoi(V[6]);auto t0=chrono::steady_clock::now();set<array<int,3>>seen;map<string,int>st;
 auto el_=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 while(el_()<T0){int n=6+rnd(dg-5);P a(n),b,c;iota(a.begin(),a.end(),0);b=c=a;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}
  shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}
  if(a==b||a==c||b==c)continue;P e(n);iota(e.begin(),e.end(),0);
  map<P,int>id;vector<P>el{e};id[e]=0;vector<array<int,3>>nb;vector<int>par{0};bool ok=true;P*g3[3]={&a,&b,&c};
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3>r;for(int k=0;k<3;k++){P y=mul(el[i],*g3[k]);auto it=id.find(y);if(it==id.end()){if((int)el.size()>=cap){ok=false;break;}it=id.emplace(y,el.size()).first;el.push_back(y);par.push_back(!par[i]);}else if(par[it->second]==par[i]){ok=false;break;}r[k]=it->second;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();auto ord=[&](int x,int y){int g=0,k=0;do{g=nb[nb[g][x]][y];k++;}while(g);return k;};
  if(ord(0,1)!=3)continue;int m=ord(1,2),l=ord(0,2);if(m<5||l<5||(mf&&m!=mf)||N/(2*m)%2||N/(2*l)%2)continue;if(!seen.insert({N,m,l}).second)continue;
  vector<int>pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(v>700||pt[0]==pt[nb[0][0]])continue;
  vector<array<int,3>>tr(H,{-1,-1,-1});for(int g=0;g<N;g++)for(int&z:tr[hx[g]]){if(z==pt[g])break;if(z<0){z=pt[g];break;}}
  set<int>nbh;for(int g=0;g<N;g++)if(pt[g]==0)nbh.insert(pt[nb[g][0]]);int d=nbh.size();
  // enumerate loops by length: start at 0, step x -> x a s
  int cnt=0,good=0,len=0,fl=0,dgood=0;string firstgood,firstbad;long nodes=0;vector<int>w;vector<char>us(v);
  vector<int>dist(N,99);{deque<int>Q{0};dist[0]=0;while(Q.size()){int y=Q.front();Q.pop_front();for(int s=1;s<3;s++){int x=nb[nb[y][s]][0];if(dist[x]>98){dist[x]=dist[y]+1;Q.push_back(x);}}}}
  auto test=[&]{vector<int>lab(v,-1);vector<char>bl(H);int g=0,L=w.size();for(int s:w){int x=nb[g][0];bl[hx[g]]=1;lab[pt[x]]=(L%2&&s==2)?1:0;int y=nb[x][s];bl[hx[x]]=bl[hx[y]]=1;g=y;}
    int k=L%2?2:1;for(int i=0;i<v;i++)if(lab[i]<0)lab[i]=k++;int D=k-1;vector<vector<U>>A(D,vector<U>(D));
    for(int h=0;h<H;h++)if(!bl[h]){int p=lab[tr[h][0]],q=lab[tr[h][1]],r=lab[tr[h][2]];if(p==q||q==r||p==r)continue;U t=1+R()%(M-1);
      // (e_q-e_p)^(e_r-e_p), coordinate of label 0 dropped
      vector<pair<int,int>>u{{q,1},{p,-1}},z{{r,1},{p,-1}};for(auto&i:u)for(auto&j:z)if(i.first&&j.first&&i.first!=j.first){U c=i.second*j.second>0?t:M-t;auto&x=A[i.first-1][j.first-1];x=(x+c)%M;auto&y=A[j.first-1][i.first-1];y=(y+M-c)%M;}}
    return D-rk(A);};
  int found=0;function<void(int,int,int)>dfs=[&](int g,int left,int mk){if(cnt>=40||++nodes>3000000)return;int x=nb[g][0];if(us[pt[x]])return;us[pt[x]]=1;for(int s=1;s<3;s++){int y=nb[x][s];w.push_back(s);if(left==1){if(y==0&&(mk|s)==3){cnt++;found=1;int def=test();if(!def)good++;string z;for(int i:w)z+="abc"[i];(def?firstbad:firstgood)=z+"("+to_string(def)+")";}}else if(dist[y]<=left-1)dfs(y,left-1,mk|s);w.pop_back();}us[pt[x]]=0;};
  int L=3,L0=0;for(;L<=40&&nodes<3000000;L++){dfs(0,L,0);if(cnt&&!L0)L0=L;if(L0&&(good||L>=L0+extra))break;}
  string k=string(d==2*m?(v>=2*d?"[overlap 1] ":"[overlap 1, v<2d] "):d==m?"[overlap 2] ":"[overlap >2] ")+(!cnt?"no loop found":good?(L==L0?"good among shortest":"good, longer by "+to_string(L-L0)):"NONE GOOD");if(nodes>=3000000)k+=" (stopped early)";st[k]++;
  if(good<cnt||!good||L!=L0)printf("N=%d m=%d l=%d v=%d d=%d L0=%d L=%d loops %d good %d %s | %s\n",N,m,l,v,d,L0,L,cnt,good,firstgood.c_str(),firstbad.c_str());else st["loops tested"]+=cnt,st["loops good"]+=good;
 }
 for(auto&x:st)printf("## %s: %d\n",x.first.c_str(),x.second);}
