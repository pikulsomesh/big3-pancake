// Groups with (ab)^3 = 1 in which ab commutes with c(ab)c (third family of SHORT_RELATIONS.md).
// Looks for a Hamilton cycle by local changes and walks it. usage: max order, seconds, seed, points
// A piece is a coset of <ab, c>, with 9 c-edges between 3 even and 3 odd half-hexagons. One c-edge at each
// half-hexagon is left out: six choices per piece. The edges inside the hexagons are then determined.
#include <bits/stdc++.h>
using namespace std;
typedef vector<unsigned char> P;
mt19937 rng;
P mul(const P&x,const P&y){P r(x.size());for(size_t i=0;i<x.size();i++)r[i]=y[x[i]];return r;}
int main(int argc,char**argv){
  size_t maxOrder=atoi(argv[1]);double secs=atof(argv[2]);rng.seed(atoi(argv[3]));int nmax=atoi(argv[4]);
  auto t0=chrono::steady_clock::now();auto elapsed=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
  set<array<int,4>> seen;int found=0,failed=0;
  while(elapsed()<secs){
    int n=5+rng()%(nmax-4);P id(n),u(n),c(n),t(n);iota(id.begin(),id.end(),0);u=c=t=id;
    // orbits of <u,c>: 1, 2, 3 (u and cuc equal or one of them trivial needs 6), 9
    vector<int> p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),rng);int i=0;
    while(i<n){int k=rng()%6;int*q=&p[i];
      if(k==0){i++;}
      else if(k==1&&i+2<=n){c[q[0]]=q[1];c[q[1]]=q[0];i+=2;}
      else if(k==2&&i+3<=n){for(int j=0;j<3;j++)u[q[j]]=q[(j+1)%3];if(rng()%2){c[q[0]]=q[1];c[q[1]]=q[0];}i+=3;}
      else if((k==3||k==4)&&i+6<=n){int z=rng()%3;for(int j=0;j<3;j++){u[q[j]]=q[(j+1)%3];if(z)u[q[3+j]]=q[3+(j+z)%3];c[q[j]]=q[3+j];c[q[3+j]]=q[j];}i+=6;}
      else if(k==5&&i+9<=n){for(int x=0;x<3;x++)for(int y=0;y<3;y++){u[q[3*x+y]]=q[3*((x+1)%3)+y];c[q[3*x+y]]=q[3*y+x];}i+=9;}}
    // t inverts u
    vector<array<int,3>> cyc;vector<int> fix;for(int x=0;x<n;x++){if(u[x]==x)fix.push_back(x);else if(x<u[x]&&x<u[u[x]])cyc.push_back({x,u[x],u[u[x]]});}
    shuffle(cyc.begin(),cyc.end(),rng);shuffle(fix.begin(),fix.end(),rng);
    for(size_t j=0;j<cyc.size();){int r=rng()%3;if(j+1<cyc.size()&&rng()%4){for(int e=0;e<3;e++){int x=cyc[j][e],y=cyc[j+1][(r+3-e)%3];t[x]=y;t[y]=x;}j+=2;}
      else{for(int e=0;e<3;e++)t[cyc[j][e]]=cyc[j][(r+3-e)%3];j++;}}
    for(size_t j=0;j+1<fix.size();j+=2)if(rng()%4){t[fix[j]]=fix[j+1];t[fix[j+1]]=fix[j];}
    P v=mul(mul(c,u),c);if(u==id||c==id||t==id||mul(u,v)!=mul(v,u)||mul(mul(t,u),t)!=mul(u,u))continue;
    P a=mul(t,u),b=mul(a,u);                       // ab = u, aba = t (checked below)
    if(mul(a,b)!=u||mul(mul(a,b),a)!=t||mul(a,a)!=id||mul(b,b)!=id||a==c||b==c)continue;
    P*g[3]={&a,&b,&c};map<P,int> ix;vector<P> el{id};ix[id]=0;vector<array<int,3>> nb;bool big=false;
    for(size_t h=0;h<el.size()&&!big;h++){array<int,3> r;for(int s=0;s<3;s++){P y=mul(el[h],*g[s]);auto it=ix.emplace(y,el.size());if(it.second)el.push_back(y);r[s]=it.first->second;}nb.push_back(r);big=el.size()>maxOrder;}
    if(big)continue;int N=el.size();
    auto ord=[&](int s,int s2){int x=0,k=0;do{x=nb[nb[x][s]][s2];k++;}while(x);return k;};
    vector<int> col(N,-1);col[0]=0;bool bip=true;for(int h=0;h<N;h++)for(int s=0;s<3;s++){int y=nb[h][s];if(col[y]<0)col[y]=1-col[h];else if(col[y]==col[h])bip=false;}
    if(!bip)continue;
    array<int,4> key{N,ord(1,2),ord(0,2),0};{int x=0;do{for(int s:{0,1,0,2})x=nb[x][s];key[3]++;}while(x);}
    if(!seen.insert(key).second)continue;
    auto U=[&](int x){return nb[nb[x][0]][1];};auto V=[&](int x){return nb[U(nb[x][2])][2];};
    // pieces: x u^i v^j (even) and its c-neighbour
    vector<int> done(N,0);vector<array<int,9>> pc;bool ok=true;
    for(int x=0;x<N&&ok;x++)if(!col[x]&&!done[x]){array<int,9> q;int y=x;for(int i=0;i<3;i++){int z=y;for(int j=0;j<3;j++){q[3*i+j]=z;if(done[z]++)ok=false;z=V(z);}y=U(y);}pc.push_back(q);}
    // the subgroup <ab, cabc> must have order 9 and not contain more of <ab, c>
    if(!ok||pc.size()*18!=(size_t)N){printf("|G|=%d |bc|=%d |ac|=%d: small case, skipped\n",N,key[1],key[2]);continue;}
    int m=pc.size();static const int pm[6][3]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{2,1,0},{1,0,2}};
    vector<int> st(m);for(int&s:st)s=rng()%6;vector<char> om(N);
    // colour left out at each vertex: c if omitted, otherwise the unused hexagon edge
    vector<int> out(N);
    auto count=[&]{fill(om.begin(),om.end(),0);for(int w=0;w<m;w++)for(int i=0;i<3;i++){int x=pc[w][3*i+pm[st[w]][i]];om[x]=om[nb[x][2]]=1;}
      for(int x=0;x<N;x++){if(om[x]){out[x]=2;continue;}
        // walk along the hexagon with a, then b, ... to the first omitted corner; an even number of corners
        // between x and it means that x is matched the other way
        int y=x,k=0,s=0;while(!om[y]){y=nb[y][s];s=1-s;k++;}out[x]=(k%2==0)?0:1;}
      for(int x=0;x<N;x++){int y=nb[x][out[x]];if(out[y]!=out[x]){puts("ERROR: not a 2-factor");exit(1);}}
      vector<char> vis(N,0);int cy=0;for(int x=0;x<N;x++)if(!vis[x]){cy++;int y=x,last=-1;do{vis[y]=1;int s=0;while(s==out[y]||s==last)s++;y=nb[y][s];last=s;}while(y!=x);}return cy;};
    int cur=count();long it=0,cap=max(2000L,(long)(6e7/N));for(;it<cap&&cur>1;it++){int w=rng()%m,o=st[w];st[w]=rng()%6;int k=count();if(k<=cur)cur=k;else st[w]=o;}
    if(cur==1)found++;else failed++;
    printf("|G|=%d |bc|=%d |ac|=%d |abac|=%d pieces=%d: %s after %ld changes\n",N,key[1],key[2],key[3],m,cur==1?"Hamilton cycle walked":"NOT FOUND",it);
  }
  printf("total: found %d, not found %d\n",found,failed);
}
