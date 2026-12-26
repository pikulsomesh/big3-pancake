// Shortest mixed rings (directed cycles of the hexagon digraph, not all a and not all b) in random groups with (ab)^3=1, X bipartite.
// For each shortest ring found: is every cycle joined by untouched hexagons? and the rerouting lemma for untouched points.
#include <bits/stdc++.h>
using namespace std; typedef vector<unsigned char> P;
mt19937 R; int rnd(int n){return R()%n;}
P mul(const P&x,const P&y){P z(x.size());for(size_t i=0;i<x.size();i++)z[i]=x[y[i]];return z;}
int main(int ac,char**av){int deg=atoi(av[1]),mx=atoi(av[2]);double sec=atof(av[3]);R.seed(atoi(av[4]));int mfix=ac>5?atoi(av[5]):0;
 auto t0=chrono::steady_clock::now();set<array<int,4>> done;long rings=0,bad=0,lem=0,lemtested=0,multi=0;int cases=0,small=0;map<string,int> note;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){
  int n=6+rnd(deg-5);P a(n),b(n),c(n);iota(a.begin(),a.end(),0);b=c=a;vector<int>o(n);iota(o.begin(),o.end(),0);shuffle(o.begin(),o.end(),R);
  // orbits of <a,b>: 3 points (natural), 6 points (regular), 2 points (sign), 1 point
  for(int i=0;i<n;){int k=rnd(8);if(k<4&&i+3<=n){swap(a[o[i]],a[o[i+1]]);swap(b[o[i+1]],b[o[i+2]]);i+=3;}
   else if(k<6&&i+6<=n){for(int j=0;j<6;j++){a[o[i+j]]=o[i+(j%2?j-1:j+1)];b[o[i+j]]=o[i+(j%2?(j+1)%6:(j+5)%6)];}i+=6;}
   else if(k<7&&i+2<=n){a[o[i]]=b[o[i]]=o[i+1];a[o[i+1]]=b[o[i+1]]=o[i];i+=2;}else i++;}
  shuffle(o.begin(),o.end(),R);int q=1+rnd(n/2);for(int i=0;i<q;i++){c[o[2*i]]=o[2*i+1];c[o[2*i+1]]=o[2*i];}
  if(a==b||a==c||b==c)continue;
  map<P,int> id;vector<P> el;P e(n);iota(e.begin(),e.end(),0);if(a==e||b==e)continue;id[e]=0;el.push_back(e);vector<array<int,3>> nb;vector<int> par{0};bool ok=true;
  for(size_t i=0;i<el.size()&&ok;i++){array<int,3> r;int k=0;for(auto*s:{&a,&b,&c}){P y=mul(el[i],*s);auto it=id.find(y);int j;if(it==id.end()){j=el.size();if(j>=mx){ok=false;break;}id[y]=j;el.push_back(y);par.push_back(!par[i]);}else{j=it->second;if(par[j]==par[i]){ok=false;break;}}r[k++]=j;}nb.push_back(r);}
  if(!ok)continue;int N=el.size();auto ord=[&](int x,int y){int g=0,k=0;do{g=nb[nb[g][x]][y];k++;}while(g);return k;};
  if(ord(0,1)!=3)continue;int m=ord(1,2),l=ord(0,2);if(m<3||l<3||(mfix&&m!=mfix)||N/(2*m)%2||N/(2*l)%2)continue;
  vector<int> pt(N,-1),hx(N,-1);int v=0,H=0;for(int g=0;g<N;g++){if(pt[g]<0){int x=g;do{pt[x]=v;x=nb[x][1];pt[x]=v;x=nb[x][2];}while(x!=g);v++;}if(hx[g]<0){int x=g;do{hx[x]=H;x=nb[x][0];hx[x]=H;x=nb[x][1];}while(x!=g);H++;}}
  if(pt[0]==pt[nb[0][0]])continue;
  auto step=[&](int g,int s){int x=s==0?nb[g][0]:s==1?nb[g][1]:nb[nb[nb[g][0]][1]][0];return x;}; // even to odd
  // all shortest mixed rings through the hexagon of 1, entered at 1 (G+ is transitive on even elements)
  vector<int> dist(N,1e9);{deque<int>Q{0};dist[0]=0;vector<vector<int>> rev(N);for(int g=0;g<N;g++)if(!par[g])for(int s=0;s<3;s++)rev[nb[step(g,s)][2]].push_back(g);while(Q.size()){int x=Q.front();Q.pop_front();for(int y:rev[x])if(dist[y]>N){dist[y]=dist[x]+1;Q.push_back(y);}}}
  vector<vector<int>> found;vector<int> w;vector<char> us(H);long nodes=0;
  function<void(int,int,int)> dfs=[&](int g,int left,int mask){if(found.size()>=40||++nodes>20000000)return;
    for(int s=0;s<3;s++){int x=nb[step(g,s)][2];int mk=mask|(1<<s);w.push_back(s);
      if(left==1){if(x==0&&mk!=1&&mk!=2)found.push_back(w);}
      else if(!us[hx[x]]&&dist[x]<=left-1){us[hx[x]]=1;dfs(x,left-1,mk);us[hx[x]]=0;}
      w.pop_back();}};
  int r=1;us[hx[0]]=1;for(;r<=60&&found.empty()&&nodes<20000000;r++)dfs(0,r,0);r--;if(found.empty()){note["gave up"]++;continue;}
  array<int,4> key{N,m,l,r};if(!done.insert(key).second)continue;cases++;if(r<=m)small++;
  bool good=false,goodk=false,hasab=false;for(auto&u:found){rings++;
    // 2-factor: start with b,c; toggle
    vector<array<char,3>> in(N,{0,1,1});int g=0;vector<char> ring(H);vector<int> touched(v);
    for(int s:u){int x=step(g,s);ring[hx[g]]=1;in[nb[x][2]][2]=in[x][2]=0;
      vector<int> cyc{g};int y=nb[g][0],k=1;while(y!=g){cyc.push_back(y);y=nb[y][k];k^=1;}
      int pos=find(cyc.begin(),cyc.end(),x)-cyc.begin();for(int i=0;i<6;i++)in[cyc[i]][0]=in[cyc[i]][1]=1;
      auto del=[&](int i,int j){int A=cyc[i%6],B=cyc[j%6];for(int k=0;k<2;k++)if(nb[A][k]==B)in[A][k]=in[B][k]=0;};
      for(int i=1;i<pos;i+=2)del(i,i+1);for(int i=pos+1;i<6;i+=2)del(i,i+1);
      g=nb[x][2];}
    for(int h=0;h<N;h++)if(!in[h][1]||!in[h][2])touched[pt[h]]=1;
    vector<int> cy(N,-1);int C=0;for(int h=0;h<N;h++)if(cy[h]<0){vector<int> st{h};cy[h]=C;while(st.size()){int x=st.back();st.pop_back();for(int k=0;k<3;k++)if(in[x][k]&&cy[nb[x][k]]<0){cy[nb[x][k]]=C;st.push_back(nb[x][k]);}}C++;}
    vector<int> uf(C);iota(uf.begin(),uf.end(),0);function<int(int)> f=[&](int x){return uf[x]==x?x:uf[x]=f(uf[x]);};
    for(int h=0;h<N;h++)if(!ring[hx[h]])uf[f(cy[h])]=f(cy[nb[h][0]]);
    int comp=0;for(int i=0;i<C;i++)comp+=f(i)==i;if(comp>1){bad++;printf("DISCONNECTED N=%d m=%d l=%d r=%d comps=%d cycles=%d word=",N,m,l,r,comp,C);for(int s:u)putchar("abB"[s]);puts("");}
    set<int> tc;for(int h=0;h<N;h++)if(touched[pt[h]])tc.insert(cy[h]);if(tc.size()>1){multi++;if(r>m)note["r>m and several loop cycles"]++;}
    { // sharper statement: Q minus the ring connected, no chord; letter aba present; reduced system inconsistent
      bool ab=false;for(int s:u)ab|=s==2;
      vector<int> q(H);iota(q.begin(),q.end(),0);function<int(int)> F=[&](int x){return q[x]==x?x:q[x]=F(q[x]);};
      set<int> rc;{int g=0;for(int s:u){int x=step(g,s);rc.insert(x);g=nb[x][2];}}
      bool chord=false;for(int h=0;h<N;h++)if(par[h]){int A=hx[h],B=hx[nb[h][2]];if(!ring[A]&&!ring[B])q[F(A)]=F(B);if(ring[A]&&ring[B]&&!rc.count(h))chord=true;}
      int k=0;for(int i=0;i<H;i++)if(!ring[i]&&F(i)==i)k++;
      string t=ab?"with aba: ":"without aba: ";note[t+"rings"]++;if(k!=1)note[t+"hexagons off the ring not connected"]++;if(chord)note[t+"chord"]++;
      good|=ab&&k==1&&!chord;goodk|=ab&&k==1;hasab|=ab;}
    // (good: some ring found here has the letter aba, does not separate the hexagons and has no chord)
    if(r>max(l,m)){note["R: rings with r>max(l,m)"]++;bool ab=false;for(int s:u)ab|=s==2;if(!ab)note["R: no aba"]++;
      // runs of the ring on each D-face and each l-face
      set<int> arcs;int g=0;for(int s:u){int x=step(g,s);arcs.insert(x);g=nb[x][2];}
      for(int t=0;t<2;t++){bool two=false,badgap=false;vector<char> sn(N);for(int q=0;q<N;q++)if(!par[q]&&!sn[q]){vector<int> ex;int x=q;do{sn[x]=1;int y=nb[x][t?0:1];ex.push_back(y);x=nb[y][2];}while(x!=q);
          int k=ex.size(),runs=0;bool allr=true;for(int i=0;i<k;i++){bool on=ring[hx[ex[i]]];allr&=on;if(on&&!arcs.count(ex[i]))runs++;}
          if(runs>1)two=true;}
        if(two)note[t?"R: some l-face with 2 runs":"R: some D-face with 2 runs"]++;}
      if(comp>1)note["R: DISCONNECTED"]++;}
    if(r>m){lemtested++;vector<set<int>> at(v);for(int h=0;h<N;h++)if(ring[hx[h]]&&!touched[pt[h]])at[pt[h]].insert(hx[h]);for(auto&x:at)if(x.size()>1){lem++;break;}}
  }
  note[good?"case: a ring with aba, not separating, no chord":goodk?"case: a ring with aba, not separating, always a chord":hasab?"case: SEPARATING":"case: no shortest ring found has aba"]++;}

 printf("cases %d (r<=m: %d) rings %ld disconnected %ld | r>m rings %ld, untouched point with >1 ring hexagon %ld | rings leaving several loop cycles %ld\n",cases,small,rings,bad,lemtested,lem,multi);for(auto&x:note)printf("%s: %d\n",x.first.c_str(),x.second);}
