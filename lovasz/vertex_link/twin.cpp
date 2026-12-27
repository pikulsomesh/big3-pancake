// class 3j=2: test and build Hamilton cycles.  stdin lines: m n  perm_a perm_b perm_r.  args: limG limV build(0/1)
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; typedef unsigned long long u64; typedef long long ll;
const ll PR=2147483629LL; mt19937_64 rng(5);
ll pw(ll a,ll e){ll r=1;a%=PR;while(e){if(e&1)r=r*a%PR;a=a*a%PR;e>>=1;}return r;}
int main(int c_,char**v_){ size_t LG=atoi(v_[1]); int LV=atoi(v_[2]); bool build=atoi(v_[3]);
 string line; set<string> seen; map<string,int> cnt;
 while(getline(cin,line)){ istringstream is(line); int m,n; if(!(is>>m>>n))continue; V p[3]; for(auto&q:p){q.resize(n);for(int&x:q)is>>x;}
  if(p[0]==p[2]){continue;}
  map<V,int> id; vector<V> el; V e(n); iota(e.begin(),e.end(),0); id[e]=0; el.push_back(e); vector<array<int,3>> C; bool big=false;
  for(size_t i=0;i<el.size()&&!big;i++){ array<int,3> t; for(int k=0;k<3;k++){ V q(n); for(int x=0;x<n;x++) q[x]=p[k][el[i][x]]; // left-mult variant: element acts, consistent Cayley graph
      auto it=id.find(q); if(it==id.end()){ if(el.size()>=LG){big=true;break;} it=id.emplace(q,el.size()).first; el.push_back(q);} t[k]=it->second;} C.push_back(t);}
  if(big){cnt["big"]++;continue;} int G=el.size();
  V col(G,-1); col[0]=0; bool bip=true; {V st{0}; while(st.size()){int g=st.back();st.pop_back(); for(int k=0;k<3;k++){int h=C[g][k]; if(col[h]<0){col[h]=1-col[g];st.push_back(h);} else if(col[h]==col[g])bip=false;}}}
  if(!bip){cnt["nonbip"]++;continue;} if(m%2||m%3==0){cnt["m"]++;continue;}
  int v=G/(2*m); if(G%(2*m)){cnt["order"]++;continue;} if(v%2){cnt["vodd"]++;continue;}
  if(v>LV){cnt["bigV"]++;continue;}
  auto A=[&](int g){return C[g][0];}; auto B=[&](int g){return C[g][1];}; auto R=[&](int g){return C[g][2];};
  auto Cc=[&](int g){return R(B(R(B(R(g)))));};
  V pt(G,-1); int np=0; for(int g=0;g<G;g++) if(pt[g]<0){int h=g; do{pt[h]=np; h=B(h); pt[h]=np; h=R(h);}while(h!=g); np++;}
  if(np!=v){cnt["badm"]++;continue;}
  vector<vector<char>> adj(v,vector<char>(v,0)); for(int g=0;g<G;g++) adj[pt[g]][pt[A(g)]]=1;
  int d=0; for(int x=0;x<v;x++) d+=adj[0][x]; if(d!=m||adj[0][0]){cnt["notsimple"]++;continue;}
  // face length and codegrees
  int l=0; {int g=0; do{g=Cc(A(g));l++;}while(g);}
  int J=0,J1=0; map<int,int> spec; for(int u=1;u<v;u++){int s=0; for(int x=0;x<v;x++) s+=adj[0][x]&&adj[u][x]; if(adj[0][u])J1=max(J1,s); else {J=max(J,s);spec[s]++;}}
  int mu2=0; {set<V> Es; vector<int> es; int g=0; do{es.push_back(g);Es.insert(el[g]);g=A(g);es.push_back(g);Es.insert(el[g]);g=Cc(g);}while(g); for(int g:es){V q(n);const V&bb=p[1]; for(int x=0;x<n;x++)q[x]=bb[el[g][bb[x]]]; mu2+=Es.count(q);} }
  string sg="mu'"+to_string(mu2)+","+to_string(G)+","+to_string(m)+",v"+to_string(v)+",J"+to_string(J)+",J1="+to_string(J1)+",l"+to_string(l);
  if(seen.count(sg)){cnt["dup"]++;continue;} seen.insert(sg);
  // w = point of flag 0. ccw order around w: corners: flags 0..; spoke flags s_i = (rb)^i. neighbor of flag g: pt[A(g)].
  // orientation: even flags g = 'start side' ; e_i edge of flag f_i, f_i even, corner i = {f_i, b f_i}, r b f_i = f_{i+1}
  auto nxt=[&](int f){return R(B(f));};
  V f(m); f[0]=0; for(int i=1;i<m;i++) f[i]=nxt(f[i-1]); // even flags at w, z_i=pt[A(f_i)]
  // at z0: edge to w: flag even at z0 on edge z0w : A(f0) is odd, r of it even -> h0=R(A(f0))
  V h(m); h[0]=R(A(f[0])); for(int i=1;i<m;i++) h[i]=nxt(h[i-1]);
  V x(m); for(int i=0;i<m;i++) x[i]=pt[A(h[i])];
  bool ok0 = x[0]==pt[0] && ((x[1]==pt[A(f[m-1])]&&x[m-1]==pt[A(f[1])]) );
  int njs=0,good=0,built=0; V T; for(int u=1;u<v;u++){bool e=true; for(int y=0;y<v&&e;y++) if(adj[0][y]!=adj[u][y])e=false; if(e)T.push_back(u);} 
  if(T.size()!=1){printf("%s twins=%zu skip\n",sg.c_str(),T.size()+1);continue;} int U=T[0];
  // positions: u must be e_{m/2} at z0
  if(x[m/2]!=U) printf("twin position unexpected\n");
  { vector<char> Z(v,0); Z[U]=1; Z[pt[0]]=1; for(int i=0;i<m;i++) Z[pt[A(f[i])]]=1; njs=1; int j=0;
    int nv=1; V ix(v,0); for(int u=0;u<v;u++) if(!Z[u]) ix[u]=nv++; int N=nv-1; // node 0 grounded
    vector<array<int,4>> TT; for(int g=0;g<G;g++) if(!col[g]){ int g2=B(A(g)),g3=B(A(g2)); if(g<g2&&g<g3){ int P=pt[g],Q=pt[g2],S=pt[g3]; if(Z[P]+Z[Q]+Z[S]<=1) TT.push_back({g,ix[P],ix[Q],ix[S]});} }
    vector<vector<ll>> M(N+1,vector<ll>(N+1,0)); // form with ground
    for(auto&t:TT){ ll w=rng()%PR; int q[3]={t[1],t[2],t[3]}; for(int k=0;k<3;k++){int s=q[k],u=q[(k+1)%3]; M[s][u]=(M[s][u]+w)%PR; M[u][s]=(M[u][s]+PR-w)%PR;} }
    // inverse of M[1..N][1..N]
    int rk=0; vector<vector<ll>> W; if(N){ W.assign(N,vector<ll>(2*N,0)); for(int i=0;i<N;i++){for(int k=0;k<N;k++)W[i][k]=M[i+1][k+1];W[i][N+i]=1;}
     for(int c=0;c<N;c++){int q=rk;while(q<N&&!W[q][c])q++; if(q==N)continue; swap(W[q],W[rk]); ll iv=pw(W[rk][c],PR-2); for(auto&y:W[rk])y=y*iv%PR; for(int i=0;i<N;i++)if(i!=rk&&W[i][c]){ll k=PR-W[i][c];for(int s=0;s<2*N;s++)if(W[rk][s])W[i][s]=(W[i][s]+k*W[rk][s])%PR;} rk++;} }
    if(rk<N) {printf("rank %d of %d\n",rk,N);break;} good++;
    if(!build) break;
    // dual form Bf on functionals e_i-e_0: Bf[i][k]=inv
    vector<vector<ll>> D(N+1,vector<ll>(N+1,0)); for(int i=0;i<N;i++)for(int k=0;k<N;k++)D[i+1][k+1]=W[i][N+k];
    V F; vector<ll> al(N+1),be(N+1); size_t s0=0; shuffle(TT.begin(),TT.end(),rng); for(int left=N;left>0;left-=2){ bool fd=false; for(;s0<TT.size();s0++){auto&t=TT[s0]; int a=t[1],b=t[2],c=t[3]; ll val=(D[b][c]-D[b][a]-D[a][c]+D[a][a])%PR; if(val<0)val+=PR; if(val<0)val+=PR; if(!val)continue; fd=true; F.push_back(t[0]);
        for(int k=0;k<=N;k++){al[k]=(D[k][b]-D[k][a]+PR)%PR; be[k]=(D[k][c]-D[k][a]+PR)%PR;} // D(k,alpha),D(k,beta)
        ll iv=pw(val,PR-2); for(int i=0;i<=N;i++)if(al[i]||be[i]){ll p1=al[i]*iv%PR,p2=be[i]*iv%PR; for(int k=0;k<=N;k++){ // D'(i,k)=D - [D(i,al)D(be,k)-D(i,be)D(al,k)]/(D(be,al))...
             D[i][k]=(D[i][k]+ (PR-p1*be[k]%PR)+p2*al[k])%PR; }}
        s0++; break;} if(!fd){break;} }
    if((int)F.size()*2!=N){printf("select fail %zu %d\n",F.size(),N);continue;}
    // build 2-factor
    vector<array<int,2>> nb(G); for(int g=0;g<G;g++) nb[g]={B(g),Cc(g)};
    auto rem=[&](int g,int o,int nw){ for(int&k:nb[g]) if(k==o){k=nw;return true;} return false;}; bool bad=false;
    auto hex=[&](int g){ V u; int k=g; for(int i=0;i<3;i++){u.push_back(k);k=A(k);u.push_back(k);k=B(k);} for(int y:u) if(!rem(y,B(y),A(y))) bad=true; };
    { // face: a-edges on outer triangles of z_i z_{i+1}: flag at z_i: from w-corner: B(f) .. outer flag q = R A? 
      // corner i of w: triangle w z_i z_{i+1}; flag at z_i on edge z_i z_{i+1} in that triangle: B(A(f_i)); outer: R of it
      int q=R(B(A(f[0]))); int k=q; int len=0; V as,cs; do{ as.push_back(k); int y=A(k); cs.push_back(y); k=Cc(y); len++; }while(k!=q&&len<=2*m);
      if(len!=m)bad=true; for(int i=0;i<len;i++){ int y=cs[i],z=Cc(y); if(!rem(y,z,A(y)))bad=true; if(!rem(z,y,A(z)))bad=true; } }
    auto sv=nb; bool done=false; { nb=sv; hex(f[0]); int h1=R(A(f[1])); V hh(m); hh[0]=h1; for(int i=1;i<m;i++)hh[i]=nxt(hh[i-1]); hex(m%3==1? h[m/2]:hh[m/2]); for(int g:F)hex(g); int len=0,pr=-1,k=0; do{int t=nb[k][0]!=pr?nb[k][0]:nb[k][1]; if(pr==-1)t=nb[k][0]; pr=k;k=t;len++;}while(k&&len<=G); if(len==G&&!bad){done=true;} }
    if(done)built++; else printf("NOT single cycle j=%d bad=%d\n",j,bad);
  }
  printf("%s chk%d js=%d good=%d built=%d spec",sg.c_str(),ok0,njs,good,built); int q=0; for(auto it=spec.rbegin();it!=spec.rend()&&q<4;++it,q++)printf(" %d^%d",it->first,it->second); puts(""); fflush(stdout);
 }
 for(auto&k:cnt) printf("# %s %d\n",k.first.c_str(),k.second);
}
