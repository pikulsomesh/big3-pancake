// Families 1 and 2 of SHORT_RELATIONS.md: does the forest for the loop (abac)^k0 exist in the quotient by (abac)^k0?
// usage: kind (+ : aba commutes with c(ab)c, - : aba inverts it), max order, seconds, seed, points
// FOREST = full rank of a random skew matrix, which is a certificate that the forest exists.
#include <bits/stdc++.h>
using namespace std;typedef vector<unsigned char> V;typedef unsigned long long U;const U Pm=(1ull<<61)-1;
U mul(U a,U b){__uint128_t r=(__uint128_t)a*b;U x=(U)(r&Pm)+(U)(r>>61);return x>=Pm?x-Pm:x;}U pw(U a,U e){U r=1;for(;e;e>>=1,a=mul(a,a))if(e&1)r=mul(r,a);return r;}
mt19937_64 R;V op(const V&x,const V&y){V r(x.size());for(size_t i=0;i<r.size();i++)r[i]=y[x[i]];return r;}
int main(int c_,char**v_){int kind=v_[1][0];size_t mx=atoi(v_[2]);double sec=atof(v_[3]);R.seed(atoi(v_[4]));int nmax=atoi(v_[5]);auto t0=chrono::steady_clock::now();
 set<vector<int>> seen;map<string,int> S;long tried=0;
 while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){tried++;
  int n=6+R()%(nmax-5);V c(n),t(n),u(n);
  // D = <t,c> dihedral with |tc| | 4 (kind -: |2): random union of orbits
  iota(c.begin(),c.end(),0);t=c;vector<int> p(n);iota(p.begin(),p.end(),0);shuffle(p.begin(),p.end(),R);
  int K=kind=='-'?2:4; int mult=1+R()%3; // allow extra central part
  K*=mult; int i=0;while(i<n){int L;do L=1+R()%(2*K);while(false);
     // path or cycle orbit of length L: cycle length 2k needs k|K ; path length k | K
     bool cyc=R()%2;if(cyc){if(L%2||K%(L/2)||i+L>n||L<4){if(R()%50==0){i++;}continue;}for(int j=0;j<L;j+=2){int a=p[i+j],b=p[i+j+1],d=p[i+(j+2)%L];t[a]=b;t[b]=a;c[b]=d;c[d]=b;}i+=L;}
     else{if(K%L||i+L>n){if(R()%50==0)i++;continue;}bool f=R()%2;for(int j=0;j+1<L;j++){V&w=((j&1)^f)?c:t;w[p[i+j]]=p[i+j+1];w[p[i+j+1]]=p[i+j];}i+=L;}}
  // u: order 3, inverted by t, commuting(+)/inverted(-) with s=ctc, commuting with (tc)^K0 automatically
  V s=op(op(c,t),c);iota(u.begin(),u.end(),0);
  // orbits of <t,s>; choose u by random placing: build 3-cycles closed under t,s
  vector<char> dn(n);bool ok=true;for(int tr=0;tr<3*n;tr++){int x=R()%n,y=R()%n,z=R()%n;if(x==y||y==z||x==z||dn[x]||dn[y]||dn[z])continue;
    map<int,int> m;bool g=true;deque<array<int,3>> q;q.push_back({x,y,z});set<array<int,3>> vis;while(!q.empty()&&g){auto a=q.front();q.pop_front();if(!vis.insert(a).second)continue;for(int j=0;j<3;j++){int f=a[j],h=a[(j+1)%3];if(dn[f]||(m.count(f)&&m[f]!=h))g=false;m[f]=h;}
      q.push_back({t[a[0]],t[a[2]],t[a[1]]});if(kind=='+')q.push_back({s[a[0]],s[a[1]],s[a[2]]});else q.push_back({s[a[0]],s[a[2]],s[a[1]]});if(vis.size()>50)g=false;}
    if(!g)continue;set<int> im;for(auto&e:m)im.insert(e.second);if(im.size()!=m.size())continue;for(auto&e:m){u[e.first]=e.second;dn[e.first]=1;}}
  V id(n);iota(id.begin(),id.end(),0);if(u==id||c==id||t==id)continue;
  // aba=t, ab=u: a = t u or so: need a t: ab a = t => a = u^-1.. choose a with a*b=u,(aba)=t: a = t*u^j ; b = u^-1... 
  V a,b;bool f=false;for(int j=0;j<3&&!f;j++){a=t;for(int k=0;k<j;k++)a=op(a,u);b=op(a,u);if(op(op(a,b),a)==t)f=true;}if(!f)continue;
  if(op(b,b)!=id||op(a,a)!=id){puts("bad");return 1;}
  auto ord=[&](V x){V y=x;int k=1;while(y!=id){y=op(y,x);k++;}return k;};
  unordered_map<string,int> ix;vector<V> el{id};auto ks=[](const V&x){return string(x.begin(),x.end());};ix[ks(id)]=0;bool big=false;
  vector<array<int,3>> nb;V*gs[3]={&a,&b,&c};for(size_t h=0;h<el.size()&&!big;h++){array<int,3> r;for(int g=0;g<3;g++){V y=op(el[h],*gs[g]);auto it=ix.emplace(ks(y),el.size());if(it.second)el.push_back(y);r[g]=it.first->second;}nb.push_back(r);if(el.size()>mx)big=true;}
  if(big)continue;int N=el.size();
  // bipartite?
  vector<int> col(N,-1);col[0]=0;bool bip=true;for(int h=0;h<N;h++)for(int g=0;g<3;g++){int y=nb[h][g];if(col[y]<0)col[y]=1-col[h];else if(col[y]==col[h])bip=false;}
  int m=ord(op(b,c)),l=ord(op(a,c));if(!bip||m<3||l<3)continue;
  V T=op(op(op(a,b),a),c);int k=ord(T),k0=1;V Z=T;while(op(Z,u)!=op(u,Z)){Z=op(Z,T);k0++;}
  vector<int> key{N,m,l,k,k0};if(!seen.insert(key).second)continue;
  auto run=[&](int k0,const V&Z){ // points of quotient by <Z>
   vector<int> zi(N);for(int h=0;h<N;h++)zi[h]=ix[ks(op(el[h],Z))];
   vector<int> pt(N,-1);int v=0;for(int h=0;h<N;h++)if(pt[h]<0){vector<int> st{h};pt[h]=v;while(!st.empty()){int x=st.back();st.pop_back();for(int y:{nb[x][1],nb[x][2],zi[x]})if(pt[y]<0){pt[y]=v;st.push_back(y);}}v++;}
   set<int> nn;for(int h=0;h<N;h++)if(pt[h]==0)nn.insert(pt[nb[h][0]]);int d=nn.size();
   set<int> S;int x=0;int steps=0;for(int i=0;i<k0;i++)for(int g:{0,1,0,2}){S.insert(pt[x]);x=nb[x][g];}
   int lam=S.size();if(d<=2||(v%2))return array<int,4>{v,d,lam,-1};
   vector<int> id2(v,-1);int q=0;for(int w=0;w<v;w++)if(!S.count(w))id2[w]=q++;
   vector<vector<U>> M(q,vector<U>(q));set<array<int,3>> tr;for(int h=0;h<N;h++){array<int,3> t3{pt[h],pt[nb[h][0]],pt[nb[nb[h][1]][0]]};sort(t3.begin(),t3.end());tr.insert(t3);}
   for(auto&t3:tr){int cs=S.count(t3[0])+S.count(t3[1])+S.count(t3[2]);if(cs>1||t3[0]==t3[1]||t3[1]==t3[2])continue;U w=R()%Pm;for(int e=0;e<3;e++){int A=id2[t3[e]],B=id2[t3[(e+1)%3]];if(A>=0&&B>=0){M[A][B]=(M[A][B]+w)%Pm;M[B][A]=(M[B][A]+Pm-w)%Pm;}}}
   int rk=0;for(int cc=0;cc<q;cc++){int pv=-1;for(int r=rk;r<q;r++)if(M[r][cc]){pv=r;break;}if(pv<0)continue;swap(M[pv],M[rk]);U iv=pw(M[rk][cc],Pm-2);for(int r=rk+1;r<q;r++)if(M[r][cc]){U f=mul(M[r][cc],iv);for(int e=cc;e<q;e++)M[r][e]=(M[r][e]+Pm-mul(f,M[rk][e]))%Pm;}rk++;}
   return array<int,4>{v,d,lam,q-rk};};
  int cn=0;{V y=Z;cn=ord(Z);}
  // t^k0 in D?
  auto r=run(k0,Z);string o="ok";if(r[3]==-1&&r[0]%2){auto r2=run(2*k0,op(Z,Z));if(r2[0]==r[0])o="v odd";else{r=r2;k0*=2;}}
  if(o!="v odd"){if(r[1]<=2)o="d<=2";else if(r[2]!=2*k0)o="repeated points";else if(r[3]==0)o="FOREST";else o="fail def "+to_string(r[3]);}
  S[o]++;
  printf("|G|=%d m=%d l=%d k=%d k0=%d |Z|=%d v'=%d d'=%d lam=%d %s\n",N,m,l,k,k0,cn,r[0],r[1],r[2],o.c_str());fflush(stdout);
 }
 printf("tried %ld\n",tried);for(auto&x:S)printf("SUM %s: %d\n",x.first.c_str(),x.second);}
