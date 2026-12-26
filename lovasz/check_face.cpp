// Test for FACE.md: for random bipartite groups with (ab)^3 = 1 and both quotients |G|/2|bc|, |G|/2|ac| even, switch the
// face <a,c> with l = |ac| even, l <= m = |bc| (or with a, b exchanged), and test whether untouched hexagons can join
// everything into one cycle. The test is the rank of a random skew matrix; miss=0 is a certificate that the forest exists.
// mu = |D n aDa|. local = 1 if (P1), (P2) of FACE.md hold, 2 if also (P3), 0 otherwise.
// usage: check_face degree maxorder seconds seed
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <functional>
#include <map>
#include <set>
#include <numeric>
#include <random>
#include <vector>
#include <string>
using namespace std;
typedef vector<unsigned char> Perm;
typedef unsigned long long u64;
static const u64 P = 2147483647ULL;
static mt19937_64 rng;

static int N;                       // group order; element 0 is the identity
static vector<int> R[3];            // right multiplication by a, b, c
static vector<int> hexOf, posOf;    // hexagon of an element and its place on it
static vector<array<int, 6>> hexes; // edges 0-1, 2-3, 4-5 are a-edges

static Perm mul(const Perm& g, const Perm& h) { // g then h
    Perm r(g.size());
    for (size_t i = 0; i < g.size(); i++) r[i] = h[g[i]];
    return r;
}

static Perm randomInvolution(int n) {
    vector<int> p(n);
    iota(p.begin(), p.end(), 0);
    shuffle(p.begin(), p.end(), rng);
    Perm r(n);
    iota(r.begin(), r.end(), 0);
    int c = 1 + rng() % (n / 2);
    for (int j = 0; j < c; j++) {
        r[p[2 * j]] = p[2 * j + 1];
        r[p[2 * j + 1]] = p[2 * j];
    }
    return r;
}

static u64 power(u64 a, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, a = a * a % P)
        if (e & 1) r = r * a % P;
    return r;
}

static int rankMod(vector<vector<u64>>& A) {
    int n = A.size(), r = 0;
    for (int c = 0; c < n && r < n; c++) {
        int p = r;
        while (p < n && !A[p][c]) p++;
        if (p == n) continue;
        swap(A[p], A[r]);
        u64 inv = power(A[r][c], P - 2);
        for (int i = r + 1; i < n; i++)
            if (A[i][c]) {
                u64 f = P - A[i][c] * inv % P;
                for (int j = c; j < n; j++) A[i][j] = (A[i][j] + f * A[r][j]) % P;
            }
        r++;
    }
    return r;
}

static bool buildGroup(int n, int maxo) {
    Perm e(n), a = randomInvolution(n), b = randomInvolution(n);
    iota(e.begin(), e.end(), 0);
    Perm ab = mul(a, b);
    if (ab == e || mul(ab, mul(ab, ab)) != e) return false;
    Perm gens[3] = {a, b, randomInvolution(n)};
    map<Perm, int> index{{e, 0}};
    vector<Perm> el{e};
    for (auto& r : R) r.clear();
    for (size_t i = 0; i < el.size(); i++)
        for (int j = 0; j < 3; j++) {
            Perm w = mul(el[i], gens[j]);
            auto z = index.emplace(w, (int)el.size());
            if (z.second) el.push_back(w);
            R[j].push_back(z.first->second);
            if ((int)el.size() > maxo) return false;
        }
    N = el.size();
    return true;
}

static bool bipartite() {
    vector<int> colour(N, -1), queue{0};
    colour[0] = 0;
    for (size_t i = 0; i < queue.size(); i++)
        for (auto& r : R) {
            int w = r[queue[i]];
            if (colour[w] < 0) { colour[w] = 1 - colour[queue[i]]; queue.push_back(w); }
            else if (colour[w] == colour[queue[i]]) return false;
        }
    return true;
}

static int orderOf(const vector<int>& word) {
    int g = 0, k = 0;
    do {
        for (int s : word) g = R[s][g];
        k++;
    } while (g);
    return k;
}

static void findHexagons() {
    hexOf.assign(N, -1);
    posOf.assign(N, 0);
    hexes.clear();
    for (int s = 0; s < N; s++) {
        if (hexOf[s] >= 0) continue;
        array<int, 6> h;
        for (int i = 0, u = s; i < 6; i++) {
            h[i] = u;
            hexOf[u] = hexes.size();
            posOf[u] = i;
            u = R[i % 2][u];
        }
        hexes.push_back(h);
    }
}

// one step of a ring: g -> g c s with s = a, b, aba for 0, 1, 2
static int step(int g, int s) {
    g = R[2][g];
    return s < 2 ? R[s][g] : R[0][R[1][R[0][g]]];
}
static int stepBack(int g, int s) {
    return R[2][s < 2 ? R[s][g] : R[0][R[1][R[0][g]]]];
}


// Lambda-walk from the 2-factor complementary to matching `o` ; steps o*x, x in {0:base,1:c}
struct Res{int miss;bool distinct;bool z1;};
static bool simple(const vector<int>&w,int o,int base,vector<int>&M){
  M=R[o];int g=0;vector<char>&u=*new vector<char>(N,0);bool ok=true;
  for(int x:w){int h=R[o][g];if(u[g]){ok=false;break;}u[g]=u[h]=1;int z=x?R[2][h]:R[base][h];M[h]=z;M[z]=h;g=z;}
  delete &u;return ok&&g==0;}
static Res eval(const vector<int>&w,int o,int base,const vector<int>&M){
  vector<int> pt(N,-1);int np=0;for(int g=0;g<N;g++)if(pt[g]<0){int u=g;do{pt[u]=np;u=R[2][u];pt[u]=np;u=R[base][u];}while(u!=g);np++;}
  vector<char> in(np,0);int nd=0,g=0;for(int x:w){if(!in[pt[g]]){in[pt[g]]=1;nd++;}g=R[o][g];g=x?R[2][g]:R[base][g];}
  vector<array<int,2>>F(N);for(int u=0;u<N;u++){int c=0;for(int j=0;j<3;j++)if(R[j][u]!=M[u])F[u][c++]=R[j][u];}
  vector<int> id(N,-1);int cnt=0;for(int s0=0;s0<N;s0++)if(id[s0]<0){int u=s0,f=F[u][1];do{id[u]=cnt;int z=F[u][0]==f?F[u][1]:F[u][0];f=u;u=z;}while(id[u]<0);cnt++;}
  Res r{-2,nd==(int)w.size(),true};
  for(auto&h:hexes){int c=0,d=0;vector<int>t;for(int u:h)t.push_back(pt[u]);sort(t.begin(),t.end());t.erase(unique(t.begin(),t.end()),t.end());for(int p:t)c+=in[p];if(t.size()==3&&c==2)r.z1=false;}
  if(cnt%2==0||cnt>1500)return r;
  vector<vector<u64>>A(cnt,vector<u64>(cnt,0));
  for(auto&h:hexes){bool ok=true;for(int u:h)ok&=M[u]==R[o][u];if(!ok)continue;int t[3],c=0;for(int i=0;i<6;i++)if(R[base][h[i]]==h[(i+1)%6])t[c++]=id[h[i]];
    if(t[0]==t[1]||t[1]==t[2]||t[0]==t[2])continue;u64 q=1+rng()%(P-1);for(int i=0;i<3;i++){int x=t[i],y=t[(i+1)%3];A[x][y]=(A[x][y]+q)%P;A[y][x]=(A[y][x]+P-q)%P;}}
  r.miss=cnt-1-rankMod(A);return r;}
// homology test: key of a mod 2 edge set modulo faces
static vector<vector<u64>> basis;static vector<int> piv;static vector<int> eid[3];
static void red(vector<u64>&v){for(size_t i=0;i<basis.size();i++)if(v[piv[i]>>6]>>(piv[i]&63)&1)for(size_t j=0;j<v.size();j++)v[j]^=basis[i][j];}
static void homInit(){int E=0;for(int j=0;j<3;j++){eid[j].assign(N,-1);for(int g=0;g<N;g++)if(eid[j][g]<0)eid[j][g]=eid[j][R[j][g]]=E++;}
  basis.clear();piv.clear();int pr[3][2]={{0,1},{1,2},{0,2}};
  for(auto&p:pr){vector<char>s(N,0);for(int g=0;g<N;g++)if(!s[g]){vector<u64>v((E+63)/64,0);int u=g;do{for(int t:{0,1}){s[u]=1;int e=eid[p[t]][u];v[e>>6]^=1ull<<(e&63);u=R[p[t]][u];}}while(u!=g);
    red(v);int k=-1;for(int e=0;e<E&&k<0;e++)if(v[e>>6]>>(e&63)&1)k=e;if(k<0)continue;
    for(auto&b:basis)if(b[k>>6]>>(k&63)&1)for(size_t j=0;j<v.size();j++)b[j]^=v[j];basis.push_back(v);piv.push_back(k);}}}

static int local(int o,int base,int L){ // 0: fails (P1)/(P2); 1: (P1),(P2) hold; 2: also (P3)
  vector<int> pt(N,-1);int np=0;for(int g=0;g<N;g++)if(pt[g]<0){int u=g;do{pt[u]=np;u=R[2][u];pt[u]=np;u=R[base][u];}while(u!=g);np++;}
  set<int> S;{int g=0;for(int i=0;i<L;i++){S.insert(pt[g]);g=R[2][R[o][g]];}} if((int)S.size()!=L)return 0;
  set<int> nb;vector<int> cnt(np,0);int blocked=0;
  for(auto&h:hexes){set<int>t;for(int u:h)t.insert(pt[u]);if(t.count(pt[0]))for(int p:t)if(p!=pt[0]&&!nb.insert(p).second)return 0;
    int c=0;for(int p:t)c+=S.count(p);if(c==3)return 0;if(c==2)blocked++;if(c)for(int p:t)if(!S.count(p)&&++cnt[p]>1)return 0;}
  if(blocked!=L)return 0;
  map<int,int> seenf;{int d=0;/* faces through point 0: d E, d in D */vector<char>done(N,0);int st=0;do{for(int k=0;k<2;k++){if(!done[st]){set<int>f;int g=st;do{done[g]=1;f.insert(pt[g]);g=R[o][g];done[g]=1;g=R[2][g];}while(g!=st);for(int p:f)if(p!=pt[0]&&seenf[p]++)return 1;}st=R[k?2:base][st];}}while(st);(void)d;}
  return 2;}
int main(int argc,char**argv){int n=atoi(argv[1]),maxo=atoi(argv[2]),secs=atoi(argv[3]);rng.seed(atoi(argv[4]));map<vector<int>,int>seen;
 for(time_t t0=time(0);time(0)-t0<secs;){if(!buildGroup(n,maxo)||!bipartite())continue;int m=orderOf({1,2}),l=orderOf({0,2}),k=orderOf({0,1,0,2});
  if(m<3||l<3||(N/2/m)%2||(N/2/l)%2)continue;
  for(int o:{0,1}){int L=o?m:l,M_=o?l:m;if(L%2||L>M_||L<4)continue;if(N/2/M_>1500)continue;if(seen[{N,M_,L,k}]++>1)continue;findHexagons();
   vector<int>w(L,1),M;if(!simple(w,o,1-o,M)){printf("N=%d m=%d l=%d k=%d NOTSIMPLE\n",N,M_,L,k);continue;}Res r=eval(w,o,1-o,M);
   int mu=0;{vector<char>in(N,0);int g=0;for(int i=0;i<M_;i++){in[g]=1;g=R[1-o][g];in[g]=1;g=R[2][g];}/* D cap oDo */for(int d=0;d<N;d++)if(in[d]){/* element o d o */int x=R[o][0];/* walk d from x */vector<int>pw;int u=0;/* find word */int h=0;bool f=false;for(int st=0;st<2&&!f;st++){h=0;int y=x;for(int i=0;i<2*M_;i++){if(h==d){mu+=in[R[o][y]];f=true;break;}int j=(i+st)%2?2:1-o;h=R[j][h];y=R[j][y];}}}}
   printf("N=%d m=%d l=%d k=%d mu=%d miss=%d distinct=%d local=%d\n",N,M_,L,k,mu,r.miss,r.distinct,local(o,1-o,L));}}}
