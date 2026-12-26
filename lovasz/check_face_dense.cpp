// Test for FACE_DENSE.md: random involutions a, b, c in PGL(2, q), q an odd prime < 255, with (ab)^3 = 1, acting on the
// projective line. For |ac| or |bc| = l even, m the other order, point degree d >= 60 and l <= d/2, prints
//   J = number of points of the face adjacent to a given one, T = max of z + 4 bl over outside points with bl > 0,
//   conn = 1 if the outside points are connected by usable triples, hyp = 1 if (Q1), (Q2) hold and l <= 4d/9 or conn = 1,
//   miss = missing rank for the forest (0 is a certificate that it exists; -1 = not computed, v odd or v > maxv).
// usage: check_face_dense q seconds seed maxv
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
  if(cnt%2==0||cnt>4000)return r;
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

static int Qp;
static Perm mobius(int A, int B, int C, int D) {  // x -> (Ax+B)/(Cx+D), the point Qp is infinity
  auto inv = [](int x) { int r = 1, e = Qp - 2; for (long long b = x; e; e >>= 1, b = b * b % Qp) if (e & 1) r = r * b % Qp; return r; };
  Perm p(Qp + 1);
  for (int x = 0; x <= Qp; x++) {
    int n = x == Qp ? A : (A * x + B) % Qp, d = x == Qp ? C : (C * x + D) % Qp;
    p[x] = d ? n * inv(d) % Qp : Qp;
  }
  return p;
}
static Perm involution() {  // trace zero
  for (;;) {
    int a = rng() % Qp, b = rng() % Qp, c = rng() % Qp;
    if ((a * a + b * c) % Qp) return mobius(a, b, c, (Qp - a) % Qp);
  }
}
static int permOrder(const Perm& g) {
  Perm e(g.size()), h = g; iota(e.begin(), e.end(), 0); int k = 1;
  while (h != e) { h = mul(h, g); k++; }
  return k;
}
static void build(const Perm* gens) {
  Perm e(Qp + 1); iota(e.begin(), e.end(), 0);
  map<Perm, int> index{{e, 0}}; vector<Perm> el{e};
  for (auto& r : R) r.clear();
  for (size_t i = 0; i < el.size(); i++)
    for (int j = 0; j < 3; j++) {
      Perm w = mul(el[i], gens[j]);
      auto z = index.emplace(w, (int)el.size());
      if (z.second) el.push_back(w);
      R[j].push_back(z.first->second);
    }
  N = el.size();
}
int main(int argc, char** argv) {
  Qp = atoi(argv[1]); int secs = atoi(argv[2]); rng.seed(atoi(argv[3])); int maxv = atoi(argv[4]);
  map<vector<int>, int> seen;
  for (time_t t0 = time(0); time(0) - t0 < secs;) {
    Perm g[3] = {involution(), involution(), involution()};
    if (permOrder(mul(g[0], g[1])) != 3) continue;
    int l = permOrder(mul(g[0], g[2])), m = permOrder(mul(g[1], g[2])), k = permOrder(mul(mul(g[0], g[1]), mul(g[0], g[2])));
    if (l > m) { swap(l, m); swap(g[0], g[1]); }
    if (l % 2 || l < 4 || m < 30 || l > m || seen[{l, m, k}]++) continue;
    build(g); bool bip = bipartite(); findHexagons();
    vector<int> pt(N, -1); int v = 0;
    for (int x = 0; x < N; x++) if (pt[x] < 0) { int u = x; do { pt[u] = v; u = R[2][u]; pt[u] = v; u = R[1][u]; } while (u != x); v++; }
    set<int> S; { int x = 0; for (int i = 0; i < l; i++) { S.insert(pt[x]); x = R[2][R[0][x]]; } }
    if ((int)S.size() != l) continue;
    vector<int> z(v, 0), bl(v, 0), up(v); set<int> nb, adj;
    iota(up.begin(), up.end(), 0);
    function<int(int)> root = [&](int x) { return up[x] == x ? x : up[x] = root(up[x]); };
    for (auto& h : hexes) {
      set<int> t; for (int u : h) t.insert(pt[u]);
      int c = 0; for (int p : t) c += S.count(p);
      if (t.count(pt[0])) for (int p : t) if (p != pt[0]) { nb.insert(p); if (S.count(p)) adj.insert(p); }
      for (int p : t) if (!S.count(p)) { if (c == 1) z[p]++; if (c == 2) bl[p]++; }
      if (c < 2) { int f = -1; for (int p : t) if (!S.count(p)) { if (f < 0) f = p; else up[root(p)] = root(f); } }
    }
    int d = nb.size(), J = adj.size();
    if (d < 60 || 2 * l > d) continue;
    int T = 0, comps = 0;
    for (int p = 0; p < v; p++) { if (bl[p]) T = max(T, z[p] + 4 * bl[p]); if (!S.count(p) && root(p) == p) comps++; }
    bool hyp = T <= m && 5 * J <= d && (9 * l <= 4 * d || comps == 1);
    int miss = -1; bool distinct = true;
    if (v % 2 == 0 && v <= maxv) { vector<int> w(l, 1), M; if (simple(w, 0, 1, M)) { Res r = eval(w, 0, 1, M); miss = r.miss; distinct = r.distinct; } }
    printf("q=%d N=%d m=%d d=%d l=%d k=%d v=%d bip=%d J=%d T=%d conn=%d hyp=%d miss=%d\n", Qp, N, m, d, l, k, v, bip, J, T, comps == 1, hyp, miss);
    fflush(stdout); (void)distinct;
  }
}
