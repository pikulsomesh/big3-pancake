// Checks EDGE_TRANSITIVE.md: cubic graphs with colours a, b, c, hexagonal a-b cycles, and a
// colour-preserving group H that is transitive on the b-edges but has two vertex orbits.
//   type 1: H = <y,z>,   y^3=1:         b (h,0)-(h,1),  a (h,1)-(hy,0),  c (h,0)-(hz,1)
//   type 2: H = <y,s,t>, y^3=s^2=t^2=1: a, b as before,  c (h,0)-(hs,0), (h,1)-(ht,1)
// For random groups it checks that the b-edges of every hexagon lie on three different b-c
// cycles, that the largest forest of triples has floor((v-1)/2) members (rank of a random skew
// matrix; reaching that rank is a certificate), and searches for hexagon switches that give a
// Hamilton cycle or path, which is then walked edge by edge.
// usage: check_edge_transitive degree maxorder seconds [seed]
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <map>
#include <random>
#include <vector>
using namespace std;
typedef vector<unsigned char> Perm;
typedef unsigned long long u64;
static const u64 P = 2147483647ULL;
static mt19937_64 rng;

static Perm mul(const Perm& g, const Perm& h) { // g then h
    Perm r(g.size());
    for (size_t i = 0; i < g.size(); i++) r[i] = h[g[i]];
    return r;
}

static Perm randomPerm(int n) {
    Perm p(n);
    for (int i = 0; i < n; i++) p[i] = i;
    shuffle(p.begin(), p.end(), rng);
    return p;
}

static Perm randomOfOrder(int n, int k) { // a product of at least one k-cycle
    Perm p = randomPerm(n), r(n);
    for (int i = 0; i < n; i++) r[i] = i;
    int c = 1 + rng() % (n / k);
    for (int j = 0; j < c; j++)
        for (int i = 0; i < k; i++) r[p[j * k + i]] = p[j * k + (i + 1) % k];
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

struct Graph {
    int N, hexagons;
    vector<int> nb[3], hex; // neighbour by colour (0 = a, 1 = b, 2 = c); hexagon of a vertex
    vector<char> sw;        // hexagon switched: use its a-edges instead of its b-edges
    int next(int v) const { return nb[sw[hex[v]] ? 0 : 1][v]; }

    int cycles(vector<int>& id) const { // of the 2-factor given by c and the switches
        id.assign(N, -1);
        int k = 0;
        for (int s = 0; s < N; s++) {
            if (id[s] >= 0) continue;
            for (int v = s; id[v] < 0;) {
                id[v] = k;
                v = nb[2][v];
                id[v] = k;
                v = next(v);
            }
            k++;
        }
        return k;
    }
    void walk(int s, vector<int>& out) const { // the whole cycle through s, starting at s
        int v = s;
        do {
            out.push_back(v);
            v = nb[2][v];
            out.push_back(v);
            v = next(v);
        } while (v != s);
    }
    bool adjacent(int u, int v) const { return nb[0][u] == v || nb[1][u] == v || nb[2][u] == v; }
};

static bool isPath(const Graph& X, const vector<int>& w) {
    vector<char> seen(X.N, 0);
    if ((int)w.size() != X.N) return false;
    for (size_t i = 0; i < w.size(); i++) {
        if (seen[w[i]]++) return false;
        if (i && !X.adjacent(w[i - 1], w[i])) return false;
    }
    return true;
}

static bool build(int type, int n, int maxo, Graph& X) {
    vector<Perm> g{randomOfOrder(n, 3)};
    if (type == 1) g.push_back(randomPerm(n));
    else { g.push_back(randomOfOrder(n, 2)); g.push_back(randomOfOrder(n, 2)); }
    Perm e(n);
    for (int i = 0; i < n; i++) e[i] = i;
    map<Perm, int> index{{e, 0}};
    vector<Perm> el{e};
    for (size_t i = 0; i < el.size(); i++)
        for (auto& s : g) {
            Perm w = mul(el[i], s);
            if (index.emplace(w, (int)el.size()).second) el.push_back(w);
            if ((int)el.size() > maxo) return false;
        }
    int H = el.size();
    X.N = 2 * H; // (h,i) is vertex 2h+i
    for (auto& c : X.nb) c.assign(X.N, -1);
    auto join = [&](int c, int u, int v) { X.nb[c][u] = v; X.nb[c][v] = u; };
    for (int h = 0; h < H; h++) {
        join(1, 2 * h, 2 * h + 1);
        join(0, 2 * h + 1, 2 * index[mul(el[h], g[0])]);
        if (type == 1) join(2, 2 * h, 2 * index[mul(el[h], g[1])] + 1);
        else {
            join(2, 2 * h, 2 * index[mul(el[h], g[1])]);
            join(2, 2 * h + 1, 2 * index[mul(el[h], g[2])] + 1);
        }
    }
    X.hex.assign(X.N, -1);
    X.hexagons = 0;
    for (int s = 0; s < X.N; s++) {
        if (X.hex[s] >= 0) continue;
        int v = s, len = 0;
        for (; X.hex[v] < 0; len++) {
            X.hex[v] = X.hexagons;
            v = X.nb[len % 2][v];
        }
        if (len != 6 || v != s) { puts("not a hexagon"); exit(1); }
        X.hexagons++;
    }
    X.sw.assign(X.hexagons, 0);
    return true;
}

int main(int argc, char** argv) {
    int n = atoi(argv[1]), maxo = atoi(argv[2]), secs = atoi(argv[3]);
    rng.seed(argc > 4 ? atoi(argv[4]) : 1);
    int cases[3] = {0, 0, 0}, odd = 0, single = 0, ranked = 0, deficits = 0;
    int cyc = 0, paths = 0, failed = 0, errors = 0, largest = 0;
    map<vector<int>, int> seen;
    for (time_t t0 = time(0); time(0) - t0 < secs;) {
        int type = 1 + rng() % 2;
        Graph X;
        if (!build(type, n, maxo, X)) continue;
        vector<int> id;
        int k = X.cycles(id), v = k;
        if (seen[{type, X.N, v}]++ >= 3) continue; // spread over different cases
        vector<vector<int>> T(X.hexagons);
        for (int u = 0; u < X.N; u += 2) T[X.hex[u]].push_back(id[u]);
        bool distinct = true;
        for (auto& t : T) distinct &= t[0] != t[1] && t[1] != t[2] && t[0] != t[2];
        if (!distinct) {
            single++;
            if (v != 1) errors++;
            continue;
        }
        cases[type]++;
        odd += v & 1;
        largest = max(largest, X.N);
        if (v <= 500) {
            ranked++;
            vector<vector<u64>> A(v, vector<u64>(v, 0));
            for (auto& t : T) { // r (u w^T - w u^T) with u = e0 - e1, w = e0 - e2
                u64 r = 1 + rng() % (P - 1);
                for (int i = 0; i < 3; i++) {
                    int x = t[i], y = t[(i + 1) % 3];
                    A[x][y] = (A[x][y] + r) % P;
                    A[y][x] = (A[y][x] + P - r) % P;
                }
            }
            if (rankMod(A) != 2 * ((v - 1) / 2)) deficits++;
        }
        // switch random hexagons, never increasing the number of cycles
        vector<int> id2;
        for (long left = 60000000L / X.N; left > 0 && k > 1; left--) {
            int h = rng() % X.hexagons;
            X.sw[h] ^= 1;
            int k2 = X.cycles(id2);
            if (k2 <= k) k = k2;
            else X.sw[h] ^= 1;
        }
        X.cycles(id);
        vector<int> w;
        if (k == 1) X.walk(0, w);
        else if (k == 2) {
            int s = 0, c = 0; // an edge s - nb[c][s] between the two cycles
            while (id[X.nb[c][s]] == id[s])
                if (++c == 2) { c = 0; s++; }
            X.walk(s, w);
            reverse(w.begin(), w.end());
            X.walk(X.nb[c][s], w);
        } else { failed++; continue; }
        if (!isPath(X, w) || (k == 1 && !X.adjacent(w.back(), w[0]))) errors++;
        else if (k == 1) cyc++;
        else paths++;
    }
    printf("degree %d: type 1: %d, type 2: %d (v odd: %d, largest graph %d); single b-c cycle: %d; "
           "ranks %d, deficits %d; Hamilton cycles walked %d, only paths %d, search failed %d; errors %d\n",
           n, cases[1], cases[2], odd, largest, single, ranked, deficits, cyc, paths, failed, errors);
}
