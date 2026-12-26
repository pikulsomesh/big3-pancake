// Checks for SHORTEST_LOOP.md, on random bipartite groups with (ab)^3 = 1 and |G|/2|bc|, |G|/2|ac| even.
// 1. |ac|, |bc| odd: the parity of the length of a simple loop depends only on its mod 2 homology class.
// 2. The shortest loops of even length that leave an odd number of cycles: distinct points? (Z1)? forest (by
// rank)? usage: check_shortest_loop degree maxorder seconds seed
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
typedef vector<unsigned char> Perm;
typedef unsigned long long u64;
static const u64 P = 2147483647ULL;
static mt19937_64 rng;

static int N;                        // group order; element 0 is the identity
static vector<int> R[3];             // right multiplication by a, b, c
static vector<int> hexOf, posOf;     // hexagon of an element and its place on it
static vector<array<int, 6>> hexes;  // edges 0-1, 2-3, 4-5 are a-edges

static Perm mul(const Perm& g, const Perm& h) {  // g then h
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
            if (colour[w] < 0) {
                colour[w] = 1 - colour[queue[i]];
                queue.push_back(w);
            } else if (colour[w] == colour[queue[i]])
                return false;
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

// A loop is a word of steps o*x, x = base (0) or c (1), where {o, base} = {a, b}. It starts from the
// matching of all o-edges.
struct Res {
    int miss;
    bool distinct;
    bool z1;
};  // miss: missing rank, or -2 if the number of cycles is even
// Is the loop simple? If so, M becomes the matching after the switch.
static bool simple(const vector<int>& w, int o, int base, vector<int>& M) {
    M = R[o];
    int g = 0;
    vector<char> u(N, 0);
    bool ok = true;
    for (int x : w) {
        int h = R[o][g];
        if (u[g]) {
            ok = false;
            break;
        }
        u[g] = u[h] = 1;
        int z = x ? R[2][h] : R[base][h];
        M[h] = z;
        M[z] = h;
        g = z;
    }
    return ok && g == 0;
}
static Res eval(const vector<int>& w, int o, int base, const vector<int>& M) {
    vector<int> pt(N, -1);
    int np = 0;
    for (int g = 0; g < N; g++)
        if (pt[g] < 0) {
            int u = g;
            do {
                pt[u] = np;
                u = R[2][u];
                pt[u] = np;
                u = R[base][u];
            } while (u != g);
            np++;
        }
    vector<char> in(np, 0);
    int nd = 0, g = 0;
    for (int x : w) {
        if (!in[pt[g]]) {
            in[pt[g]] = 1;
            nd++;
        }
        g = R[o][g];
        g = x ? R[2][g] : R[base][g];
    }
    vector<array<int, 2>> F(N);
    for (int u = 0; u < N; u++) {
        int c = 0;
        for (int j = 0; j < 3; j++)
            if (R[j][u] != M[u]) F[u][c++] = R[j][u];
    }
    vector<int> id(N, -1);
    int cnt = 0;
    for (int s0 = 0; s0 < N; s0++)
        if (id[s0] < 0) {
            int u = s0, f = F[u][1];
            do {
                id[u] = cnt;
                int z = F[u][0] == f ? F[u][1] : F[u][0];
                f = u;
                u = z;
            } while (id[u] < 0);
            cnt++;
        }
    Res r{-2, nd == (int)w.size(), true};
    for (auto& h : hexes) {
        int c = 0;
        vector<int> t;
        for (int u : h) t.push_back(pt[u]);
        sort(t.begin(), t.end());
        t.erase(unique(t.begin(), t.end()), t.end());
        for (int p : t) c += in[p];
        if (t.size() == 3 && c == 2) r.z1 = false;
    }
    if (cnt % 2 == 0 || cnt > 600) return r;
    vector<vector<u64>> A(cnt, vector<u64>(cnt, 0));
    for (auto& h : hexes) {
        bool ok = true;
        for (int u : h) ok &= M[u] == R[o][u];
        if (!ok) continue;
        int t[3], c = 0;
        for (int i = 0; i < 6; i++)
            if (R[base][h[i]] == h[(i + 1) % 6]) t[c++] = id[h[i]];
        if (t[0] == t[1] || t[1] == t[2] || t[0] == t[2]) continue;
        u64 q = 1 + rng() % (P - 1);
        for (int i = 0; i < 3; i++) {
            int x = t[i], y = t[(i + 1) % 3];
            A[x][y] = (A[x][y] + q) % P;
            A[y][x] = (A[y][x] + P - q) % P;
        }
    }
    r.miss = cnt - 1 - rankMod(A);
    return r;
}
// homology test: key of a mod 2 edge set modulo faces
static vector<vector<u64>> basis;
static vector<int> piv;
static vector<int> eid[3];
static void red(vector<u64>& v) {
    for (size_t i = 0; i < basis.size(); i++)
        if (v[piv[i] >> 6] >> (piv[i] & 63) & 1)
            for (size_t j = 0; j < v.size(); j++) v[j] ^= basis[i][j];
}
static void homInit() {
    int E = 0;
    for (int j = 0; j < 3; j++) {
        eid[j].assign(N, -1);
        for (int g = 0; g < N; g++)
            if (eid[j][g] < 0) eid[j][g] = eid[j][R[j][g]] = E++;
    }
    basis.clear();
    piv.clear();
    int pr[3][2] = {{0, 1}, {1, 2}, {0, 2}};
    for (auto& p : pr) {
        vector<char> s(N, 0);
        for (int g = 0; g < N; g++)
            if (!s[g]) {
                vector<u64> v((E + 63) / 64, 0);
                int u = g;
                do {
                    for (int t : {0, 1}) {
                        s[u] = 1;
                        int e = eid[p[t]][u];
                        v[e >> 6] ^= 1ull << (e & 63);
                        u = R[p[t]][u];
                    }
                } while (u != g);
                red(v);
                int k = -1;
                for (int e = 0; e < E && k < 0; e++)
                    if (v[e >> 6] >> (e & 63) & 1) k = e;
                if (k < 0) continue;
                for (auto& b : basis)
                    if (b[k >> 6] >> (k & 63) & 1)
                        for (size_t j = 0; j < v.size(); j++) b[j] ^= v[j];
                basis.push_back(v);
                piv.push_back(k);
            }
    }
}
int main(int argc, char** argv) {
    int n = atoi(argv[1]), maxo = atoi(argv[2]), secs = atoi(argv[3]);
    rng.seed(atoi(argv[4]));
    map<vector<int>, int> seen;
    int cases = 0, some = 0, somed = 0, dex = 0;
    long cl = 0, pairs = 0, bad = 0;
    for (time_t t0 = time(0); time(0) - t0 < secs;) {
        if (!buildGroup(n, maxo) || !bipartite()) continue;
        int m = orderOf({1, 2}), l = orderOf({0, 2}), k = orderOf({0, 1, 0, 2});
        if (m < 3 || l < 3 || (N / 2 / m) % 2 || (N / 2 / l) % 2 || seen[{N, min(m, l), max(m, l), k}]++)
            continue;
        findHexagons();
        if (m % 2 && l % 2 && N <= 800) {
            homInit();
            int E = 3 * N / 2;
            map<vector<u64>, int> par;
            for (int it = 0; it < 20000; it++) {  // random simple Lambda cycle: loop part of a random walk
                vector<int> at(N, -1), path, xs;
                int g = 0;
                while (at[g] < 0) {
                    at[g] = path.size();
                    path.push_back(g);
                    int x = rng() % 2;
                    xs.push_back(x);
                    g = R[0][g];
                    g = x ? R[2][g] : R[1][g];
                }
                vector<u64> v((E + 63) / 64, 0);
                int L = 0;
                for (size_t i = at[g]; i < path.size(); i++) {
                    int u = path[i];
                    int e = eid[0][u];
                    v[e >> 6] ^= 1ull << (e & 63);
                    u = R[0][u];
                    int j = xs[i] ? 2 : 1;
                    e = eid[j][u];
                    v[e >> 6] ^= 1ull << (e & 63);
                    L++;
                }
                red(v);
                auto z = par.emplace(v, L % 2);
                if (z.second)
                    cl++;
                else {
                    pairs++;
                    bad += z.first->second != L % 2;
                }
            }
        }
        bool any = false, anyd = false, hasd = false;
        string out;
        for (int o : {0, 1}) {
            int base = 1 - o;
            vector<array<int, 2>> D(N, {-1, -1});
            vector<array<int, 2>> q{{0, 0}};
            D[0][0] = 0;
            for (size_t i = 0; i < q.size(); i++) {
                auto [u, p] = q[i];
                for (int x : {0, 1}) {
                    int w = R[o][x ? R[2][u] : R[base][u]];
                    if (D[w][p ^ 1] < 0) {
                        D[w][p ^ 1] = D[u][p] + 1;
                        q.push_back({w, p ^ 1});
                    }
                }
            }
            bool found = false;
            for (int L = 2; L <= 60 && !found; L += 2) {
                vector<vector<int>> ws;
                vector<int> w;
                long bud = 300000;
                function<void(int)> ex = [&](int g) {
                    if (bud-- < 0 || ws.size() > 400) return;
                    int left = L - w.size();
                    if (!left) {
                        if (!g) ws.push_back(w);
                        return;
                    }
                    int f = rng() % 2;
                    for (int y : {0, 1}) {
                        int x = y ^ f;
                        int z = R[o][g];
                        z = x ? R[2][z] : R[base][z];
                        int d = D[z][(left - 1) & 1];
                        if (d < 0 || d > left - 1) continue;
                        w.push_back(x);
                        ex(z);
                        w.pop_back();
                    }
                };
                ex(0);
                int nb = 0, good = 0, nd = 0, gd = 0, nz = 0;
                for (auto& z : ws) {
                    vector<int> M;
                    if (!simple(z, o, base, M)) continue;
                    Res r = eval(z, o, base, M);
                    if (r.miss == -2) continue;
                    if (++nb > 24) break;
                    good += !r.miss;
                    if (r.distinct) {
                        nd++;
                        gd += !r.miss;
                        nz += r.z1;
                    }
                }
                if (nb) {
                    found = true;
                    any |= good > 0;
                    anyd |= gd > 0;
                    hasd |= nd > 0;
                    char s[200];
                    sprintf(s, " o=%d lam=%d n=%d ok=%d distinct=%d ok=%d z1=%d;", o, L, nb, good, nd, gd,
                            nz);
                    out += s;
                }
            }
        }
        cases++;
        some += any;
        somed += anyd;
        dex += hasd;
        printf("N=%d m=%d l=%d k=%d%s%s\n", N, m, l, k, any ? "" : " NONE", out.c_str());
    }
    printf(
        "SUM deg %d cases %d works %d; shortest distinct exists %d works %d; homology classes %ld repeats "
        "%ld parity mismatches %ld\n",
        n, cases, some, dex, somed, cl, pairs, bad);
}
