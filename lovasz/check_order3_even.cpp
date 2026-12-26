// Checks for ORDER3_EVEN.md: groups G = <a, b, c> with (ab)^3 = (bc)^3 = 1, X bipartite, 4 | |G|, |ac| even.
// Y is the graph on the hexagons (cosets of <a,b>, type A, and <b,c>, type C), f the face <a,c>.
// The region is f, the type A hexagons on f, and a set of further hexagons; the type C hexagons on f stay outside.
// Prints the components of Y minus the ring of f, tests by rank whether a set J exists, and for small groups finds J
// and walks the boundary of the region through all of G.
//
// usage: check_order3_even degree maxorder seconds seed        random permutations
//        check_order3_even - maxorder < file                   lines "degree a.. b.. c.." with images from 0
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef unsigned long long u64;
typedef vector<int> Perm;
static const u64 P = 2147483647ULL;
static mt19937_64 rng;

static Perm mul(const Perm& g, const Perm& h) {  // g then h
    Perm r(g.size());
    for (size_t i = 0; i < g.size(); i++) r[i] = h[g[i]];
    return r;
}

static u64 power(u64 x, u64 e) {
    u64 r = 1;
    for (; e; e >>= 1, x = x * x % P)
        if (e & 1) r = r * x % P;
    return r;
}

static int rankMod(vector<vector<u64>>& A) {
    int n = A.size(), r = 0;
    for (int c = 0; c < n; c++) {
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

struct Group {
    int N = 0;
    vector<int> R[3];  // right multiplication by a, b, c

    bool build(const Perm gens[3], int limit) {
        Perm e(gens[0].size());
        iota(e.begin(), e.end(), 0);
        map<Perm, int> index{{e, 0}};
        vector<Perm> el{e};
        for (size_t i = 0; i < el.size(); i++)
            for (int j = 0; j < 3; j++) {
                Perm w = mul(el[i], gens[j]);
                auto z = index.emplace(w, (int)el.size());
                if (z.second) el.push_back(w);
                R[j].push_back(z.first->second);
                if ((int)el.size() > limit) return false;
            }
        N = el.size();
        return true;
    }
    int order(const vector<int>& word) const {
        int g = 0, k = 0;
        do {
            for (int s : word) g = R[s][g];
            k++;
        } while (g);
        return k;
    }
    bool bipartite() const {
        vector<int> colour(N, -1), queue{0};
        colour[0] = 0;
        for (size_t i = 0; i < queue.size(); i++)
            for (auto& r : R) {
                int w = r[queue[i]];
                if (colour[w] < 0) colour[w] = 1 - colour[queue[i]], queue.push_back(w);
                else if (colour[w] == colour[queue[i]]) return false;
            }
        return true;
    }
};

// H: vertex 0 is the ring point, the others are the hexagons off the ring. Is there J with H - J a tree?
struct Reduced {
    int V = 1;
    vector<array<int, 2>> edges;
    vector<vector<int>> at;  // edges at each vertex

    vector<int> tree;  // -1 for tree edges, otherwise number of the cotree edge
    vector<vector<pair<int, int>>> fn;
    int beta = 0;
    bool connected = true;

    void prepare() {
        at.assign(V, {});
        for (size_t e = 0; e < edges.size(); e++)
            for (int x : edges[e]) at[x].push_back(e);
        vector<int> parent(V, -2), up(V, -1), queue{0}, depth(V, 0);
        tree.assign(edges.size(), 0);
        parent[0] = -1;
        for (size_t i = 0; i < queue.size(); i++)
            for (int e : at[queue[i]]) {
                int x = queue[i], y = edges[e][0] ^ edges[e][1] ^ x;
                if (parent[y] != -2) continue;
                parent[y] = x, up[y] = e, tree[e] = -1, depth[y] = depth[x] + 1;
                queue.push_back(y);
            }
        connected = (int)queue.size() == V;
        fn.assign(edges.size(), {});
        beta = 0;
        for (size_t e = 0; e < edges.size(); e++) {
            if (tree[e] < 0) continue;
            tree[e] = beta;
            fn[e].push_back({beta, 1});
            for (int side : {0, 1})
                for (int x = edges[e][1 - side]; parent[x] >= 0; x = parent[x]) {
                    int s = (edges[up[x]][0] == x ? 1 : -1) * (side ? -1 : 1);
                    auto& f = fn[up[x]];
                    if (!f.empty() && f.back().first == beta) {
                        f.back().second += s;
                        if (!f.back().second) f.pop_back();
                    } else f.push_back({beta, s});
                }
            beta++;
        }
    }
    int missing(const vector<u64>& weight) const {
        vector<vector<u64>> A(beta, vector<u64>(beta, 0));
        for (int x = 1; x < V; x++) {
            if (!weight[x]) continue;
            for (auto [i, s] : fn[at[x][0]])
                for (auto [j, t] : fn[at[x][1]]) {
                    u64 w = s * t > 0 ? weight[x] : P - weight[x];
                    A[i][j] = (A[i][j] + w) % P;
                    A[j][i] = (A[j][i] + P - w) % P;
                }
        }
        return beta - rankMod(A);
    }
};

static int walked = 0, walkFailed = 0, exists = 0, notExists = 0, tooLarge = 0, cases = 0;

static void analyse(const Group& G, int l, int k) {
    int N = G.N;
    vector<int> hex[2];  // number of the type A and type C hexagon of an element
    int n = 0;
    for (int t : {0, 1}) {
        hex[t].assign(N, -1);
        for (int g = 0; g < N; g++) {
            if (hex[t][g] >= 0) continue;
            for (int u = g; hex[t][u] < 0;) {
                hex[t][u] = n;
                u = G.R[1][u];
                hex[t][u] = n;
                u = G.R[2 * t][u];
            }
            n++;
        }
    }
    vector<int> ring(n, -1);  // position on the ring; even positions are of type A
    vector<char> onFace(N, 0);
    for (int i = 0, g = 0; i < 2 * l; i++) {
        onFace[g] = 1;
        ring[hex[i % 2][g]] = i;
        g = G.R[i % 2 ? 2 : 0][g];
    }
    Reduced H;
    vector<int> id(n, 0);
    for (int h = 0; h < n; h++)
        if (ring[h] < 0) id[h] = H.V++;
    int chords = 0;
    vector<vector<int>> next(H.V);
    vector<int> sitesA(H.V, 0), sitesC(H.V, 0);
    for (int g = 0; g < N; g++) {
        if (g > G.R[1][g]) continue;
        int x = hex[0][g], y = hex[1][g];
        if (ring[x] >= 0 && ring[y] >= 0) chords += (ring[x] - ring[y] + 2 * l) % (2 * l) != 1 && (ring[y] - ring[x] + 2 * l) % (2 * l) != 1;
        else if (ring[x] >= 0) sitesA[id[y]]++, H.edges.push_back({0, id[y]});
        else if (ring[y] >= 0) sitesC[id[x]]++;
        else {
            H.edges.push_back({id[x], id[y]});
            next[id[x]].push_back(id[y]);
            next[id[y]].push_back(id[x]);
        }
    }
    map<array<int, 3>, int> components;
    vector<char> done(H.V, 0);
    for (int s = 1; s < H.V; s++) {
        if (done[s]) continue;
        vector<int> todo{s};
        done[s] = 1;
        array<int, 3> c{0, 0, 0};
        for (size_t i = 0; i < todo.size(); i++) {
            c[0]++, c[1] += sitesA[todo[i]], c[2] += sitesC[todo[i]];
            for (int y : next[todo[i]])
                if (!done[y]) done[y] = 1, todo.push_back(y);
        }
        components[c]++;
    }
    H.prepare();
    string result = "disconnected";
    if (H.connected && H.beta > 1100) result = "large", tooLarge++;
    else if (H.connected) {
        vector<u64> weight(H.V, 0);
        for (int x = 1; x < H.V; x++)
            if (H.at[x].size() == 3) weight[x] = 1 + rng() % (P - 1);
        int miss = H.missing(weight);
        result = "missing=" + to_string(miss);
        (miss ? notExists : exists)++;
        if (!miss && H.beta <= 130) {
            for (int x = 1; x < H.V; x++) {
                u64 old = weight[x];
                if (!old) continue;
                weight[x] = 0;
                if (H.missing(weight)) weight[x] = old;
            }
            auto inside = [&](int h) { return ring[h] >= 0 ? ring[h] % 2 == 0 : !weight[id[h]]; };
            auto used = [&](int g, int j) {  // is the edge g - gj on the boundary of the region?
                bool one = j == 1 ? inside(hex[0][g]) : inside(hex[j / 2][g]);
                bool two = j == 1 ? inside(hex[1][g]) : onFace[g];
                return one != two;
            };
            int g = 0, last = -1, length = 0;
            do {
                int j = 0;
                while (j < 3 && (j == last || !used(g, j))) j++;
                if (j == 3) break;
                g = G.R[j][g], last = j, length++;
            } while (g && length <= N);
            bool ok = !g && length == N;
            result += ok ? " HAMILTON" : " WALK FAILED";
            (ok ? walked : walkFailed)++;
        }
    } else notExists++;
    cases++;
    printf("|G|=%d |ac|=%d k=%d chords=%d beta=%d %s components (size, A sites, C sites):", N, l, k, chords, H.beta, result.c_str());
    for (auto& c : components) printf(" (%d,%d,%d)x%d", c.first[0], c.first[1], c.first[2], c.second);
    puts("");
}

static void consider(const Perm gens[3], int limit, set<array<int, 3>>* seen) {
    Group G;
    if (!G.build(gens, limit) || G.N % 4 || !G.bipartite()) return;
    int l = G.order({0, 2}), k = G.order({0, 1, 0, 2});
    if (l % 2 || G.order({0, 1}) != 3 || G.order({1, 2}) != 3) return;
    if (seen && !seen->insert({G.N, l, k}).second) return;
    analyse(G, l, k);
    fflush(stdout);
}

int main(int argc, char** argv) {
    int limit = atoi(argv[2]);
    if (string(argv[1]) == "-") {
        int n;
        while (cin >> n) {
            Perm gens[3];
            for (auto& g : gens) {
                g.resize(n);
                for (int& x : g) cin >> x;
            }
            consider(gens, limit, nullptr);
        }
    } else {
        int n = atoi(argv[1]);
        rng.seed(atoi(argv[4]));
        set<array<int, 3>> seen;
        Perm e(n);
        iota(e.begin(), e.end(), 0);
        auto cube = [&](const Perm& x, const Perm& y) {
            Perm z = mul(x, y);
            return x != y && mul(z, mul(z, z)) == e;
        };
        for (time_t t0 = time(0); time(0) - t0 < atoi(argv[3]);) {
            int swaps = 1 + rng() % (n / 2);
            Perm gens[3];
            for (auto& g : gens) {
                Perm s = e;
                g = e;
                shuffle(s.begin(), s.end(), rng);
                for (int i = 0; i < swaps; i++) swap(g[s[2 * i]], g[s[2 * i + 1]]);
            }
            if (gens[0] == gens[2] || !cube(gens[0], gens[1]) || !cube(gens[1], gens[2])) continue;
            consider(gens, limit, &seen);
        }
    }
    printf("%d cases: J exists in %d, does not in %d, too large %d; cycles walked %d, failed %d\n", cases, exists,
           notExists, tooLarge, walked, walkFailed);
}
