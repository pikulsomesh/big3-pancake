// Tests SHORT_RINGS.md: for a random bipartite group with (ab)^3 = 1 and both quotients
// |G|/2|bc|, |G|/2|ac| even, take the shortest rings of hexagons with an even number of steps
// from {a, b} that leave an odd number of cycles, and test whether the untouched hexagons can
// join everything into one cycle. The test is the rank of a random skew matrix; full rank is a
// certificate that the forest of triples exists.
// usage: check_short_rings degree maxorder seconds seed [minorder]
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <functional>
#include <map>
#include <numeric>
#include <random>
#include <vector>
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

enum { NOT_SIMPLE = -1, EVEN_COUNT = -2, TOO_LARGE = -3 };

// Toggle the ring, starting from the 2-factor of c-edges and base-edges (base = a or b).
// Returns the missing rank (0: a Hamilton cycle exists) or one of the codes above.
static int missingRank(const vector<int>& ring, int base) {
    vector<char> onRing(hexes.size(), 0);
    vector<array<int, 2>> F(N);
    for (int g = 0; g < N; g++) F[g] = {R[2][g], R[base][g]};
    int g = 0;
    for (int s : ring) {
        int in = R[2][g], out = step(g, s), h = hexOf[in];
        if (onRing[h]) return NOT_SIMPLE;
        onRing[h] = 1;
        int p = posOf[in], q = posOf[out];
        int mate[6] = {-1, -1, -1, -1, -1, -1}; // the removed edges on this hexagon
        for (int i = 1; i < 6; i++) {
            int u = (p + i) % 6, w = (u + 1) % 6;
            if (u == q || mate[u] >= 0) continue;
            mate[u] = w;
            mate[w] = u;
        }
        for (int i = 0; i < 6; i++) {
            int u = hexes[h][i], next = hexes[h][(i + 1) % 6], prev = hexes[h][(i + 5) % 6];
            if (i == p || i == q) F[u] = {next, prev};
            else F[u] = {R[2][u], mate[i] == (i + 1) % 6 ? prev : next};
        }
        g = out;
    }
    vector<int> id(N, -1);
    int count = 0;
    for (int s = 0; s < N; s++) {
        if (id[s] >= 0) continue;
        int u = s, from = F[s][1];
        do {
            id[u] = count;
            int w = F[u][0] == from ? F[u][1] : F[u][0];
            from = u;
            u = w;
        } while (id[u] < 0);
        if (u != s) { puts("not a 2-factor"); exit(1); }
        count++;
    }
    if (count % 2 == 0) return EVEN_COUNT;
    if (count > 700) return TOO_LARGE;
    vector<vector<u64>> A(count, vector<u64>(count, 0));
    for (size_t h = 0; h < hexes.size(); h++) {
        if (onRing[h]) continue;
        int t[3], c = 0;
        for (int i = 0; i < 6; i++)
            if (R[base][hexes[h][i]] == hexes[h][(i + 1) % 6]) t[c++] = id[hexes[h][i]];
        if (t[0] == t[1] || t[1] == t[2] || t[0] == t[2]) continue;
        u64 r = 1 + rng() % (P - 1);
        for (int i = 0; i < 3; i++) {
            int x = t[i], y = t[(i + 1) % 3];
            A[x][y] = (A[x][y] + r) % P;
            A[y][x] = (A[y][x] + P - r) % P;
        }
    }
    return count - 1 - rankMod(A);
}

// closed step words of length r from the identity with an even number of steps in {a, b}
static vector<vector<int>> closedWords(int r, const vector<array<int, 2>>& dist) {
    vector<vector<int>> words;
    vector<int> w;
    long budget = 300000;
    function<void(int, int)> extend = [&](int g, int parity) {
        if (budget-- < 0 || words.size() > 400) return;
        int left = r - w.size();
        if (!left) {
            if (!g && !parity) words.push_back(w);
            return;
        }
        int order[3] = {0, 1, 2};
        shuffle(order, order + 3, rng);
        for (int s : order) {
            int z = step(g, s), p = parity ^ (s < 2);
            if (dist[z][p] < 0 || dist[z][p] > left - 1) continue;
            w.push_back(s);
            extend(z, p);
            w.pop_back();
        }
    };
    extend(0, 0);
    shuffle(words.begin(), words.end(), rng);
    return words;
}

int main(int argc, char** argv) {
    int n = atoi(argv[1]), maxo = atoi(argv[2]), secs = atoi(argv[3]);
    rng.seed(atoi(argv[4]));
    int mino = argc > 5 ? atoi(argv[5]) : 0;
    map<vector<int>, int> seen;
    int cases = 0, some = 0, all = 0, failed = 0, noRing = 0;
    for (time_t t0 = time(0); time(0) - t0 < secs;) {
        if (!buildGroup(n, maxo) || N < mino || !bipartite()) continue;
        int m = orderOf({1, 2}), l = orderOf({0, 2}), k = orderOf({0, 1, 0, 2});
        if (m < 3 || l < 3 || (N / 2 / m) % 2 || (N / 2 / l) % 2) continue;
        if (seen[{N, min(m, l), max(m, l), k}]++) continue;
        findHexagons();
        vector<array<int, 2>> dist(N, {-1, -1}); // steps from (g, parity) to (1, even)
        vector<array<int, 2>> queue{{0, 0}};
        dist[0][0] = 0;
        for (size_t i = 0; i < queue.size(); i++) {
            auto [u, p] = queue[i];
            for (int s = 0; s < 3; s++) {
                int w = stepBack(u, s), pw = p ^ (s < 2);
                if (dist[w][pw] >= 0) continue;
                dist[w][pw] = dist[u][p] + 1;
                queue.push_back({w, pw});
            }
        }
        int odd = 0, good = 0, r = 2;
        for (; r <= 70 && !odd; r++) {
            int rings = 0;
            for (auto& w : closedWords(r, dist)) {
                if (rings == 12) break;
                for (int base : {1, 0}) {
                    int z = missingRank(w, base);
                    if (z == NOT_SIMPLE || z == TOO_LARGE) break;
                    rings += base;
                    if (z == EVEN_COUNT) continue;
                    odd++;
                    good += z == 0;
                }
            }
        }
        cases++;
        if (!odd) noRing++;
        else if (!good) failed++;
        else { some++; all += good == odd; }
        printf("|G|=%d |bc|=%d |ac|=%d k=%d ring length %d: %d of %d work\n", N, m, l, k, r - 1, good, odd);
    }
    printf("degree %d: %d cases, a shortest ring works in %d (every one tried in %d), fails in %d, no ring found in %d\n",
           n, cases, some, all, failed, noRing);
}
