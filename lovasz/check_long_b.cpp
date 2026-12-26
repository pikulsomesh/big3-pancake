// Search for a counterexample to the conjecture in section 6 of TWO_GENERATORS.md where b is long
// and has few cosets.
//
//   g++ -O2 -o check_long_b check_long_b.cpp
//   ./check_long_b seconds seed
//
// a = (a0, x -> ux + c) and b = (b0, x -> x + 1) act on a few points and on Z_r. Kept: |a| = 4, |b|
// even and at least 8, a^2 not a power of b, at most 18 cosets of <b>. All choices of matchings are
// tried for up to 10 cosets, up to symmetry; for more cosets random ones, as many as half of all.
// Groups that agree in order, |b| and the orders of three words are counted once. Output: for each
// number N of cosets, in how many groups some choice connects the cosets of <a> (ok) or none was
// found (fail).
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
typedef vector<int> P;
mt19937 R;
P mul(const P& a, const P& b) {
    P c(a.size());
    for (size_t i = 0; i < a.size(); i++) c[i] = b[a[i]];
    return c;
}
int ord(const P& a) {
    P id(a.size()), c = a;
    iota(id.begin(), id.end(), 0);
    int k = 1;
    while (c != id) {
        c = mul(c, a);
        if (++k > 3000) return -1;
    }
    return k;
}
P rnd(int d, vector<int> L) {
    P p(d), q(d);
    iota(p.begin(), p.end(), 0);
    q = p;
    shuffle(q.begin(), q.end(), R);
    int i = 0;
    while (i < d) {
        int l = L[R() % L.size()];
        if (i + l > d) break;
        for (int j = 0; j < l; j++) p[q[i + j]] = q[i + (j + 1) % l];
        i += l;
    }
    return p;
}
int main(int c, char** v) {
    double T = atof(v[1]);
    R.seed(atoi(v[2]));
    auto t0 = chrono::steady_clock::now();
    auto el = [&] { return chrono::duration<double>(chrono::steady_clock::now() - t0).count(); };
    set<vector<int>> seen;
    map<array<int, 3>, array<int, 2>> tot;
    while (el() < T) {
        int d = 1 + R() % 9, r = 2 + R() % 48;
        P a0 = rnd(d, {1, 2, 4, 4}), b0 = rnd(d, {1, 2, 3, 4, 5, 6});
        int u = 1 + R() % r;
        if (__gcd(u, r) > 1 || (long)u * u % r * u % r * u % r != 1 % r) continue;
        int cc = R() % r;
        P a(d + r), b(d + r);
        for (int i = 0; i < d; i++) a[i] = a0[i], b[i] = b0[i];
        for (int x = 0; x < r; x++) a[d + x] = d + (u * x + cc) % r, b[d + x] = d + (x + 1) % r;
        if (ord(a) != 4) continue;
        int n = ord(b);
        if (n < 8 || n % 2) continue;
        P a2 = mul(a, a), p = b;
        bool in = 0;
        for (int i = 1; i < n; i++, p = mul(p, b))
            if (p == a2) in = 1;
        if (in) continue;
        map<P, int> id;
        vector<P> e;
        P I(d + r);
        iota(I.begin(), I.end(), 0);
        id[I] = 0;
        e.push_back(I);
        vector<int> A, B;
        bool ok = 1;
        for (size_t i = 0; i < e.size() && ok; i++) {
            for (int s = 0; s < 2; s++) {
                P g = mul(e[i], s ? b : a);
                auto it = id.emplace(g, e.size());
                if (it.second) e.push_back(g);
                (s ? B : A).push_back(it.first->second);
            }
            if ((int)e.size() > 18 * n || e.size() > 6000) ok = 0;
        }
        if (!ok) continue;
        int G = e.size(), N = G / n;
        if (N > 18) continue;
        P ab = mul(a, b), q = mul(a, mul(b, mul(mul(a2, a), b))), w = mul(a2, b);
        if (!seen.insert({G, n, ord(ab), ord(q), ord(w)}).second) continue;
        vector<int> ca(G, -1), M;
        int m = 0;
        for (int i = 0; i < G; i++)
            if (ca[i] < 0) {
                int j = i;
                do {
                    ca[j] = m;
                    j = A[j];
                } while (j != i);
                m++;
            }
        vector<vector<int>> C;
        vector<char> vis(G, 0);
        for (int i = 0; i < G; i++)
            if (!vis[i]) {
                C.push_back({});
                int j = i;
                do {
                    vis[j] = 1;
                    C.back().push_back(ca[j]);
                    j = B[j];
                } while (j != i);
            }
        int best = 1e9, good = 0, tr = 0;
        vector<int> uf(m);
        long lim = 1L << (N - 1);
        for (long s = 0; s < lim; s++) {
            long S = N <= 10 ? s : (R() & (2 * lim - 1));
            iota(uf.begin(), uf.end(), 0);
            int k = m;
            auto F = [&](int x) {
                while (uf[x] != x) x = uf[x] = uf[uf[x]];
                return x;
            };
            for (int i = 0; i < N; i++)
                for (int j = S >> i & 1; j < n; j += 2) {
                    int x = F(C[i][j]), y = F(C[i][(j + 1) % n]);
                    if (x != y) uf[x] = y, k--;
                }
            best = min(best, k);
            tr++;
            if (k == 1) {
                good++;
                break;
            }
        }
        tot[{N, 0, 0}][best > 1]++;
        if (best > 1) {
            printf("FAIL G=%d n=%d N=%d best=%d r=%d u=%d c=%d a0:", G, n, N, best, r, u, cc);
            for (int x : a0) printf(" %d", x);
            printf(" b0:");
            for (int x : b0) printf(" %d", x);
            puts("");
        }
    }
    for (auto& t : tot) printf("N=%d ok %d fail %d\n", t.first[0], t.second[0], t.second[1]);
}
