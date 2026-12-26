// Checks for TWO_GENERATORS.md.
// Random permutations a, b of even orders m, n generate a group G. In every coset of <a> and of <b>
// one of the two perfect matchings of the cycle is chosen. Together they form a 2-factor of
// Cay(G; a, b).
//
//   ./check_two_generators walk m n maxorder seconds seed
//       local search for a choice with few cycles
//   ./check_two_generators connect m n maxorder seconds seed
//       all choices in the cosets of <b> (at most 18 of them): the least number of components of the
//       graph on the cosets of <a> that the chosen b-edges give
//
// The results are split by whether a^2 is a power of b, and by whether the graph is bipartite.
//
// Groups that agree in order and in the orders of a few words are counted once.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
typedef vector<unsigned char> Perm;

static mt19937 rng;

static Perm mul(const Perm& x, const Perm& y) {  // first x, then y
  Perm z(x.size());
  for (size_t i = 0; i < x.size(); i++) z[i] = y[x[i]];
  return z;
}

static Perm inverse(const Perm& x) {
  Perm z(x.size());
  for (size_t i = 0; i < x.size(); i++) z[x[i]] = i;
  return z;
}

static int order(const Perm& p) {
  int o = 1;
  vector<char> seen(p.size());
  for (size_t i = 0; i < p.size(); i++) {
    int len = 0;
    for (int j = i; !seen[j]; j = p[j]) seen[j] = 1, len++;
    if (len) o = lcm(o, len);
  }
  return o;
}

// a random permutation of d points whose cycle lengths divide k
static Perm randomPerm(int d, int k) {
  vector<int> pts(d);
  iota(pts.begin(), pts.end(), 0);
  shuffle(pts.begin(), pts.end(), rng);
  Perm p(d);
  for (int i = 0; i < d;) {
    vector<int> lengths;
    for (int e = 1; e <= k && i + e <= d; e++)
      if (k % e == 0) lengths.push_back(e);
    int e = lengths[rng() % lengths.size()];
    for (int j = 0; j < e; j++) p[pts[i + j]] = pts[i + (j + 1) % e];
    i += e;
  }
  return p;
}

struct Group {
  int size = 0;
  vector<int> right[2];  // right multiplication by a and by b
};

static bool generate(const Perm& a, const Perm& b, int maxOrder, Group& g) {
  Perm e(a.size());
  iota(e.begin(), e.end(), 0);
  map<Perm, int> index{{e, 0}};
  vector<Perm> elems{e};
  for (size_t i = 0; i < elems.size(); i++)
    for (int s = 0; s < 2; s++) {
      Perm z = mul(elems[i], s ? b : a);
      auto it = index.find(z);
      if (it == index.end()) {
        if ((int)elems.size() >= maxOrder) return false;
        it = index.emplace(z, (int)elems.size()).first;
        elems.push_back(z);
      }
      g.right[s].push_back(it->second);
    }
  g.size = elems.size();
  return true;
}

static bool bipartite(const Group& g) {
  vector<int> colour(g.size, -1), queue{0};
  colour[0] = 0;
  for (size_t i = 0; i < queue.size(); i++)
    for (int s = 0; s < 2; s++) {
      int x = queue[i], y = g.right[s][x];
      if (colour[y] < 0) {
        colour[y] = 1 - colour[x];
        queue.push_back(y);
      } else if (colour[y] == colour[x]) {
        return false;
      }
    }
  return true;
}

static vector<vector<int>> cosets(const vector<int>& right) {
  vector<vector<int>> out;
  vector<char> seen(right.size());
  for (size_t i = 0; i < right.size(); i++) {
    if (seen[i]) continue;
    vector<int> w;
    for (int j = i; !seen[j]; j = right[j]) seen[j] = 1, w.push_back(j);
    out.push_back(w);
  }
  return out;
}

static int walk(const Group& g) {
  vector<vector<int>> cyc[2] = {cosets(g.right[0]), cosets(g.right[1])};
  vector<int> mate[2] = {vector<int>(g.size), vector<int>(g.size)};
  struct Place { int side, k; };
  vector<Place> places;
  for (int s = 0; s < 2; s++)
    for (size_t k = 0; k < cyc[s].size(); k++) places.push_back({s, (int)k});
  vector<int> state(places.size());
  auto put = [&](int p, int c) {
    const vector<int>& w = cyc[places[p].side][places[p].k];
    int len = w.size();
    for (int i = c; i < len + c; i += 2) {
      int x = w[i % len], y = w[(i + 1) % len];
      mate[places[p].side][x] = y;
      mate[places[p].side][y] = x;
    }
    state[p] = c;
  };
  for (size_t p = 0; p < places.size(); p++) put(p, rng() % 2);
  vector<int> mark(g.size);
  int stamp = 0;
  auto count = [&] {
    stamp++;
    int cycles = 0;
    for (int i = 0; i < g.size; i++) {
      if (mark[i] == stamp) continue;
      cycles++;
      int x = i;
      do {
        mark[x] = stamp;
        x = mate[0][x];
        mark[x] = stamp;
        x = mate[1][x];
      } while (x != i);
    }
    return cycles;
  };
  int cur = count(), best = cur, limit = max<int>(3000, 40 * places.size());
  for (int it = 0; it < limit && best > 1; it++) {
    int p = rng() % places.size(), q = rng() % 3 ? -1 : (int)(rng() % places.size());
    put(p, !state[p]);
    if (q >= 0) put(q, !state[q]);
    int now = count();
    if (now <= cur || rng() % 200 == 0) {
      cur = now;
      best = min(best, cur);
    } else {
      put(p, !state[p]);
      if (q >= 0) put(q, !state[q]);
    }
  }
  return best;
}

static int connectAll(const Group& g) {
  vector<vector<int>> ca = cosets(g.right[0]), cb = cosets(g.right[1]);
  int nb = cb.size();
  if (nb > 18) return -1;
  vector<int> which(g.size), root(ca.size());
  for (size_t k = 0; k < ca.size(); k++)
    for (int x : ca[k]) which[x] = k;
  auto find = [&](int x) {
    while (root[x] != x) x = root[x] = root[root[x]];
    return x;
  };
  int best = ca.size();
  for (long mask = 0; mask < 1L << nb && best > 1; mask++) {
    iota(root.begin(), root.end(), 0);
    int comps = ca.size();
    for (int k = 0; k < nb; k++) {
      int len = cb[k].size(), c = mask >> k & 1;
      for (int i = c; i < len + c; i += 2) {
        int x = find(which[cb[k][i % len]]), y = find(which[cb[k][(i + 1) % len]]);
        if (x != y) root[x] = y, comps--;
      }
    }
    best = min(best, comps);
  }
  return best;
}

int main(int argc, char** argv) {
  if (argc != 7) {
    puts("usage: check_two_generators walk|connect m n maxorder seconds seed");
    return 1;
  }
  bool connect = !strcmp(argv[1], "connect");
  int m = atoi(argv[2]), n = atoi(argv[3]), maxOrder = atoi(argv[4]);
  double seconds = atof(argv[5]);
  rng.seed(atoi(argv[6]));
  clock_t start = clock();
  set<vector<int>> seen;
  map<array<int, 3>, int> tally;
  while ((clock() - start) / (double)CLOCKS_PER_SEC < seconds) {
    int d = 4 + rng() % 11;
    Perm a = randomPerm(d, m), b = randomPerm(d, n);
    if (order(a) != m || order(b) != n) continue;
    Group g;
    if (!generate(a, b, maxOrder, g) || g.size == m || g.size == n) continue;
    int bip = bipartite(g);
    Perm ai = inverse(a), bi = inverse(b);
    vector<int> key{g.size, bip, order(mul(a, b)), order(mul(a, bi)),
                    order(mul(mul(a, b), mul(ai, bi))), order(mul(mul(a, a), b))};
    if (!seen.insert(key).second) continue;
    int best = connect ? connectAll(g) : walk(g);
    if (best < 0) continue;
    int common = 0;  // is a^2 a power of b?
    {
      Perm a2 = mul(a, a), p = b;
      for (int i = 1; i < n; i++, p = mul(p, b))
        if (p == a2) common = 1;
    }
    tally[{common, bip, best}]++;
    if (connect && best > 1) {
      printf("not connected: |G| = %d, least %d components, a =", g.size, best);
      for (int x : a) printf(" %d", x);
      printf(", b =");
      for (int x : b) printf(" %d", x);
      puts("");
    }
  }
  for (auto& [k, v] : tally)
    printf("%s (%d,%d) a^2 %s <b>, %s: %s %d in %d groups\n", argv[1], m, n, k[0] ? "in" : "not in",
           k[1] ? "bipartite" : "not bipartite",
           connect ? "least number of components" : "cycles reached", k[2], v);
}
