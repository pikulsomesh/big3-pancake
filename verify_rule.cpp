// Independent check of the explicit rule in explicit_rule/PROOF.md, section 1. Written from the
// rule's statement only, without reading explicit_rule/big3_rule.c or check_proof.py.
//
// It walks the rule from the sorted stack, marks every stack in a bitmap, and requires n! distinct
// stacks and a return to the start. It does not assume that the rule gives a bijection.
//
// Build: g++ -O2 -o verify_rule verify_rule.cpp        Usage: ./verify_rule 12
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

static int n, m; // m = n - 1
static uint64_t factorial[14];

// Values are 1..n as in the statement; p[0] is the top pancake and p[n-1] the bottom one.
static bool in_S(const uint8_t* p) {
    int x = p[n - 1];
    if (x == 1 || x == 2) return false;
    if (x == n) { // K must be the circle (1 2 ... m), in either direction
        int at = std::find(p, p + m, 1) - p;
        bool up = true, down = true;
        for (int i = 0; i < m; i++) {
            up = up && p[(at + i) % m] == i + 1;
            down = down && p[(at + m - i) % m] == i + 1;
        }
        return up || down;
    }
    int at = std::find(p, p + m, n) - p;
    int step = 1; // direction from n that meets 1 before 2
    for (int i = 1; i < m; i++) {
        int v = p[(at + i) % m];
        if (v == 1) break;
        if (v == 2) { step = m - 1; break; }
    }
    int r = p[(at + step) % m];
    int phi = (r == 1 || r == 3) ? m : r - 1; // r = 2 cannot occur
    return x == phi;
}

static uint64_t lex_rank(const uint8_t* p) {
    uint64_t r = 0;
    uint32_t used = 0; // bit v set when value v+1 has been seen
    for (int i = 0; i < n; i++) {
        int v = p[i] - 1;
        r += (v - __builtin_popcount(used & ((1u << v) - 1))) * factorial[n - 1 - i];
        used |= 1u << v;
    }
    return r;
}

int main(int argc, char** argv) {
    n = argc > 1 ? atoi(argv[1]) : 0;
    m = n - 1;
    if (n < 5 || n > 13) { fprintf(stderr, "usage: verify_rule n   (5 <= n <= 13)\n"); return 2; }
    factorial[0] = 1;
    for (int i = 1; i <= 13; i++) factorial[i] = factorial[i - 1] * i;
    const uint64_t total = factorial[n];
    std::vector<uint64_t> seen((total + 63) / 64);
    uint8_t p[16];
    for (int i = 0; i < n; i++) p[i] = i + 1;

    // Marks are delayed by a short queue so that the bitmap word can be prefetched.
    const int Q = 32;
    uint64_t queue[Q];
    uint64_t distinct = 0;
    auto mark = [&](uint64_t r) {
        uint64_t bit = uint64_t(1) << (r & 63);
        distinct += !(seen[r >> 6] & bit);
        seen[r >> 6] |= bit;
    };
    for (uint64_t t = 0; t < total; t++) {
        uint64_t r = lex_rank(p);
        __builtin_prefetch(&seen[r >> 6], 1);
        if (t >= Q) mark(queue[t % Q]);
        queue[t % Q] = r;
        int k = (t % 2 == 0) ? n : in_S(p) ? n - 2 : n - 1;
        std::reverse(p, p + k);
    }
    for (uint64_t i = 0; i < std::min<uint64_t>(Q, total); i++) mark(queue[i]);
    bool closes = lex_rank(p) == 0;
    bool ok = closes && distinct == total;
    printf("n=%d steps=%llu distinct=%llu closes=%d %s\n", n, (unsigned long long)total,
           (unsigned long long)distinct, closes, ok ? "VALID" : "INVALID");
    return !ok;
}
