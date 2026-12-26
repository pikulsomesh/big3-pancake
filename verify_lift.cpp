// Checker for symmetric cycles, written without using any code from the search programs.
// Input file: first line "n h", second line a flip word w in digits 0/1/2 (reverse the top
// n, n-1, n-2 pancakes). Claim checked: w repeated h times, starting from the sorted stack,
// visits every one of the n! stacks exactly once and returns to the sorted stack.
//
// Every one of the n! steps is carried out and recorded in a bitmap; the symmetry argument is
// not relied on. The h copies of w are walked in parallel: copy i starts at pi^i, where pi is the
// stack reached after one copy, and must end exactly where copy i+1 starts.
//
// Build: g++ -O2 -fopenmp -o verify_lift verify_lift.cpp
// Usage: xz -dc cycles/big3_n12_sym35.txt.xz | ./verify_lift
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Stack = std::array<uint8_t, 16>;

// Myrvold-Ruskey ranking: a bijection from permutations of 0..n-1 to 0..n!-1, in O(n).
static uint64_t mr_rank(int n, const Stack& s) {
    Stack p = s, inv{};
    for (int i = 0; i < n; i++) inv[p[i]] = i;
    uint64_t r = 0, radix = 1;
    for (int k = n; k > 1; k--) {
        int last = p[k - 1], where = inv[k - 1];
        std::swap(p[k - 1], p[where]);
        std::swap(inv[last], inv[k - 1]);
        r += radix * last;
        radix *= k;
    }
    return r;
}

int main() {
    int n = 0, h = 0;
    std::string w;
    if (!(std::cin >> n >> h >> w) || n < 4 || n > 13 || h < 1) { std::cout << "INVALID: bad input\n"; return 1; }
    uint64_t total = 1;
    for (int i = 2; i <= n; i++) total *= i;
    if (w.find_first_not_of("012") != std::string::npos || w.size() * uint64_t(h) != total) {
        std::cout << "INVALID: word length " << w.size() << " x " << h << " is not " << n << "!\n"; return 1; }

    Stack sorted{};
    for (int i = 0; i < n; i++) sorted[i] = i;
    Stack pi = sorted;
    for (char c : w) std::reverse(pi.begin(), pi.begin() + (n - (c - '0')));
    std::vector<Stack> start(h + 1, sorted);   // start[i] = pi^i
    for (int i = 0; i < h; i++)
        for (int j = 0; j < n; j++) start[i + 1][j] = start[i][pi[j]];

    std::vector<std::atomic<uint64_t>> seen((total + 63) / 64);
    uint64_t repeats = 0, broken = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+ : repeats, broken)
    for (int i = 0; i < h; i++) {
        Stack p = start[i];
        for (char c : w) {
            uint64_t r = mr_rank(n, p), bit = uint64_t(1) << (r & 63);
            if (seen[r >> 6].fetch_or(bit, std::memory_order_relaxed) & bit) repeats++;
            std::reverse(p.begin(), p.begin() + (n - (c - '0')));
        }
        if (p != start[i + 1]) broken++;
    }
    uint64_t distinct = 0;
    for (auto& x : seen) distinct += __builtin_popcountll(x.load());
    bool closes = start[h] == sorted;
    bool ok = !repeats && !broken && closes && distinct == total;
    std::cout << "n=" << n << " copies=" << h << " steps=" << w.size() * uint64_t(h) << " distinct=" << distinct
              << " repeats=" << repeats << " broken_joins=" << broken << " closes=" << closes
              << (ok ? " VALID" : " INVALID") << "\n";
    return !ok;
}
