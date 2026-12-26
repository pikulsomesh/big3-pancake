/* Explicit successor rule for the Big-3 pancake network, n >= 5.
 *
 *   ./big3_rule n          walk the rule from the sorted stack, count steps until it returns
 *   ./big3_rule n print    also print the flips (0 = A, 1 = B, 2 = C), for verify.py / verify_fast.c
 *
 * A = reverse top n, B = reverse top n-1, C = reverse top n-2.
 * Flips at odd steps are A. At even steps the flip is C if use_c(p) holds, otherwise B.
 * use_c only looks at the current stack, and has the same value before and after the flip,
 * so A-edges and B/C-edges form a 2-factor. Hence the walk is a simple cycle, and it is
 * Hamiltonian exactly when it first returns to the start (before an A-flip) after n! steps.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int use_c(const unsigned char *p, int n) {
    int x = p[n-1], m = n-1;            /* bottom pancake; p[0..m-1] is read as a circle */
    if (x == 1 || x == 2) return 0;
    if (x == n) {                       /* the one extra gluing: circle is 1,2,...,n-1 */
        int up = 1, down = 1;
        for (int i = 0; i < m; i++) {
            int a = p[i], b = p[i+1 == m ? 0 : i+1];
            if (b != a % m + 1) up = 0;
            if (a != b % m + 1) down = 0;
            if (!up && !down) return 0;
        }
        return 1;
    }
    int in = 0, i1 = 0, i2 = 0;
    for (int i = 0; i < m; i++) {
        if (p[i] == n) in = i;
        else if (p[i] == 1) i1 = i;
        else if (p[i] == 2) i2 = i;
    }
    int d1 = (i1 - in + m) % m, d2 = (i2 - in + m) % m;
    /* r = neighbour of n on the side from which 1 is met before 2 */
    int r = d1 < d2 ? p[(in + 1) % m] : p[(in + m - 1) % m];
    return x == ((r == 1 || r == 3) ? n-1 : r-1);
}

static void flip(unsigned char *p, int k) {
    for (int i = 0, j = k-1; i < j; i++, j--) { unsigned char t = p[i]; p[i] = p[j]; p[j] = t; }
}

int main(int argc, char **argv) {
    int n = argc > 1 ? atoi(argv[1]) : 0, print = argc > 2 && !strcmp(argv[2], "print");
    if (n < 5 || n > 16) { fprintf(stderr, "usage: %s n [print]   (5 <= n <= 16)\n", argv[0]); return 2; }
    unsigned char p[16], start[16];
    unsigned long long steps = 0, fact = 1;
    for (int i = 0; i < n; i++) { p[i] = start[i] = i+1; fact *= i+1; }
    do {
        flip(p, n);
        int c = use_c(p, n);
        flip(p, c ? n-2 : n-1);
        if (print) { putchar('0'); putchar(c ? '2' : '1'); }
        steps += 2;
    } while (memcmp(p, start, n));
    if (print) putchar('\n');
    fprintf(stderr, "n=%d  cycle length %llu  n!=%llu  %s\n", n, steps, fact, steps == fact ? "HAMILTON" : "NOT HAMILTON");
    return steps != fact;
}
