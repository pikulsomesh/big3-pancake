# Merging a set of points, for smaller degree

**Status.** Written proof with computer checks, by an AI session. A second AI session checked it line by line and found no gap in the theorems. Theorem 2 and its Hamilton cycle are proved in Lean by a different count, with nothing assumed and also for l = 2 ([`lean/FaceAny`](lean/FaceAny/README.md)). Theorem 1 and the Corollary for 8 ≤ d < 40 are proved in Lean too, with nothing assumed ([`lean/FaceSmall`](lean/FaceSmall/README.md)). No independent expert has reviewed it. The finite inequalities are checked in exact fractions. Taken as given: Lovász's min-max formula with the normalisation of [PROOF.md](PROOF.md), section 5, Lemma 1'' of [EVEN.md](EVEN.md), the face switch of [FACE.md](FACE.md), section 3, and [ORDER4.md](ORDER4.md), section 3 (only for |S| = 2).

[FACE_ANY.md](FACE_ANY.md) has a shorter proof for d >= 72, found independently and with a different count. Here the bound is d >= 40, or d >= 8 with one condition.

## 0. Results

G, a, b, c, (ab)^3 = 1, D = <b,c>, points = cosets of D, triples {gD, gaD, gbaD}, a not in D, Γ = graph of neighbours, d = its degree,
v = number of points. **n = d/2.** A *unit* is μ triples (μ = triples on a pair of neighbours): every point is on n units, every pair of
neighbours on exactly 1 unit. S = any set of points, l = |S|, U = V∖S. A triple is *blocked* if at least two of its points are in S.
**p = number of units of triples with exactly two points in S** (so p = (blocked triples with a point outside S)/μ).

**Theorem 1 (proved).** Let v and l be even, 4 <= l <= d/2 (so d >= 8), and **p < d − 1**. After S is merged to one point, there are
(v − l)/2 unblocked triples that form a forest and join everything.

**Theorem 2 (proved).** If d >= 40 the same holds for *every* even set S with 4 <= l <= d/2. No condition on p.

(For l = 2 and d >= 6 the forest exists too: ORDER4.md, section 3, case |S| = 2; that argument uses only |S| = 2.)

**Corollary (proved from 1, 2).** Let l = |ac| be even, 4 <= l <= d/2, and let the face <a,c> visit l different points. Then Cay(G;a,b,c)
has a Hamilton cycle if d >= 40, and also for 8 <= d < 40 if p < d − 1. Let J be the number of neighbours in S of a point of S (it is the
same for all of them, as <a,c> is transitive on S). p <= lJ/2, so the condition holds whenever J <= 3, and for J = 4 whenever l <= d/2 − 1.
(J <= 3: 3l/2 <= 3n/2 < 2n − 1 as n >= 4. J = 4: 2l <= 2n − 2.)
*Proof.* v odd: PROOF.md. v even: Corollary of FACE_DENSE.md, word for word.

So (Q1), (Q2), (Q3) of Theorem M+ are not needed, and d >= 60 becomes d >= 40, or d >= 8 with the single condition p < d − 1, which is
read off one face. (Q3) is in fact automatic for every S with l < d (Lemma B).

## 1. Notation and two facts about counting

For x in U: bl(x), z(x) = units at x with two, exactly one point in S; ζ(x) = z(x) + 2bl(x) = number of neighbours in S.
(1.1) ζ(x) <= l <= n, so **bl(x) <= n/2**; Σ_U bl = p.
Let 2ε = number of ordered pairs of neighbours in S. Then p <= ε <= l(l−1)/2, and M := Σ_U ζ = 2nl − 2ε <= 2nl − 2p.
For X ⊆ U let F(X) = units of unblocked triples that meet X and U∖X.
(1.2) An edge between two points of U lies on 1 unit, all of it unblocked; a triple counted in F(X) has at most two edges from X to U∖X. So
e(X, U∖X) <= 2F(X), and as x in X has >= 2n − ζ(x) − (|X|−1) neighbours in U∖X:
   2F(X) >= Σ_{x∈X} (2n + 1 − |X| − ζ(x)) >= |X|(2n + 1 − |X| − l).
(1.3) δ(X) = e(X,U∖X) + ζ(X) <= 2F(X) + ζ(X)   (δ = edges of Γ leaving X).

k0 = ⌈d/3⌉; φ = min of i(d−i+1), k0<=i<=2k0−2, and d·k0. **Lemma 1''** (EVEN.md): |A|, |A^c| >= k0 implies δ(A) >= φ. And φ >= 2d²/9 = 8n²/9.

**Lemma A (cut bound).** If d >= 6 and |A|, |A^c| >= 3, then δ(A) >= 3(d−2), so at least 3n − 3 units cross A.
*Proof.* The proof of Lemma 1 in PROOF.md with 3(d−2) in place of 2d: take a counterexample with δ, then |A|, minimal, so |A| <= v/2. If a translate gA ≠ A meets A, the uncrossing
step there, used for A∩gA and A∪gA and also for A∖gA and gA∖A, gives |A| <= 4, and 3(d−2) <= 4(d−3) for d >= 6; otherwise A is independent and δ(A) = d|A| >= 3d. ∎

**Lemma B (connectivity).** Removing fewer than d points from Γ leaves a connected graph. (Watkins, Mader; proof for completeness.)
*Proof.* N(A) = points outside A with a neighbour in A. Suppose Γ is not complete; κ = min |N(A)| over nonempty A with A ∪ N(A) ≠ V. A set
attaining κ is a *fragment*; take one, A, of least size s. V∖A∖N(A) is a fragment too [its neighbours lie in N(A), and it is nonempty], so
v − κ >= 2s. Let B = gA ≠ A meet A. |N(A∩B)| + |N(A∪B)| <= 2κ. |N(A∩B)| >= κ [A∩B has nonempty rest]. So |N(A∪B)| <= κ and
|A∪B| + |N(A∪B)| <= 2s − 1 + κ < v; so A∪B has nonempty rest, |N(A∪B)| >= κ, |N(A∩B)| = κ, and A∩B is a smaller fragment. Contradiction.
So the translates of A partition V. A induces a connected graph [a component C of it has N(C) ⊆ N(A), so it is a fragment]. If s >= 2, A contains
an edge, so by edge-transitivity each edge is inside a translate, against connectivity of Γ. So s = 1, κ = d. ∎

**Lemma C (matching).** Let X1, X2 ⊆ U be disjoint, R = U∖X1∖X2, and σ = units of (unblocked) triples meeting X1 and X2. Then
σ >= min(|X1|, |X2|, 2n − l − |R|).
*Proof.* Let K be a vertex cover of the edges between X1 and X2. If K contains neither X1 nor X2, removing S ∪ R ∪ K separates X1∖K from X2∖K,
so |K| >= d − l − |R| (Lemma B). By König there is a matching of that size between X1 and X2. Each of its edges is on 1 unit, and a triple contains
at most one edge of a matching. ∎
With R empty: F(X) >= min(|X|, |U∖X|, 2n − l) for every X ⊆ U.   (C')

## 2. A failure

Suppose there is no such forest. As in ORDER4.md, section 3, there is a partition of V with S inside a part Y0 and big blocks Q (sets of N >= 3 parts),
two blocks sharing at most one part, every three-part triple in a block, with
   Σ_Y (|Y| − 2) + Σ_Q c_Q <= l − 4,     c_Q = N − 2 (N even), N − 1 (N odd).            (2.1)
(Merged system: v' = v−l+1 odd points, 2ν <= v'−3. Blocked triples meet at most two parts, so they may be added as blocks of value 0.)
Multiply by n. Every two-part triple has a *host* (two points) and a *guest*; host pays 1 per unit to the guest. For a part Y: q = hosted units,
g = units as a guest, t = units of three-part triples at Y, t_Q those of Q, e = units inside. n|Y| = 2q + 3e + g + t.
Y0 = S ∪ Y°, κ = |Y°|. *Singles* = parts of one point other than Y0; *ordinary* = other parts with k >= 2 points. B = B_Q = singles in Q, b = |B|, j = ordinary
parts in Q. τ_Q = units of three-part triples of Q whose point in Y0 is in Y°. C_Q = Σ_{x∈B} (n − t_Q(x)); C'_Q = Σ_{x∈B}(n − bl(x) − t_Q(x)) counts only
unblocked triples. C' >= 0.
(2.2) A pair (k = 2) has q <= 1; an ordinary part has q <= min(k(k−1)/2, nk/2).
(2.3) If Y0 ∈ Q, an unblocked triple with a point in B and one in U∖B that is not counted in C'_Q is a three-part triple of Q, and its points outside B are in the
ordinary parts of Q, or in Y0.

### Sizes of the exceptional sets (used in both proofs)
*Kind I*: Y0 ∈ Q, j = 0, N even (b >= 3 odd), C' + τ_Q < n. By (2.3) F(B) <= C' + τ_Q < n.
*Kind II*: Y0 ∈ Q, j = 1, N even (b >= 2 even), the ordinary part is a pair Y, and C' + τ_Q < u, u the burden of Y (u <= 1 in section 3, u <= 2 in section 4).
Put B' = B ∪ Y. X_Q := B for kind I, B' for kind II. The X_Q are disjoint, as two blocks with Y0 share only Y0.
- I: (1.2) gives b(2n+1−b−l) < 2n. For n >= 6 and l <= n the left side is >= b(n+1−b) >= 2n for 3 <= b <= n−2 (concave; ends 3(n−2), 3(n−2)). So **b > n − 2** >= 2n/3, b >= k0.
  For n < 6 we have l = 4, and b = 3 gives 3(2n−6) >= 2n for n >= 4.5; for n = 4, k0 = 3. So b >= k0 always.
- II: edges from B to U∖B: at most 2b to Y, and at most 2(C'+τ_Q) others. So b(2n+1−b−l) < 2b + 2u, b(n−1−b) < 2u. For u <= 1, n >= 4 and for u <= 2, n >= 6 this fails for
  2 <= b <= n−2 (ends 2(n−3), n−2; for u=2 n>=20 only is used). So **b > n − 2, |B'| > n** >= k0.

## 3. Proof of Theorem 1

**Pairs and shares.** f(Y) = n(k−2) + g − q = n(2k−2) − 3q − 3e − t for ordinary Y (value after the payments); Lemma 2 of PROOF.md holds.
Shares: a pair with f < 0 (then t > 0) gives its whole f to ONE block that contains it, one without Y0 if there is one; its *burden* is −f <= q <= 1, and if β = 1,
−f = 3q + t − 2n. k = 3: f/2 to each block with t_Q > n. k >= 4: t_Q/2. Other pairs 0. (Difference to PROOF.md section 7: there −f is split among the blocks.)

**Blocks without Y0 pay for themselves:** C_Q + nj + shares >= 2n (N even), >= n (N odd). Put γ = n − 3 >= 1, so Lemma A says: >= 2n + γ units cross. The complement of every set below
contains S, so has >= 4 points. W = union of the parts of Q; F(Y) = units not in Q that touch Y and leave W; w (j = 2) = units inside Y1 ∪ Y2, not inside one of them. (4): F(Y) + t_Q(Y) + w <= nk − q.
 (W) C + ΣF(Y) >= 2n+γ.  (Z) b >= 3: C + Σt_Q(Y) >= 2n+γ.  (ZY) j = 2: C + F(Y1) + w + t2 >= 2n+γ.
 (Z) holds also for b = 2, j = 2, C <= n: with s <= 1 units {z,z',y}, t1+t2 = 2(2n−C−2s)+s, so C+t1+t2 >= 4n−C−3 >= 2n+γ.
- j >= 3: nj − j >= 2n (n >= 4: 3n−3 >= 2n). j = 2, N odd: 2n − 2 >= n. j = 0: C >= 2n+γ.
- j = 1, N odd: only a pair with burden matters: C >= 2n+γ−F >= γ + q + t_Q >= q.
- j = 1, N even (b >= 3), need C + share >= n. k >= 4: C >= 2n−t, share t/2. k = 3: t <= n: C >= n; t > n: (Z)+(W)+(4): 2C >= n + q, share >= (n−q)/2.
  k = 2: (Z)+(W)+(4): 2C >= 2n + 2γ + q, so C >= n + γ + q/2 >= n + q.
- j = 2, N even, need C + shares >= 0. May assume C <= n and Y1 a pair with burden <= q1. (ZY)+(4): C >= γ + t1 + q1 − t2.  (α)
  Two pairs: (W)+(4): C >= γ+t1+t2+q1+q2−2n; with (Z): 2C >= 2γ+q1+q2, and γ >= 1 >= (q1+q2)/2, so C >= q1+q2.
  k2 >= 4: (α)+(Z): C + t2 >= n, so C + t2/2 >= n/2 >= 1. k2 = 3, t2 <= n: (α)+(Z): 2C >= 2n+2γ+q1−2t2 >= 2γ, C >= 1 >= q1.
  k2 = 3, t2 > n: (W)+(4): C >= γ+t1+t2+q1+q2−3n; with (Z): 2C >= 2γ+q1+q2−n; share >= (n−q2)/2; sum >= γ + q1/2 >= q1. ∎

**Y0.** Its hosted units: p* blocked ones (third point outside Y0), q1 with one point in S and one in Y°, q2 with two in Y°. q1 + 2q2 + Στ_Q <= nκ. So Y0 has, after subtracting (l−4)n,
   n(κ+2) + g − p* − q1 − q2 >= 2n − p* + Στ_Q.

**Blocks with Y0** contribute nc_Q − Σ_B t_Q + shares = C_Q + nj + shares (N odd), C_Q + n(j−1) + shares (N even). C_Q = C'_Q + (blocked units with third point in B). So let p0 = blocked units
whose third point is in U, not in Y°, and not in B_Q for a Q containing Y0. If N is odd or j >= 2 the rest C' + n(..)+shares is >= 0. So with def = u − C' − τ_Q > 0 for kind II:
   Σ_I (n − C' − τ_Q) + Σ_II def >= 2n − p0.                                         (3.1)
*Kind II.* Y is in no block without Y0 (else charged there) and in no other block with Y0. So β = 1, t_Q = t, and with x = C'+τ_Q: def + x = 3q + t − 2n. Unblocked triples that meet B' and U∖B' either have a point in
B, and are counted in x, or are units at Y not in Q. All units at Y not in Q, blocked ones included, number 2n − q − t. So
   F(B') + bl(Y) <= x + 2n − q − t = 2q − def <= 2 − def.                                (3.2)
Let r0, r1 be the numbers of blocks of kind I, II, p0' = p0 − Σ_II bl(Y) = Σ bl over U∖Y°∖(B_Q, Q∋Y0)∖(the Y's), R = U∖∪X_Q. So p0' <= Σ_R bl. By (3.1), (3.2)
   **ΣF(X_Q) <= (r0 − 2)n + p0' + 2r1.**                                                  (3.3)
By (1.3) and Σ ζ(X_Q) <= M − ζ(R) <= M − 2p0', if r0 + r1 >= 2 (then each X_Q and its complement have >= k0 points):
   (r0+r1)φ <= 2ΣF(X_Q) + M − ζ(R).                                                    (3.4)

**r0+r1 = 0:** (3.1) gives p0 >= 2n > p. No.
**r0+r1 >= 3:** (3.3),(3.4): r0(φ−2n) + r1(φ−4) <= M − 4n <= 2nl − 4n. As φ > 2n >= 4: 3φ <= 2nl + 2n <= 2n² + 2n, but 3φ >= 8n²/3 and n > 3. No.
**r0 = 0, r1 = 1:** F(B') <= p0' + 2 − 2n < 1. If R = ∅, p0' = 0 and F < 0. Otherwise (C') gives F(B') >= 1. No.
**r0 = 1, r1 = 0:** F(B) <= p0 − n < n − 1. R = U∖B, a = |R|; p0 >= n, so a >= 1. F(R) = F(B). By (1.2) for R and p0 <= Σ_R bl:
   Σ_R(ζ+2bl) >= a(2n+1−a) + 2n.  Left side <= min(2al, al+2p).  a = 1: 2n < 4n. a = 2: 4n < 6n−2. 3 <= a <= n−1: < an + 4n − 2 <= a(2n+1−a) + 2n since a(n+1−a) >= 2n−2 (ends 3(n−2), 2(n−1)).
   So a > n−1. Likewise b > n−2 by section 2, more exactly b(n+1−b) <= 2F(B) < 2n−2 excludes 2 <= b <= n−1 (n >= 4), so b > n−1. By (C') F(B) >= min(a, b, 2n−l) >= n−1. No.
**r0+r1 = 2:** in all three cases (3.3) gives F(X1)+F(X2) <= p0' (r0 = r1 = 1: p0'−n+2; r1 = 2: p0'−2n+4). A triple counted in F(R) or in σ is counted at least once, one counted in both at least twice, in
   F(X1)+F(X2): so **F(R) + σ <= p0' <= Σ_R bl**.
 - a = |R| = 0: p0' = 0, so σ = 0, against Lemma C (min(k0, k0, 2n−l) > 0).
 - 1 <= a < k0: by (1.2) Σ_R(ζ+2bl) >= a(2n+1−a) + 2σ.  (3.5)
   By (3.4) ζ(R) <= 2p0' + M − 2φ <= 2nl − 2φ. For 8 <= d <= 17 (l even, l <= d/2) this is <= 0 [d: φ = 8:18, 9:21, 10:28, 11:32, 12:36, 13:45, 14:50, 15:55, 16:66, 17:72; and nl <= φ], against (3.5).
   d >= 18: 2n−l−a >= n−a. |X_i| > n−2. a = 1: left <= 2n, right >= 2n + 2(n−2). a = 2: left <= 4n, right >= 4n−2+2(n−2). a >= 3: left < an+4n−2, right >= a(2n+1−a)+2(n−a); so it suffices that
   a(n−1−a) >= 2n−2, true for 3 <= a <= k0−1 <= (2n−1)/3 if n >= 11. For d = 18..21 the program uses in addition ζ(R) <= 2nl−2φ.
 - a >= k0: then R, X1, X2 all satisfy Lemma 1'': 3φ <= 2(F(R)+F(X1)+F(X2)) + M <= 4p0' + 2nl − 2p <= 2nl + 2p < 2n² + 4n − 2; false for n >= 5, and for n = 4, 4.5 as 54 >= 46, 63 >= 52. ∎
`check_face_small.py` part 1 checks all inequalities of this case list exactly for d = 8..200 and every even l; above that they follow from the lines given.

## 4. Proof of Theorem 2, d >= 40, n >= 20

Now blocked triples are dropped; the free singles have to be paid. In (2.1) times n: a single has −n + g, Y0 has 3n + n(κ−1) + g − q1 − q2, ordinary parts n(k−2) + g − q, where g, q, t, e from now on count
unblocked units only, so a single has g + t = n − bl, and 2q + 3e + g + t = nk − bl(Y). We get 0 >= Σ parts + n Σ c_Q.   (4.1)

**Free singles** w (in no block). g = n − bl. A triple {s, w, u}, s∈S, is hosted by Y0. The other H = n − bl − z >= bl units [as z + 2bl <= n] have both other points in one part and in U. If bl(w) > 0 each of these units pays bl/H <= 1 more.
Then w has exactly 0. **Y0** pays at most q1 + 2q2, so it keeps >= 2n + Στ_Q, and it gives τ_Q to Q. **Singles in β >= 1 blocks**: with C'_Q(w) to each block, there remain (β−1)bl(w) >= 0.   (4.2)
**Ordinary parts** pay X(Y) <= q(Y) extra, and ΣX(Y) <= Σ_{free} bl.
- k = 2: value g − q − X >= −2, burden u = max(0, q+X−g). In no block: g >= 2n − n − 2q, value >= n − 4. So a burden can be charged to one block, without Y0 if possible.
- k >= 3 gives s_k t_Q to each block, s_3 = 1/4, s_4 = 2/5, s_k = 1/2 (k >= 5). Its *deficit* is Def(Y) = max(0, X + (1−2s)q − n(k(1−s) − 2)) [using t <= nk − 2q]. With X <= q <= k(k−1)/2 it is 0 if
  (1−s)k(n+1−k) >= 2n: true for k = 3 (2.25(n−2)), k = 4 (2.4(n−3)), 5 <= k <= n−4 (ends 2.5(n−4), 2.5(n−4)). So Def > 0 needs k > n−4, and then X > n(k/2 − 2) > n(n−8)/2. Two such parts would need
  n(n−8) < p <= n(n−1)/2, n < 15. So **at most one part ("big") has a deficit.**

**Blocks without Y0.** Value w(Q) = n(c_Q − b) + C' + Σ s_k t_Q − 2·(pairs). So needed for w >= 0: j >= 3 or (j = 2, N odd): nothing (n−6 >= 0). j = 0: C' >= 2n (N even), n (N odd). j = 1, N even: C' >= n+2 (pair), C' + s t >= n.
j = 1, N odd: C' >= 2 (pair). j = 2, N even: C' >= 4 (two pairs), C' + s t_2 >= 2 (one pair), nothing (none). Let T = Σ t_Q over ordinary parts, R = U∖B, c = |R|. Every triple {s,x,·}, s∈S, x∈B, is counted in C' (Y0 ∉ Q).

(a) *b < k0.* A Q-triple at x∈B uses two edges from x to other parts of Q. So: C' + T >= Σ_B(n−bl) − b(b−1)/2 >= b(n+1−b)/2; and if all ordinary parts are pairs, C' >= b(n+1−b−2j)/2.
  Also T <= min(b(b−1)/2, kb/2) for j = 1; and for j = 2 with one pair C' >= b(n/2 − b − 1) [each Q-triple at x contains another point of B or a point of the pair], and C' + 2t_2 >= b(n−1−b)/2.
  These give every need for n >= 20, 2 <= b < k0, except j = 0, b = 4 where C' >= 4n − 6 − bl(B): deficit at most 6 + bl(B) − 2n. ("4-blocks".) [All bounds are concave in b; at the small end linear in n, at b = (2n−1)/3 quadratic. Program, part 2.]
(b) *b >= k0, c >= k0* (c >= k0+k when parts are added to B below; for c smaller use (c)). For W = B or B ∪ ordinary parts, let x_W be the unblocked units crossing W. Lemma 1'' for W: φ <= 2x_W + 2bl(W). For W ∪ S:
  φ <= e(W,U∖W) + e(S,U∖W) <= 2x_W + M − ζ(W) <= 2x_W + 2nl − 2p − 2bl(W) <= 2x_W + 2nl − 4bl(W). Twice the first plus the second: **x_W >= Θ := φ/2 − nl/3 >= n²/9.**
  x_B <= C' + T; adding a part Y to W replaces t_Q(Y) by F(Y) <= nk − t_Q(Y) [units at Y not in Q]. So: j = 0: C' >= Θ >= 2n. Pair: C' >= Θ − n >= n+2. Two pairs: C' >= Θ − 2n >= 4. Pair + larger: C' + t_2 >= Θ − n, times 1/4 is >= 2.
  k >= 5: (C'+t)/2 >= Θ/2 >= n. k = 3, 4: C' >= max(0, Θ−t, Θ−kn+t), C' + s t >= n (program).
(c) *b >= k0, c small.* e(B, R) >= Σ_{y∈R}(2n − ζ(y) − (c−1)) >= c(n+1−c); the same with R∖(parts of Q), summed over fewer y. Triples through y ∈ R∖(ordinary parts of Q) and x∈B are not in Q. So C' >= (c − h)(n+1−c)/2, h = points in ordinary parts of Q,
  C' + T >= c(n+1−c)/2. For 5 <= c < k0 + 4 this gives every need (program; k = 3, 4 use both bounds). For c <= 4 see "c <= 4" below.

**c <= 4.** Let Q ∌ Y0 have c <= 4 (b >= k0). Another block shares at most one part with Q, so its other singles are in R.
- c = 0: U = B, Y0 = S, no other blocks or parts. (4.1): 0 >= 2n + (C' − 2n) = C'. So z = 0 on U: every unit at s∈S contains another point of S, so s has >= n neighbours in S; but l − 1 < n. Contradiction.
- 1 <= c <= 4: no kind I or II (they have > n−2 singles), no big part (k > n−4 > 4). Another 4-block has >= 3 singles in R; two would share two, so there is at most one, deficit <= 6, and only if c >= 3. Deficit of Q: j = 0: <= 2n − c(n+1−c)/2, that is 3n/2, n+1, n/2+3, 6;
  j = 1 (c >= 2): <= n+2; j = 2 (c >= 4): <= 4. Total < 2n for n >= 20, against (4.1).
From now on blocks without Y0 have deficit only if they are 4-blocks.

**4-blocks.** Deficit <= Σ_{w∈B}(3/2 + bl(w) − n/2) <= Σ_B 3bl(w)/n [bl <= n/2, n >= 3], and it is > 0 only if each bl(w) > n/2 − 6 >= 4. A w in β 4-blocks has (β−1)bl(w) left by (4.2). So all 4-block deficits, net, are D4 <= Σ' 3bl(w)/n (each w once).
  In the same way, for any choice of h >= 2 singles in each deficient 4-block, D4 <= (6/h)·(number of chosen points) [6/h <= 3 <= bl(w)].
  **D := D4 + Def(big) <= 3n/2.** No big part: D <= 3p/n <= 3(n−1)/2. With a big part of k points: D <= X − n(k/2−2) + 3(p−X)/n, X <= min(k(k−1)/2, nk/2, p), p <= l(l−1)/2: <= 3n/2 (program; k = n gives exactly 3n/2 with X = p = n(n−1)/2, k = n−1 about n+4, k >= n+1/2 less).

**Blocks with Y0.** N odd: n j + C' − 2j >= 0. N even, j >= 2: n(j−1) − 2j >= 0. j = 1 larger part: >= 0. Rest: kinds I, II with deficits n − C' − τ_Q <= n − F(B), def = u − x, x = C' + τ_Q.
 II: Y is in no other block, u = q + X − g <= 2q − g, g = 2n − bl(Y) − 2q − t. Unblocked units at Y not in Q: 2n − bl(Y) − q − t = g + q <= 3q − u. So F(B') <= x + 3q − u <= 3 − def.
 (4.1): **2n <= D + Σ_I(n − F(B)) + Σ_II def**, and so ΣF(X_Q) <= (r0−2)n + D + 3r1.
- r0 = 0, r1 <= 2: 2n <= 3n/2 + 4. No.
- r0 = 1, r1 = 0: F(B) <= D − n <= n/2. R = U∖B. If R = ∅ then D = 0 (a big part lies in R; a 4-block has >= 3 singles outside B). (C'): F(B) >= min(b, |R|, n), b > n−2; so |R| <= n/2, there is no big part, D <= 2|R| (h = 3), F(B) <= 2|R| − n < |R|. No.
- r0 + r1 = 2 (r0 >= 1): ΣF <= D. R = U∖X1∖X2, a = |R|, F(R) + σ <= D as in section 3. A 4-block has >= 2 singles in R, a big part lies in R [a big part is not the pair of a kind II].
  a = 0: D = 0 = σ, against Lemma C. 1 <= a < k0 <= n−4: no big part, D <= 3a (h = 2). a(n+1−a)/2 + σ <= 3a, but a(n−5−a) >= 0 and σ > 0. No. a >= k0: 3φ <= 4D + M <= 6n + 2n², but 3φ >= 8n²/3 and n > 9. No.
- r0 + r1 >= 3: r0(φ−2n) + r1(φ−6) <= 2D − 4n + M <= 2n² − n, so 3φ <= 2n² + 5n. No, as n > 7.5. ∎

`check_face_small.py` part 2 checks all inequalities marked "program" and the others for d = 40..1000. For larger d: each is, at a fixed small value of b, c or k, linear in n with the larger slope on the needed side; at the upper ends b, c ≈ 2n/3 (+4) and for Θ >= n²/9
it compares a quadratic with a linear function; in between the bounds are concave in b, c, k.

## 5. What is tight, and what stops the method

- d >= 60 in M+ came from paying free singles 4/3 and from bounds b(3n/4 − ..) with T subtracted; not from φ. The cut bound φ >= 2d²/9 was not improved, except: *if two neighbours have at most λ common neighbours*, a set of i points has at most i(i+λ)/4 inner edges
  (Σ_edges (d_x+d_y−i) <= λe), so i(d−i+1) may be replaced by i(d − min(i−1,(i+λ)/2)). Proved, not needed.
- **8 <= d < 40, p >= d−1 is open here.** For a face this needs J >= 5, or J = 4 and l >= (d−1)/2. In Theorem 1 the limit is real in two places: with p0 >= 2n the part Y0 has nothing left even without any exceptional block; and for one block of kind I, (C') gives only
  F(B) >= n while F(B) <= p0 − n. In Theorem 2 the first failing inequalities at d = 39 are (1−s)k(n+1−k) >= 2n for k = 5 and c(n+1−c)/2 >= 2n for c = 5. They fail by small amounts, so 40 can probably be lowered somewhat (guess); below about d = 36 also k = 3, 4 fail.
- d = 6, 7 allow only l = 2, where the forest exists. So with l <= d/2 no smaller d is left.
- **l > d/2**: (1.1) breaks down (points with bl > n/2, ζ > n). The forest really fails for some sets with l = d (section 8). Nothing is proved for d/2 < l < d.

## 6. Relation to Theorem M+ (FACE_DENSE.md)

(Q3) is superfluous, since U is connected through Γ by Lemma B (l < d), and an edge inside U lies only on unblocked triples. For l <= d/2, Theorem 2 implies M+ (and Theorem H of EVEN.md for l >= 4).

## 7. Conjecture (guess, supported by tests)

For d >= 6 and any even S with |S| <= d/2 the forest exists, without any condition. *Now proved for |S| >= 4 (so d >= 8) in [FACE_ALL.md](FACE_ALL.md) and in Lean ([`lean/FaceAll`](lean/FaceAll/README.md)). The case |S| = 2 with d < 40 is not covered there.*

## 8. Tests (rank of a random skew matrix mod 2^31−1; full rank certifies the forest)

**Faces** (`check_face_small.cpp`): random involutions in subgroups of S_8, S_9, S_11 (order up to 41,000) and in PSL/PGL(2,q), q = 11 to 37, S = the face <a,c>, 6 <= d <= 59, 4 <= l <= d/2. 1,073 lines (up to two per (|G|,m,l,|abac|) and program run).

| class | forest exists | not computed (v odd or > 900) |
|---|---|---|
| p < d−1, d < 40 (Theorem 1) | 683 | 358 |
| d >= 40 (Theorem 2) | 8 | 0 |
| p >= d−1, d < 40 (not covered) | 23 | 1 |

No failure. J was 2, 3 or 4 in all lines. The uncovered ones all have J = 4 and (d,l) = (20,10), (24,12), (29,14).

**Arbitrary sets S** (`check_face_small_sets.cpp`): uniform, clustered around a point, greedy for large p, greedy for large ζ. Subgroups of S_7, S_8, S_9 of order <= 6,000; PSL/PGL(2,q), q = 7 to 31 and 41 to 53.

| class, 4 <= |S| <= d/2, v even | sets | failures |
|---|---|---|
| p < d−1, 8 <= d < 40 | 52,693 | 0 |
| d >= 40, p < d−1 / p >= d−1 (last run, includes some with |S| = 2 in the first number) | 1,189 / 35 | 0 |
| p >= d−1, 8 <= d < 40 (not covered) | 1,911 | 0 |

Control: with |S| up to d (PGL/PSL(2,13)) the same program does find failures, all with |S| = d, so it can detect them.

    python3 check_face_small.py 1000
    g++ -std=c++17 -O3 -march=native -o faces check_face_small.cpp;  ./faces sym 9 30000 240 1 900 6 59
    g++ -std=c++17 -O3 -march=native -o sets check_face_small_sets.cpp;  ./sets psl 41 160000 110 141 1300 40 110
