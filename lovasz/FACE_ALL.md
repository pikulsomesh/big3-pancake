# Merging a set of points: every degree d ≥ 8

**Status.** Written proof with exact computer checks, by an AI session. A second AI session re-derived sections 1 to 5 and recomputed the inequalities for d = 12 to 41 with its own program. It corrected one weight and one unclear case in section 3, and found no gap after that. No independent expert has reviewed it. Theorem A and Corollaries B, C and D are proved in Lean with nothing assumed ([`lean/FaceAll`](lean/FaceAll/README.md)), by a shorter count: for d ≥ 12 one fixed weight θ = 15/(4(n−1)) serves for all p and l, so section 5 needs no choice of θ, and the inequalities [P] are proved by hand for all n at once ([`lean/FaceAny`](lean/FaceAny/README.md)). The Lean files do not check this written proof line by line. The conjecture for all groups remains open. Taken as given: the min-max formula
and normalisation of PROOF.md section 5; Lemma 1'' (EVEN.md); from FACE_SMALL.md: (1.1), (1.2), Lemma C with its consequence (C'), the partition form (2.1), and
Theorem 1 (used only for 8 <= d < 12). Marks: **[P]** = finite inequality checked in exact fractions by `check_face_all.py` for d = 12..60. For d >= 40 one can also use Theorem 2.

## 0. Results

G, a, b, c, (ab)^3 = 1, D = <b,c>, Γ, d, v as in FACE_SMALL.md.

**Theorem A (PROVED, with [P]).** Let d >= 8, v even, S any set of points with |S| = l even, 4 <= l <= d/2. After S is merged to one point there are (v−l)/2 unblocked
triples that form a forest and join everything. (No condition on p.)

**Corollary B (PROVED from A).** l = |ac| even, 4 <= l <= d/2, <a,c> visits l different points (equivalently D∩<a,c> = <c>). Then Cay(G;a,b,c) has a Hamilton cycle.
*Proof.* v odd: PROOF.md. v even: Corollary of FACE_DENSE.md, with Theorem A. ∎

**Corollary C (PROVED from B).** If D∩aDa = 1, l is even and 4 <= l <= m, there is a Hamilton cycle. This is the Conjecture of FACE.md, section 8, in full.
*Proof.* d = 2m >= 8, l <= m = d/2, and D∩<a,c> = <c> as in FACE_ANY.md, Corollary 3. ∎
With a and b exchanged: if l, m are both even, >= 4, and D∩aDa = <a,c>∩b<a,c>b = 1, there is a Hamilton cycle.

**Corollary D (PROVED from A).** Corollary 4 of [FACE_ANY.md](FACE_ANY.md), on faces that visit points several times, holds for every even l' with 4 <= l' <= d/2, without d >= 72.
*Proof.* The proof there uses only the statement of Theorem A for the l' visited points, and l' >= 4 gives d >= 8. ∎

*Proof of A, reduction.* For 8 <= d < 12: l = 4, p <= 6 < d−1, Theorem 1 of FACE_SMALL.md. For d >= 40 also Theorem 2. So let 12 <= d <= 39 (the proof below works for each d
for which the program finds no failure; it was run for 12..60). **n = d/2 >= 6.**

What is new against FACE_SMALL.md: its two accounts (free singles paid by Y0 / paid by the hosts) are mixed with a weight θ, and θ is chosen so that Y0 is
used up exactly. Then every other term is positive by itself, and nothing has to be added up over blocks.

## 1. The account

Units, U, bl(x), z(x), ζ = z+2bl <= l, p, ε, M = 2nl−2ε, F, φ, k0 as in FACE_SMALL.md. p <= ε <= l(l−1)/2.
Suppose the forest does not exist. (2.1) gives parts Y0 ⊇ S, *singles*, *ordinary* parts (k >= 2 points), and blocks Q (N_Q >= 3 parts, two share <= 1 part, every unblocked three-part triple in one).
From now on only unblocked units are counted, except in bl and p. For a part: q = units hosted, g = units in which it is the guest, t_Q = units of three-part triples of Q at it, t = Σt_Q.
κ = |Y0∖S|, Y° = Y0∖S, g0 = g(Y0); q1, q2 = units hosted by Y0 with one, no point in S. τ_Q = units of three-part triples of Q whose point in Y0 lies in Y°.
B_Q = singles of Q, b = |B_Q|, j = ordinary parts in Q, T_Q = Σ_{w∈B_Q} t_Q(w), C_Q = Σ_{w∈B_Q}(n − bl(w) − t_Q(w)) >= 0 (this is C' of FACE_SMALL.md).

(2.1) times n: Δ := n(κ+2) + Σ_ord n(k−2) − n·#singles + Σ_Q n c_Q <= 0. For a single w: n = bl(w) + g(w) + Σ_Q t_Q(w). And Σ g = Σ q over all parts. So

**(1)** Δ = [n(κ+2) + g0 − q1 − q2] + Σ_ord [n(k−2) + g − q] + Σ_Q (n c_Q − T_Q) − Σ_singles bl(w).

Also q1 + 2q2 + Στ_Q <= nκ (incidences of Y°).

**(2) Master inequality.** Let 0 <= θ <= 1, ω = 2−θ. For Q ∌ Y0 put A_Q = n c_Q − ωT_Q, H_Q = n(c_Q−b) + C_Q + θ bl(B_Q). For Q ∋ Y0 put K_Q = n(c_Q−b) + C_Q + τ_Q + θ bl(B_Q). Then

    0 >= Δ >= 2n − θ·Σ_singles bl + g0 + θq2 + Σ_ord [n(k−2)+g−ωq] + Σ_{Q∌Y0} max(A_Q,H_Q) + Σ_{Q∋Y0} K_Q.

*Proof.* Call Q *home* if Q ∋ Y0 or H_Q >= A_Q. A single is *homed* if it is in β_H >= 1 home blocks.
- Homed w: its terms in (1), apart from hosted units, are −bl + Σ_{Q∋w}(n − t_Q(w)) (the n's taken from n c_Q = nb + n(c_Q−b) for each Q). For a home block n − t_Q(w) = C_Q(w) + bl(w). So these terms are
  Σ_home (C_Q(w) + θbl(w)) − θbl(w) + (β_H−1)(1−θ)bl(w) + Σ_{not home}(n − t_Q(w)), and in a non-home block −t_Q(w) >= −ωt_Q(w).
- Other w: bl(w) <= n − bl(w) − z(w), as z+2bl <= l <= n. The right side counts the units at w without a point in S. In each of them w is a guest of an ordinary part, a guest of Y0 of type q2, or it is a
  three-part unit of a block that contains w (not of Y0's blocks, as w is not homed). So −bl(w) >= −θbl(w) − (1−θ)(those units): hosts and non-home blocks pay ω instead of 1 for them.
- Y0 pays q1 + ωq2 = q1 + 2q2 − θq2, so it keeps 2n + g0 + θq2 + Στ_Q. ∎

(Tested: (1), (2) with exact fractions, `check_face_all_account.py`, 1,760 random partitions in random groups, θ = 0, 1/2, 4/(n−1), 1: no violation.)

**Burdens.** V(Y) = n(k−2)+g−ωq. For a pair, q <= 1. If V(Y) <= 0, u = −V <= ω is its burden. Then g <= 2, t = 2n−2q−g−bl(Y) >= n−4 > 0, so Y is in a block; the burden is
charged to one block containing Y, without Y0 if there is one.
**Shares.** For k >= 3, q <= min(k(k−1)/2, (nk−t)/2). Let s_k be the largest s with V >= s·t on 0 <= t <= nk under this bound (V is convex and piecewise linear in t, so only the break point and the end t = nk count).
Y gives s_k t_Q to each Q ∌ Y0. If θ >= 4/(n−1), then V > 0 and s_k > 0 for all k >= 3: [P] for k <= n+2; for k >= n+1, V >= n(kθ/2 − 2) + ωt/2 > ωt/2, so s_k >= ω/2.
At a fixed configuration V, A, H grow with θ. So s_k computed at the least θ is allowed for all larger θ.

## 2. Inner pairs

For a set X of i points with j points outside, the number of pairs of neighbours inside X is ni − δ(X)/2, and δ(X) >= i(2n+1−i), δ(X) >= j(2n+1−j), and δ(X) >= φ if i, j >= k0.
Let Q ∌ Y0. In Q let x3, x2, x1 be the units of three-part triples with 3, 2, 1 points in B. *An unblocked triple with two points w ≠ w' in B lies inside B or has its third point in an ordinary part
of Q* (its three parts lie in a block containing w and w', which is Q). So B has exactly I = 3x3+x2 <= b(b−1)/2 inner pairs. T = 3x3+2x2+x1, **C + bl(B) = nb − T**, z(B) <= C.
S∪B has ε + 2bl(B) + z(B) + I inner pairs, ε >= p. Let c = |U∖B|, and h = number of points in the ordinary parts of Q (h <= c).
A pair Y in Q: 2x2(Y)+x1 <= 2b, and x2(Y)+x1 <= t(Y) <= 2n.

(3) b, c >= k0:  [B] C + bl >= φ/2 − (x2+x1);  [SB] C − bl >= p − nl + φ/2 − (x2+x1).
(4) If in addition P is a set of ordinary parts of Q with h' points, and x2, x1 only involve P: [BP] C + bl >= φ/2 + x2 + 2x1 − nh', [SBP] C − bl >= p − nl + φ/2 + x2 − nh' (j = 1 for the latter, so x1 = 0). These need
 l+c−h' >= k0 and c−h' >= k0. If not, φ is replaced by r(2n+1−r), r = the number of points outside.
(5) *Few points outside B.* Put D' = 2n+1−l−c. A point of U∖B has >= D' neighbours in B. So C >= (c−h)D'/2 [a unit with points in B and in U∖B outside the parts of Q is not in Q], C+x2 >= cD'/2 for j <= 1.
 And ζ(B) >= M − cl >= 2nl − l(l−1) − cl, so bl(B) >= (l·D' − C)/2.

## 3. Blocks without Y0 are positive

**Claim Q.** *Let θ and p satisfy (R0) θ = 2n/p, p >= 2n; or θ = 1; or (R1): 4/(n−1) <= θ <= 1, p >= m/θ, with m, and θ_min <= θ, as computed in section 5, and c >= k0 for every Q ∌ Y0 with b >= k0. Then for every Q ∌ Y0,
max(A,H) − burdens charged to Q + shares received is >= 0; it is > 0 if bl(B_Q) > 0 or a share received is > 0 or a burden is charged to it.*

In (R0) θ >= θ_min := 4n/(l(l−1)) >= 4/(n−1), as l <= n. Put
**(G_X)** φ/2 − X − (1−θ)(nl−p)/2 > 0. In R0 p = m/θ with m = 2n, in R1 p >= m/θ. So it follows from nlθ + m/θ > nl + m − φ + 2X on [θ_min, 1], which is tested exactly at the end points or, if θ² = m/(nl) lies
inside, by 4nlm > (right side)². [P] below includes this. In all bounds with b < k0 only the least θ matters, by monotonicity.

- **N odd, j >= 2; N even, j >= 3.** H >= n(j−1) − ωj, n(j−2) − ωj; both > 0 for n >= 6, ω < 2 (θ = 0 is not used here).
- **j = 0.** T = I. b <= n+1: A >= n c_Q − ωb(b−1)/2 > 0 [P]. b > n+1: H >= −2n + C + θbl. If c >= k0, (1+θ)/2·[B] + (1−θ)/2·[SB] gives H >= φ/2 − 2n − (1−θ)(nl−p)/2 > 0 (G_2n) [P]. If c < k0: (5),
  H >= −2n + (1−θ/2)·cD'/2 + θ l D'/2 > 0 for 0 <= c < k0 [P].
- **j = 1, N odd (b even), Y a pair.** T <= b(b−1)/2 + b. If b <= n−2 or b < k0: A − ω >= nb − ω(b(b−1)/2+b+1) > 0 [P]. Otherwise, c >= k0: half of [B] + [BY]: C+bl >= φ/2−n, H−ω >= θ(φ/2−n) − ω > 0 [P]. c < k0: (5) [P].
  **Y larger:** H = C + θbl >= 0, and the statement on > 0 is clear.
- **j = 1, N even (b odd >= 3), Y a pair.** b <= n: A − ω >= n(b−1) − ω(b(b−1)/2+b+1) > 0 [P]. b > n: H−ω = −n−ω+C+θbl. c >= k0+2: the means of [B],[BY] and of [SB],[SBY], with weights (1±θ)/2:
  G_X with X = 2n+ω [P]. c = k0, k0+1: (5), or G_X with X = 2n+ω+(φ−r(2n+1−r))/8, r = c−2 [P] ([SBY] enters with weight (1−θ)/4 and φ'/2 instead of φ/2). c < k0: (5) [P].
- **j = 1, N even, Y with k >= 3.** Value max(A, H) + s x2, s = s_k. b < k0: with x2 <= I <= J = b(b−1)/2 and bl(B) <= lb/2:
  A + sx2 >= n(b−1) − (2ω−s)J and H + sx2 >= −n + nb − (1−θ)lb/2 − (2−s)J; or a mixture λA + (1−λ)(H with C replaced by κC), 0 <= λ, κ <= 1 [P, s = min s_k].
  b >= k0, c >= k0: (i) If x2 >= n/s then H + sx2 >= 0 (> 0 unless x2 = n/s, where the next line applies); otherwise [B], [SB] give G_X with X = n+(1−s)n/s = n/s. (ii) [B], [SB] with weight (1+s)/2 and [BY], [SBY] with
  (1−s)/2: x2 cancels, G_X with X = n + (1−s)nk/2. For every k (i) holds, or (ii) holds [P]. (ii) needs c−k >= k0. For c = k0..k0+k−1 either (5) suffices, H + sx2 >= −n + min(1−θ/2, s)·kD'/2 + (1−θ/2)(c−k)D'/2 + θlD'/2, or (ii) with
  X increased by (1−θ)(1−s)(φ−r(2n+1−r))/8 for r = c−k, and by (1+θ)(1−s)(φ−r(2n+1−r))/8 for r = l+c−k if this is < k0 [P: 1−θ at the least θ, 1+θ at θ = 1]. c < k0: (5) [P]. (For k > n+2 s = ω/2 and (i) [P].)
- **j = 2, N even (b even >= 2), two pairs.** T <= J + 2b. b < k0 or b <= n−1: A − 2ω >= nb − ω(J+2b+2) > 0 [P]. Else c >= k0: half of [B] and [BP], P = both pairs (outside: l+c−4 >= k0 points): C+bl >= φ/2−2n, θ(φ/2−2n) − 2ω > 0 [P]. c < k0: (5) [P].
  (If only one of them is charged to Q, the value is larger.)
- **j = 2, N even, a charged pair Y1 and a larger Y2.** t2 = t_Q(Y2) = x2(Y2)+x1. b < k0: mixture as above; prices per pair in B and per pair B–Y1 (x1 uses 1, x2(Y1) uses 2 of the 2b) [P]. b, c >= k0: [B]: C+bl+t2 >= φ/2−x2(Y1). Inner pairs of B∪Y1
  (T + x2(Y1) − x2(Y2) of them at least): C+bl+t2 >= φ/2−2n+x2(Y1). Mean φ/2−n; H−ω+s t2 >= min(θ,s)(φ/2−n) − ω > 0 [P]. c < k0: the units {w,w',y}, y ∈ Y1, lie in Q and are in neither C nor t2, so only the c−k−2 points outside Y1 and Y2 are used:
  C >= (c−k−2)D'/2 and, by (5), θbl >= θ(lD'−C)/2, so H−ω >= −ω + (1−θ/2)(c−k−2)D'/2 + θlD'/2 > 0, without the share of Y2 [P]. **No charged pair:** H + shares >= 0, > 0 as claimed. ∎

(Tested: `check_face_all_lp.py`, a separate program that treats each case as a linear program with floating numbers and takes the cuts for all four sets directly: 12,394 feasible random
parameter sets in R0 and 7,126 in R1, smallest value 2.4. `check_face_all_account.py`: 371,788 blocks from real partitions, though few of them have θ < 1.)

## 4. Blocks with Y0

N = 1+b+j. N odd: K >= nj − ωj >= 0, and K >= θbl(B) if j = 0. N even, j >= 2: K >= n(j−1) − ωj > 0. j = 1, larger part: K >= θbl(B). Left:
- **Kind I:** j = 0, b >= 3 odd, C+τ < n. Then F(B) <= C+τ < n, and b(2n+1−b−l) <= 2F < 2n by (1.2). Let b_min be the least odd b >= 3 allowed by this. b_min > n−2, b_min >= k0 [P]. (C+τ >= n: K >= θbl(B).)
- **Kind II:** j = 1, b even, Y a pair with V(Y) <= 0 in no block without Y0, and K <= 0 after the burden u <= ω. *It does not occur (if θ > 0).* Let x = C+τ <= u. As in FACE_SMALL.md section 2, b(n−1−b) <= 2u < 4, which excludes 2 <= b <= n−2 (values >= min(2(n−3), n−2) >= 4).
  So B' = B∪Y has more than n points. Y is in no other block. A unit counted in F(B') has a point in B and is counted in x, or it is one of the q+g units at Y not in Q. So F(B') <= u+q+g = (1+ω)q <= 3. By (C') F(B') >= min(|B'|, |U∖B'|, 2n−l), so |U∖B'| <= 3.
  Now use (2) with θ = 0: Y0 keeps 2n, Q (with the burden of Y) has >= −2, and the rest is >= 0: another block contains at most one part of Q besides Y0, not Y if it is without Y0, so its other parts lie in U∖B'.
  A block without Y0 is one of: 3 singles, A >= 2n−6; 4 singles, A >= 2n−12; 2 singles and a pair, A−2 >= 2n−8. A block with Y0: N = 3, K >= nj−2j; N = 4 with 3 singles: 3 < n−2, so C+τ >= n by the bound for kind I. An ordinary part with 3 points has V >= n−6; a pair in no block has V = 2n−4q−bl(Y) >= n−4.
  So 0 >= 2n−2. Contradiction.

So for θ > 0: K_Q >= 0 except for kind I. Let r0 = number of blocks of kind I. Their sets B_i are disjoint.

**Lemma P.** *If a single w with bl(w) > 0 is not in a block of kind I, then one of the terms on the right of (2), other than 2n − θΣbl and the kind I terms, is > 0 (Claim Q holding).*
*Proof.* If w is in a block Q ∌ Y0, the claim gives it. In a block with Y0, K > 0 by the list [K >= θbl(w), or a positive multiple of n less burdens; an unburdened pair with j = 1: K >= θbl(w); a burdened one: K > 0 as kind II does not occur].
If w is in no block, all its n−bl(w) > 0 units have it as a guest. If one is hosted by an ordinary Y with k >= 3: V(Y) > 0, and either not all of V is given away or a block receives a share > 0. If by a pair: q > 0;
either V > 0, or it is charged to a block, which then has a value > 0. If all are hosted by Y0: if q2 > 0 then θq2 > 0. Otherwise all units at w contain a point of S, z(w) = n−bl(w), ζ(w) = n+bl(w) > l, impossible. ∎

## 5. The end

**r0 = 0.** p >= 2n: θ = 2n/p. Σ_singles bl <= p, so 2n − θΣbl >= 0, and all other terms are >= 0. So all are 0; Σ_singles bl = p > 0, so there is a w as in Lemma P. Contradiction. p < 2n: θ = 1, and 2n − p > 0. Contradiction.

**r0 >= 1, θ = 1.** Put R = U∖∪B_i, P = Σ bl over the singles in R. (2) gives (all other terms >= 0)  **ΣF(B_i) <= (r0−2)n + P.**   (6)
Also P <= ζ(R)/2, P <= p <= ε.
- *r0 >= 3.* The B_i and their complements have >= k0 points. r0φ <= Σζ(B_i) + 2ΣF <= M − ζ(R) + 2(r0−2)n + 2P <= 2nl + 2(r0−2)n. So 3(φ−2n) <= r0(φ−2n) <= 2nl−4n. False [P].
- *r0 = 2.* F1+F2 <= P. 2φ <= M − ζ(R) + 2P <= M = 2nl−2ε. So **P <= ε <= nl−φ**. Put a = |R|, σ = units meeting B1 and B2. F(R)+σ <= F1+F2 <= P.
  a = 0: σ <= 0, against Lemma C. 1 <= a < k0: (1.2) gives a(2n+1−a) + 2σ <= ζ(R) + 2P. The right side is <= 2al, and, as ζ(R) <= M − 2φ + 2P <= 2nl−2φ, it is <= 4(nl−φ). With σ >= min(b_min, 2n−l−a) this is false [P].
  a >= k0: 3φ <= 2(F(R)+F1+F2) + M <= 4P + 2nl − 2ε <= 2nl+2ε <= 4nl−2φ, 5φ <= 4nl <= 4n². False, as φ >= 8n²/9 [P].
- *r0 = 1.* B = B_1, F = F(B), a = |R|. For any θ > 0 for which the other terms are >= 0, (2) gives 0 >= n + F − θP + (other terms).
  P <= n+F: θ = 1. If P < n+F this is a contradiction, and if P = n+F > 0, Lemma P gives one.
  P > n+F: put **θ = (n+F)/P < 1.** Then Lemma P gives a contradiction, if Claim Q holds for this θ. This is (R1), with m = n+F: p >= P = m/θ.
  *c >= k0 for Q' ∌ Y0:* Q' shares at most one part with Q, so U∖B_Q' contains at least b_min−1 >= k0 points of B [P].
  *Bound for θ.* F = F(R) >= f := max(min(a, b_min, 2n−l), a(2n+1−a−l)/2) by (C') and (1.2). P <= al/2, P <= l(l−1)/2. If l+a >= k0: φ <= ζ(B)+2F <= 2nl−2ε−ζ(R)+2F <= 2nl−4P+2F, so P <= (nl−φ/2+F)/2.
  θ >= (n+f)/(these bounds at F = f) =: θ_min(a): the quotient grows with F [for the last bound as long as nl−φ/2 >= n; if nl−φ/2 < n, P > n+F is impossible]. G_X only becomes easier for larger m. For a > 2n+1 the values are those of a = 2n+1.
  The program runs Claim Q for every a from 1 to 2n+1 with θ_min(a) and m = n+f. θ_min(a) >= 4/(n−1) and all of Claim Q hold [P]. ∎

## 6. Checks

| what | program | result |
|---|---|---|
| every [P], exact fractions, every even l from 4 to d/2, all a, b, c, k that matter | `python3 check_face_all.py 12 60` | 0 failures for each d = 12..60 |
| (1), (2), shares, block values, Δ > 0 on random partitions of real systems | `python3 check_face_all_account.py 200 1` | 1,760 partitions, 7,040 pairs with θ, 0 violations; only 25 of them have p >= d−1 |
| Claim Q by linear programs (floating) | `python3 check_face_all_lp.py 18000 3`, `python3 check_face_all_lp.py 20000 2 1` | no value <= 0, smallest about 2.4 |
| the statement itself, arbitrary S, rank certificate | `check_face_small_sets.cpp` | 126 sets with p >= d−1, 12 <= d < 40, and 16,158 with p < d−1: 0 failures (some with l = 2) |

The last line is weak for large p, but FACE_SMALL.md has 1,911 more such sets without a failure.

## 7. What remains open here

- d/2 < l < d. (ζ <= n is used for "bl <= n−bl−z" and in θ_min; for l = d the forest can fail.)
- |ac| odd, and |ac| > |bc| with |bc| odd: other files treat these.
- Faces that visit points several times, outside Corollary D.
