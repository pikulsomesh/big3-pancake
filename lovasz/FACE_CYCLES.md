# One face that leaves several cycles, and faces with more than d/2 points

**Status.** Partial results, written by an AI session. Theorem E and section 1a were added later. The second session checked them too and corrected consequence (3) and the list in section 6 (included here). Marks: PROVED = proof written here; TESTED = rank of a random skew matrix mod 2^31-1; GUESSED. A second AI session re-derived sections 1 to 4, taking the files listed as given. It repaired one missed case in 3.3 (included here) and found no other gap. It did not check the numbers in section 5. No independent expert has reviewed this page. Everything marked PROVED is in Lean ([lean/FaceCycles](lean/FaceCycles/README.md)), with nothing assumed, except the example at the start of section 0 and the forests of Theorem B other than the path with two edges, which Theorem E makes superfluous. The session that wrote this page has read the Lean statements of these theorems against it (statements and definitions only, it did not recompile them) and found that they match. The half of Theorem C' for |U| odd, a forest with (|U|-1)/2 triples, was added to Lean later and has been read against the page in the same way. The Lean versions of Theorems A and C (2) need less: Z0 >= n is not needed in A, and d >= 8 is enough in C (2).

This continues [FACE_OVERLAP.md](FACE_OVERLAP.md). It also shows that the guess in section 6 there is false if hexagons with two points on the face are not allowed.

Notation of FACE_OVERLAP.md. nu = nu' = |N'/K|, so S has l' = nu*lb points in G. n = d/2. "Unblocked" = at most one point in S.
Taken as given: FACE_OVERLAP 1.1-1.7, Lemma B of FACE_SMALL (Gamma minus fewer than d points is connected), Lovasz's matroid parity formula for graphic systems,
and the Lean theorems FaceAny.forest_all and FaceAny.no_normal (lean/FaceAny). For Theorem A (even g, and g >= 3) I use the *proof* of no_normal, not only its statement: see 3.1.

## 0. Results
**Correction to the guess (PROVED, checked by strict.py).** With "unblocked = at most one point in S" the guess is FALSE: no such forest exists if g >= |U|+1 (section 2).
Example inside PGL(2,7) x Dih_108: |G| = 36288, |bc| = 756, |ac| = 108, d = db = 7, l' = lb = 4, |U| = 20, g = 27 (permutations in strict.txt).
The tests behind the guess (check_face_overlap.cpp) also use untouched hexagons {w,s,s'} with s, s' in S on different cycles; with these the example does work (rank test). In that wider form no counterexample is known.

**Theorem A (PROVED; eta arbitrary).** nu = 1, 4 <= lb <= d/2. X has a Hamilton cycle if g = 1 and d >= 12 (known), or if 2 <= g <= 1 + Z0/n and
 (g odd, d >= 12) or (g even, d >= 18, J < 8(n-1)/15).
 Z0 = lb(n - beta), beta = units of blocked triples at a point of S, beta <= J. (g even is the same as vb-lb odd here.) J <= 4 is enough for the last condition.
**Theorem B (PROVED; any nu, any eta).** db >= 12, 4 <= lb <= db/2. H = graph on Ub (points of R off the face): x x' joined if some {s,x,x'}, s on the face, is a triple. For a forest F in H without
 isolated points put W = its points, exc(F) = #edges - #components, so |W| = #edges + #components.
 (1) vb-lb even: Hamilton cycle if g = 1 (known) or if there is F with |W| even, lb+|W| <= db/2, g <= 1 + nu*exc(F).
 (2) vb-lb odd: Hamilton cycle if there are F0, F1 with |W0|, |W1| odd, lb+|Wi| <= db/2 and 1 + nu*exc(F0) <= g <= 1 + nu*exc(F1).
     (Smallest F0: a path with two edges, |W0| = 3, exc = 1. It exists only if H has a point of degree at least 2. So lb <= db/2-3 and g >= nu+1.)
**Theorem C (PROVED; eta = 2).** Let r = (bc)^j c in R with ara in D (this is eta = 2), f = gcd(j-1, mb) <= 2, db >= 8, lb*J < 2db (for J = 2: just lb < db), lb >= 3.
 (1) vb-lb even, g = 1: Hamilton cycle (any nu). No local condition, and the whole range db/2 < lb < db.
 (2) nu = 1, J = 2, 2 <= g <= (d-7)/2: Hamilton cycle, for either parity.
**Theorem C' (PROVED).** The merging statement behind C holds for every set S, not only faces, also with |S| > d: section 4.

What is open: section 6.

**Theorem E (PROVED in section 1a).** The upper bounds on g above are not needed. If M_{g'} is perfect for some g' <= g with g' = g mod 2, X has a Hamilton cycle. (For g odd M_1 is enough.) The idea (switch all copies k^i H of one hexagon) comes from the
 thread "Settle groups with very short relations". Consequences:
 (1) vb-lb even (then g is odd): Hamilton cycle for every g and nu, if the face is good in R. That is the case for 4 <= lb <= db/2 with db >= 8 (lb even) or db >= 12 (lb odd), for db >= 40 and 2 <= lb <= db/2, and under the conditions of Theorem C (1) or of Theorem 8 of FACE_OVERLAP.md.
 (2) nu = 1, g even: the conditions of Theorem A for g = 2 (d >= 18, 4 <= lb <= d/2, J < 8(n-1)/15, Z0 >= n), or of Theorem C (2) for g = 2 (d >= 11), are enough for every even g.
 (3) nu >= 2, vb-lb odd: Theorem B (2) holds for all g >= 1 + nu*exc(F0). So it holds for lb <= db/2-3 and all g >= nu+1, if H has a point of degree at least 2. (For eta = 1 H can be a matching, and then there is no F0. Example found by the second session: PGL(2,41) x Dih_18, db = 20, lb = 7, vb = 3444, nu = 2, g = 9.) If l' is even and 4 <= l' <= d/2, it holds for every g (then g is odd, and M_1 is perfect by FACE_ALL.md in G).

## 1. The system M_g and the formula
M_g: points U and S_1..S_g; triples: the triples inside U, and {S_i,x,x'} for every i and every triple {s,x,x'}, s in S, x,x' in U. By 1.7 of FACE_OVERLAP (mu is a multiple of k, k of g)
 there is a hexagon over each of them, untouched by the face. **If M_g has a forest of (|U|+g-1)/2 triples joining everything ("M_g is perfect"), X has a Hamilton cycle**, for the true g. |U|+g is odd by 1.6.
 M_g makes sense for every g >= 1; below it is also used for other values than the true one.
Partition P of the points of M_g, with blocks: sets of >= 2 parts, two blocks share at most one part, every triple that meets three parts lies in a block. N_Q = number of parts, c(N) = 2*floor((N-1)/2).
 **val_g(P) = sum_Y (|Y|-2) + sum_Q c(N_Q).**
(1.1) If M_g has a forest of (|U|+g-k)/2 triples then val_g(P) >= -k for all P. If M_g is not perfect and |U|+g is odd, some P has val_g(P) <= -3.
 *Proof.* Lovasz: 2*max = min over P of 2(v-|P|) + sum c(N_Q), v = |U|+g, and 2(v-|P|)+sum c - v = val. (Blocks sharing two parts may be united without raising the sum: (1.3).)
(1.2) val_g(P) = |U|+g mod 2.
(1.3) c(N1+N2-2) <= c(N1)+c(N2). (N1,N2 both even: equality; one odd: N1+N2-3 on both sides; both odd: smaller.) If t >= 2 parts of a block are merged, c drops by >= t-2; exactly t-2 only if N is even and N-t+1 odd.
 [c(N) = N-1-[N even].] c(N)-c(N-a) = a for a even; it is >= a-1 always (N-a >= 1).
A part is *special* if it contains some S_i; sigma = number of special parts, e_j = number of S_i in the j-th, A_j its points in U, alpha = sum |A_j|.
**(1.4) Dichotomy.** Let sigma >= 2. Either one block Q0 contains all special parts, and then every single part {w}, w in U, that lies on an unblocked triple {s,w,x} is in Q0; or ("no Q0") for every unblocked triple {s,x,x'}
 x and x' are in the same part, or (only if sigma = 2) one is in A_1 and one in A_2.
 *Proof.* Take {s,x,x'} with P(x) != P(x'). If neither is special, {S_i,x,x'} has three parts for each i; these triples share P(x),P(x'), so lie in one block, which contains all special parts. If just P(x) = Y_1 is special, {S_i,x,x'} has three parts
 for i outside Y_1; they share Y_1 and P(x'): one block with all special parts. If P(x) = Y_1, P(x') = Y_2 and sigma >= 3, use i outside both. In each case the block contains P(x), P(x') and all special parts. Two different blocks cannot both contain two special parts. So
 it is always the same block Q0. If w is a single part and {s,w,x} unblocked, then P(w) != P(x), and we are in one of these cases with w in the block. QED
**(1.5) Merging the special parts.** Let P' be P with all special parts merged and S_1..S_g replaced by one point: a partition for M_1 [every triple with three parts for P' had three parts for P]. Then
 val_g(P) = val_1(P') + g+1-2*sigma + (sum c - sum c'), where by (1.3) sum c - sum c' >= 0, and >= sigma-2 if Q0 exists.
 So sigma = 1: val_g = val_1(P')+g-1.  Q0: val_g >= val_1(P')+(g-sigma)-1.  No Q0: val_g >= val_1(P')+g+1-2*sigma.
**(1.6) Changing g.** (a) No Q0, no triple {s,x,x'} with x in A_1, x' in A_2, g1 >= g: add g1-g new S_i as parts of one point. No new three-part triple arises. So val_{g1}(P+) = val_g(P)-(g1-g); if M_{g1} is perfect, val_g(P) >= -1+(g1-g).
 (b) sigma = 1, g0 <= g, M_{g0} perfect: val_g(P) >= -1+(g-g0) (leave out S_i's from Y*).
 (c) Q0 exists, g0 <= g, g0 = g mod 2, M_{g0} perfect: val_g(P) >= -1. *Proof.* Remove g-g0 of the S_i, first from special parts that keep another point (b removals, each lowers val by 1), then a special parts of one point (removing them changes val by a-(drop of c) <= 1, and by 0 for a even).
 a+b is even; so the total change is <= 0 (a odd implies b >= 1). The result is a partition for M_{g0}, val >= -1. QED

## 1a. All copies of one hexagon (PROVED)
**Lemma.** Toggle the face. Let H be a hexagon over an unblocked triple {s,x,x'}, s in S, x, x' in U, and let m be odd, 1 <= m <= g. Let k be the generator of K that moves the flags of H on the cycle C(x), in its direction, to the next of their K-translates.
 Switching H, kH, ..., k^{m-1}H joins C(x), C(x') and m of the g cycles on S into one cycle.
*Proof.* K fixes all points, so all these hexagons lie over {s,x,x'}. They are different and untouched. Direct all cycles so that the b-edges of hexagons are run from s-flags to e-flags, as in VERTEX_LINK.md, 1.4; all s-flags have the same parity.
 K is centralised by the even elements (FACE_OVERLAP, 1.1), so k is the same rotation on C(x) and on C(x'): on both, the corners of H, kH, k^2H, ... follow each other in this order. K permutes the g cycles on S cyclically (FACE_OVERLAP, 1.7: the arc at y^{m'i} is in class i mod g), so k^iH, 0 <= i < m, has its corner at s on m different cycles S_i, one each.
 Number the copies mod m; on C(x) and C(x') copy i is followed by copy i+1, and copy m-1 by copy 0. After the switch, one that arrives at one corner of a copy goes on from the next corner of the same copy. Let the order of the corners be s, x, x'. Arrive at s in copy i: go on from x in copy i, along C(x) to x in copy i+1, go on from x' in copy i+1, along C(x') to x' in copy i+2,
 go on from s in copy i+2, once around S_{i+2} to s in copy i+2. So i goes to i+2 mod m. For m odd this is one cycle through all i, and it uses every arc of C(x), C(x') and the S_i. QED
 (For m even two cycles are left.)
*Proof of Theorem E.* A forest that shows that M_{g'} is perfect joins S_1 to other points, so it contains a triple {S_i,x,x'}. Apply the Lemma with m = g-g'+1, which is odd, to a hexagon over it. Now g'-1 cycles on S and the big one are left, as if the triple had been switched in M_{g'}. Over each other triple {S_j,y,y'} of the forest there is a hexagon with its corner at s
 on the cycle wanted (1.7), different from the copies used, since its triple is different. Switch them one after another; each joins three cycles. QED
 (1) Good in R means a forest over R that lifts (FACE_OVERLAP, Theorem 1), so M_1 is perfect in G; |U| = nu(vb-lb) is even and g is odd. (2) M_2 is perfect by the proofs of Theorems A and C (2). (3) By 3.4, M_{g'} is perfect for g' = 1 + nu*exc(F0), and g = g' mod 2 as both are = |U|+1.
*TESTED* (`check_copies.py` on groups from `small_groups.cpp`): 617 groups Q x Dih_n type with |G| <= 40,000 and g up to 27: the copies always joined what the Lemma says. For g odd and |U| even the forest was then searched greedily and the whole cycle walked: 183 of 185 Hamilton cycles, in the other 2 the greedy search found no forest. The group of section 2 (|G| = 36,288, g = 27) is one of the 183.

## 2. The strict guess fails for large g (PROVED)
If M_g is perfect then g <= |U|-1 (or g = 1). *Proof.* In a forest choose from each {S_i,x,x'} the edge xx' and from each triple inside U two edges. These edges form a forest on U, so there are at most |U|-1 triples: (|U|+g-1)/2 <= |U|-1. QED
How such g arise: G in Q x Dih_n with a,b -> a reflection, c -> another; if L = lcm(|ac|,|bc|) in Q, n = |ac|_Q*(L-1) and gcd(|bc|_Q,n) divides |ac|_Q, then l' = |ac|_Q and g = L-1. For Q = PGL(2,7), 4 and 14: L-1 = 27.
`bigg.cpp` searched for groups with lb < db and large g: 1,666 lines (28 not computed), g/|U| up to 1.55, no failure when untouched {w,s,s'} are used too. In all 1,047 lines with N = K we saw g < |U|.

## 3. eta arbitrary, lb <= db/2
**3.1 Strong form of no_normal (PROVED from the Lean proof).** d >= 12, S a set, 4 <= |S| <= n (or d >= 40, |S| >= 2), |S| of any parity, P' a partition of the points with S inside one part Y* (S merged to one point). Then
   n(val_1(P')+3) > G* + 2I*,   G* = units of unblocked triples with one point in Y* and two in one other part, I* = units of unblocked triples {s,x,x'} inside Y* with s in S.   In particular val_1(P') >= -2.
 *Proof.* no_normal derives a contradiction from a structure `Normal tau 4 |Z|`; its field `count` says exactly val_1(P') <= -3, and no parity of |Z| is assumed. `count` is used only once, in the lemma `base` (Parts.lean); the file search `grep N.count` shows this.
 `base` says 2n + sum ta + sum LL + n sum wt <= 0. Its proof adds `guests` (all payments of hosts = all receipts of guests, where the receipt gg(Y*) >= 0 of the special part is dropped) and `special`
 (incidences of Y*-S; a triple inside Y* with one point in S has two incidences there that are dropped). Keeping both, `base` follows from the weaker assumption n(val_1+3) <= G*+2I*. The rest of the proof is unchanged and gives the contradiction. QED
 *With slack:* put Delta = n(val_1(P')+3). Then every use of `base`, so also `main_out`, holds with Delta added on the right side.
**3.2 Lemma.** d >= 18, 4 <= |S| <= n, every point of S has <= J neighbours in S, J < 8(n-1)/15. Let P' be as in 3.1, with a block Q' containing Y*, N_{Q'} odd (N_{Q'} = 1, that is Q' = {Y*}, is allowed), such that every single w on an unblocked triple {s,w,x} is in Q'. Then val_1(P') >= -1.
 *Proof.* Write beta(s) = blocked units at s; each contains an edge from s inside S, so beta(s) <= J. s has at least 2(n-J) neighbours x outside S that lie on an unblocked triple {s,x,x'}. Call them good. A block Q != Q' shares at most one part with Q', and only Y* if both contain Y*.
 (a) Q without Y*: at most one good point is a single of Q. So at least 2n-2J-1 points are outside S and the singles of Q; 3(2n-2J-1)+3 >= 2n as J <= 2n/3. So Q satisfies the conclusion of `no_large`, and `row` gives val(Q)+theta*bl(B_Q) >= 0 (row does not use count).
 (b) Q with Y* and val(Q)+theta*bl(B_Q) < 0. Q != Q', because for N odd val >= n*j - 2j >= 0 (j = number of other parts with >= 2 points). By `rowS`: |B_Q| >= 2n/3, and with B+ = B_Q or B_Q with one pair: if the complement of B+ has >= 2n/3 points, then 8n^2+6n <= 9(zeta(B+)+2E), E <= n+2.
   No single of Q is good, so zeta = 2bl on B_Q, and the pair has zeta <= 2n. The blocked units with third point outside S number p <= |S|J/2 <= nJ/2. So 8n^2+6n <= 9(nJ+2n+2n+4), J >= 8n/9-10/3-4/n. If the complement has < 2n/3 points: it contains the good points of one s except
   at most 2 (pair), so 2n-2J-2 < 2n/3, J > 2n/3-1. Both are impossible: for n = 9 the assumption means J <= 4, the bounds are 4.22 and 5; n = 9.5: J <= 4, 4.69, 5.33; for n >= 10, 8(n-1)/15 is smaller than both [at n = 10: 4.8 < 5.15, 5.67; slopes 8/15 < 2/3, 8/9].
 (c) So `main_out` with the empty family and slack: 2n <= theta*sum bl + Delta <= theta*p + Delta, theta = 15/(4(n-1)). theta*p <= 15nJ/(8(n-1)) < n. So Delta > n, val_1 > -2. QED
**3.3 Proof of Theorem A.** nu = 1: the points of G and R are the same, |S| = lb. Suppose val_g(P) <= -3 (g >= 2). val_1(P') >= -2, and >= -1 if |U| is even, that is g odd (1.2).
 - sigma = 1: val_g >= -2+1. No.
 - Q0: val_g >= val_1(P')-1 >= -2 for g odd. For g even val_g = -3 needs val_1(P') = -2, g = sigma, and a drop of exactly sigma-2 for Q0, so N_{Q0} even and Q' = image of Q0 has an odd number of parts
   [if N_{Q0} = sigma+1 then N is odd, the drop is sigma; if N_{Q0} = sigma, Q' = {Y*} has one part, and no single lies on an unblocked triple with S]. Q0 stays a block of its own: another block shares only one part with Q0, and after merging it shares at most Y* with Q'. So 3.2 applies: val_1(P') >= -1. No.
 - No Q0: all unblocked triples at S are inside Y* or have two points in one other part, for P'. So G*+2I* >= Z0 and by 3.1 val_1(P') > -3+Z0/n. If sigma >= 3: val_g > -2-g+Z0/n >= -3 (sigma <= g). No. If sigma = 2: val_g >= val_1(P')+g-3; g >= 4: >= -1;
   g = 3: >= -1 as val_1 >= -1; g = 2: Z0 >= n, so val_1(P') > -2, val_g >= -2. No. QED
**3.4 Proof of Theorem B.** *Perfect systems.* Let F be a forest in H as described, Zb = face + W in R, |Zb| = vb mod 2, 4 <= |Zb| <= db/2. forest_all in R gives a forest joining everything to Zb; as in FACE_OVERLAP Theorem 1 it lifts to G: every other point of G is joined
 to exactly one point over Zb (components are simply connected), and every triple has at most one point over Zb. For a component T of F with q edges take its nu lifts; for each edge xx' of a lift a triple {S_i,x,x'} with an i of our choice (the lift of {s,x,x'} has its point s in S). With q different indices a lift of T joins q of the S_i.
 This is a hyperforest on S_1..S_{g*} for suitable choices when g* = 1 + nu*sum(q-1) = 1 + nu*exc(F). So **M_{g*} is perfect for g* = 1 + nu*exc(F)**; for F empty (vb-lb even) M_1 is perfect.
 (1) Let vb-lb be even, so |U| is even, g odd, M_1 perfect, val_1 >= -1 always. sigma = 1, Q0: (1.5) gives >= -2. No Q0, sigma = 2: val_g >= -1+g-3 >= -1 for g >= 3. No Q0, sigma >= 3: (1.6a) with g1 = 1+nu*exc(F) >= g. So val_g >= -2 always.
 (2) Let g0 <= g <= g1 be the two numbers. All are = |U|+1 mod 2. If g = g0 M_g is perfect. Let g >= g0+2. sigma = 1: (1.6b). Q0: (1.6c). No Q0 without a triple between A_1 and A_2: (1.6a). No Q0, sigma = 2 with such a triple: val_1(P') >= -g0 by (1.5) for sigma = 1 and M_{g0} perfect;
 val_g >= -g0+g-3 >= -1. QED

## 4. eta = 2
Setting: a system on points V with a graph Gamma, simple, degree d, removing < d points leaves it connected, such that around each point w the neighbours are arranged in f cycles (*umbrellas*) of d/f >= 3 points each, and the triples at w are {w,x,x'}, x,x' consecutive in an umbrella.
In R (eta = 2) and in G (if |D n aDa| = 2|N|) this holds: ara in D gives graD = gaD, so flags g and gr have the same pair of points; b and r generate the umbrella, with (br)^+-1 = (bc)^{1-j}; so there are f = gcd(j-1, |bc|/|N|) umbrellas. An umbrella is a coset of <b,r>N in D.
For a face and f = 2, lb >= 3: a face point D has the neighbours aD and caD on the face, and c<b,r>N = (bc)^{-1}<b,r>N is the other coset. So **each umbrella at a face point contains a point of the face**.

**Theorem C'.** Let d >= 8, f <= 2, S a set of points with (i) every umbrella at a point of S contains a point of S, (ii) sum over s in S of deg_S(s) < 2d. Then val_1(P) >= -2 for all P, that is: after merging S there are at least (|U|-1)/2 unblocked triples that form a forest;
 if |U| is even there are |U|/2, joining everything.
*Proof.* Let Y* contain S, A = Y*-S, alpha = |A|. *Singles* = parts {w}, w in U, except Y*. NS = all points in other parts, incl. Y*. *Ordinary* = parts != Y* with >= 2 points. Blocks of 2 parts have c = 0, forget them.
 **(4.1)** All three-part triples in one umbrella at a single w are in one block. [Two consecutive ones are separated by a run of neighbours in one part X, and share the parts w, X.] So w is in beta_w <= f blocks, once every single that has no three-part triple in a block Q is removed from Q (c does not rise). If a whole umbrella lies in one part it has no three-part triple: *flat*. An umbrella that is not flat touches one block.
   Let b_Q, j_Q be the numbers of singles and other parts of Q. c(N_Q) >= b_Q+j_Q-2, one more if N_Q is odd. So
   val_1(P) >= (alpha-1) + sum_ord(|Y|-2) - #{beta_w = 0} + sum_{beta_w >= 1}(beta_w-1) - cost of blocks, cost(Q) = 0 if j_Q >= 2; for j_Q = 1: 1 (b odd >= 3) or 0; for j_Q = 0: 2 (b even >= 4) or 1 (b odd >= 3).
   With W_Q = singles of Q with beta = 2, sum(beta_w-1) >= (1/2) sum |W_Q|. *Items*: singles with beta = 0, net cost 1; blocks with net(Q) = cost(Q)-|W_Q|/2 > 0. So val_1(P) >= alpha-1+sum_ord(|Y|-2)-(total net cost).
   If the total net cost is <= 1, val_1 >= -2. Let it be > 1; then there are at least two items, or one item that is a block with j = 0 (net 3/2 or 2), for which (4.3) needs no second item.
 **(4.2) Runs.** For x in NS cut its umbrellas at the points of NS: *runs* of singles. A run of length >= 2 at x belongs to the block of its triples {x,w,w'}. A run {w} between x1, x2 in NS: if P(x1), P(x2) are both P(x), look at the umbrella of w containing x: if it touches a block, the run belongs to it; if it is flat, the run belongs to the item containing w
   (w itself if beta = 0, else its only block). Otherwise it belongs to a block with j >= 2, not an item. Each run belongs to at most one item. Let run(x) be the number of runs at x that belong to items, pi(I) the number of runs of the item I.
   If a run at x belongs to an item, its two end neighbours in NS are in P(x), or the run is a whole umbrella. [Run of length >= 2 with end x1 not in P(x): {x,w,x1} has three parts, two of them not single, j_Q >= 2.]
 **(4.3) pi(I) >= d*net(I), even counting only runs at points of Y* or of parts with >= 4 points** (*paying* parts). For a block I put I0 = its singles with beta = 1; for beta = 0, I0 = {w}. The I0 of different items are disjoint and not adjacent [an edge ww' between singles lies on a three-part triple, so on a common block].
   So for a set T in I0, |N(T)| >= d (there is a point outside T and N(T): a point of another item; for one block with j = 0 a point of NS not adjacent, see below). For w in I0 each x in NS adjacent to w gives a run of I at x. A flat umbrella of w gives d/f runs {w}, at points of one part with >= d/f >= 4 points or of Y*; for different w different runs.
   - beta = 0: f flat umbrellas, d runs, all paying [f = 2: d/2 >= 4].
   - f = 1, j = 1: W empty, N(I0) lies in the other part Y of Q; so |Y| >= d, pi >= d. (f = 1, j = 0: the singles of Q are closed under neighbours, so are everything. Impossible.)
   - f = 2, j = 1, b >= 3, |W| <= 1, other part Y; t = number of w in I0 with a flat umbrella. t >= 2: 2*d/2 runs, paying. t <= 1: the others, I0' (not empty), have N(I0') in W + Y + (at most one point), so |Y| >= d-2 >= 4, all of NS next to I0 is paying, pi >= |N(I0)|-|W| >= d-|W| >= d(1-|W|/2).
   - f = 2, j = 0: a single of Q has an umbrella in Q, all of whose points are singles of Q. Let t of them have a flat umbrella, r both umbrellas in Q, b = r+t+|W|. If r = 0: t = b-|W|, runs t*d/2 >= d*net (b >= 4 for cost 2, b >= 3 for cost 1). If r > 0, the r points have all neighbours among the t+|W| others or each other, so t+|W| >= d >= 8 [Lemma B; a point of NS
     is outside], again t*d/2 >= d*net. All paying. (No second item is needed here.)
 **(4.4) What the parts can pay.** x in an ordinary paying part: an umbrella of length p has <= max(1,p/2) runs, so run(x) <= d/2. So the part receives <= |Y|d/2 <= d(|Y|-2).
   a in A: run(a) <= number of neighbours of a in U <= d-deg_S(a). s in S: by (i) and (4.2) each umbrella with an item run contains a point of Y*, and each such run is followed by a different neighbour in Y*; so run(s) <= deg_S(s)+deg_A(s).
   Together Y* has at most sum_S deg_S(s) + alpha*d < (alpha+2)d runs.
 So total net cost < sum_ord(|Y|-2)+alpha+2, val_1(P) > -3. QED
**Remark.** For S = face, sum deg_S = lb*J. J = 2 gives exactly lb < db. S = all neighbours of w has lb = db, and there val = -3 occurs (w alone, 5.2 of FACE_OVERLAP).
**Proof of Theorem C (1).** Theorem C' in R; vb-lb even, so M_1 over R is perfect; the forest lifts to G (FACE_OVERLAP, Theorem 1). g = 1. QED

**4.5 Theorem C (2), and more.** Let eta_G = 2 (umbrellas in G), f <= 2, J = 2, d >= 8, S the face in G with l' points. Let Jb = number of neighbours x in U of s for which both triples on the edge sx are blocked. (J = 2, d >= 8: Jb <= 1, and Jb = 0 if f = 2.) Suppose l'*Jb < d. Then val_g(P) >= -2 for all P with sigma >= 2, if 2 <= g <= (d-7)/2.
*Proof.* Use (4.1)-(4.4) for M_g, blocked triples left out. w not in Q0 (or no Q0) single: by (1.4) it has no unblocked triple with S. So an umbrella of w has no point of S or lies in S completely (call it flat too). So items (blocks != Q0 and singles with beta = 0) touch S only at runs {w}, w one of the Jb points: at most l'*Jb < d runs.
 Singles in Q0: umbrellas with a point of S touch only Q0 [each stretch between blocked triples contains a point of S], the others touch one block as before. Points of A_j: run <= d/2 as in the ordinary case.
 *Why |N(T)| >= d still holds in (4.3) without a second item:* S is outside T+N(T). For f = 2 we have Jb = 0, so no item touches S. For f = 1 and a block Q != Q0 with j = 1, a single w of Q has its one umbrella not flat, so without points of S. (f = 1, j = 0 is impossible as before; for beta = 0 the d neighbours are counted directly.)
 So (4.3) and (4.4) give: total net cost < 1 + alpha/2 + sum over ordinary Y with |Y| >= 4 of |Y|/2. (Points of A_j always pay, whatever |A_j| is.)
 - *Q0 exists.* c(N_{Q0}) >= b+j-2, j >= sigma. val_g(P) >= sum_j(e_j+|A_j|-2) + (sigma-2) + sum_ord(|Y|-2) - net > (g+alpha-2sigma)+(sigma-2)-alpha/2-1 >= g-sigma-3 >= -3.
 - *No Q0.* val_g(P) > g-2sigma+alpha/2-1+sum_ord u(Y), u(Y) = |Y|-2-(|Y|/2 if |Y| >= 4) >= max(0,|Y|/2-2). At s the two neighbours in S cut the umbrellas into two arcs of U, together d-2 points; an arc with >= 2 points lies in one ordinary part or in A (1.4). A one-point arc is counted in Jb <= 1. So >= d-3 points lie in A and at most two ordinary parts:
   alpha/2+sum u >= (d-3)/2-4. With sigma <= g: val_g > -g-1+(d-11)/2 = -g+(d-13)/2 >= -3 if g <= (d-7)/2. QED
**Proof of Theorem C (2).** nu = 1, so l' = lb < d and l'*Jb < d. sigma = 1: val_g = val_1(P')+g-1 >= -2+1 by Theorem C'. sigma >= 2: 4.5. QED
**Remark (nu >= 2).** If Jb = 0, eta_G = eta = 2 and vb-lb even, the same holds for 2 <= g <= (d-7)/2 and any nu (sigma = 1 by the lifted forest, val_1 >= -1). TESTED only through nu = 1.

## 5. Tests
All are rank certificates for the *strict* systems M_g (no triple with two points in S). No predicted case failed.

| program | what | result |
|---|---|---|
| tst.cpp (T1-T6), sym 7, 8, pgl 13, 17, 19, 23 | R = G/N', face, eta = 1, lb <= d/2: M_g for g inside Theorem A (g = 1 if d < 18) | 404 of 404 perfect (or corank 2 when |U|+g is even) |
| same | eta = 2, f <= 2, lb < d: g inside Theorem C | 421 of 421 |
| same | larger g, not claimed | about 1:1 failures, so the range of g really matters |
| same, part B | Theorem C', random sets S with (i), (ii): f = 1: 519 sets with |S| < d and 993 with |S| >= d; f = 2: 532 sets | corank of M_1 <= 2 in all |
| tstnu.cpp (N1-N6) | Theorem B in G with nu >= 2 | even: 65 (g = 1) + 16 (g > 1), odd: 5 : all perfect. Also 3 of 3 with g < nu+1 (not claimed) |
| bigg.cpp | true g, G in Q x Dih_n, lb < db, also hexagons {w,s,s'} | 1,638 computed, 0 failures |
| strict.py | second program for the example in section 0 | g = 27, |U| = 20 |
| scan.cpp, st.py | J and f for eta = 2, lb < db | J = 2 in all (1 if lb = 2); f = 1, 2, >= 3 all occur often |
| comparison with the 8,490 lines of FACE_OVERLAP.md, section 6 | nu = 1, 4 <= lb <= db/2, g > 1: 1,030 lines | 268 covered by Theorem A; 571 have db < 12, 162 g even and db < 18, 29 g too large |

Not tested: the inequality chain of 3.2 and the accounts (4.1)-(4.5) as such (only their conclusions).

## 6. What is open (beyond FACE_OVERLAP, Theorem 7)
 Here Theorem E is used.
 1. Any eta, lb <= db/2:
    - lb odd >= 5 with db < 12; lb = 2, 3 with db < 40, or with vb-lb odd;
    - vb-lb odd, nu = 1 (g even): d < 18, or J >= 8(n-1)/15 (the condition Z0 >= n is not needed, see the Lean version);
    - vb-lb odd, nu >= 2: g <= nu-1, or lb > db/2-3, or H has no point of degree >= 2, unless l' is even and at most d/2.
    With vb-lb even nothing else is left.
 2. eta = 2, lb < db: f >= 3; db < 8; lb*J >= 2db (never seen; that J = 2 always is not proved); vb-lb odd with nu >= 2, or with nu = 1 and J > 2 (d >= 8 is enough in the Lean version).
 3. eta = 3, 6 (never seen): lb > db/2.
 4. lb = db: the class S = N(w) as far as it is left in VERTEX_LINK.md, section 9; and eta = 2 with S not of the form N(w), where nothing is proved.
 Why f >= 3 resists: a face point then has f-2 umbrellas without a face neighbour, each can be one run of the same item, and (4.4) for S fails.

## 7. Run

In the folder [face_cycles/](face_cycles):

    g++ -O3 -march=native -std=c++17 -o tst tst.cpp ; ./tst pgl 17 20000 400 11 4 650
    g++ -O3 -march=native -std=c++17 -o tstnu tstnu.cpp ; ./tstnu pgl 19 90000 330 32 3 1700
    g++ -O3 -march=native -std=c++17 -o bigg bigg.cpp ; ./bigg pgl 7 150000 280 1
    g++ -O3 -march=native -std=c++17 -o bigg2 bigg2.cpp ; ./bigg2 pgl 7 40000 100 1 | grep / > strict.txt ; python3 strict.py
    g++ -O3 -march=native -std=c++17 -o small small_groups.cpp ; ./small pgl 7 40000 25 3 > lines.txt ; python3 check_copies.py lines.txt
    g++ -O2 -std=c++17 -o scan scan.cpp ; ./scan sym 7 20000 100 1 12 > s7.txt ; python3 st.py
