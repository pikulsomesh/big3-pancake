# One face when ⟨b, c⟩ and a⟨b, c⟩a overlap, or the face visits points several times

**Status.** Partial results, written by an AI session. PROVED = proof written here, with inequalities checked by program where said. A second AI session re-derived sections 1 to 4, 5.1 and 5.3. It repaired one count in Theorem 4 (included here) and found no other gap. It did not check the tests in section 6, the remark on g > 1 in 5.2, or 5.4. No independent expert has reviewed this page. Every statement marked PROVED is proved in Lean, partly by other counts ([lean/FaceOverlap](lean/FaceOverlap/README.md), which also says which remarks are not formalised). The conjecture remains open for the groups in section 7.

This continues [FACE_ANY.md](FACE_ANY.md) and [FACE_ALL.md](FACE_ALL.md), which treat a face that visits an even number l' <= d/2 of points and leaves one cycle on them.

Taken as given: FACE_SMALL.md (Theorem 2, Lemmas B, C and the accounting of its section 4), FACE_ANY.md, Lemma 1'' of EVEN.md, Lemma W7 of WIDER.md,
LOOP_SURFACE.md Theorem P, SHORT_RELATIONS.md Theorem 2, Lovasz's formula.

## 0. Setting and notation
G=<a,b,c>, (ab)^3=1, X bipartite, D=<b,c>, E=<a,c>, y=bc, tau=ac, m=|y|, l=|tau| even >= 6, v even. Even elements: G+ = <ab,y>.
N=<y> n a<y>a, N'=<tau> n b<tau>b, K=<y> n <tau>, k=|K|, l'=l/k, m'=m/k, y^{m'}=tau^u, g=gcd(k,u-1).
**R = G/N'** (points of G modulo N'). A bar means "in R". lb=|tau| in R, vb = number of points of R, db = degree in R, n=d/2, nb=db/2, nu'=|N'/K|.
S = points on E, U = the other points. A unit is mu hexagons. zeta(w) = number of neighbours in S. J = largest number of neighbours in S of a point of S.
F(W), for W in U: units of unblocked triples that meet W and U-W. k0=ceil(d/3); phi as in FACE_SMALL, phi >= 8n^2/9.
Z0 = units of triples with exactly one point in S; p = units with exactly two.

## 1. Facts about the overlap (PROVED)
**1.1** N, N' are normal, centralised by G+, inverted by a,b,c (W7). K = N n N'.
 *Proof of the last.* y and tau centralise K, so ab=tau y^-1 does; so K is normal, and a<y>a, b<tau>b contain K. Conversely N n N' lies in <y> n <tau>.
**1.2** N acts trivially on the points; N'/K acts freely on them. *Proof.* If z in N' fixes gD then z in gDg^-1, so z^{+-1} in D, z is even, z in <y> n <tau>=K.
 So the preimage of a point of R has nu' points, l'=nu' lb, v=nu' vb, S is the full preimage of the face of R, and <y> n <tau> = 1 in R
 (if y^i=tau^j z', z' in N', then y^i in K).
**1.3** mu is |N| or 2|N|, never 4|N|. *Proof.* a preserves parity. An even element of D n aDa is a rotation in both, so lies in N; the even elements have index <= 2.
 So for N=1: mu=2 means exactly that there is a reflection r=(bc)^j c with ara=r, that is **[a,(bc)^j c]=1**; mu=4 does not occur.
**1.4 Case (iv) is empty.** *Proof.* tau^i is even and (bc)^j c is odd, and X is bipartite.
**1.5** Put Q=G/NN', mb=|y| in Q=m/|N| and lb=|tau| in Q=l/|N'| (same as in R). Then db=2mb/eta with eta in {1,2,3,6}.
 *Proof.* N acts trivially, so R and Q have the same points. By 1.3 in Q, mu_Q is 1 or 2 times |N_Q|, N_Q={y^i central in Q+}. For such i, [ab,y^i] is in the
 central group NN', i -> [ab,y^i] is a homomorphism, and its values have order dividing 3 as (ab)^3=1. Its kernel is the set of y^i central in G+; for those
 a y^i a = (b(ba)) y^i (b(ba))^-1 = y^-i, so y^i in N. So |N_Q| is 1 or 3.
 (eta = 3, 6 never occurred in the tests.) The same for the exchanged side, db'=2lb/eta'.
**1.6 Parity takes care of itself.** Toggle E. The number g of cycles left on S satisfies g = l'+1 mod 2.
 *Proof.* One loop of l steps, all by the letter c: the surface of LOOP_SURFACE is connected and orientable, chi=1+l'-l, and the number of boundary circles is = chi mod 2. l is even.
 So the 2-factor has |U|+g cycles, always an odd number (v even), which a forest of triples needs. In particular **l' odd forces g even, so (ii) is part of (iii)**.
**1.7 The g cycles look alike.** They all visit all points of S, and for every triple {s,x,x'} with s in S, x,x' in U, each of the g cycles contains the b-edge at s of
 exactly mu/g (times the multiplicity) of its hexagons. *Proof.* At D the c-edges removed are {kappa,kappa c}, kappa in K; they leave k arcs, permuted cyclically by K.
 By the count in Corollary 4 of FACE_ANY the cycles correspond to the cosets of <tau^g> in <tau>. The arc at y^{m'i}=tau^{ui} belongs to the class ui = i mod g (u=1 mod g).
 g | k, so classes are equally frequent and K (which fixes every point) permutes the hexagons over {s,x,x'} accordingly.
 So the system to be solved is: points U and S_1..S_g, where every triple {s,x,x'} is replaced by {S_i,x,x'}, i=1..g, each with 1/g of the units.

## 2. Lifting (PROVED)
**Theorem 1.** Let g=1, db >= 40, 2 <= lb <= db/2 and vb = lb mod 2. Then X has a Hamilton cycle. (l' plays no role.)
 *Proof.* For lb=2 use ORDER4.md section 3, case |S|=2 (vb is even). For lb>=3: Theorem 2 of FACE_SMALL in R, for the lb points of the face: its proof uses the parity of v and |S| only through "v-|S|+1 is odd"; the inequalities hold also with odd |S|
 (`check_face_overlap_odd.py`, the program of FACE_SMALL part 2 run with |S|=floor(d/2), d=40..400; smaller |S| only weakens what has to be shown. This extension to odd |S| should be re-read by a checker). It gives (vb-lb)/2 unblocked triples that form a tree after the face is merged. Before
 merging, each component has exactly one point on the face. Components are simply connected, so all lifts to G of the triples form nu' copies of each component, each with exactly
 one point in S. So they form a forest of (v-l')/2 unblocked triples which joins everything to S. As g=1, E toggled gives one cycle on S. Switch the hexagons. QED
**Corollary 2.** Let g=g'=1 (e.g. K=1), eta=eta'=1, max(lb,mb) >= 20. The shorter side, say lb <= mb, satisfies lb <= mb = db/2. So there is a Hamilton cycle if vb = lb mod 2 for that side.
 So for eta=eta'=1 case (i) is only a question of parity.

**Theorem 1' .** If lb is even and at least 4, Theorem 1 holds for db >= 8 instead of db >= 40. *Proof.* The same, with FACE_ALL.md, Theorem A, in R. QED
 If lb is odd and at least 5, it holds for db >= 12. *Proof.* The same, with `forest_all` of [lean/FaceAny](lean/FaceAny/README.md) in R, which allows odd sets when the number of points is odd. QED

## 3. A criterion for sets of any size (PROVED)
**Theorem 3.** Let n >= 20, S any set of points, |S| = v mod 2, such that
 (H1) every point outside S has at most n-4 neighbours in S; (H2) F(W) >= 2.2n for every W in U with |W|,|U-W| >= k0; (H3) Z0>0.
 Then after S is merged there are (v-|S|)/2 unblocked triples that form a forest and join everything. There is no bound on |S|.
 *Proof.* The accounting of FACE_SMALL, section 4. What changes:
 - Free singles: bl <= zeta/2 <= (n-4)/2, H=n-bl-z = n-zeta+bl, so the extra payment per unit is bl/H <= zeta/(2n-zeta) <= rho:=(n-4)/(n+4) < 1.
 - Ordinary parts: Def(Y) <= rho q+(1-2s)q-n(k(1-s)-2) <= 0 for every k. For k>=5 (s=1/2): k <= n+1: n(k-4)-rho k(k-1) is concave in k, n-20rho>=0 at k=5 and
   n(4n-8)/(n+4)>0 at k=n+1; k >= n+1: n(k(1-rho)-4) = n(8k/(n+4)-4) > 0. For k=3,4: 2.25(n-2) >= 2n, 2.4(n-3) >= 2n. So there is no "big" part.
 - 4-blocks: deficit <= 6+bl(B)-2n <= 6+2(n-4)-2n < 0. None.
 - Blocks Q without Y0. b<k0: (a) there, which only uses bl <= n/2. b>=k0 and the complement (of B, or B with parts added) >= k0: (b) there needs a lower bound Theta for the crossing units;
   the needs hold with Theta=2.2n. Small complement 5<=c<k0+4: (c) there, local. c=0: then U=B, (4.1) reads 0 >= C' and C' >= Z0-units > 0. 1<=c<=4: at most one such block, deficit
   <= max(2n-c(n+1-c)/2, n+2, 4) < 2n, and nothing else has a deficit (kinds I, II have more than n-2 >= 5 singles, two blocks share at most one part).
 - Kinds I, II: they have more than n-2 points as before, so >= k0. If there are two or more, H2 gives F >= 2.2n for each, but kind I has F<n and kind II F<=3. So there is at most one, deficit <= n.
 - Y0 keeps >= 2n + sum tau_Q whatever |S| is. So all deficits together are < 2n, contradiction. QED  (`check_face_overlap.py`)

**Theorem 4 (merging to g equal points).** Assume H1, H2, n >= 20, g >= 2, |U|+g odd, and Z0 >= max(4n, g n, (2g/(g-1)) n^2/(n-zmax)), zmax = largest zeta outside S.
 Then the system of 1.7 has a forest of (|U|+g-1)/2 triples that joins everything.
 *Proof.* Otherwise 0 >= 3n + sum_parts [n(|Y|-2)+guests-hosted] + n sum c_Q  (same normalisation; weights are any weights on available triples; S_i has z*=Z0/g units).
 A part is *special* if it contains e>=1 of the S_i; let kappa be the number of its other points, sigma the number of special parts. A special part pays 1 for a hosted unit with an S_i (q1 units),
 1+rho for one without (q2); q1+2q2+tau <= n kappa, where tau counts three-part units at its other points.
 *sigma=1.* 3n + value >= 3n+n(kappa+g-2)-n kappa+tau >= 2n+tau: the proof of Theorem 3 applies unchanged.
 *sigma>=2.* (A) A special part has value >= n(e-2)+tau. (B) Suppose {S_i,x,x'} meets three parts, in the block Q0. Then so is every special part: if P(S_k) is not P(x) or P(x'), {S_k,x,x'} is
 a three-part triple whose block shares P(x),P(x') with Q0, so equals Q0. As two blocks share at most one part, Q0 is the only block with three-part triples containing an S_i,
 and any other block has at most one special part.
 *Q0 exists.* Charge the -n of the special parts with e=1 to Q0 (c_Q0 has n for each of its parts). Then Q0 lacks at most 2n (N even, no other larger part; other cases less).
 In any other block a special part acts as an ordinary part with >=3 points that gives share tau_Q and no burden; triples {S_i,x,.} at its singles x are counted in C'. The needs of Theorem 3 hold
 (crossing units are now counted by F only, which is why H2 is stated for F). A block with 1<=c<=4 would lack up to 2n; but no unit {S_i,x,x'} has x,x' both among its singles (it would be Q0), so all Z0 units
 have a point among <=4 points, each on <= n-4 of them: Z0 < 4n, contradiction. If c=0, that block is Q0. So the lack is <= 2n < 3n.
 *No Q0.* A unit at S_i is a guest, or in q1, or one of i1 units inside the part. So for e=1, with q1+2q2+2i1+tau <= n kappa: value >= n(kappa-1)+z*-2q1-i1-(1+rho)q2 >= tau/2 + [n kappa(1-rho)/2 - n + z* - q1(3-rho)/2], q1 <= min(z*, kappa n/g).
 The bracket is linear on 0<=kappa<=gz*/n with end values z*-n and z*(1-rho)(g-1)/2-n, and increasing after. With rho <= zmax/(2n-zmax), 1-rho >= (n-zmax)/n, both are >= 0 by assumption.
 For e>=2 the value is >= tau. So special parts act as larger ordinary parts with share tau/2, blocks lack nothing except one with c<=4, at most 2n < 3n. QED
 (Rows "larger part" with share 1/2: same program, k=5 row.)

**Theorem 5 (g=1 only; H2 replaced).** Let n >= 20, |S| = v mod 2, H1, H3, |S| < 5d/6, and (|S| <= 2d/3-6.6 or p <= phi/2-2.2n; p <= d^2/9-1.1d is enough). Then the forest exists.
 *Proof.* For blocks without Y0 crossing units may include triples at S, x_W. As in FACE_SMALL (b), x_W >= phi/2-p, and x_W >= phi/2-n|S|/3; so x_W >= 2.2n. Kinds: let r0,r1 be their numbers, r=r0+r1>=2.
 Lemma C with |S|<d: F(X) >= min(n-1, 2n-|S|) for each. A failure needs sum(n-F)+3r1 >= 2n, so r phi <= 2 sum F + 2n|S| <= 2((r0-2)n+3r1)+2n|S|; for |S|<5n/3 this gives r<=3, and then the
 deficits are <= 3 max(1,|S|-n,3) < 2n. With r<=1 they are <= n. QED (`check_face_overlap.py`)

## 4. (H2) for faces (PROVED)
**Lemma 6.** Let nb >= 20 and lb <= 8nb/9-4.4 (= 4db/9-4.4).
 (a) If nu'=1, H1, H2, H3 hold for S in G. (b) If nu'>1 and lb>=4, they hold if at least 2.2m' faces of R are disjoint from the given face; vb >= lb^2+2.2lb is enough.
 *Proof.* D is transitive on neighbours, so over each neighbour in R lie n/nb neighbours; so zeta <= lb n/nb <= n-4 and J <= (lb-1)n/nb < n: H1, H3.
 In R: for X in Ub with both sides >= k0(db), 2phi <= 4F+2nb lb gives F(X) >= (phi-nb lb)/2 >= 2.2nb. If |X|<k0(db), F(X) >= |X|(2nb+1-lb-|X|)/2, which is >= 2.2nb unless |X|<=3.
 Let W in U, |W|,|U-W| >= k0. Let P, I, O be the points of Ub whose fibre is split by W, inside W, outside W. A hexagon of R which meets P and not-P, or I and not-I, has a crossing lift, hence >= k of them,
 so F(W)/n >= F(P)/nb, F(I)/nb, F(O)/nb. (Units at a point: m hexagons in G, m'=m/k in R.) So if F(W)<2.2n each of P,I,O has <=3 points or all but <=3.
 - P has <=3 points. Then I or O has <=3; say W lies over <=6 points. Each w in W has >= (n/nb)(2nb-lb-5) neighbours in U-W, F(W) >= (2n/3)(2nb-lb-5)/2 > 2.2n.
 - All but <=3 points are in P (only if nu'>1). Every face of R disjoint from the given one has lb>=4 points, so a split one. The face of G above it (one coset of E, as N' is in E) goes k times around its l' points and
   each time crosses between W and U-W at least twice: >= 2k crossing a-edges. An a-edge is in one face and one hexagon; a crossing hexagon has <=2 crossing a-edges. So >= 2.2m'k hexagons cross, 2.2n units.
 Number of faces of R: vb m'/lb; those meeting the given one: <= lb(m'-1)+1. QED

**Theorem 7 (PROVED).** Let db >= 40, lb <= 4db/9-4.4, and if nu'>1 let 4 <= lb and at least 2.2m' faces of R be disjoint from E. Let g=1, or
 Z0/n >= max(4, g, (2g/(g-1)) n/(n-zmax)). Then X has a Hamilton cycle, for every parity of l', lb, vb.
 (Z0/n >= l'(1-J/n). With J<=n/2 and zmax<=n/2 it is enough that l' >= max(2g,16).) *Proof.* 1.6, 1.7, Lemma 6, Theorems 3, 4. Untouched hexagons join three different cycles, one after the other. QED
 This settles (ii) and (iii) in this range. For nu'=1 there is no condition on faces and l'=lb.
**Theorem 8 (PROVED).** Let g=1, vb=lb mod 2, db>=40, lb < 5db/6; in R let every point outside the face have <= db/2-4 neighbours on it, some triple meet the face in exactly one point, and p <= db^2/9-1.1db or lb <= 2db/3-6.6.
 Then X has a Hamilton cycle. *Proof.* Theorem 5 in R, lifted as in Theorem 1. QED
 (p <= lb J/2. In the tests J<=4.)

## 5. mu = 2|N|: what these groups are
Work in Q with N=N'=1, eta=2: r=(bc)^j c commutes with a, D n aDa={1,r}, db=mb. Put rho_i=y^i c (b=rho_1, c=rho_0, rho_i rho_k rho_i=rho_{2i-k}).
**5.1 (PROVED)** <a,b,r> is a quotient of the Coxeter group [3,s], (ab)^3=(ar)^2=(br)^s=1, a reflexible triangulation. If gcd(j-1,mb)=1 it is all of G: points are vertices, Gamma the 1-skeleton, c a reflection at the vertex D.
Here lb <= mb=db for the shorter side, so Theorems 1 and 8 leave lb/db between 5/6 and 1 (and above 1/2 if the local conditions fail).
**5.2 A true obstruction to one face.** If E fixes a neighbour w of D, all points of S are neighbours of w. If lb=db then S=N(w), every triple at w is blocked, so no forest of unblocked triples exists.
 For g=1 no hexagon at w can then be used in this method. For g>1 a hexagon {w,s,s'} that is disjoint from E may join two different cycles S_i, S_j; so the face can still work (it did in 15 lines, all with g>=3).
**5.3 (PROVED)** Common neighbours of D, aD that lie on a triple with both: baD and r baD.
 - c fixes baD iff j=2, that is r=bcb, that is (abac)^2=1. *Proof.* Then abcba in D, so bcb=a(abcba)a in D n aDa, bcb=r. Conversely a(bcb)a=bcb in D. And (abac)^2 = [aba,c], conjugate to [a,bcb].
 - c fixes r baD iff 3j=2 mod mb. *Proof.* ab(rcr)ba in D, so b rho_{2j} b=rho_{2-2j} in D n aDa, =rho_j. Conversely the same.
 In both classes <a,b,r>=G (c=brb, resp. (rb)^3=y^{-1}) and S is the link of w in the triangulation.
 In the first class, (abac)^2 lies in NN' in G, so it commutes with ab (1.1), and SHORT_RELATIONS.md, Theorem 2, gives a Hamilton cycle of X. **So this class is settled.**
 For the second class nothing is proved.
**5.4 (GUESSED)** In the second class, if the triangulation has no short extra closed paths, no even set Z of <= d/2 points has a Hamiltonian induced subgraph X[Z]; then no method with one small loop can work. Not proved.

## 6. Tests (rank of a random skew matrix; full rank certifies)
`face.cpp`: random a,b,c in S_7, S_8, PGL(2,q), q=11,13,17,19,23,29, combined with a dihedral group Dih_n (this gives the central extensions). Only bipartite groups, both orders even >= 6, both quotients even,
not covered before by the face or the exchanged face. S is split into its g cycles exactly. 8,490 lines (one per group and side), 2,882 different (|G|,m,l,k,g,d,disjoint faces); 336 not computed (too large). Groups repeat between runs.

| lb/db | S=N(w) | forest exists | fails |
|---|---|---|---|
| <1/2 or = | no | 2,235 | 0 |
| 1/2 to 5/6 | no | 2,613 | 0 |
| 5/6 to 1 | no | 1,212 | 0 |
| = 1 | no | 448 | 0 |
| = 1 | yes (zeta(w)=d) | 15 (all with g>=3, see 5.2) | 252 |
| > 1 | - | 894 | 485 |

- For lb<db the 6,060 computed lines include 1,502 with l' odd, 4,654 with l'>d/2, 2,035 with the wrong parity of vb-lb: no failure.
- 2,316 lines (later runs): mu in {|N|,2|N|} always, D n E as in 1.4 always, g = l'+1 mod 2 always, 2mb/db in {1,2} always (here mb=m/|N|).
- Both faces fail only when lb=mb=db, S=N(w) on both sides (checked in those runs, 37 pairs).
- Several faces together (random 3 or 5 cosets of E, up to 400 tries) in 39 pairs of the last runs where both faces fail: works in all 4 with [(abac)^2,ab] != 1 (d=10, 11, 13, 13), in none of the 35 where (abac)^2 commutes with ab.
  Those 35 are family 1 of SHORT_RELATIONS.md.
- The hypotheses n>=20 of the theorems were met by only a few of these groups (q=23, 29); the theorems rest on the proofs.
**GUESSED:** if lb<=db, the face works for every parity and every g, unless S=N(w). Here an untouched hexagon with two points of the face on different cycles may be used too, as in the tests. If only hexagons with at most one point on the face are allowed, the statement is false: [FACE_CYCLES.md](FACE_CYCLES.md), section 2.

Runs: `g++ -std=c++17 -O3 -march=native -o face check_face_overlap.cpp`, `./face pgl 11 80000 150 21 600 1000 6 1` (group type, q or degree, largest order, seconds, seed, largest n, largest matrix, smallest db, only open cases).
`python3 check_face_overlap.py 600` (all inequalities exact, d=40..600). For larger d: every bound for a block is concave in b (or c), so only the ends of its range matter. At the lower end b, c or k is a fixed small number, both sides are linear in n, and the side that must be larger has the larger slope and wins from n = 20 on. At the upper end b or c is about 2n/3, and a quadratic in n is compared with a linear function. The second session found no violation for d = 40..1500 with its own program.

## 7. Exactly what is left (after exchanging a and b if useful; both sides must be bad)
 1. eta=1, wrong parity (vb-lb odd) or g>1: when 4db/9-4.4 < lb <= db/2; or nu'>1 and (fewer than 2.2m' faces of R avoid the face, or lb<4); or g too large for Theorem 7 (roughly g > l').
 2. eta=2: g=1 and right parity: 5/6 <= lb/db <= 1, or 1/2 < lb/db < 5/6 with a point having > db/2-4 neighbours on the face, or p too large. Wrong parity or g>1: lb > 4db/9-4.4 and the exceptions in 1.
    Among these the class 3j=2, lb=db, where one face certainly fails.
 3. eta=3, 6 (no example seen): lb > db/2 on both sides.
 4. db < 40 (or db' < 40 when only the exchanged side is good), except for Theorem 1' and what other files cover.
