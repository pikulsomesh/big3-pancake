# Fewer than 4n/3 flips for every large stack: the proof in words, part 1
**What this is.** The proof in words of a theorem that is proved in Lean: there are delta > 0 and C such that every stack of n pancakes can be sorted with at most (4/3 - delta) n + C flips (`below_four_thirds`). [`BELOW.md`](BELOW.md) has the statement, a short overview and the list of Lean files.
This part has the layouts, the small lists and the count. Part 2, [`BELOW-PLAN.md`](BELOW-PLAN.md), has the plan theorem. Lean arranges some steps differently. For example, its letters are 0, .., n - 1, and it puts the largest pancake at the bottom first. Where the text and Lean differ, Lean counts.

**Who checked it.** Two Claude sessions that had not written it read this text. They found no step that breaks, and their corrections are in. The Lean proof was compiled again from clean copies, and Lean's separate kernel checker accepts it. A session that had no part in the proof read the definitions, the statement and the last step, but not the other Lean proofs line by line. The author of this repository has reviewed the text and the Lean proof; no independent expert or referee has.

**Words.** The pancakes are called *letters* and are numbered by size. A *kept single* is a letter that stays on the letter below it during the first half of the sort. A *block* is a set of consecutive letters that the first half puts together; a *pair* is a block of two. The *phase* is the class mod 3 of the kept singles. For a letter x and a class c, "x = c" means that x is in the class c, that is, x = c (mod 3).

## 1. Layouts
Letters 1..n. p(x) = letter directly ABOVE x in the start stack, p^-1(x) = letter directly below. A *layout* cuts 1..n into kept singles and blocks (2 to 5 consecutive letters). Conditions:
**(A)** Between two kept singles there is at least one block.
**(K)** If w is an inner letter of a block, p(w) is not a kept single.
**(X)** No block is *crossed*: a block [e .. g] is crossed if e-1 and g+1 are kept singles, p(g) = e-1 and p(e) = g+1. (Then the two kept links and the two cuts beside the block form a closed cycle in the second half of the sort, and this costs one flip more.)
The blocks are divided into *operations* of bounded size. **(C)** If w is an inner letter of a block, the block of p(w) is in the same operation.
**(T) Plan theorem** ([`BELOW-PLAN.md`](BELOW-PLAN.md); `plan_theorem` in Lean). Let a layout have (A), (K), (X), (C), and let each operation be possible in every state of the others. Then the stack is sorted with n + (number of blocks) + small flips.
*The rows of an operation may be chosen when the state is known.* This is needed: already S0 has no choice of rows that works in every state.
(A) holds in all layouts below: in both phases, in groups, double groups and D there is always a block between two kept singles. Only at the border of two intervals it can fail, and a bounded number of letters may be left out there (section 7). (C) holds in every shape of section 2.
- *Base layout of phase f:* letters = f (mod 3) are kept singles, the others form pairs (f+1, f+2). Cost 4n/3.
- *Crossed pairs.* If the pair (e, g) is crossed, we take the block [e-1, e, g, g+1] instead. The number of blocks is the same, and this block can be made in every state, in one row (list: never stuck). From now on "the pair (e, g)" means this block if the pair is crossed.
  The two singles that are lost stand directly above g and e. So a run of kept singles that ends at such a pair ends one letter earlier, still outside; nothing else changes below.
- *Group at m:* block [m-1, m, m+1], phase m+1 to the left, phase m-1 to the right of it. It saves 1/3 flip. Groups at m1 < m2 < m3 of classes f-1, f, f+1 bring phase f back and save one flip.
  m is **crossed** if p(m+1) = m-2 and p(m-1) = m+2. Then this block is crossed and not allowed as it is.
- *Releasing a kept single q:* q is joined to the pair beside it, or to the block beside it. The number of blocks stays the same, so this is free.
- *Double group:* groups at c < c' of the same class and, somewhere between them, two pairs side by side without a single: phase m-1, then (x, x+1)(x+2, x+3), then phase m+1. Same number of blocks and same change of phase as ONE group of this class. (Count: section 4, step 4.)

*Which blocks can be crossed.* A block with a released single at one end has a pair or a block beside this end, not a kept single. So only pairs, the block [y m z] without m+-2, and the block [a y m z b] of section 2 in base phase m have to be looked at. The two pairs in the middle of a double group stand side by side, so they are not crossed.
Two kept singles that face each other over more than one block do no harm: there is a cut between them (`mid_spec` in Lean).

**Picture.** Fix a group at m, class c = m mod 3. Letters near m that are left of m are kept iff = c+1, right of m iff = c+2. Letters = c are never kept. All other letters near m are in pairs, left (c+2, c), right (c, c+1).
Far letters (section 3) lie in intervals J with their own phase phi(J); x in J is kept iff x = phi(J) (mod 3). Near letters do not depend on phi.
y = m-1, z = m+1. "*new pair letter*" = letter that is not kept and not in a block of the shape. "Not kept" includes the singles that the shape releases.

## 2. Shapes and lists
For a kept letter q near m let q\* be its neighbour in the direction of m, q\*\* the next one (q\* = q+1, q\*\* = q+2 if q < m; q\* = q-1, q\*\* = q-2 if q > m). Then (q\*, q\*\*) is the pair beside q, and q\*\* = c. For a far kept q both directions are allowed.
Shapes at m, with the last value s. All blocks are disjoint.

| shape | blocks | relations |
|---|---|---|
| S0 | [y m z] | p(m) = s |
| S1 | [y m z] [q1 r1 f1] | p(m) = q1, p(r1) = s |
| S1t | [q1 y m z], q1 = m-2 | p(m) = q1, p(y) = s |
| S2 | [y m z] [q1 r1 f1] [q2 r2 f2] | p(m) = q1, p(r1) = q2, p(r2) = s |
| S2t | [q2 y m z] [q1 r1 f1], q2 = m-2 | p(m) = q1, p(r1) = q2, p(y) = s |
| S2s | [q1 y m z] [q2 r2 f2], q1 = m-2 | p(m) = q1, p(y) = q2, p(r2) = s |
| S2tt | [q1 y m z q2], q1 = m-2, q2 = m+2 | p(m) = q1, p(y) = q2, p(z) = s |
| S0x, for crossed m | [a y m z b], a = m-2, b = m+2 | p(m) = s, p(y) = b, p(z) = a |

(r = q\*, f = q\*\*; the shapes with m+2 in place of m-2 are mirror images, y and z change places.) The shapes S0 to S2tt are used only if m is not crossed. If s is a new pair letter, its pair [s v] belongs to the shape and is made together with it.
One more shape, for a **direct place** at a crossed m of class c. It stands in the layout of *base phase c* (near letters are kept iff = c), and it saves one flip by itself (two pairs and the single m become one block):

| shape | blocks | relations |
|---|---|---|
| D | [a y m z b] [q r f] [t v] | p(m) = q, p(y) = b, p(z) = a, p(q) = y, p(a) = r, p(r) = t; q = c, (r, f) the pair to the left or to the right of q |

(and its mirror image, where p(q) = z and p(b) = r in place of p(q) = y and p(a) = r.)

**Relations.** X > Y (X, Y letters of the shape): going down from X one comes to Y before any other letter of the shape and before any cut. X _ Y: going down from X one comes to a finished block outside the shape, through it, and up to Y from below. In every state the
strands outside the shape join the open ends of the shape only in these two ways, or an end stays open. (*Reason:* an inner letter w of a finished block is cut below w and below p(w), so it is a strand of its own. Seen from outside, a finished block only joins the lower sides of its first and its last letter. So a strand that goes down turns up there,
and it never turns down again.)
**Lists** (all ways to join the open ends, every orientation of the inner letters, every order of the rows; in Lean: `ShapeList.lean`, `ShapeLists.lean`, see [`SHAPES.md`](SHAPES.md)). A joining is *stuck* if no order of legal rows makes all blocks of the shape. The minimal stuck joinings are:
- s a new pair letter: **none**, in S0 to S2tt. The same if the pair of s is crossed (block [d v s e] with p(s) = d, p(v) = e). s = m: **none** in S1, S2, S2s. S1t with s = z: **none**.
- **(Y)** S1 with s = y, 9 patterns:
  Y1 m>y z>f1 r1>z | Y2 m>f1 z>q1 r1>z | Y3 f1>y m>f1 r1>z | Y4 z>f1 r1>z f1>q1 | Y5 m>f1 f1>z r1>q1 | Y6 z>y m>z r1_f1 | Y7 m_z f1>q1 r1>f1 | Y8 m>z r1>f1 | Y9 z>y m>f1 f1>z
  s = z: the same with y and z exchanged.
- **(F)** S2 with s = f1, 5 patterns: r2>q1 r1>f2 f2>f1 | f2>q1 r1>f2 r2>q2 | r1>q1 r2>f2 | y_m z>y r1>z f2>q2 r2>f2 | y>z r1>y m_z f2>q2 r2>f2. **Each contains r2>q1, r2>q2 or r2>f2, and each contains a relation r1>...**
- **(G)** S2t with s = f1, 10 patterns: m>q2 y>z z_r1 | m>q2 y>q1 r1>z | y>q2 m_z r1>q1 | y>q2 m>z r1>q1 | y_m z>f1 r1>q1 | y_z m>z r1>q1 | y_z m>f1 r1>q1 | y>z r1>q1 | m>z z>f1 r1>q1 | m>q2 y>z r1>f1.
  **Each contains m>q2 or r1>q1; those without r1>q1 contain y>z or y>q1; all but the first contain a relation r1>..., and the first contains m>q2.** Mirror image: y and z exchanged.
- **(S0x)** s a new pair letter, 8 patterns: y>a m_z v>s | y_m z>b v>s | y>s m>v z>b | v>a y>s z>b | y>a m>v z>s | y>a z>s v>b | m>v z>s v>b | v>a y>s m>v. **Each contains y>a, y>s, z>b or z>s.** (Pair of s crossed: 8 patterns, each contains y>a, z>b or y>d, z>d, where d = p(s).)
- **(D)** 2 patterns: m>f z>b f>v | m>v z>b v>f. **Each contains z>b.** (Also if the pair of t is crossed. Mirror image: y>a.)

**Known ends.** Going down from X: if there is at most ONE kept single between X and the next letter Y that is not kept (Y in the shape, or outside), the *lower end of X is known* and equal to Y. In the same way the *upper end of Y is known* and equal to X if going up from Y there is at most one
kept single before the next letter X that is not kept. (No letter at all: known, nothing.)
**X > Y is *excluded*** if the lower end of X is known and is not Y, or the upper end of Y is known and is not X. (X _ Y is never excluded here.)
**m is good at phi** if some shape at m has the property that each stuck pattern of its list contains an excluded relation. So it is good if the list is empty.

**Lemma S.** Let m be good at phi. In every state of everything else the shape can be made, if before it the outside pairs at its known ends are made, and if no letter of the shape, of the runs of kept singles at known ends, or of these pairs, belongs to another place.
*Proof.* Cuts are made only below letters of blocks: for an inner letter w also the link above w is used, and that is the cut below p(w), which is in a block by (K). So there is never a cut below a kept single, and the runs are whole. If the lower end of X is known and outside, the pair of this letter Y is made,
so there is a cut below Y, and going down from X one meets no letter of the shape before it. If the upper end of Y is known and outside, the pair of this letter X is made, there is a cut below X, and nothing comes down to Y. If the known end is in the shape, it is the letter that is met first. So excluded relations are false in
the state that is met. The open ends are joined in some way, this joining contains no stuck pattern, so there is an order of legal rows. Pairs can be made in every state. QED
The same holds for D in base phase c, with the kept singles of that phase.

## 3. Near, far, nearly all
A *step* goes from x to x+1, x-1, p(x) or p^-1(x). If a set of letters has share s, the share of letters with a letter of it within l steps is at most 4^(l+1) s. (\*) Let W = 100.
If p(x) = x+-1 for a share theta of letters, a fixed saving is known (`mixed_two`, in Lean). So let this share be as small as we like.
**Scales:** for a suitable G and H = F(G), F a growth function fixed in advance, all letters but a share eps1 have: every word of at most W steps that starts there moves by at most G (*near*) or by more than H (*far*).
(*Reason.* From one letter at most 4^(W+1) letters are reached by a word of at most W steps. Take G_0 = 1, G_(i+1) = F(G_i). Each letter has a word of medium length, more than G_i and at most G_(i+1), for at most 4^(W+1) of the i. So for one i below 4^(W+1)/eps1 + 1 at most a share eps1 of the letters has one.)
Zone: L letters, L >> G. *Block of zones*: k zones, k a large constant. (From section 5 on, "rigid block", "zones of one block" and "the block of m" mean blocks of zones, not blocks of letters.) Interval: H' letters, k L << H' < H. Every interval J has a phase phi(J), all independent. Two letters that are far from each other lie in different intervals, two letters of one interval that are joined by a word of at most W steps are near.
**"Nearly all"** letters have a property if the share of the others is below any absolute constant we need, by the choice of eps1, L/G and k at the beginning. By (\*), if nearly all letters have a property, then for nearly all letters x all letters within W steps of x have it.
We use this only a bounded number of times (the number does not depend on n, G, ...). Exceptional from the start: letters with p(x) = x+-1, letters with a word of medium length, letters within G W of a border of a zone, block or interval, the top and the bottom letter.
H(J, a) := set of all phi with phi(J) = a.
**A(c, Z)** := set of all phi at which class c has no good place in zone Z, where a good place is a letter m = c in Z that is good at phi, or a double group in Z that is good at phi (both its groups have a shape as in Lemma S). A(c, Z) does not depend on the phase of the interval of Z.

## 4. Near half
**Lemma 1.** Let Z be a zone in which nearly all letters are not exceptional, and without a direct place of class c (shape D). Then A(c, Z) is contained in some H(J, a). If moreover nearly all letters of Z have no far letter within W steps, A(c, Z) is empty.

*Proof.* Suppose not. Then A = A(c, Z) is not empty and we have:
**(1)** *For every m = c in Z (nearly all) and every single far letter w within W steps of m there is a phi in A at which w is not kept.* (In the first case, w in J, because A is not contained in H(J, w mod 3). In the second case there is no such w for nearly all m.)
At every phi in A every m is bad. The shapes below release only near letters, so they are the same shapes for all phi in A, and all relations excluded by near letters are excluded for all phi in A. What we need from phi is always only that ONE named far letter is not kept;
what other far letters do, in the same interval or elsewhere, plays no role, because no other far letter is used to exclude a relation. So: **it is enough to show that m is good as soon as one named far letter is not kept.**

*Names.* c_i = the letters = c in Z, c_(i+1) = c_i + 3. Domino D_i = {l_i, u_i}, l_i = c_i + 1, u_i = c_i + 2. C = all c_i, S = all l_i, u_i. In the picture of m = c_i: kept are l_j with j < i and u_j with j >= i, one letter of every domino. For q in S: q\* = other letter of its domino; for q kept in the picture of m: q\*\* = letter of C next to q\*.
For m = c_i: y = u_(i-1), z = l_i, a = m-2 = l_(i-1), b = m+2 = u_i. So m is crossed if p(l_i) = l_(i-1) and p(u_(i-1)) = u_i.

**Step 1 (values).** Let m in C be not crossed, q1 = p(m). If q1 is far, take phi in A where it is not kept: new pair letter, S0, good. If q1 is near and not kept: S0, good. So **q1 is near and kept**, hence in S.
q2 = p(q1\*). Far: take phi with q2 not kept, S1 or S1t with a new pair letter, good. Near and in C: m or a new pair letter (q1\*\* is next to q1\*), good (S1, S1t; in S1t p(y) = m is a link +-1). Near, in S, not kept and not y, z: new, good. So **q2 is near, in S, and it is kept or y or z.**
If q2 is kept, q3 = p(q2\*). Far: good in the same way (S2, S2t, S2s, S2tt). So **q3 is near.** If q1 = m+-2, then q2 is kept, because S1t with s = z (mirror: y) has an empty list.

**Step 2 (count).** *Units* of m: q1(m) and q2(m) if m is not crossed; a = l_(i-1) and b = u_i if m = c_i is crossed. All units are in S, and all units are different: the letter below q1(m) is m, in C. The letter below q2(m) is q1(m)\*, in S.
The letter below the unit l_(i-1) of a crossed c_i is l_i, and below the unit u_i it is u_(i-1); if one of them were q1(m')\*, then the other unit would be q1(m') and would stand above m', in C: impossible.
In Z there are two letters of S for each letter of C. So nearly all letters of S are a unit: S = Q1 + Q2 + X (disjoint), X = units of crossed letters. If m is crossed, p(m) is not in S (it stands above a letter of C, and it is not a q1(m')). So for crossed m **p(m) is in C or far.**

**Step 3.** If q2 = q2(m) is kept, then q3 = p(q2\*) is in C. Suppose q3 is in S, so it is a unit, with q2\* in S below it. If q3 is in Q2: q2\* = q1(m')\*, so q2 = q1(m') is in Q1, no. If q3 is in X: q3 = l_(k-1), q2\* = l_k, q2 = u_k, or q3 = u_k, q2\* = u_(k-1), q2 = l_(k-1), with c_k crossed, so q2 is in X, no.
q3 = m or new: good (empty lists; in S2t and S2tt q3 = m is a link +-1). So q3 = q1\*\* = f1. In S2s and S2tt there is no f1. So
**if q2 is kept then q1 is not m+-2, and q3 = f1.** With step 1: **q1 is never m+-2.**

**Step 4.** No domino has both letters in Q1. Suppose l_i = p(c_a), u_i = p(c_b); c_a, c_b are not crossed. The values are kept in the pictures of c_a, c_b: b <= i < a, and by step 3 b <= i-1, a >= i+2. Take groups at c_b and c_a and between them the two pairs (c_i, l_i)(u_i, c_(i+1)). Left of c_b phase c+1, between c_b and c_i phase c+2, between c_(i+1)
and c_a phase c+1, right of c_a phase c+2. Number of blocks between a single l_0 and a single u_N: (b-1) + 1 + (i-b) + 1 + (a-2-i) + 1 + (N-a) = N, the same as with one group. p(c_b) = u_i and p(c_a) = l_i are now new pair letters, both groups are S0, good at every phi. So A is empty, contradiction.

**Step 5.** *If q2(m) is kept in the picture of m, then both letters of its domino are in Q2.* Let r2 = q2\*, and suppose r2 is in Q1 or X.
The lower end of r2 is known: if r2 is in Q1, the letter below it is in C. If r2 = l_k is in X, the letter below it is l_(k+1); r2 is not kept, so k >= i (m = c_i), and l_(k+1) is not kept either. If r2 = u_k is in X: the letter below is u_(k-1), not kept, in the same way.
This lower end is not q1 or q2 (kept) and not f2 (link +-1), and it is not z (in C, or u_(k-1), or l_(k+1) with k >= i).
- q2 not m+-2: S2 with s = f1, list (F): r2>q1, r2>q2, r2>f2 are excluded, good.
- q2 = m-2: S2t with s = f1, list (G), r2 = y: y>z and y>q1 are excluded. The other patterns contain r1>q1. p(q1) is in C or far or in X: it is not in Q2, because q1\* is not in Q1 (step 4). In C: the upper end of q1 is known and not r1. Far: take phi with p(q1) not kept, the same.
  In X: q1 stands below a unit of a crossed letter, then q1\* = r1 is itself a unit of this crossed letter (q1 = l_k, p(q1) = l_(k-1), r1 = u_k, or q1 = u_(k-1), p(q1) = u_k, r1 = l_(k-1)), it is in X and not kept, so its lower end is known as above and is not q1. Excluded, good. Mirror image: q2 = m+2.

**Step 6 (crossed letters).** *Nearly no letter of C is crossed.* Let c_i be crossed and no letter within W steps of it exceptional, in any of the senses used so far. We find a direct place at c_i, a contradiction.
(a) *z = l_i and y = u_(i-1) are in Q1 or X.* Suppose l_i = q2(m'). Its domino partner u_i is in X, so by step 5 l_i is not kept in the picture of m', so it is y(m') or z(m'), so m' = c_i. But c_i is crossed. In the same way for u_(i-1), its partner is l_(i-1).
So in the picture of c_i the lower ends of y and z are known: a letter of C, or u_(i-2), or l_(i+1), which are not kept there.
(b) s := p(c_i) is in C or far (step 2). Take S0x, for far s at a phi in A where s is not kept. By (a) y>a and z>b are excluded, and y>s, z>s too, unless s stands directly below y or z. So c_i is good, a contradiction, unless this is the case (if the pair of s is crossed, there is no exception at all).
Then s is near, **s = c_h, p(c_i) = c_h, and p(c_h) is y or z.** c_h is not crossed, because p(c_h) is in S. By mirror symmetry let p(c_h) = y = u_(i-1). It is kept in the picture of c_h and not c_h + 2, so h <= i-2.
(c) Look at the group at c_h: q1 = u_(i-1), r1 = l_(i-1) = a, f1 = c_(i-1), q2 = p(a). The letter below r1 is l_i, not kept in the picture of c_h and not in any shape at c_h (q2\* = l_i would mean q2 = u_i, in X). So the lower end of r1 is known, and **all relations r1>... are excluded.**
  - q2 kept and not c_h +-2: S2, list (F), all patterns are excluded: good, contradiction.
  - q2 = c_h - 2 = l_(h-1): S2t, list (G), only the first pattern is left, and it contains m>q2. By step 5 both letters of D_(h-1) are in Q2. u_(h-1) = q2(m') for some m', and m' is not c_h, so u_(h-1) is kept in the picture of m' (it is y of c_h only), and by step 3 p(l_(h-1)) is in C. So the upper end of q2 is known.
    It is not c_h, because the letter below c_h is c_i. So m>q2 is excluded: good, contradiction. Mirror image: q2 = c_h + 2, with D_h.
  - So r := q2 = p(a) is u_(h-1) or l_h (y or z of c_h). In the first case S1 with s = y, list (Y): only Y6 and Y9 are left, both contain z>y (y, z of c_h). If this were excluded, c_h would be good. So the upper end of y = r is not known, or it is z: **t := p(r) is in S and near.** In the second case the same with y and z exchanged.
(d) Now the layout of base phase c, with the blocks [a y m z b], m = c_i, and [q r f], q = c_h, r as in (c), f = r\*: [l_(h-1) u_(h-1) c_h] or [c_h l_h u_h]. These are the blocks of shape D: p(m) = q, p(q) = y, p(y) = b, p(z) = a, p(a) = r, p(r) = t. The blocks are disjoint (h <= i-2).
  t is a letter of S, so it is not kept in this layout. It is in a new pair: the letters below a, b, y are z, y, c_h, the letter below z is in C or l_(i+1), none of them is r; and t is not in D(r).
  The upper end of b is known: p(b) = p(u_i) is in S, not kept, and it is not z. (If z = l_i is in Q1, then u_i = q1\* and p(u_i) is in Q2. If l_i is in X, then c_(i+1) is crossed and p(u_i) = u_(i+1).) So z>b is excluded, and by list (D) the shape can always be made.
  (X) holds: a and b have the kept singles c_(i-1), c_(i+1) beside them, but p(a) = r is in S. The block [q r f] has a pair beside q. So this is a direct place of class c. QED for step 6.

*From now on crossed letters are exceptional,* so X is empty for nearly all letters.
**Step 7.** There are as many dominoes as letters of C, and each has at most one letter in Q1. So **nearly every domino has exactly one letter in Q1 and one in Q2.** By step 5 q2(m) is never kept. So **for nearly all m: q2(m) = y or z.**
p maps C to Q1, and letters of Q1 to C or to far letters (if p(q) is in S for q = q1(m), it is in Q2, so q is a q1(m')\*, in Q2, no).

**Step 8 (end).** By mirror symmetry let q2(m) = y, m = c_i. S1 with s = y, list (Y). z = l_i is in Q1 (if z = q2(m'), then m' = c_i, but q2(c_i) = y). So the lower end of z is its owner, in C, and z>y, z>q1 are excluded: Y2, Y6, Y9 are out. Left: Y1, Y3, Y4, Y5, Y7, Y8. Each contains r1>z, r1>q1 or r1>f1.
r1 = q1\* is in Q2, so r1 = q2(m') for some m', and it is y or z of m'. So m' is the letter of C next to r1, m' = q1\*\* = f1. Let e := p(f1) = q1(f1), in Q1. So q2(f1) = p(e\*) = r1: *the letter below r1 is e\*, in Q2.* Exactly one letter of the domino {e, e\*} is kept in the picture of m.
- e\* is not kept: it is the lower end of r1. z and q1 are in Q1, f1 is in C. So r1>z, r1>q1, r1>f1 are excluded. Good.
- e\* is kept, e is not: e is the upper end of f1, it is not m and not r1, so m>f1, r1>f1 are excluded: Y3, Y5, Y7, Y8 are out. Y1 and Y4 contain r1>z. p(z) is in C or far. In C: it is the upper end of z, and not r1. Far: take phi with p(z) not kept, the same. Good.
So m is good at some phi in A. Contradiction. QED

## 5. Rigid blocks
Let Z1 < Z2 < Z3 be zones of one block, not neighbours. If some phi is in none of A(f-1, Z1), A(f, Z2), A(f+1, Z3), there are three good places that together save one flip, for the phase f of this interval. This happens with chance at least some q > 0 (q depends on k, L, W only), since only boundedly many phases matter.
If a zone of the block contains a direct place of class c, this place alone saves one flip if the phase of the interval is c, with chance 1/3.
A block is *rigid* if no zone of it contains a direct place (of any class), and for every f and all such Z1, Z2, Z3 the three sets cover all phi. By Lemma 1 (nearly all blocks are clean, so that it applies to all their zones) each lies in some H(J_i, a_i). Three such sets cover everything only if J1 = J2 = J3 and a1, a2, a3 are different, and then each A equals its H.
Put a class c in the middle role with zones 1 and k outside: A(c, Z) is the same set for all zones Z from 3 to k-2. Three inner zones, not neighbours, in the three roles: the J is the same for the three classes. So in a rigid block there are one interval J and a permutation PHI of the classes with
**A(c, Z) = H(J, PHI(c)) for every class c and every inner zone Z (3 to k-2).**
**If a fixed share of blocks is not rigid, section 7 gives the claim. Suppose the contrary: nearly all letters lie in inner zones of rigid blocks.** We derive a contradiction.

## 6. Far half
From now on m, x, ... are any letters (every class). For nearly all m, with c = m mod 3, block with J and PHI: **m is bad at every phi with phi(J) = PHI(c)** - all other phases are free. "Good" below always means: good at some such phi, which is a contradiction. All statements are for nearly all letters.

**Step 1.** *p(m) is near: then it is left of m and = c+1, or right of m and = c+2. p(m) is far: then it is in J and = PHI(c).* Otherwise, for some phi with phi(J) = PHI(c), p(m) is a new pair letter, and S0 is good if m is not crossed. (This covers a third interval: there phi is free.)
*Nearly no letter is crossed:* let m be crossed, z = m+1. If z were crossed too, p(z+1) = z-2 = m-1, but p(m-1) = m+2 = z+1: impossible. So the statement holds for z. But p(z) = m-2 is near, left of z, and has the class of z: contradiction. So the statement holds for nearly all m.
So a near arrow x -> p(x) to the left raises the class by 1, to the right lowers it by 1. A far arrow from our block goes to J, class x to class PHI(x).
**(2)** *In the picture of m, phi(J) = PHI(c): if x = c+1 and x <= m+1, or x = c+2 and x >= m-1, x near m, then p(x) is not kept.* (x = c+1: to the left the value is = c+2 and left of m; to the right = c; far = PHI(c+1), not PHI(c). Mirror image.)

**Step 2.** *p(m) is never m+-2.* q1 = m-2: p(y) is not kept by (2), y = c+2. So it is z or new (not m, q1, links +-1). S1t, good.

**Step 3.** Let m -> q be a near arrow to the left, q = m-5 or less, r = q+1 = c+2. p(r), by step 1 for r: left, = c: new, S1, good. Far, = PHI(c+2): not kept, new, good. Right, = c+1: right of m+1: new, good. So p(q+1) = m+1, or p(q+1) is kept, q+1 < p(q+1) < m, and then by step 2 q+6 <= p(q+1) <= m-2. Call the arrow
*interior* in this second case. Arrows to the right: mirror image, p(q-1) = m-1 or interior, m+2 <= p(q-1) <= q-6.

**Step 4.** *Interior arrows are rare: nearly no letter starts one.* Let m -> q be interior, to the left, q' = p(q+1), r' = q'+1 = c+2, f' = q'+2 = c, x = p(r').
Child 1: the arrow q+1 -> q' goes to the right. Step 3 for it: p(q'-1) = q, or it is interior. But p(m) = q and q'-1 < m. So it is interior.
Second child:
- q' = m-2: S2t, r' = y. By (2) x is not kept; x is not z (step 2 for y). So x is new: good, or x = f1 = q+2, list (G): m>q2: p(q2) is not kept by (2) and not m by step 2, so the upper end of q2 is known, excluded. r1>q1: p(q1) is not kept by (2) and not r1 (link +-1), excluded. Good. So **q' <= m-5.**
- x far: = PHI(c+2), new, good. x left of r', = c: new, good, or x = q+2 = f1. x right of r', = c+1: x > m+1 is new, good. x = m+1: then step 3 for the arrow r' -> m+1 says p(m) = q' or p(m) >= r'+2, but p(m) = q. Impossible. x < m: the arrow r' -> x goes to the right; step 3: p(x-1) = q' or interior; p(q+1) = q' and x-1 is not q+1.
  So it is interior: **child 2**, starts at q'+1.
- x = f1 = q+2: S2 with list (F). p(q1), p(q2) are not kept by (2). p(q1) = r2 is not possible by step 1 (q1 = c+1, arrow to the right gives class c, r2 = c+2), p(q2) = r2 is a link +-1. So r2>q1, r2>q2 are excluded. Left: patterns with r2>f2. Let w be the letter below r2 = r'.
  If w is not kept for some phi with phi(J) = PHI(c): known end, not f2 (link +-1): excluded, good. So w is kept for all of them.
  w near: w -> r' raises the class by one if it goes to the left: w = c+1, or to the right: w = c, not kept. So w > r', w = c+1, kept, so w <= m-2. Step 3 for w: p(f') = p(r'+1) is w+1 or (interior) = c+2 and < w. In both cases it is = c+2, left of m, not kept, not r'. So the upper end of f2 is known, r2>f2 excluded, good.
  w far: then w is in J and = PHI(c). w is the start of a far arrow w -> r', so the block of w has our interval as its J, and w is bad at every phi with phi(our interval) = r' = c+2. Look at the group at w: p(w) = r', release r' to the right: r1(w) = r'+1 = f', f1(w) = r'+2. e := p(f'), f' = c. Step 1 for f': e left, = c+1: not kept in this picture
  (kept there: = c+2), new for w, S1, good. e far: in J, = PHI(c) = class of w, joined to w by a short word, so near w: never kept in the picture of w, so e = w or new, S1, good. So e is right of f', and step 3 for the arrow f' -> e: p(e-1) = f'-1 = r', or interior. But p(w) = r' and w is far from e-1. So f' -> e is interior: **child 3**, starts at q'+2.
So every interior arrow to the left has two different interior children, both to the right: one starts at q+1, one at q'+1 or q'+2. For arrows to the right: mirror image, children go to the left.
*Every arrow is a child of at most one arrow.* Let the child go to the right and start at s (then the parent goes to the left). Let t be the letter below s-1, so t -> s-1 is an arrow. Child 1: s-1 = q, t = m: t -> s-1 goes to the left. Child 2: s-1 = q', t = q+1: to the right. Child 3: s-1 = r', t = w: far. So t tells which child it is, and then
m is determined: m = t; or q = t-1, m = p^-1(q); or q' = s-2, q+1 = p^-1(q'), m = p^-1(q).
*Count.* Let N be the number of interior arrows, B the number of letters with an exceptional letter within W steps. At least N - B interior arrows have two children among the N. So 2 (N - B) <= N, N <= 2B. From now on letters near (within W steps of) the start of an interior arrow count as exceptional. So:
**(3)** *m -> q to the left: p(q+1) = m+1. m -> q to the right: p(q-1) = m-1.*

**Step 5 (far arrows).** Let m -> q1 be a far arrow, a := PHI(c), q1 = a, q1 in J. Let d = +1 or -1, r = q1 + d, t = p(r).
- t near r. On the side -d of r: the class of t is a + d + d = a + 2d, not kept in the picture of m; t is not q1 + 2d (other side): new, S1, good. On the side d of r: (3) for r: p(t-d) = r-d = q1. But p(m) = q1 and m is far from t-d. Impossible.
- So t is far from r, not in J. If its interval is not the interval I of m, its phase is free: new for some phi, good. So t is in I, near m (short word). If t = m, or if t is not kept and not y, z: S1, good. So **t is y or z or kept**, in particular not = c.
This holds for d = 1 and d = -1. q1 + 1 and q1 - 1 lie in the same rigid block as q1, with far interval I and permutation PHI'. So PHI'(a+1), PHI'(a-1) are not c. Hence PHI'(a) = c. **(4)** *For every far arrow m -> q1: p(q1+1), p(q1-1) are far from q1 and near m, and PHI'(PHI(c)) = c.*
The arrow r -> t is also a far arrow. (4) for it: p(t+1), p(t-1) are in J, near r, and PHI(PHI'(r)) = class of r. So PHI and PHI' are inverse to each other on all classes.

**Step 6 (no far arrows).** Take d = 1: r1 = q1+1, f1 = q1+2, t = p(r1). By mirror symmetry near m (it does not change J) t = y, or t is kept and left of m. Picture: phi(J) = a.
**(5)** p(q1) is not kept, and it is none of z, r1, r2, f1. If it is near q1, its class is a+1 or a+2 (step 1), not kept, and it is not q1+-1 (link), q1+-2 (step 2). If it is far, it is in I and = PHI'(a) = c, so not kept and not z, r2 (classes c+1, c+2).
- **t = y.** c+2 = PHI'(a+1), so PHI(c+2) = a+1, PHI(c+1) = a+2. List (Y). By (2) p(y) and p(z) are not kept, so the upper ends of y and z are known. p(y) is not m (link), not z (step 2). p(z) is not m (link), not y (step 2), not r1 (if it is far, its class is PHI(c+1) = a+2, r1 = a+1). By (5) z>q1, f1>q1, r1>q1 are excluded.
  Y1: m>y. Y2: z>q1. Y3: r1>z. Y4: f1>q1. Y5: r1>q1. Y6: z>y. Y7: f1>q1. Y8: m>z. Y9: z>y. All excluded, m is good.
- **t = q2 kept, left of m**, q2 = c+1 = PHI'(a+1). So PHI(c+1) = a+1, PHI(c+2) = a+2. r2 = q2+1 = c+2. By (4) for r1 -> q2, p(r2) is in J near r1, = PHI(c+2) = a+2: not kept. So it is new: good (S2, S2t), or f1.
  q2 = m-2, list (G): m>q2: p(q2) is not kept (2), not m (step 2): excluded. r1>q1: excluded by (5). Good.
  q2 <= m-5, list (F): r2>q1 is excluded by (5), r2>q2 by (2) and since it is a link +-1. r2>f2: let w be the letter below r2. If w is not kept for some allowed phi: known end, not f2, excluded. w near and kept: as in step 4 w > r2, w = c+1, w <= m-2, and by (3) p(f2) = p(r2+1) = w+1 = c+2, left of m, not kept, not r2: excluded.
  w far and kept for all allowed phi: w is in J, near r1, in the same rigid block, and PHI'(w) = class of r2 = c+2, so w = PHI(c+2) = a+2, not kept. Contradiction. So m is good.
**So nearly no letter starts a far arrow.** Then nearly all letters have no far letter within W steps, and the second part of Lemma 1 gives A(c, Z) empty for nearly all zones. But in rigid blocks A(c, Z) = H(J, PHI(c)) is not empty. Contradiction. So a fixed share of blocks is not rigid. QED

## 7. Many places
Every letter of a shape, of its runs and of its outside pairs is reached from its centre by a word of at most W/2 = 50 steps (a shape needs fewer than 15). A *place* is a direct place, or three good places m1 < m2 < m3 (each a group or a double group) in zones of one block that are not neighbours.
The groups of one place do not disturb each other: two of them are more than G and less than H apart. A common letter would give a word of at most W steps from one centre to the other, impossible. In the same way no letter of one group is near another centre, so each group sees its own picture. By Lemma S they can be made one after another, in every state of everything else.
Two places are *close* if they have a letter in common, or if a letter of one (shape, runs, pairs) lies in the window of the other, where the window of a place is [m1 - G, m3 + G] (or [m - G, m + G]). A window has at most k L + 2G letters, so each place is close to a bounded number of others, and this number does not depend on H'.
So a fixed share q' of n of places can be used at once, no two of them close. All of them together have (A), (K), (X) and (C). Each saves one flip. Borders of intervals cost at most c n / H'. Choose F so that H' > 2c/q'. At least q' n/2 flips are saved, and (T) gives the claim. All constants are absolute, and W = 100.
