import OrderFiveSeven.LoopCut
import OrderFiveSeven.SixHam

/-! |ac| = |bc| = 7: **short loops**. A closed walk `a x₀ a x₁ ⋯ = 1` with at most 16 letters `xᵢ ∈ {b, c}`, no two `b` in a row,
whose points are different and have no other edges between them, gives a Hamilton cycle. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset Tits Tiling
open OrderFive (HC)
open Classical

/-- the word `a x₀ a x₁ ⋯` -/
def wL (xs : List ℕ) : List ℕ := xs.flatMap fun x => [0, x]
/-- the points of the loop -/
def lpt (xs : List ℕ) (i : ℕ) : List ℕ := wL (xs.take i)
/-- the letter number `i` is `c` -/
def isC (xs : List ℕ) (i : ℕ) : Bool := Nat.beq (xs.getD i 2) 2
/-- the places with two letters `c`: there a triple has two points on the loop, and one outside -/
def outI (xs : List ℕ) : List ℕ := (List.range xs.length).filter fun i => Nat.blt 0 i && (isC xs (i - 1) && isC xs i)
def lptA (xs : List ℕ) : List (List ℕ) := (List.range xs.length).map (lpt xs) ++ (outI xs).map fun i => lpt xs i ++ [1, 0]
def pairU (u v : List ℕ) : List (List ℕ) := (List.range 14).map fun y => u ++ (dw y ++ v.reverse)
def pairsU : List (List ℕ) → List (List ℕ)
  | [] => []
  | u :: A => A.flatMap (pairU u) ++ pairsU A
/-- the words that need a certificate: those with an even number of letters that are not in `X` -/
def okP (X : List (List ℕ)) (w : List ℕ) : Bool := evenL w && !X.contains w
/-- the edges of the loop, from `i` to `j > i` -/
def isE (xs : List ℕ) (i j y : ℕ) : Bool :=
  (Nat.beq j (i + 1) && Nat.beq y 0) || ((Nat.beq j (i + 2) && (Nat.beq y 1 && !isC xs i)) || (Nat.beq i 0 &&
    ((Nat.beq (j + 1) xs.length && Nat.beq y 13) || (Nat.beq (j + 2) xs.length && (Nat.beq y 12 && !isC xs j)))))
def edgeU (xs : List ℕ) (i : ℕ) : List (List ℕ) :=
  ((List.range xs.length).filter fun j => Nat.blt i j).flatMap fun j => ((List.range 14).filter fun y => !isE xs i j y).flatMap fun y =>
    (List.range 14).map fun z => lpt xs i ++ (dw y ++ 0 :: ((dw z).reverse ++ (lpt xs j).reverse))

/-- the conditions on the word -/
def shapeB (xs : List ℕ) : Bool :=
  ((xs.all fun x => Nat.beq x 1 || Nat.beq x 2) && ((List.range xs.length).all fun i => isC xs i || isC xs (i + 1))) &&
    ((!isC xs 0 && isC xs (xs.length - 1)) && ((Nat.blt 3 xs.length && Nat.blt xs.length 17) && (Nat.beq (xs.length % 2) 0 &&
      (Nat.blt (outI xs).length 9 && !Nat.beq (outI xs).length 1))))

/-- the word has the period `p` -/
def perB (xs : List ℕ) (p : ℕ) : Bool := (List.range (xs.length - p)).all fun i => isC xs (i + p) == isC xs i

/-- The certificates: the relations `R` contain the loop; the words of `X` are the exceptions. If the word has the period `p`,
the edges from the first `p` points are enough. -/
structure LoopC (R X : List (List ℕ)) (xs : List ℕ) (p : ℕ) : Prop where
  mem : wL xs ∈ R
  shape : shapeB xs = true
  pos : Nat.blt 1 p = true
  per : perB xs p = true
  pair : ∃ cs, runL 7 7 R (((pairsU (lptA xs)).filter (okP X)).map fun w => [w]) cs = true
  edge : ∀ i < p, ∃ cs, runL 7 7 R (((edgeU xs i).filter (okP X)).map fun w => [w]) cs = true

section
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "𝕋" => (Subgroup.closure {a, b} : Subgroup G)

/-- the letters in the group -/
def lx (b c : G) (xs : List ℕ) (i : ℕ) : G := if isC xs i then c else b

/-- what follows from the shape -/
structure Shape (xs : List ℕ) : Prop where
  letter : ∀ x ∈ xs, x = 1 ∨ x = 2
  nobb : ∀ i < xs.length, isC xs i = false → isC xs (i + 1) = true
  first : isC xs 0 = false
  last : isC xs (xs.length - 1) = true
  three : 3 < xs.length
  card : xs.length < 17
  even : xs.length % 2 = 0
  outs : (outI xs).length < 9
  out1 : (outI xs).length ≠ 1

lemma shape_spec {xs : List ℕ} (h : shapeB xs = true) : Shape xs := by
  simp only [shapeB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Bool.not_eq_true', List.mem_range] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8, h9⟩ := h
  exact ⟨h1, fun i hi h => (h2 i hi).resolve_left (by simp [h]), h3, h4, h5, h6, h7, h8, by rw [← Bool.not_eq_true, Nat.beq_eq] at h9; exact h9⟩

lemma ev_letter {xs : List ℕ} (S : Shape xs) {i : ℕ} (hi : i < xs.length) : ev a b c [0, xs[i]] = a * lx b c xs i := by
  have h := S.letter _ (List.getElem_mem hi)
  have e : isC xs i = Nat.beq xs[i] 2 := by rw [isC, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  rw [lx, e]
  rcases h with h | h <;> rw [h] <;> simp [ev_cons]

lemma walk_lpt {xs : List ℕ} (S : Shape xs) : ∀ i ≤ xs.length, HardCase.walk a (lx b c xs) i = ev a b c (lpt xs i) := by
  intro i hi
  induction i with
  | zero => simp [HardCase.walk, lpt, wL]
  | succ i ih =>
    have h : lpt xs (i + 1) = lpt xs i ++ [0, xs[i]] := by
      rw [lpt, lpt, List.take_add_one, List.getElem?_eq_getElem (by omega), wL, List.flatMap_append]; rfl
    rw [HardCase.walk, ih (by omega), h, ev_append, ev_letter S (by omega), mul_assoc]

lemma lpt_lt {xs : List ℕ} (S : Shape xs) (i : ℕ) : ∀ g ∈ lpt xs i, g < 3 := by
  intro g hg
  simp only [lpt, wL, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨x, hx, rfl | rfl⟩ := hg
  · norm_num
  · rcases S.letter _ (List.mem_of_mem_take hx) with h | h <;> omega

/-- a list of words that are not 1 -/
lemma not_words (O : OkS a b c 7 7) (X3 : Odd3 χ a b c) {R X : List (List ℕ)} (hR : ∀ v ∈ R, ev a b c v = 1) (hX : ∀ w ∈ X, ev a b c w ≠ 1)
    {L : List (List ℕ)} (hL : ∃ cs, runL 7 7 R ((L.filter (okP X)).map fun w => [w]) cs = true) {w : List ℕ} (hw : w ∈ L)
    (hlt : ∀ g ∈ w, g < 3) : ev a b c w ≠ 1 := by
  intro h
  refine runL_spec O.toOk hL hR (w := [w]) (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨hw, ?_⟩, rfl⟩) (by simpa using h)
  rw [okP, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  exact ⟨even_of_one X3 hlt h, fun h' => hX w h' h⟩

lemma lx_mem (xs : List ℕ) (i : ℕ) : lx b c xs i = b ∨ lx b c xs i = c := by unfold lx; split_ifs <;> simp

lemma lx_D (xs : List ℕ) (i : ℕ) : lx b c xs i ∈ 𝔻 := by
  rcases lx_mem (b := b) (c := c) xs i with h | h <;> rw [h] <;> exact Subgroup.subset_closure (by simp)

lemma mk_D (g : G) {d : G} (hd : d ∈ 𝔻) : ((g * d : G) : G ⧸ 𝔻) = g := QuotientGroup.mk_mul_of_mem _ hd

lemma ne_words (O : OkS a b c 7 7) {u v : List ℕ} (h : ∀ w ∈ pairU u v, (∀ g ∈ w, g < 3) → ev a b c w ≠ 1)
    (hu : ∀ g ∈ u, g < 3) (hv : ∀ g ∈ v, g < 3) : ((ev a b c u : G) : G ⧸ 𝔻) ≠ (ev a b c v : G) := by
  intro h1
  obtain ⟨y, hy, e⟩ := exists_dw O.I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h1)
  rw [O.hm] at hy
  refine h _ (List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩) (fun g hg => ?_) ?_
  · simp only [List.mem_append, List.mem_reverse] at hg
    rcases hg with hg | hg | hg
    exacts [hu g hg, dw_lt3 y hy g hg, hv g hg]
  · rw [ev_append, ev_append, OrderFive.ev_rev O.I, e]; group

lemma pairs_ne (O : OkS a b c 7 7) : ∀ {A : List (List ℕ)}, (∀ w ∈ pairsU A, (∀ g ∈ w, g < 3) → ev a b c w ≠ 1) → (∀ u ∈ A, ∀ g ∈ u, g < 3) →
    A.Pairwise fun u v => ((ev a b c u : G) : G ⧸ 𝔻) ≠ (ev a b c v : G)
  | [], _, _ => List.Pairwise.nil
  | u :: A, h, hA => List.pairwise_cons.2 ⟨fun v hv => ne_words O (fun w hw => h w (by
      rw [pairsU]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨v, hv, hw⟩))) (hA u (by simp)) (hA v (by simp [hv])),
      pairs_ne O (fun w hw => h w (by rw [pairsU]; exact List.mem_append_right _ hw)) fun v hv => hA v (by simp [hv])⟩

/-- two points of `Z` in a triple -/
lemma two_gen (I : TheoremD.Invs a b c) (H : Pts a b c 𝔻) {Z : Finset (G ⧸ 𝔻)} {Q : G → Prop}
    (hQ : ∀ h : G, (h : G ⧸ 𝔻) ∈ Z → ((h * a : G) : G ⧸ 𝔻) ∈ Z → Q h) (qa : ∀ h, Q h → Q (h * a)) (qb : ∀ h, Q h → Q (h * b))
    {g : G} [Fintype G] (hg : g ∈ twoZ (tri a b 𝔻) Z) : Q g := by
  have pb : ∀ g : G, ((g * b : G) : G ⧸ 𝔻) = g := fun g => mk_D g (Subgroup.subset_closure (by simp))
  have ba : ∀ g : G, ((g * a * b * a : G) : G ⧸ 𝔻) = (g * b * a : G) := fun g => by
    rw [show g * a * b * a = g * b * a * b by rw [mul_assoc g, mul_assoc g, mul_assoc g, mul_assoc g, H.braid], pb]
  have aa : ∀ g : G, g * a * a = g := fun g => by rw [mul_assoc, I.a2, mul_one]
  have bb : ∀ g : G, g * b * b = g := fun g => by rw [mul_assoc, I.b2, mul_one]
  rw [mem_twoZ'] at hg
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hg
  obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
  obtain ⟨hq, hqZ⟩ := mem_filter.1 hq
  have c1 : (g : G ⧸ 𝔻) ∈ Z → ((g * a : G) : G ⧸ 𝔻) ∈ Z → Q g := hQ g
  have c2 : (g : G ⧸ 𝔻) ∈ Z → ((g * b * a : G) : G ⧸ 𝔻) ∈ Z → Q g := fun h1 h2 => by
    have := qb _ (hQ (g * b) (by rwa [pb]) h2); rwa [bb] at this
  have c3 : ((g * a : G) : G ⧸ 𝔻) ∈ Z → ((g * b * a : G) : G ⧸ 𝔻) ∈ Z → Q g := fun h1 h2 => by
    have := qa _ (qb _ (hQ (g * a * b) (by rwa [pb]) (by rwa [ba]))); rwa [bb, aa] at this
  simp only [tri, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  exacts [(hpq rfl).elim, c1 hpZ hqZ, c2 hpZ hqZ, c1 hqZ hpZ, (hpq rfl).elim, c3 hpZ hqZ, c2 hqZ hpZ, c3 hqZ hpZ, (hpq rfl).elim]

/-- what the certificates say about the points `P 0, P 1, …` of the loop -/
structure LoopF (a b c : G) (xs : List ℕ) (P : ℕ → G) : Prop where
  closed : P xs.length = 1
  zero : P 0 = 1
  succ : ∀ i, P (i + 1) = P i * a * lx b c xs i
  dist : ∀ i < xs.length, ∀ j < xs.length, i ≠ j → ((P i : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) ≠ (P j : G)
  out : ∀ e ∈ outI xs, ∀ j < xs.length, ((P j : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) ≠ (P e * b * a : G)
  outs : ∀ e ∈ outI xs, ∀ f ∈ outI xs, e ≠ f → ((P e * b * a : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) ≠ (P f * b * a : G)
  edge : ∀ i j y, j < xs.length → i < j → y < 14 → ((P i * ev a b c (dw y) * a : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G)) = (P j : G) →
    isE xs i j y = true

lemma outI_lt {xs : List ℕ} {e : ℕ} (h : e ∈ outI xs) : e < xs.length ∧ 0 < e ∧ isC xs (e - 1) = true ∧ isC xs e = true := by
  simpa [outI, Nat.blt_eq] using h

lemma walk_shift {xs : List ℕ} {p : ℕ} (h : perB xs p = true) : ∀ i, i + p ≤ xs.length →
    HardCase.walk a (lx b c xs) (i + p) = HardCase.walk a (lx b c xs) p * HardCase.walk a (lx b c xs) i
  | 0, _ => by simp [HardCase.walk]
  | i + 1, hi => by
    have h1 := List.all_eq_true.1 h i (List.mem_range.2 (by omega))
    have h2 : lx b c xs (i + p) = lx b c xs i := by rw [lx, lx, beq_iff_eq.1 h1]
    rw [show i + 1 + p = i + p + 1 by omega, HardCase.walk, walk_shift h i (by omega), h2, HardCase.walk, mul_assoc, mul_assoc, mul_assoc]

lemma isE_shift {xs : List ℕ} {p : ℕ} (h : perB xs p = true) {i j y : ℕ} (hj : j + p < xs.length) (hp : 1 < p) (hij : i < j)
    (hE : isE xs i j y = true) : isE xs (i + p) (j + p) y = true := by
  have h1 := beq_iff_eq.1 (List.all_eq_true.1 h i (List.mem_range.2 (by omega)))
  simp only [isE, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hE ⊢
  rw [h1]
  rcases hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, ⟨h1, -⟩ | ⟨h1, -⟩⟩
  · exact Or.inl ⟨by omega, h2⟩
  · exact Or.inr (Or.inl ⟨by omega, h2⟩)
  · omega
  · omega

theorem loop_facts (O : OkS a b c 7 7) (X3 : Odd3 χ a b c) {R X : List (List ℕ)} {xs : List ℕ} {p : ℕ} (C : LoopC R X xs p)
    (hR : ∀ v ∈ R, ev a b c v = 1) (hX : ∀ w ∈ X, ev a b c w ≠ 1) : LoopF a b c xs (HardCase.walk a (lx b c xs)) := by
  have S := shape_spec C.shape
  have hP := fun i hi => walk_lpt (a := a) (b := b) (c := c) S i hi
  have l10 : ∀ i, ∀ g ∈ lpt xs i ++ [1, 0], g < 3 := fun i g hg => by
    rcases List.mem_append.1 hg with h | h
    · exact lpt_lt S i g h
    · simp at h; omega
  have hA : ∀ u ∈ lptA xs, ∀ g ∈ u, g < 3 := fun u hu => by
    rcases List.mem_append.1 hu with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact lpt_lt S i
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact l10 i
  have hp := pairs_ne O (fun w hw => not_words O X3 hR hX C.pair hw) hA
  rw [lptA, List.pairwise_append] at hp
  obtain ⟨p1, p2, p3⟩ := hp
  rw [List.pairwise_map] at p1 p2
  have hO : ∀ e ∈ outI xs, HardCase.walk a (lx b c xs) e * b * a = ev a b c (lpt xs e ++ [1, 0]) := fun e he => by
    rw [hP e (outI_lt he).1.le, ev_append]; simp [ev_cons, mul_assoc]
  refine ⟨?_, rfl, fun _ => rfl, fun i hi j hj hne => ?_, fun e he j hj => ?_, fun e he f hf hne => ?_, fun i j y hj hij hy h => ?_⟩
  · rw [hP _ le_rfl, lpt, List.take_length]; exact hR _ C.mem
  · rw [hP i hi.le, hP j hj.le]
    have : Std.Symm fun i j : ℕ => ((ev a b c (lpt xs i) : G) : G ⧸ 𝔻) ≠ (ev a b c (lpt xs j) : G) := ⟨fun _ _ h => h.symm⟩
    exact p1.forall (List.mem_range.2 hi) (List.mem_range.2 hj) hne
  · rw [hP j hj.le, hO e he]
    exact p3 _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) _ (List.mem_map.2 ⟨e, he, rfl⟩)
  · rw [hO e he, hO f hf]
    have : Std.Symm fun i j : ℕ => ((ev a b c (lpt xs i ++ [1, 0]) : G) : G ⧸ 𝔻) ≠ (ev a b c (lpt xs j ++ [1, 0]) : G) := ⟨fun _ _ h => h.symm⟩
    exact p2.forall he hf hne
  · have hp0 : 1 < p := by simpa [Nat.blt_eq] using C.pos
    induction i using Nat.strong_induction_on generalizing j with | _ i ih => ?_
    rcases Nat.lt_or_ge i p with hip | hip
    swap
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hip
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show p ≤ j by omega)
      refine isE_shift C.per hj hp0 (by omega) (ih i (by omega) j (by omega) (by omega) ?_)
      rw [walk_shift C.per i (by omega), walk_shift C.per j (by omega)] at h
      have h := congrArg (fun q : G ⧸ 𝔻 => (HardCase.walk a (lx b c xs) p)⁻¹ • q) h
      simpa [MulAction.Quotient.smul_mk, mul_assoc] using h
    by_contra hE
    rw [hP i (by omega), hP j hj.le] at h
    obtain ⟨z, hz, e⟩ := exists_dw O.I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h.symm)
    rw [O.hm] at hz
    have e1 : ev a b c (lpt xs i ++ (dw y ++ 0 :: ((dw z).reverse ++ (lpt xs j).reverse))) = 1 := by
      rw [ev_append, ev_append, ev_cons, ev_append, OrderFive.ev_rev O.I, OrderFive.ev_rev O.I, e]
      change ev a b c (lpt xs i) * (ev a b c (dw y) * (a * _)) = 1
      group
    refine not_words O X3 hR hX (C.edge i hip) ?_ (fun g hg => ?_) e1
    · refine List.mem_flatMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 hj, blt_true hij⟩, List.mem_flatMap.2 ⟨y, List.mem_filter.2
        ⟨List.mem_range.2 hy, by simpa using hE⟩, List.mem_map.2 ⟨z, List.mem_range.2 hz, rfl⟩⟩⟩
    · simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hg
      rcases hg with hg | hg | rfl | hg | hg
      exacts [lpt_lt S i g hg, dw_lt3 y hy g hg, by norm_num, dw_lt3 z hz g hg, lpt_lt S j g hg]
end

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ}

set_option quotPrecheck false in
local notation "𝔻" => (Subgroup.closure {b, c} : Subgroup G)
set_option quotPrecheck false in
local notation "𝕋" => (Subgroup.closure {a, b} : Subgroup G)

lemma card_T (O : OkS a b c 7 7) : Nat.card 𝕋 = 6 := by
  have I := O.I
  have := PathTheorem.card_dihedral (a := c) (b := a) (c := b) ⟨I.c2, I.a2, I.b2, I.c1, I.a1, I.b1, I.ac.symm, I.bc.symm, I.ab⟩
  rw [this, orderOf_eq_prime O.h3 fun h => I.ab (mul_eq_one_iff_eq_inv.1 h |>.trans (inv_eq_of_mul_eq_one_left I.b2))]

/-- the elements `g y`, `y ∈ ⟨a, b⟩` -/
noncomputable def cosT (a b g : G) : Finset G := univ.filter fun h => g⁻¹ * h ∈ (Subgroup.closure {a, b} : Subgroup G)

lemma card_cosT (O : OkS a b c 7 7) (g : G) : (cosT a b g).card = 6 := by
  rw [← card_T O, Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  exact card_bij (fun y _ => g * y) (fun y hy => mem_filter.2 ⟨mem_univ _, by rw [inv_mul_cancel_left]; exact (mem_filter.1 hy).2⟩)
    (fun _ _ _ _ h => mul_left_cancel h) fun h hh => ⟨g⁻¹ * h, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hh).2⟩, mul_inv_cancel_left _ _⟩

variable {xs : List ℕ} {P : ℕ → G} (O : OkS a b c 7 7) (S : Shape xs) (F : LoopF a b c xs P)

/-- the points -/
noncomputable def ptsZ (b c : G) (xs : List ℕ) (P : ℕ → G) : Finset (G ⧸ (Subgroup.closure {b, c} : Subgroup G)) :=
  (range xs.length).image fun i => ((P i : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G))

lemma mem_ptsZ {p : G ⧸ 𝔻} : p ∈ ptsZ b c xs P ↔ ∃ i < xs.length, ((P i : G) : G ⧸ 𝔻) = p := by
  simp only [ptsZ, mem_image, mem_range]

include O S F

/-- the next point -/
lemma F_next (i : ℕ) (hi : i < xs.length) : ((P i * a : G) : G ⧸ 𝔻) ∈ ptsZ b c xs P := by
  have h1 : ((P (i + 1) : G) : G ⧸ 𝔻) = (P i * a : G) := by rw [F.succ]; exact mk_D _ (lx_D xs i)
  rcases Nat.lt_or_ge (i + 1) xs.length with h | h
  · exact mem_ptsZ.2 ⟨i + 1, h, h1⟩
  · refine mem_ptsZ.2 ⟨0, by omega, ?_⟩
    rw [← h1, show i + 1 = xs.length by omega, F.closed, F.zero]

lemma two_P (H : Pts a b c 𝔻) {g : G} (hg : g ∈ twoZ (tri a b 𝔻) (ptsZ b c xs P)) : ∃ e < xs.length, (P e)⁻¹ * g ∈ 𝕋 := by
  have I := O.I
  have ma : a ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have mb : b ∈ 𝕋 := Subgroup.subset_closure (by simp)
  have qa : ∀ h : G, (∃ e < xs.length, (P e)⁻¹ * h ∈ 𝕋) → ∃ e < xs.length, (P e)⁻¹ * (h * a) ∈ 𝕋 := fun h ⟨e, he, h1⟩ =>
    ⟨e, he, by rw [← mul_assoc]; exact mul_mem h1 ma⟩
  have qb : ∀ h : G, (∃ e < xs.length, (P e)⁻¹ * h ∈ 𝕋) → ∃ e < xs.length, (P e)⁻¹ * (h * b) ∈ 𝕋 := fun h ⟨e, he, h1⟩ =>
    ⟨e, he, by rw [← mul_assoc]; exact mul_mem h1 mb⟩
  have key : ∀ (h : G) (i j : ℕ), j < xs.length → i < j → ((P i : G) : G ⧸ 𝔻) = h → ((P j : G) : G ⧸ 𝔻) = (h * a : G) →
      ∃ e < xs.length, (P e)⁻¹ * h ∈ 𝕋 := by
    intro h i j hj hij h1 h2
    obtain ⟨y, hy, e⟩ := exists_dw I (by rw [O.hm]; norm_num) (QuotientGroup.eq.1 h1)
    rw [O.hm] at hy
    have e' : P i * ev a b c (dw y) = h := by rw [e, mul_inv_cancel_left]
    have hE := F.edge i j y hj hij hy (by rw [e']; exact h2.symm)
    simp only [isE, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hE
    rcases hE with ⟨-, rfl⟩ | ⟨-, rfl, -⟩ | ⟨rfl, ⟨h3, rfl⟩ | ⟨h3, rfl, hb⟩⟩
    · exact ⟨i, by omega, by rw [← e']; simp [ev_dw]⟩
    · refine ⟨i, by omega, ?_⟩
      rw [← e', inv_mul_cancel_left]; simpa [ev_dw] using mb
    · have h4 : ev a b c (dw 13) = c := by
        have h3 : (b * c) ^ 7 = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _
        have h4 : ev a b c (dw 13) = (b * c) ^ 6 * b := by rw [ev_dw]; simp
        rw [h4]
        have h5 : (b * c) ^ 6 * b * c = 1 := by rw [mul_assoc, ← pow_succ, h3]
        exact (eq_inv_of_mul_eq_one_left h5).trans (inv_eq_of_mul_eq_one_left I.c2)
      have h5 : P j * a * c = 1 := by
        have := F.succ j
        rw [h3, F.closed, lx, show j = xs.length - 1 by omega, S.last, if_pos rfl] at this
        rw [show j = xs.length - 1 by omega]; exact this.symm
      refine ⟨j, hj, ?_⟩
      have h6 : h = P j * a := by
        rw [← e', F.zero, one_mul, h4]
        exact ((eq_inv_of_mul_eq_one_left h5).trans (inv_eq_of_mul_eq_one_left I.c2)).symm
      rw [h6, inv_mul_cancel_left]; exact ma
    · -- the last letter `b`
      have bb := inv_eq_of_mul_eq_one_left I.b2
      have cc := inv_eq_of_mul_eq_one_left I.c2
      have aa := inv_eq_of_mul_eq_one_left I.a2
      have h4 : ev a b c (dw 12) = c * b := by
        have h3 : (b * c) ^ 7 = 1 := by rw [← O.hm]; exact pow_orderOf_eq_one _
        have h4 : ev a b c (dw 12) = (b * c) ^ 6 := by rw [ev_dw]; simp
        rw [h4, eq_inv_of_mul_eq_one_left (show (b * c) ^ 6 * (b * c) = 1 by rw [← pow_succ, h3]), mul_inv_rev, bb, cc]
      have h5 : P j * a * b * a * c = 1 := by
        have h7 := F.succ j
        have h8 := F.succ (j + 1)
        rw [show j + 1 + 1 = xs.length by omega, F.closed, lx, show j + 1 = xs.length - 1 by omega, S.last, if_pos rfl,
          show xs.length - 1 = j + 1 by omega, h7, lx] at h8
        simp only [Bool.not_eq_true'] at hb
        rw [hb] at h8
        simpa using h8.symm
      refine ⟨j, hj, ?_⟩
      have h6 : (P j)⁻¹ = a * b * a * c := by
        refine inv_eq_of_mul_eq_one_right ?_
        rw [← h5]; simp only [mul_assoc]
      rw [← e', F.zero, one_mul, h4, h6, show a * b * a * c * (c * b) = a * b * a * (c * c) * b by simp only [mul_assoc], I.c2, mul_one]
      exact mul_mem (mul_mem (mul_mem ma mb) ma) mb
  refine two_gen I H (Q := fun h => ∃ e < xs.length, (P e)⁻¹ * h ∈ 𝕋) (fun h h1 h2 => ?_) qa qb hg
  have hne := H.ne1 h
  obtain ⟨i, hi, e1⟩ := mem_ptsZ.1 h1
  obtain ⟨j, hj, e2⟩ := mem_ptsZ.1 h2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key h i j hj hij e1 e2
  · exact (hne (e1.symm.trans e2)).elim
  · have := qa _ (key (h * a) j i hi hij e2 (by rw [e1, mul_assoc, I.a2, mul_one]))
    rwa [mul_assoc, I.a2, mul_one] at this

lemma out_ne {e : ℕ} (he : e ∈ outI xs) : ((P e * b * a : G) : G ⧸ 𝔻) ∉ ptsZ b c xs P := fun h => by
  obtain ⟨i, hi, h⟩ := mem_ptsZ.1 h; exact F.out e he i hi h

lemma triP (H : Pts a b c 𝔻) {e g : G} (h : e⁻¹ * g ∈ 𝕋) : tri a b 𝔻 g = tri a b 𝔻 e := by
  rw [← tri_T O H e h, mul_inv_cancel_left]

/-- the triples with a point outside -/
lemma out_P (H : Pts a b c 𝔻) {g : G} : g ∈ outT a b 𝔻 (ptsZ b c xs P) ↔ ∃ e ∈ outI xs, g ∈ cosT a b (P e) := by
  have I := O.I
  have hP : ∀ i < xs.length, ((P i : G) : G ⧸ 𝔻) ∈ ptsZ b c xs P := fun i hi => mem_ptsZ.2 ⟨i, hi, rfl⟩
  constructor
  · intro hg
    obtain ⟨h1, p, hp, hpZ⟩ := mem_outT.1 hg
    obtain ⟨e, he, h⟩ := two_P O S F H h1
    -- a triple of an edge with the letter `b` lies in `Z`
    have hb : ∀ i < xs.length, isC xs i = false → ∀ p ∈ tri a b 𝔻 (P i), p ∈ ptsZ b c xs P := by
      intro i hi hx p hp
      have hne : i + 1 < xs.length := by
        by_contra h
        have := S.last
        rw [show xs.length - 1 = i by omega, hx] at this; exact absurd this (by decide)
      simp only [tri, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hP i hi
      · exact F_next O S F i hi
      · have h1 := F_next O S F (i + 1) hne
        rw [F.succ i, lx, hx] at h1
        have h2 : P i * a * b * a = P i * b * a * b := by rw [mul_assoc (P i), mul_assoc (P i), H.braid]; group
        simp only [Bool.false_eq_true, if_false] at h1
        rwa [h2, mk_D _ (Subgroup.subset_closure (by simp))] at h1
    have h0 : tri a b 𝔻 g = tri a b 𝔻 (P e) := triP O S F H h
    rw [h0] at hp
    have h2 : isC xs e = true := by
      by_contra h; exact hpZ (hb e he (by simpa using h) p hp)
    have h3 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with rfl | h
      · rw [S.first] at h2; exact absurd h2 (by decide)
      · exact h
    have h4 : isC xs (e - 1) = true := by
      by_contra h4
      have h4 : isC xs (e - 1) = false := by simpa using h4
      refine hpZ (hb (e - 1) (by omega) h4 p ?_)
      have h5 : (P (e - 1))⁻¹ * P e ∈ 𝕋 := by
        have h5 := F.succ (e - 1)
        rw [show e - 1 + 1 = e by omega, lx, h4] at h5
        simp only [Bool.false_eq_true, if_false] at h5
        rw [h5, mul_assoc, inv_mul_cancel_left]
        exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
      rwa [← triP O S F H h5]
    refine ⟨e, ?_, mem_filter.2 ⟨mem_univ _, h⟩⟩
    simp only [outI, List.mem_filter, List.mem_range, Bool.and_eq_true, Nat.blt_eq]
    exact ⟨he, h3, h4, h2⟩
  · rintro ⟨e, he, hg⟩
    have h0 : tri a b 𝔻 g = tri a b 𝔻 (P e) := triP O S F H (mem_filter.1 hg).2
    obtain ⟨h1, -⟩ := outI_lt he
    rw [mem_outT, mem_twoZ', h0]
    refine ⟨?_, _, tm3 (P e), out_ne O S F he⟩
    rw [← card_pair (H.ne1 (P e))]
    refine card_le_card fun x hx => ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨tm1 _, hP e h1⟩
    · rw [mem_singleton.1 hx]; exact mem_filter.2 ⟨tm2 _, F_next O S F e h1⟩

lemma out_card (H : Pts a b c 𝔻) : (outT a b 𝔻 (ptsZ b c xs P)).card ≤ 48 := by
  have h1 : outT a b 𝔻 (ptsZ b c xs P) ⊆ (outI xs).toFinset.biUnion fun e => cosT a b (P e) := fun g hg => by
    obtain ⟨e, he, h⟩ := (out_P O S F H).1 hg
    exact mem_biUnion.2 ⟨e, List.mem_toFinset.2 he, h⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [sum_congr rfl fun e _ => card_cosT O (P e), sum_const, smul_eq_mul]
  have h2 := List.toFinset_card_le (outI xs)
  have := S.outs
  omega

lemma out_mem (H : Pts a b c 𝔻) {e : ℕ} (he : e ∈ outI xs) {g : G} (hg : g ∈ cosT a b (P e)) {x : G ⧸ 𝔻} (hx : x ∈ tri a b 𝔻 g)
    (hxZ : x ∉ ptsZ b c xs P) : x = (P e * b * a : G) := by
  have h1 := (mem_outT.1 ((out_P O S F H).2 ⟨e, he, hg⟩)).1
  refine out_unique H h1 hx ?_ hxZ (out_ne O S F he)
  rw [triP O S F H (mem_filter.1 hg).2]; exact tm3 _

/-- **The loop satisfies the conditions of the cut theorem.** -/
theorem loopZ (H : Pts a b c 𝔻) : LoopZ a b 𝔻 (ptsZ b c xs P) := by
  have hc : (ptsZ b c xs P).card = xs.length := by
    rw [ptsZ, card_image_of_injOn, card_range]
    intro i hi j hj h
    by_contra hne
    exact F.dist i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) hne h
  refine ⟨by rw [hc]; have := S.card; omega, ?_, out_card O S F H, fun x hx => ?_⟩
  · rw [hc, ← card_range xs.length]
    refine card_le_card_of_injOn P (fun i hi => ?_) fun i hi j hj h => ?_
    · have hi := mem_range.1 (mem_coe.1 hi)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, mem_ptsZ.2 ⟨i, hi, rfl⟩, F_next O S F i hi⟩)
    · by_contra hne
      exact F.dist i (mem_range.1 (mem_coe.1 hi)) j (mem_range.1 (mem_coe.1 hj)) hne (by rw [h])
  · rcases (outC a b 𝔻 (ptsZ b c xs P) {x}).eq_empty_or_nonempty with h | ⟨g, hg⟩
    · rw [h, card_empty]; omega
    obtain ⟨h1, p, hp, hpx⟩ := mem_outC.1 hg
    rw [mem_singleton] at hpx; subst hpx
    obtain ⟨e, he, h2⟩ := (out_P O S F H).1 h1
    have h3 := out_mem O S F H he h2 hp hx
    have h4 : outC a b 𝔻 (ptsZ b c xs P) {p} ⊆ cosT a b (P e) := fun k hk => by
      obtain ⟨h5, q, hq, hqx⟩ := mem_outC.1 hk
      rw [mem_singleton] at hqx; subst hqx
      obtain ⟨f, hf, h6⟩ := (out_P O S F H).1 h5
      have h7 := out_mem O S F H hf h6 hq hx
      by_cases hef : e = f
      · rw [hef]; exact h6
      · exact (F.outs e he f hf hef (h3.symm.trans h7)).elim
    have h5 := card_le_card h4
    rw [card_cosT O] at h5
    -- another place
    obtain ⟨f, hf, hef⟩ : ∃ f ∈ outI xs, f ≠ e := by
      by_contra h
      push Not at h
      have h6 : (outI xs).Nodup := List.nodup_range.filter _
      have h7 : (outI xs).toFinset ⊆ {e} := fun f hf => mem_singleton.2 (h f (List.mem_toFinset.1 hf))
      have h8 := card_le_card h7
      rw [List.toFinset_card_of_nodup h6, card_singleton] at h8
      have := List.length_pos_of_mem he
      exact S.out1 (by omega)
    have hd : Disjoint (cosT a b (P e)) (cosT a b (P f)) := by
      rw [disjoint_left]; intro k hk hk'
      have h6 : tri a b 𝔻 (P e) = tri a b 𝔻 (P f) := (triP O S F H (mem_filter.1 hk).2).symm.trans (triP O S F H (mem_filter.1 hk').2)
      have h7 := tm3 (a := a) (b := b) (c := c) (P f)
      rw [← h6] at h7
      have h8 := out_mem O S F H he (g := P e) (mem_filter.2 ⟨mem_univ _, by rw [inv_mul_cancel]; exact one_mem _⟩) h7 (out_ne O S F hf)
      exact F.outs f hf e he hef h8
    have h6 : cosT a b (P e) ∪ cosT a b (P f) ⊆ outT a b 𝔻 (ptsZ b c xs P) := fun k hk =>
      (out_P O S F H).2 ((mem_union.1 hk).elim (fun h => ⟨e, he, h⟩) fun h => ⟨f, hf, h⟩)
    have h7 := card_le_card h6
    rw [card_union_of_disjoint hd, card_cosT O, card_cosT O] at h7
    omega
end

/-- The walk `a x₀ a x₁ ⋯` is closed, its points are different, and a forest of triples joins them with all other points. -/
def LoopForest {G : Type u} [Group G] [Fintype G] (a b c : G) (D : Subgroup G) (xs : List ℕ) : Prop :=
  ShortWalk a b c D xs.length (lx b c xs) ∧ 4 ≤ xs.length ∧ ∃ T : Finset G, JoinsAll a b (walkPoints a D xs.length (lx b c xs) : Set (G ⧸ D)) T ∧
    2 * T.card + (walkPoints a D xs.length (lx b c xs)).card = Nat.card (G ⧸ D)

/-- **The forest around a short loop.** -/
theorem loop_forest {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (X3 : Odd3 χ a b c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {D : Subgroup G} (hD : D = Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ D)))
    (hno : NoExtra a b c extra77 extraP77) {R X : List (List ℕ)} {xs : List ℕ} {p : ℕ} (C : LoopC R X xs p) (hR : ∀ v ∈ R, ev a b c v = 1)
    (hX : ∀ w ∈ X, ev a b c w ≠ 1) : LoopForest a b c D xs := by
  subst hD
  have I := O.I
  have S := shape_spec C.shape
  have F := loop_facts O X3 C hR hX
  have hm := O.hm
  have h3 := O.h3
  let cs := (triM 7 7 (by norm_num) (by norm_num)).toCoxeterSystem
  obtain ⟨π, hπ⟩ := exists_map (l := 7) (m := 7) (by norm_num) (by norm_num) cs I.a2 I.b2 I.c2 h3
    (by rw [← hm]; exact pow_orderOf_eq_one _) (by rw [← O.hl]; exact pow_orderOf_eq_one _)
  have S' : Qu cs a b c π := ⟨hπ 0, hπ 1, hπ 2⟩
  have H : Pts a b c (Subgroup.closure {b, c}) := ⟨⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, a_not O⟩
  have hN : Nat.card (Subgroup.closure {b, c} : Subgroup G) = 14 := (card_dihedral I).trans (by rw [hm])
  have hd : (nbrs a (Subgroup.closure {b, c})).ncard = 14 := by
    have h1 : nbrs a (Subgroup.closure {b, c}) = (fun d : G => ((d * a : G) : G ⧸ (Subgroup.closure {b, c} : Subgroup G))) '' ((Subgroup.closure {b, c} : Subgroup G) : Set G) := by
      ext p; simp [nbrs, eq_comm]
    rw [h1, Set.InjOn.ncard_image]
    · exact hN
    · intro d hd d' hd' h
      have h1 := QuotientGroup.eq.1 h
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2] at h1
      exact inv_mul_eq_one.1 (O.free _ (mul_mem (inv_mem hd) hd') (by simpa only [mul_assoc] using h1))
  set P := HardCase.walk a (lx b c xs)
  have hZ := loopZ O S F H
  have W : ShortWalk a b c (Subgroup.closure {b, c}) xs.length (lx b c xs) := ⟨lx_mem xs, F.closed, fun i hi j hj h => by
    by_contra hne; exact F.dist i hi j hj hne h⟩
  have e : walkPoints a (Subgroup.closure {b, c}) xs.length (lx b c xs) = ptsZ b c xs P := by
    ext p; rw [mem_walkPoints, mem_ptsZ]; exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  have hc : (ptsZ b c xs P).card = xs.length := by rw [← e]; exact W.card_points
  have hsub : exZ (tri a b (Subgroup.closure {b, c})) (ptsZ b c xs P) ⊆ outT a b (Subgroup.closure {b, c}) (ptsZ b c xs P) := fun g hg => by
    refine mem_outT.2 ⟨exZ_sub hg, ?_⟩
    by_contra h
    push Not at h
    have h1 : ((tri a b (Subgroup.closure {b, c}) g).filter fun p => p ∈ ptsZ b c xs P).card = 2 := by convert (mem_filter.1 hg).2
    have h2 := H.tri_card g
    have h3 := (card_le_card (t := (tri a b (Subgroup.closure {b, c}) g).filter fun p => p ∈ ptsZ b c xs P) fun p hp => mem_filter.2 ⟨hp, h p hp⟩).trans h1.le
    omega
  obtain ⟨T, hT, hT'⟩ := forest_of_cuts H (by rw [hd]; norm_num) hv (Z := ptsZ b c xs P) (by rw [hc, Nat.even_iff]; exact S.even)
    (by rw [hc]; exact S.three.le) (by
      rw [hd, hN]
      have := (card_le_card hsub).trans (out_card O S F H)
      omega) fun B hB1 hB2 hB3 => loop_cut O S' (tab77_ok O hno) (Or.inl ⟨rfl, rfl, rfl⟩) X3 H hZ B hB1 hB2 hB3
  exact ⟨W, S.three, T, by rw [e]; exact hT, by rw [e]; exact hT'⟩

/-- a forest around a loop gives a Hamilton cycle -/
theorem LoopForest.hamilton {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} (I : TheoremD.Invs a b c) (h3 : (a * b) ^ 3 = 1)
    {xs : List ℕ} (h : LoopForest a b c (Subgroup.closure {b, c}) xs) : HC a b c := by
  have two : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun h h' => orderOf_eq_prime (by rwa [pow_two]) h'
  have hm : (Subgroup.closure {b, c} : Subgroup G).map (MonoidHom.id G) = Subgroup.closure {b, c} := Subgroup.map_id _
  rw [← hm] at h
  obtain ⟨W, h4, T, hT, hT'⟩ := h
  refine NormalLift.hamilton_of_loop_forest (two I.a2 I.a1) (two I.b2 I.b1) (two I.c2 I.c1) I.ab I.ac I.bc h3 (MonoidHom.id G)
    Function.surjective_id (fun n hn _ => hn) xs.length (lx b c xs) (fun i => lx_mem xs i) W ?_ h4 hT hT'
  have h := W.closed
  rw [h]; ext x; simp

/-- **Short loops.** -/
theorem loop_hamilton {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G} {χ : G →* ℤˣ} (O : OkS a b c 7 7) (L : Loop a b c χ)
    (hno : NoExtra a b c extra77 extraP77) {R X : List (List ℕ)} {xs : List ℕ} {p : ℕ} (C : LoopC R X xs p) (hR : ∀ v ∈ R, ev a b c v = 1)
    (hX : ∀ w ∈ X, ev a b c w ≠ 1) : HC a b c :=
  (loop_forest O ⟨L.xa, L.xb, L.xc⟩ L.gen rfl L.even hno C hR hX).hamilton O.I O.h3

end OrderFiveSeven

#print axioms OrderFiveSeven.loop_hamilton
