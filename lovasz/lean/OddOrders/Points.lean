import OddOrders.Curve
import OddOrders.Count
import Explode.Main

/-! The hexagons that can be used after a cycle of points is exploded, and their vertices
(`ODD_ORDERS.md`). -/

namespace OddOrders

open HardCase PathTheorem CoreLoop Finset
open HardCase.Pts (cod cr)
open TheoremD hiding Good Good.const Good.connected
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-! ### Consequences of (G) -/

section
variable (H : Pts a b c D)
include H

/-- No closed chain of three hexagons. -/
lemma no3 (hG : NoShort a b D) {x y z : G} (h1 : Adj a D x y) (h2 : Adj a D y z)
    (h3 : Adj a D z x) (n1 : hx a b x ≠ hx a b y) (n2 : hx a b y ≠ hx a b z)
    (n3 : hx a b z ≠ hx a b x) : False := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have key : ∀ x y, a * ((x * a)⁻¹ * y) = x⁻¹ * y := fun x y => by
    rw [mul_inv_rev, ia, ← mul_assoc, ← mul_assoc, H.a2, one_mul]
  have L : ∀ x y, Adj a D x y → hx a b x ≠ hx a b y →
      (x * a)⁻¹ * y ∈ D ∧ (x * a)⁻¹ * y ≠ 1 ∧ (x * a)⁻¹ * y ≠ b :=
    fun x y h h' => ⟨letter_mem H h, letter_ne H h'⟩
  refine hG [(x * a)⁻¹ * y, (y * a)⁻¹ * z, (z * a)⁻¹ * x] (by simp) (by simp) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨L _ _ h1 n1, L _ _ h2 n2, L _ _ h3 n3⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, key]; group

/-- No closed chain of four hexagons. -/
lemma no4 (hG : NoShort a b D) {x y z w : G} (h1 : Adj a D x y) (h2 : Adj a D y z)
    (h3 : Adj a D z w) (h4 : Adj a D w x) (n1 : hx a b x ≠ hx a b y) (n2 : hx a b y ≠ hx a b z)
    (n3 : hx a b z ≠ hx a b w) (n4 : hx a b w ≠ hx a b x) : False := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have key : ∀ x y, a * ((x * a)⁻¹ * y) = x⁻¹ * y := fun x y => by
    rw [mul_inv_rev, ia, ← mul_assoc, ← mul_assoc, H.a2, one_mul]
  have L : ∀ x y, Adj a D x y → hx a b x ≠ hx a b y →
      (x * a)⁻¹ * y ∈ D ∧ (x * a)⁻¹ * y ≠ 1 ∧ (x * a)⁻¹ * y ≠ b :=
    fun x y h h' => ⟨letter_mem H h, letter_ne H h'⟩
  refine hG [(x * a)⁻¹ * y, (y * a)⁻¹ * z, (z * a)⁻¹ * w, (w * a)⁻¹ * x] (by simp) (by simp) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨L _ _ h1 n1, L _ _ h2 n2, L _ _ h3 n3, L _ _ h4 n4⟩
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, key]; group

/-- `D ∩ aDa = 1`. -/
lemma free_of_noShort (hG : NoShort a b D) (x : G) (hx : x ∈ D) (h : a * x * a ∈ D) : x = 1 := by
  by_contra h1
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have hab : a * b * a ∉ D := fun h' => by
    rw [H.braid] at h'
    have := D.mul_mem (D.mul_mem H.b_mem h') H.b_mem
    rw [show b * (b * a * b) * b = (b * b) * a * (b * b) by group, H.b2, one_mul, mul_one] at this
    exact H.a_notMem this
  have e : a * x * a * (a * x * a)⁻¹ = 1 := mul_inv_cancel _
  refine hG [x, (a * x * a)⁻¹] (by simp) (by simp) ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨hx, h1, ?_⟩, D.inv_mem h, ?_, ?_⟩
    · rintro rfl; exact hab h
    · rw [Ne, inv_eq_one]
      intro h2
      apply h1
      calc x = a * (a * x * a) * a := by
            rw [show a * (a * x * a) * a = (a * a) * x * (a * a) by group, H.a2, one_mul, mul_one]
        _ = 1 := by rw [h2, mul_one, H.a2]
    · rw [Ne, inv_eq_iff_eq_inv, inv_eq_of_mul_eq_one_left H.b2]
      intro h2
      apply hab
      rw [← h2, show a * (a * x * a) * a = (a * a) * x * (a * a) by group, H.a2, one_mul, mul_one]
      exact hx
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc]; exact e

lemma bnorm_of (hG : NoShort a b D) : Explode.BNorm a b D := by
  intro x hx h
  rw [free_of_noShort H hG x hx h, mul_one, H.b2, mul_one, H.a2]; exact D.one_mem

/-- The points of a hexagon, by elements. -/
lemma mem_tri_hx {e : G} {p : G ⧸ D} : p ∈ tri a b D e ↔ ∃ y : G, hx a b y = hx a b e ∧
    (y : G ⧸ D) = p := by
  constructor
  · intro h
    simp only [tri, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨e, rfl, rfl⟩
    · exact ⟨e * a, hx_a H _, rfl⟩
    · exact ⟨e * b * a, by rw [hx_a H, hx_b H], rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rw [← tri_hexagon H ((hx_iff H).2 hy)]
    simp [tri]

lemma tri_hx {e e' : G} (h : hx a b e = hx a b e') : tri a b D e = tri a b D e' :=
  tri_hexagon H ((hx_iff H).2 h)

/-- From one point of a hexagon to another. -/
lemma step_tri {e : G} {p q : G ⧸ D} (hp : p ∈ tri a b D e) (hq : q ∈ tri a b D e) (h : p ≠ q) :
    ∃ x : G, hx a b x = hx a b e ∧ (x : G ⧸ D) = p ∧ ((x * a : G) : G ⧸ D) = q := by
  obtain ⟨y, h1, rfl⟩ := (mem_tri_hx H).1 hp
  obtain ⟨z, h2, rfl⟩ := (mem_tri_hx H).1 hq
  obtain ⟨x, h3, h4, h5⟩ := flag H (h1.trans h2.symm) h
  exact ⟨x, h3.trans h1, h4, h5⟩

/-- Two points are on at most one hexagon. -/
lemma hx_unique (hG : NoShort a b D) {e e' : G} {p q : G ⧸ D} (h : p ≠ q) (hp : p ∈ tri a b D e)
    (hq : q ∈ tri a b D e) (hp' : p ∈ tri a b D e') (hq' : q ∈ tri a b D e') :
    hx a b e = hx a b e' := by
  obtain ⟨x, h1, h2, h3⟩ := step_tri H hp hq h
  obtain ⟨y, h1', h2', h3'⟩ := step_tri H hp' hq' h
  rw [← h1, ← h1']
  exact two_hex H hG (h2.trans h2'.symm) (h3.trans h3'.symm)

variable [Fintype G]

/-- A hexagon has at most 6 elements. -/
lemma card_hx (e : G) : (univ.filter fun x => hx a b x = hx a b e).card ≤ 6 := by
  refine (card_le_card (t := {e, e * b, e * a, e * a * b, e * b * a, e * b * a * b})
    fun x hx => ?_).trans (card_le_six)
  have := (hx_eq H).1 (mem_filter.1 hx).2.symm
  simp only [mem_insert, mem_singleton]; exact this

omit H in
/-- A set of elements in one hexagon. -/
lemma card_one_hx (H : Pts a b c D) {P : G → Prop} [DecidablePred P]
    (h : ∀ x y, P x → P y → hx a b x = hx a b y) : (univ.filter P).card ≤ 6 := by
  rcases (univ.filter P).eq_empty_or_nonempty with h0 | ⟨e, he⟩
  · rw [h0]; simp
  · refine (card_le_card fun x hx => ?_).trans (card_hx H e)
    exact mem_filter.2 ⟨mem_univ _, h _ _ (mem_filter.1 hx).2 (mem_filter.1 he).2⟩

lemma card_two (hG : NoShort a b D) {p q : G ⧸ D} (h : p ≠ q) :
    (univ.filter fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e).card ≤ 6 :=
  card_one_hx H (P := fun e => p ∈ tri a b D e ∧ q ∈ tri a b D e)
    fun _ _ hx hy => hx_unique H hG h hx.1 hx.2 hy.1 hy.2

variable (hD : Nat.card D = 2 * orderOf (c * b))
include hD

lemma deg_six (p : G ⧸ D) : (univ.filter fun e => p ∈ tri a b D e).card = orderOf (c * b) * 6 := by
  have := H.deg_eq p
  rw [hD] at this
  rw [show orderOf (c * b) * 6 = 3 * (2 * orderOf (c * b)) by ring, ← this]
  congr!

lemma nbrs_card (hG : NoShort a b D) : (nbrs a D).ncard = 2 * orderOf (c * b) := by
  have h1 := Explode.card_nbrs (D := D) H.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h2 : (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia] at hx ⊢
    rw [free_of_noShort H hG y hy hx, mul_one, H.a2]; exact Subgroup.one_mem _
  rw [h2, hD] at h1
  simpa using h1

/-- The cut bound. -/
lemma cr_big (hG : NoShort a b D) (B : Finset (G ⧸ D)) (h1 : orderOf (c * b) ≤ 100 * B.card)
    (h2 : orderOf (c * b) ≤ 100 * Bᶜ.card) :
    orderOf (c * b) * (orderOf (c * b) * 6) ≤ 200 * cr a b D B := by
  have hd := nbrs_card H hD hG
  have m0 : 0 < orderOf (c * b) := orderOf_pos _
  have hge := fun B => H.cr_ge (A := B)
  have hni := H.cut_ninth (by omega) B
  rw [hd] at hge hni
  rw [show 3 * Nat.card D = orderOf (c * b) * 6 by omega] at hge hni
  set n := orderOf (c * b)
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → B.card ≤ n → n * (n * 6) ≤ 200 * cr a b D B := by
    intro B h1 h2
    have h3 := hge B
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * 6) ≤ (k + 1) * n * (n * 6) := by
      gcongr; omega
    have h5 : (k + 1) * (n * 6) * (2 * n) = 2 * ((k + 1) * n * (n * 6)) := by ring
    have h6 : (k + 1) * n * (n * 6) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * 6)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * 6) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : n * (n * 6) ≤ 100 * (k + 1) * (n * 6) := Nat.mul_le_mul_right _ (by omega)
    have h10 : 100 * (k + 1) * (n * 6) = 100 * ((k + 1) * (n * 6)) := by ring
    omega
  by_cases h3 : B.card ≤ n
  · exact key B h1 h3
  by_cases h4 : Bᶜ.card ≤ n
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := hni (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  have h6 : 2 * (2 * n) * (n * 6) = 4 * (n * (n * 6)) := by ring
  omega

end

/-! ### Usable hexagons -/

/-- The points that stand for the long cycle: `rz z` for each `z : Z`, a third point `U_k`, or for
`z ∈ l` a point `P_k` with a turn that is not the widest one. -/
structure Reps (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    {Z : Type} (f : G ⧸ D → Z) (rz : Z → G ⧸ D) (l : Finset Z) : Prop where
  on : ∀ z, OnC a b c D g i neg (rz z)
  fr : ∀ z, f (rz z) = z
  third : ∀ z, z ∉ l → ∃ k, neg k ∧ rz z = (nxt a b c g i k : G)
  light : ∀ z ∈ l, ∃ k, i k + 2 < orderOf (c * b) ∧ rz z = (g k : G)
  one : l.card ≤ 1

/-- Usable hexagons: untouched, with at most one point of the curve, which is a chosen one. -/
def Us (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    {Z : Type} (f : G ⧸ D → Z) (rz : Z → G ⧸ D) (e : G) : Prop :=
  (∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
    (∀ p ∈ tri a b D e, OnC a b c D g i neg p → p = rz (f p)) ∧
    ∀ p ∈ tri a b D e, ∀ q ∈ tri a b D e, OnC a b c D g i neg p → OnC a b c D g i neg q → p = q

/-- The points of a vertex. -/
noncomputable def pts {Z : Type} (rz : Z → G ⧸ D) : Ver a b c D g i neg Z → Finset (G ⧸ D)
  | Sum.inl z => {rz z}
  | Sum.inr (Sum.inl q) => {((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) false : G) : G ⧸ D),
      ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) true : G) : G ⧸ D)}
  | Sum.inr (Sum.inr p) => {p.1}

/-- The usable hexagons at `p` with a point of another exploded hexagon at `P_k`. -/
noncomputable def fewS [Fintype G] (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) {Z : Type} (f : G ⧸ D → Z) (rz : Z → G ⧸ D) (p : G ⧸ D) (k : ZMod L) :
    Finset G :=
  univ.filter fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e ∧ ∃ (j : Fin (i k)) (s : Bool),
    (lab f p : Ver a b c D g i neg Z) ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
      ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ tri a b D e

lemma mem_fewS [Fintype G] {Z : Type} {f : G ⧸ D → Z} {rz : Z → G ⧸ D} {p : G ⧸ D} {k : ZMod L}
    {e : G} : e ∈ fewS a b c D g i neg f rz p k ↔ Us a b c D g i neg f rz e ∧ p ∈ tri a b D e ∧ ∃ (j : Fin (i k)) (s : Bool),
    (lab f p : Ver a b c D g i neg Z) ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
      ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ tri a b D e := by
  unfold fewS; rw [mem_filter]; exact and_iff_right (mem_univ _)

section
variable (H : Pts a b c D) (hG : NoShort a b D) (I : Invs a b c) (C : Curve a b c D χ L g i neg)
  {Z : Type} {f : G ⧸ D → Z} {rz : Z → G ⧸ D} {l : Finset Z} (R : Reps a b c D g i neg f rz l)
include H C

lemma pair_ne (q : Σ k, Fin (i k)) : ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) false : G) : G ⧸ D) ≠
    ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) true : G) : G ⧸ D) := H.ne3 _

lemma pts_card (x : Ver a b c D g i neg Z) :
    ((pts rz x).card = 1 ∧ ¬ ∃ q, x = Sum.inr (Sum.inl q)) ∨
      ((pts rz x).card = 2 ∧ ∃ q, x = Sum.inr (Sum.inl q)) := by
  rcases x with z | q | p
  · exact Or.inl ⟨card_singleton _, by simp⟩
  · exact Or.inr ⟨card_pair (pair_ne H C q), q, rfl⟩
  · exact Or.inl ⟨card_singleton _, by simp⟩

include R in
/-- A point of a vertex has this vertex. -/
lemma lab_pts {x : Ver a b c D g i neg Z} {p : G ⧸ D} (h : p ∈ pts rz x) : lab f p = x := by
  rcases x with z | q | ⟨p', hp'⟩
  · rw [pts, mem_singleton] at h
    rw [h, lab_on f (R.on z), R.fr]
  · rw [pts, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    exacts [lab_pair H C f q false, lab_pair H C f q true]
  · rw [pts, mem_singleton] at h
    subst h; exact lab_out f hp'

/-- A point of a usable hexagon is a point of its vertex. -/
lemma pts_lab {e : G} (he : Us a b c D g i neg f rz e) {p : G ⧸ D} (hp : p ∈ tri a b D e) :
    p ∈ pts rz (lab f p : Ver a b c D g i neg Z) := by
  rcases kinds (a := a) (b := b) (c := c) (g := g) (i := i) (neg := neg) p with h | ⟨q, s, h⟩ | h
  · rw [lab_on f h, pts, mem_singleton]; exact he.2.1 p hp h
  · rw [h, lab_pair H C f q s, pts, mem_insert, mem_singleton]
    cases s <;> simp
  · rw [lab_out f h, pts, mem_singleton]

/-- Hexagons off the curve are usable. -/
lemma us_off {e : G} (h : ∀ p ∈ tri a b D e, ¬ OnC a b c D g i neg p) :
    Us a b c D g i neg f rz e :=
  ⟨free_off H C fun x hx => h _ ((mem_tri_hx H).2 ⟨x, (hx_iff H).1 hx, rfl⟩),
    fun p hp h' => absurd h' (h p hp), fun p hp _ _ h' => absurd h' (h p hp)⟩

omit C H in
lemma us_hx (H : Pts a b c D) {e e' : G} (h : hx a b e = hx a b e') :
    Us a b c D g i neg f rz e' → Us a b c D g i neg f rz e := by
  rintro ⟨h1, h2, h3⟩
  unfold Us
  rw [tri_hx H h]
  exact ⟨fun x hx => h1 x (by rw [hx_iff H] at hx ⊢; rw [hx, h]), h2, h3⟩

/-- Exploded hexagons are not usable. -/
lemma not_us (hac : a ≠ c) {e : G} (he : Us a b c D g i neg f rz e) (q : Σ k, Fin (i k)) :
    hx a b (g q.1 * (c * b) ^ (q.2.1 + 1)) ≠ hx a b e := by
  intro h
  have h1 := he.1 _ ((hx_iff H).2 h)
  rw [col_c H C (Inner.inC H ⟨q.1, q.2.1 + 1, by omega, q.2.2, Or.inl rfl⟩)] at h1
  exact hac h1.symm

variable [Fintype G] (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

include R xa xb xc in
/-- The hexagons at a third point, other than the one of the chain. -/
lemma us_U {z : Z} {k : ZMod L} (hk : neg k) (hz : rz z = (nxt a b c g i k : G)) {e : G}
    (hp : rz z ∈ tri a b D e) (hne : hx a b e ≠ hx a b (nxt a b c g i k)) :
    Us a b c D g i neg f rz e := by
  obtain ⟨y, hy, hyp⟩ := (mem_tri_hx H).1 hp
  rw [hz] at hyp
  have hj : ∃ j, 0 < j ∧ j < orderOf (c * b) ∧ hx a b e = hx a b (nxt a b c g i k * (c * b) ^ j) := by
    obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hyp
    · refine ⟨j, Nat.pos_of_ne_zero ?_, hj, hy.symm⟩
      rintro rfl
      rw [pow_zero, mul_one] at hy; exact hne hy.symm
    · rw [← pow_b H, hx_b H] at hy
      refine ⟨j + 1, by omega, lt_of_le_of_ne hj fun h => ?_, hy.symm⟩
      rw [h, pow_orderOf_eq_one, mul_one] at hy; exact hne hy.symm
  obtain ⟨j, h0, hj, he⟩ := hj
  refine us_hx H he ?_
  have hon : ∀ p ∈ tri a b D (nxt a b c g i k * (c * b) ^ j), OnC a b c D g i neg p → p = rz z := by
    intro p hp h
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hz, p_pow H]
    · exact absurd h (C.off' k j hk h0 hj false)
    · exact absurd h (C.off' k j hk h0 hj true)
  refine ⟨free_U H C xa xb xc hk h0 hj, fun p hp h => ?_, fun p hp q hq h h' => ?_⟩
  · rw [hon p hp h, R.fr]
  · rw [hon p hp h, hon q hq h']

include R xa xb xc in
/-- A usable hexagon at `P_k`. -/
lemma us_P {z : Z} {k : ZMod L} (hz : rz z = (g k : G)) {j : ℕ} (h0 : i k + 1 < j)
    (hj : j < orderOf (c * b)) : Us a b c D g i neg f rz (g k * (c * b) ^ j) := by
  have hon : ∀ p ∈ tri a b D (g k * (c * b) ^ j), OnC a b c D g i neg p → p = rz z := by
    intro p hp h
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hz, p_pow H]
    · exact absurd h (C.off k j (by omega) hj (by omega) false)
    · exact absurd h (C.off k j (by omega) hj (by omega) true)
  refine ⟨free_P H C xa xb xc h0 hj, fun p hp h => ?_, fun p hp q hq h h' => ?_⟩
  · rw [hon p hp h, R.fr]
  · rw [hon p hp h, hon q hq h']

include xa xb xc in
/-- Different points of a usable hexagon have different vertices. -/
lemma lab_inj (hG : NoShort a b D) (I : Invs a b c) {e : G} (he : Us a b c D g i neg f rz e)
    {p q : G ⧸ D} (hp : p ∈ tri a b D e) (hq : q ∈ tri a b D e)
    (h : (lab f p : Ver a b c D g i neg Z) = lab f q) : p = q := by
  by_contra hne
  by_cases hon : OnC a b c D g i neg p ∧ OnC a b c D g i neg q
  · exact hne (he.2.2 p hp q hq hon.1 hon.2)
  obtain ⟨x, h1, rfl⟩ := (mem_tri_hx H).1 hp
  obtain ⟨y, h2, rfl⟩ := (mem_tri_hx H).1 hq
  have m1 := (hx_iff H).2 h1
  have m2 := (hx_iff H).2 h2
  refine ver_ne H hG I C f he.1 m1 m2 hne hon ?_
  rw [ver_free H C xa xb xc f I.ac (he.1 _ m1), ver_free H C xa xb xc f I.ac (he.1 _ m2), h]

/-! ### Counts -/

/-- The points of the curve. -/
noncomputable def cur (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ)
    (neg : ZMod L → Prop) : Finset (G ⧸ D) := univ.filter fun p => OnC a b c D g i neg p

lemma card_cur : (cur a b c D g i neg).card ≤ 2 * L := by
  have : NeZero L := ⟨C.pos.ne'⟩
  have h1 : cur a b c D g i neg ⊆ (univ.image fun k => ((g k : G) : G ⧸ D)) ∪
      univ.image fun k => ((nxt a b c g i k : G) : G ⧸ D) := by
    intro p hp
    rcases (mem_filter.1 hp).2 with ⟨k, rfl⟩ | ⟨k, -, rfl⟩
    · exact mem_union_left _ (mem_image_of_mem _ (mem_univ k))
    · exact mem_union_right _ (mem_image_of_mem (fun k => ((nxt a b c g i k : G) : G ⧸ D)) (mem_univ k))
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_image_le (s := (univ : Finset (ZMod L))) (f := fun k => ((g k : G) : G ⧸ D))
  have h4 := card_image_le (s := (univ : Finset (ZMod L)))
    (f := fun k => ((nxt a b c g i k : G) : G ⧸ D))
  rw [card_univ, ZMod.card] at h3 h4
  omega

/-- (F1): the usable hexagons at a point. -/
lemma us_deg (hG : NoShort a b D) (hD : Nat.card D = 2 * orderOf (c * b)) {p : G ⧸ D}
    (hp : ¬ OnC a b c D g i neg p) : orderOf (c * b) * 6 ≤
      (univ.filter fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e).card + 2 * L * 6 := by
  rw [← deg_six H hD p]
  have h1 : (univ.filter fun e => p ∈ tri a b D e) ⊆
      (univ.filter fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e) ∪
        (cur a b c D g i neg).biUnion fun q => univ.filter fun e =>
          p ∈ tri a b D e ∧ q ∈ tri a b D e := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases h : ∃ q ∈ tri a b D e, OnC a b c D g i neg q
    · obtain ⟨q, hq, h⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨mem_univ _, h⟩,
        mem_filter.2 ⟨mem_univ _, he, hq⟩⟩)
    · push Not at h
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, us_off H C h, he⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 6 fun q hq => ?_).trans ?_)
  · exact card_two H hG fun h => hp (h ▸ (mem_filter.1 hq).2)
  · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_cur H C)

include R xa xb xc in
/-- The same for `U_k`. -/
lemma us_deg_U (hD : Nat.card D = 2 * orderOf (c * b)) {z : Z} (hz : z ∉ l) : orderOf (c * b) * 6 ≤
      (univ.filter fun e => Us a b c D g i neg f rz e ∧ rz z ∈ tri a b D e).card + 6 := by
  obtain ⟨k, hk, hz⟩ := R.third z hz
  rw [← deg_six H hD (rz z)]
  have h1 : (univ.filter fun e => rz z ∈ tri a b D e) ⊆
      (univ.filter fun e => Us a b c D g i neg f rz e ∧ rz z ∈ tri a b D e) ∪
        univ.filter fun e => hx a b e = hx a b (nxt a b c g i k) := by
    intro e he
    have he := (mem_filter.1 he).2
    by_cases h : hx a b e = hx a b (nxt a b c g i k)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, us_U H C R xa xb xc hk hz he h, he⟩)
  exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_hx H _) _))

/-- (F3): the usable hexagons at a point `p` that contain a point of an exploded hexagon at `P_k`,
other than the one that `p` belongs to, are at most one. -/
lemma few_one (hG : NoShort a b D) (hac : a ≠ c) (p : G ⧸ D) (k : ZMod L) :
    (fewS a b c D g i neg f rz p k).card ≤ 6 := by
  unfold fewS
  refine card_one_hx H (P := fun e => Us a b c D g i neg f rz e ∧ p ∈ tri a b D e ∧
    ∃ (j : Fin (i k)) (s : Bool), (lab f p : Ver a b c D g i neg Z) ≠ Sum.inr (Sum.inl ⟨k, j⟩) ∧
      ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D) ∈ tri a b D e) ?_
  rintro e e' ⟨he, hp, j, s, hj, hy⟩ ⟨he', hp', j', s', hj', hy'⟩
  have hl := lab_pair (neg := neg) H C f ⟨k, j⟩ s
  have hl' := lab_pair (neg := neg) H C f ⟨k, j'⟩ s'
  have hz := not_us H C hac he ⟨k, j⟩
  have hz' := not_us H C hac he' ⟨k, j'⟩
  have ho := pair_off H C (k := k) (Nat.succ_pos j.1) j.2 s
  have ho' := pair_off H C (k := k) (Nat.succ_pos j'.1) j'.2 s'
  simp only at hl hl' hz hz'
  simp only [Nat.succ_eq_add_one] at ho ho'
  have hzt : ∀ (j : ℕ) s, ((nb a b (g k * (c * b) ^ (j + 1)) s : G) : G ⧸ D) ∈
      tri a b D (g k * (c * b) ^ (j + 1)) := fun j s => (mem_tri_hx H).2 ⟨_, hx_nb H _ _, rfl⟩
  have hPt : ∀ j : ℕ, ((g k : G) : G ⧸ D) ∈ tri a b D (g k * (c * b) ^ (j + 1)) := fun j =>
    (mem_tri_hx H).2 ⟨_, rfl, p_pow H _ _⟩
  have m1 := hzt j s
  have m2 := hzt j' s'
  set y := ((nb a b (g k * (c * b) ^ (j.1 + 1)) s : G) : G ⧸ D)
  set y' := ((nb a b (g k * (c * b) ^ (j'.1 + 1)) s' : G) : G ⧸ D)
  set z := g k * (c * b) ^ (j.1 + 1)
  set z' := g k * (c * b) ^ (j'.1 + 1)
  have hne : p ≠ y := fun h => hj (by rw [h, hl])
  have hne' : p ≠ y' := fun h => hj' (by rw [h, hl'])
  by_contra hee
  obtain ⟨q1, a1, a2, a3⟩ := step_tri H hp hy hne
  obtain ⟨q4, b1, b2, b3⟩ := step_tri H hy' hp' hne'.symm
  by_cases hyy : y = y'
  · exact hee (hx_unique H hG hne hp hy hp' (hyy ▸ hy'))
  by_cases hzz : hx a b z = hx a b z'
  · rw [← tri_hx H hzz] at m2
    obtain ⟨q2, c1, c2, c3⟩ := step_tri H m1 m2 hyy
    refine no3 H hG (x := q1) (y := q2) (z := q4) (a3.trans c2.symm) (c3.trans b2.symm)
      (b3.trans a2.symm) ?_ ?_ ?_
    · rw [a1, c1]; exact hz.symm
    · rw [c1, b1, hzz]; exact hz'
    · rw [b1, a1]; exact fun h => hee h.symm
  · obtain ⟨q2, c1, c2, c3⟩ := step_tri H m1 (hPt j) fun h => ho (Or.inl ⟨k, h⟩)
    obtain ⟨q3, d1, d2, d3⟩ := step_tri H (hPt j') m2 fun h => ho' (Or.inl ⟨k, h.symm⟩)
    refine no4 H hG (x := q1) (y := q2) (z := q3) (w := q4) (a3.trans c2.symm) (c3.trans d2.symm)
      (d3.trans b2.symm) (b3.trans a2.symm) ?_ ?_ ?_ ?_
    · rw [a1, c1]; exact hz.symm
    · rw [c1, d1]; exact hzz
    · rw [d1, b1]; exact hz'
    · rw [b1, a1]; exact fun h => hee h.symm

end

end OddOrders
