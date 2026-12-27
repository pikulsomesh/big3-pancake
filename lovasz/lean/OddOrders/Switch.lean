import OddOrders.Chain
import CoreLoop.Many

/-! The 2-factor of a curve with wide turns (`ODD_ORDERS.md`). -/

namespace OddOrders

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- The in-vertex by which the curve enters the next point after `g k`: it leaves the point of
`g k` at `g k (cb)^(i k + 1) b`, which is vertex number `2 (i k) + 1`, by an `a`-edge. -/
def nxt (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (k : ZMod L) : G :=
  g k * (c * b) ^ (i k + 1) * b * a

/-- The points of the curve: the points `P_k` of `g k` and the third points `U_k` of the steps
against the direction. -/
def OnC (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    (p : G ⧸ D) : Prop :=
  (∃ k, p = g k) ∨ ∃ k, neg k ∧ p = (nxt a b c g i k : G)

/-- The two other points of the hexagon of `x`, by elements. -/
def nb (a b x : G) (s : Bool) : G := if s then x * b * a else x * a

/-- **The curve.** It enters the point `P_k` at the in-vertex `g k` (number 0) and leaves it at the
out-vertex with number `2 (i k) + 1`; then it goes straight to `P_{k+1}` or, if `neg k`, through
the third point `U_k` of the hexagon with a `b`-turn. The other fields are the facts of Lemma 4. -/
structure Curve (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (L : ℕ) (g : ZMod L → G)
    (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Prop where
  pos : 0 < L
  sign : ∀ k, χ (g k) = 1
  turn : ∀ k, i k + 2 ≤ orderOf (c * b)
  next : ∀ k, ¬ neg k → g (k + 1) = nxt a b c g i k
  next' : ∀ k, neg k → g (k + 1) = nxt a b c g i k * b * a
  /-- the points of the curve are different -/
  inj : ∀ k l, (g k : G ⧸ D) = g l → k = l
  third : ∀ k l, neg k → ((nxt a b c g i k : G) : G ⧸ D) ≠ g l
  third' : ∀ k l, neg k → neg l → ((nxt a b c g i k : G) : G ⧸ D) = (nxt a b c g i l : G) → k = l
  /-- a hexagon at `P_k` that is not on the chain contains no other point of the curve -/
  off : ∀ k j, 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → ∀ s,
    ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G)
  /-- a hexagon at `U_k` that is not on the chain contains no other point of the curve -/
  off' : ∀ k j, neg k → 0 < j → j < orderOf (c * b) → ∀ s,
    ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k * (c * b) ^ j) s : G)
  /-- two different hexagons at the points `P_k`, not on the chain, have no common point off the
  curve -/
  pairs : ∀ k l j j', 0 < j → j < orderOf (c * b) → j ≠ i k + 1 → 0 < j' → j' < orderOf (c * b) →
    j' ≠ i l + 1 → ∀ s s', ((nb a b (g k * (c * b) ^ j) s : G) : G ⧸ D) =
      (nb a b (g l * (c * b) ^ j') s' : G) → k = l ∧ j = j'

/-- The elements that lose their `c`-edge: numbers `0, …, 2 (i k) + 1` at `P_k`. -/
def InC (b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (x : G) : Prop :=
  ∃ k j, j ≤ i k ∧ (x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * c)

/-- The in-vertices of the edges that lose their `b`-edge, in the exploded hexagons and at the
points `U_k`. -/
def Cut (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (u : G) : Prop :=
  (∃ k j, 0 < j ∧ j ≤ i k ∧ (u = g k * (c * b) ^ j * b * a ∨ u = g k * (c * b) ^ j * a * b)) ∨
    ∃ k, neg k ∧ u = nxt a b c g i k

def InB (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop) (x : G) : Prop :=
  ∃ u, Cut a b c g i neg u ∧ (x = u ∨ x = u * b)

/-- The 2-factor of the curve, given by the letter that each element leaves out. -/
noncomputable def col0 (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    (x : G) : G :=
  if InC b c g i x then c else if InB a b c g i neg x then b else a

/-- The elements number `1, …, 2 (i k)` of `P_k`: they are not on the long cycle. -/
def Inner (b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (x : G) : Prop :=
  ∃ k j, 0 < j ∧ j ≤ i k ∧ (x = g k * (c * b) ^ j ∨ x = g k * (c * b) ^ j * b)

/-- The point that an element belongs to: its own point, and for the inner elements of `P_k` the
point behind the `a`-edge. -/
noncomputable def rep (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (x : G) :
    G ⧸ D := if Inner b c g i x then ((x * a : G) : G ⧸ D) else x

/-- Points off the curve and in no exploded hexagon. -/
def Outer (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    (p : G ⧸ D) : Prop :=
  ¬ OnC a b c D g i neg p ∧ ∀ (q : Σ k, Fin (i k)) s,
    p ≠ (nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G)

/-- The vertices: `Z` for the long cycle, one vertex for each exploded hexagon `(k, j)`, one for
each outer point. -/
abbrev Ver (a b c : G) (D : Subgroup G) (g : ZMod L → G) (i : ZMod L → ℕ) (neg : ZMod L → Prop)
    (Z : Type) : Type u := Z ⊕ (Σ k, Fin (i k)) ⊕ {p : G ⧸ D // Outer a b c D g i neg p}

/-- The vertex of a point. -/
noncomputable def lab {Z : Type} (f : G ⧸ D → Z) (p : G ⧸ D) : Ver a b c D g i neg Z :=
  if h : OnC a b c D g i neg p then Sum.inl (f p)
  else if h' : ∃ (q : Σ k, Fin (i k)) (s : Bool),
      p = (nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G) then Sum.inr (Sum.inl h'.choose)
  else Sum.inr (Sum.inr ⟨p, h, fun q s e => h' ⟨q, s, e⟩⟩)

/-- The vertex of an element. -/
noncomputable def ver {Z : Type} (f : G ⧸ D → Z) (x : G) : Ver a b c D g i neg Z :=
  lab f (rep a b c D g i x)

/-! ### The elements of a point -/

section
variable (H : Pts a b c D)
include H

lemma cb_mem (j : ℕ) : (c * b) ^ j ∈ D := D.pow_mem (D.mul_mem H.c_mem H.b_mem) _

lemma p_pow (u : G) (j : ℕ) : ((u * (c * b) ^ j : G) : G ⧸ D) = u :=
  QuotientGroup.mk_mul_of_mem u (cb_mem H j)

omit H in
lemma pow_c_b (u : G) (j : ℕ) : u * (c * b) ^ j * c * b = u * (c * b) ^ (j + 1) := by
  rw [pow_succ]; simp only [mul_assoc]

lemma pow_b (u : G) (j : ℕ) : u * (c * b) ^ (j + 1) * b = u * (c * b) ^ j * c := by
  rw [← pow_c_b, H.bb]

lemma mem_coset [Finite G] {u x : G} (h : (x : G ⧸ D) = u) :
    ∃ j < orderOf (c * b), x = u * (c * b) ^ j ∨ x = u * (c * b) ^ j * c := by
  have hm : (0 : ℤ) < orderOf (c * b) := by exact_mod_cast orderOf_pos (c * b)
  have h1 := QuotientGroup.eq.1 h.symm
  rw [H.D_eq, Set.pair_comm] at h1
  have h2 : ∀ n : ℤ, ∃ j < orderOf (c * b), (c * b) ^ n = (c * b) ^ j := by
    intro n
    have h3 := Int.emod_nonneg n hm.ne'
    have h4 := Int.emod_lt_of_pos n hm
    refine ⟨(n % orderOf (c * b)).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg h3, zpow_mod_orderOf]
  obtain ⟨n, h3 | h3⟩ := (HardCase.mem_dihedral H.c2 H.b2).1 h1
  · obtain ⟨j, hj, h4⟩ := h2 n
    exact ⟨j, hj, Or.inl (by rw [← h4, ← h3]; group)⟩
  · obtain ⟨j, hj, h4⟩ := h2 (n - 1)
    refine ⟨j, hj, Or.inr ?_⟩
    rw [← h4]
    have : (c * b) ^ (n - 1) * c = (c * b) ^ n * b := by
      rw [zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
        inv_eq_of_mul_eq_one_left H.c2]
      simp only [mul_assoc, H.c2, mul_one]
    rw [mul_assoc, this, ← h3]; group

variable (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)

omit H in
include xb xc in
lemma chi_pow (u : G) (j : ℕ) : χ (u * (c * b) ^ j) = χ u := by simp [xb, xc]

omit H in
lemma pow_inj {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b))
    (h : u * (c * b) ^ j = u * (c * b) ^ l) : j = l :=
  pow_injOn_Iio_orderOf hj hl (mul_left_cancel h)

omit H in
include xc xb in
lemma pow_ne_c {u v : G} (huv : χ u = χ v) {j l : ℕ} : u * (c * b) ^ j ≠ v * (c * b) ^ l * c := by
  intro h
  have := congrArg χ h
  rw [chi_pow xb xc, map_mul _ _ c, chi_pow xb xc, xc, huv] at this
  rcases Int.units_eq_one_or (χ v) with h1 | h1 <;> rw [h1] at this <;> exact absurd this (by decide)

lemma hx_iff {e x : G} : x ∈ hexagon a b e ↔ hx a b x = hx a b e := by
  rw [mem_hexagon, ← hx_eq H]; exact eq_comm

lemma hx_nb (x : G) (s : Bool) : hx a b (nb a b x s) = hx a b x := by
  cases s <;> simp [nb, hx_a H, hx_b H]

/-- The points of a hexagon. -/
lemma hx_pts {e x : G} (h : hx a b x = hx a b e) :
    (x = e ∨ x = e * b) ∨ ∃ s, (x : G ⧸ D) = (nb a b e s : G) := by
  rcases (hx_eq H).1 h.symm with rfl | rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · exact Or.inr ⟨false, rfl⟩
  · exact Or.inr ⟨false, H.pb _⟩
  · exact Or.inr ⟨true, rfl⟩
  · exact Or.inr ⟨true, H.pb _⟩

end

/-! ### The 2-factor -/

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (C : Curve a b c D χ L g i neg)
include H C

lemma InC.on {x : G} (h : InC b c g i x) : ∃ k, (x : G ⧸ D) = g k := by
  obtain ⟨k, j, -, rfl | rfl⟩ := h
  · exact ⟨k, p_pow H _ _⟩
  · exact ⟨k, by rw [pc H, p_pow H]⟩

/-- An exploded hexagon has its two other points off the curve. -/
lemma pair_off {k : ZMod L} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (s : Bool) :
    ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) :=
  C.off k j h0 (by have := C.turn k; omega) (by omega) s

lemma Cut.cases {u : G} (h : Cut a b c g i neg u) :
    (∃ k j s, 0 < j ∧ j ≤ i k ∧ (u : G ⧸ D) = (nb a b (g k * (c * b) ^ j) s : G) ∧
      hx a b u = hx a b (g k * (c * b) ^ j) ∧ u = if s then nb a b (g k * (c * b) ^ j) s
        else nb a b (g k * (c * b) ^ j) s * b) ∨ ∃ k, neg k ∧ u = nxt a b c g i k := by
  rcases h with ⟨k, j, h0, hj, rfl | rfl⟩ | h
  · exact Or.inl ⟨k, j, true, h0, hj, rfl, by rw [hx_a H, hx_b H], rfl⟩
  · exact Or.inl ⟨k, j, false, h0, hj, H.pb _, by rw [hx_b H, hx_a H], rfl⟩
  · exact Or.inr h

lemma Cut.not_P {u : G} (h : Cut a b c g i neg u) (k : ZMod L) : (u : G ⧸ D) ≠ g k := by
  rcases Cut.cases H C h with ⟨k', j, s, h0, hj, h1, -, -⟩ | ⟨k', h1, rfl⟩
  · intro h2; rw [h1] at h2
    exact pair_off H C h0 hj s (Or.inl ⟨k, h2⟩)
  · exact C.third _ _ h1

lemma InB.pt {x : G} (h : InB a b c g i neg x) :
    ∃ u, Cut a b c g i neg u ∧ (x : G ⧸ D) = u ∧ (x = u ∨ x = u * b) := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  exacts [⟨_, hu, rfl, Or.inl rfl⟩, ⟨_, hu, H.pb _, Or.inr rfl⟩]

lemma not_both {x : G} (h : InB a b c g i neg x) : ¬ InC b c g i x := by
  intro h'
  obtain ⟨u, hu, h1, -⟩ := InB.pt H C h
  obtain ⟨k, h2⟩ := InC.on H C h'
  exact Cut.not_P H C hu k (h1.symm.trans h2)

/-- One cut edge at each point. -/
lemma Cut.unique {u u' : G} (h : Cut a b c g i neg u) (h' : Cut a b c g i neg u')
    (he : (u : G ⧸ D) = u') : u = u' := by
  rcases Cut.cases H C h with ⟨k, j, s, h0, hj, h1, h2, h3⟩ | ⟨k, h1, rfl⟩ <;>
    rcases Cut.cases H C h' with ⟨k', j', s', h0', hj', h1', h2', h3'⟩ | ⟨k', h1', rfl⟩
  · have t := C.turn k
    have t' := C.turn k'
    obtain ⟨rfl, rfl⟩ := C.pairs k k' j j' h0 (by omega) (by omega) h0' (by omega) (by omega) s s'
      (by rw [← h1, ← h1', he])
    have : s = s' := by
      rw [h1, h1'] at he
      cases s <;> cases s' <;> simp only [nb] at he ⊢
      · exact absurd he (H.ne3 _)
      · exact absurd he.symm (H.ne3 _)
    subst this
    rw [h3, h3']
  · exact absurd (Or.inr ⟨k', h1', by rw [← h1, he]⟩) (pair_off H C h0 hj s)
  · exact absurd (Or.inr ⟨k, h1, by rw [← h1', he]⟩) (pair_off H C h0' hj' s')
  · rw [C.third' _ _ h1 h1' he]

lemma col_c {x : G} (h : InC b c g i x) : col0 a b c g i neg x = c := by
  unfold col0; rw [ite_eq_left h]

lemma col_b {x : G} (h : InB a b c g i neg x) : col0 a b c g i neg x = b := by
  unfold col0; rw [ite_eq_right (not_both H C h), ite_eq_left h]

omit H C in
lemma col_a {x : G} (h : ¬ InC b c g i x) (h' : ¬ InB a b c g i neg x) :
    col0 a b c g i neg x = a := by
  unfold col0; rw [ite_eq_right h, ite_eq_right h']

omit C in
lemma InC.mul_c {x : G} (h : InC b c g i x) : InC b c g i (x * c) := by
  obtain ⟨k, j, hj, rfl | rfl⟩ := h
  exacts [⟨k, j, hj, Or.inr rfl⟩, ⟨k, j, hj, Or.inl (cc H _)⟩]

omit C in
lemma InB.mul_b {x : G} (h : InB a b c g i neg x) : InB a b c g i neg (x * b) := by
  obtain ⟨u, hu, rfl | rfl⟩ := h
  exacts [⟨_, hu, Or.inr rfl⟩, ⟨_, hu, Or.inl (H.bb _)⟩]

/-- The `a`-edges of the changed elements lead to changed elements. -/
lemma act_a {x : G} (h : InC b c g i x ∨ InB a b c g i neg x) :
    InC b c g i (x * a) ∨ InB a b c g i neg (x * a) := by
  have e1 : ∀ y : G, y * b * a * b * a = y * a * b := fun y => by rw [← H.aba, H.aa]
  rcases h with ⟨k, j, hj, rfl | rfl⟩ | ⟨u, ⟨k, j, h0, hj, rfl | rfl⟩ | ⟨k, hk, rfl⟩, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [pow_zero, mul_one]
      have hk : k - 1 + 1 = k := by ring
      by_cases h1 : neg (k - 1)
      · have h2 := C.next' _ h1
        rw [hk] at h2
        rw [h2, H.aa]
        exact Or.inr ⟨_, Or.inr ⟨_, h1, rfl⟩, Or.inr rfl⟩
      · have h2 := C.next _ h1
        rw [hk] at h2
        rw [h2, nxt, H.aa]
        exact Or.inl ⟨k - 1, i (k - 1), le_rfl, Or.inr (pow_b H _ _)⟩
    · exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inr (H.bb _).symm⟩
  · rw [← pow_b H]
    rcases Nat.lt_or_ge j (i k) with h1 | h1
    · exact Or.inr ⟨_, Or.inl ⟨k, j + 1, by omega, h1, Or.inl rfl⟩, Or.inl rfl⟩
    · obtain rfl : j = i k := le_antisymm hj h1
      by_cases h2 : neg k
      · exact Or.inr ⟨_, Or.inr ⟨k, h2, rfl⟩, Or.inl rfl⟩
      · exact Or.inl ⟨k + 1, 0, by omega, Or.inl (by rw [C.next k h2, pow_zero, mul_one]; rfl)⟩
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    rw [H.aa]
    exact Or.inl ⟨k, l, by omega, Or.inr (pow_b H _ _)⟩
  · rw [e1]
    exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inr rfl⟩, Or.inl rfl⟩
  · rw [H.aba]
    exact Or.inr ⟨_, Or.inl ⟨k, j, h0, hj, Or.inl rfl⟩, Or.inr rfl⟩
  · rw [H.bb, H.aa]
    exact Or.inl ⟨k, j, hj, Or.inl rfl⟩
  · rw [nxt, H.aa]
    exact Or.inl ⟨k, i k, le_rfl, Or.inr (pow_b H _ _)⟩
  · rw [← C.next' k hk]
    exact Or.inl ⟨k + 1, 0, by omega, Or.inl (by rw [pow_zero, mul_one])⟩

/-- **The 2-factor is a 2-factor.** -/
theorem col0_valid : Valid a b c (col0 a b c g i neg) := by
  intro x
  by_cases h1 : InC b c g i x
  · rw [col_c H C h1, col_c H C (InC.mul_c H h1)]; simp
  by_cases h2 : InB a b c g i neg x
  · rw [col_b H C h2, col_b H C (InB.mul_b H h2)]; simp
  · rw [col_a h1 h2]
    refine ⟨by simp, ?_⟩
    have h3 : ¬ (InC b c g i (x * a) ∨ InB a b c g i neg (x * a)) := fun h => by
      have := act_a H C h
      rw [H.aa] at this
      tauto
    push Not at h3
    exact col_a h3.1 h3.2

/-! ### The vertices -/

variable {Z : Type} (f : G ⧸ D → Z)

omit H C in
lemma lab_on {p : G ⧸ D} (h : OnC a b c D g i neg p) :
    (lab f p : Ver a b c D g i neg Z) = Sum.inl (f p) := by
  unfold lab; rw [dite_eq_left h]

lemma lab_pair (q : Σ k, Fin (i k)) (s : Bool) :
    (lab f ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G) : G ⧸ D) : Ver a b c D g i neg Z) =
      Sum.inr (Sum.inl q) := by
  have hq := q.2.2
  have h1 := pair_off H C (k := q.1) (Nat.succ_pos q.2.1) (by omega) s
  have h2 : ∃ (q' : Σ k, Fin (i k)) (s' : Bool),
      ((nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G) : G ⧸ D) =
        (nb a b (g q'.1 * (c * b) ^ (q'.2.1 + 1)) s' : G) := ⟨q, s, rfl⟩
  unfold lab
  rw [dite_eq_right h1, dite_eq_left h2]
  obtain ⟨s', h3⟩ := h2.choose_spec
  have hq' := h2.choose.2.2
  have t := C.turn q.1
  have t' := C.turn h2.choose.1
  have h4 := C.pairs _ _ _ _ (Nat.succ_pos q.2.1) (by omega) (by omega)
    (Nat.succ_pos h2.choose.2.1) (by omega) (by omega) s s' h3
  congr 2
  generalize h2.choose = q' at h4
  obtain ⟨k, j, hj⟩ := q
  obtain ⟨k', j', hj'⟩ := q'
  obtain ⟨rfl, h5⟩ := h4
  simp only [Nat.succ_eq_add_one, Nat.add_right_cancel_iff] at h5
  subst h5; rfl

omit H C in
lemma lab_out {p : G ⧸ D} (h : Outer a b c D g i neg p) :
    (lab f p : Ver a b c D g i neg Z) = Sum.inr (Sum.inr ⟨p, h⟩) := by
  unfold lab
  rw [dite_eq_right h.1, dite_eq_right fun ⟨q, s, h'⟩ => h.2 q s h']

omit H C in
lemma kinds (p : G ⧸ D) : OnC a b c D g i neg p ∨ (∃ (q : Σ k, Fin (i k)) (s : Bool),
    p = (nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G)) ∨ Outer a b c D g i neg p := by
  by_cases h1 : OnC a b c D g i neg p
  · exact Or.inl h1
  by_cases h2 : ∃ (q : Σ k, Fin (i k)) (s : Bool),
    p = (nb a b (g q.1 * (c * b) ^ (q.2.1 + 1)) s : G)
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨h1, fun q s h => h2 ⟨q, s, h⟩⟩)

omit C in
lemma Inner.mul_b {x : G} : Inner b c g i (x * b) ↔ Inner b c g i x := by
  have : ∀ x, Inner b c g i x → Inner b c g i (x * b) := by
    rintro x ⟨k, j, h0, hj, rfl | rfl⟩
    exacts [⟨k, j, h0, hj, Or.inr rfl⟩, ⟨k, j, h0, hj, Or.inl (H.bb _)⟩]
  refine ⟨fun h => ?_, this x⟩
  have := this _ h
  rwa [H.bb] at this

omit C in
lemma Inner.inC {x : G} (h : Inner b c g i x) : InC b c g i x := by
  obtain ⟨k, j, h0, hj, rfl | rfl⟩ := h
  · exact ⟨k, j, hj, Or.inl rfl⟩
  · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact ⟨k, l, by omega, Or.inr (pow_b H _ _)⟩

/-- the vertex of an inner element -/
lemma ver_inner {x : G} {k : ZMod L} {j : ℕ} (hj : j < i k)
    (hx : x = g k * (c * b) ^ (j + 1) ∨ x = g k * (c * b) ^ (j + 1) * b) :
    (ver f x : Ver a b c D g i neg Z) = Sum.inr (Sum.inl ⟨k, j, hj⟩) := by
  have h : Inner b c g i x := ⟨k, j + 1, by omega, hj, hx⟩
  unfold ver rep
  rw [ite_eq_left h]
  rcases hx with rfl | rfl
  · exact lab_pair H C f ⟨k, j, hj⟩ false
  · exact lab_pair H C f ⟨k, j, hj⟩ true

omit H C in
lemma ver_not {x : G} (h : ¬ Inner b c g i x) :
    (ver f x : Ver a b c D g i neg Z) = lab f (x : G ⧸ D) := by
  unfold ver rep; rw [ite_eq_right h]

/-- the vertex of an element of an exploded hexagon -/
lemma ver_hex {x : G} {k : ZMod L} {j : ℕ} (hj : j < i k)
    (hx' : hx a b x = hx a b (g k * (c * b) ^ (j + 1))) :
    (ver f x : Ver a b c D g i neg Z) = Sum.inr (Sum.inl ⟨k, j, hj⟩) := by
  rcases hx_pts H hx' with h | ⟨s, h⟩
  · exact ver_inner H C f hj h
  · rw [ver_not f, h]
    · exact lab_pair H C f ⟨k, j, hj⟩ s
    · intro h1
      obtain ⟨l, hl⟩ := InC.on H C (Inner.inC H h1)
      exact pair_off H C (Nat.succ_pos j) hj s (Or.inl ⟨l, h ▸ hl⟩)

/-- the vertex of the other changed elements -/
lemma ver_long {x : G} (h : InC b c g i x ∨ InB a b c g i neg x)
    (hx' : ∀ k j, j < i k → hx a b x ≠ hx a b (g k * (c * b) ^ (j + 1))) :
    ¬ Inner b c g i x ∧ OnC a b c D g i neg (x : G ⧸ D) := by
  have h1 : ¬ Inner b c g i x := by
    rintro ⟨k, j, h0, hj, h1⟩
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    refine hx' k l (by omega) ?_
    rcases h1 with rfl | rfl <;> simp only [hx_b H]
  refine ⟨h1, ?_⟩
  rcases h with h | h
  · exact Or.inl (InC.on H C h)
  · obtain ⟨u, hu, h2, h3⟩ := InB.pt H C h
    rcases Cut.cases H C hu with ⟨k, j, s, h0, hj, h4, h5, h6⟩ | ⟨k, h4, rfl⟩
    · obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      refine absurd ?_ (hx' k l (by omega))
      rw [← h5]
      rcases h3 with rfl | rfl <;> simp only [hx_b H]
    · exact Or.inr ⟨k, h4, h2⟩

/-- An edge joins elements of one vertex, or two elements of the long cycle. -/
lemma ver_adj {x y : G} (h : (fac a b c (col0 a b c g i neg)).Adj x y) :
    (ver f x : Ver a b c D g i neg Z) = ver f y ∨
      ∃ z z', (ver f x : Ver a b c D g i neg Z) = Sum.inl z ∧
        (ver f y : Ver a b c D g i neg Z) = Sum.inl z' := by
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with rfl | rfl | rfl
  · have h3 : InC b c g i x ∨ InB s b c g i neg x := by
      by_contra h3
      push Not at h3
      exact h1 (col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, ∃ _ : j < i k, hx s b x = hx s b (g k * (c * b) ^ (j + 1))
    · obtain ⟨k, j, hj, h4⟩ := h4
      left
      rw [ver_hex H C f hj h4, ver_hex H C f hj (by rw [hx_a H, h4])]
    · push Not at h4
      have h5 := ver_long H C h3 h4
      have h6 := ver_long H C (act_a H C h3) (by simpa only [hx_a H] using h4)
      exact Or.inr ⟨_, _, by rw [ver_not f h5.1, lab_on f h5.2], by rw [ver_not f h6.1, lab_on f h6.2]⟩
  · left
    by_cases hI : Inner s c g i x
    · obtain ⟨k, j, h0, hj, hx⟩ := hI
      obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
      rw [ver_inner H C f (by omega) hx, ver_inner H C f (k := k) (j := l) (by omega)]
      rcases hx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (H.bb _)
    · rw [ver_not f hI, ver_not f fun h => hI ((Inner.mul_b H).1 h), H.pb]
  · left
    rw [ver_not f fun h => h1 (col_c H C (Inner.inC H h)).symm,
      ver_not f fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H]

lemma ver_reach {x y : G} (h : (fac a b c (col0 a b c g i neg)).Reachable x y) :
    (ver f x : Ver a b c D g i neg Z) = ver f y ∨
      ∃ z z', (ver f x : Ver a b c D g i neg Z) = Sum.inl z ∧
        (ver f y : Ver a b c D g i neg Z) = Sum.inl z' := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Or.inl rfl
  | cons h _ ih =>
    rcases ver_adj H C f h with h1 | ⟨z, z', h1, h2⟩
    · rwa [h1]
    · right
      rcases ih with h3 | ⟨z₂, z₂', h3, h4⟩
      · exact ⟨z, z', h1, by rw [← h3, h2]⟩
      · exact ⟨z, z₂', h1, h4⟩

end

end OddOrders
