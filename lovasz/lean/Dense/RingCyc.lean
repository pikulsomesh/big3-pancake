import Dense.RingBand
import ShortChains.Special
import SmallTurns.Choice

/-! The cycles of the 2-factor of a pure chain with the least even value: runs between the cut edges
of a point, and the points of a cycle. -/

namespace Dense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y : ℕ}

/-- Reachable in the 2-factor. -/
abbrev Rx (a b c : G) (g : ZMod 3 → G) (y : ℕ) (x x' : G) : Prop :=
  Re a b c g (fun _ => y - 1) (fun _ => False) x x'

/-- A point off the curve and in no band. -/
def Ord (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (p : G ⧸ D) : Prop :=
  (∀ k, p ≠ g k) ∧ ∀ k j s, 0 < j → j < y → p ≠ (Uc a b c g k j s : G)

/-- A cut edge with a long run behind it. -/
def Fat (a b c : G) (y j : ℕ) (s : Bool) : Prop := s = false ∨ ¬ Od a b c y j

/-- A set of points off the curve that contains both ends of each band that it meets. -/
def Clo (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) (A : Set (G ⧸ D)) : Prop :=
  ∀ p ∈ A, (∀ k, p ≠ g k) ∧ ∀ k j s, 0 < j → j < y → p = (Uc a b c g k j s : G) →
    ((Uc a b c g k j (!s) : G) : G ⧸ D) ∈ A

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (R : Rg a b c D χ g y) [Finite G]
include H xa xb xc T R

/-- The other cut edge at the point of a cut edge. -/
lemma cut_at {k : ZMod 3} {j d : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) (d0 : 0 < d)
    (d1 : d < orderOf (c * b))
    (h : Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s * (c * b) ^ d)) :
    (s = false ∧ Od a b c y (y - j) ∧ d = orderOf (c * b) - (y - j)) ∨
      (s = true ∧ Od a b c y j ∧ d = j) := by
  have t := R.big
  obtain ⟨k', j', s', h0', hj', e⟩ := cut_Uc H xa xb xc T R h
  have hp : ((Uc a b c g k j s : G) : G ⧸ D) = Uc a b c g k' j' s' := by rw [← e, p_pow H]
  rcases t3 k k' with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Uc_same H xa xb xc T R h0 hj h0' hj' hp
    have := pow_inj (u := Uc a b c g k' j s) d1 (l := 0) (by omega) (by rw [e, pow_zero, mul_one])
    omega
  · obtain ⟨rfl, rfl, h1, h2⟩ := Uc_next H xa xb xc T R h0 hj h0' hj' hp
    obtain rfl : j' = y - j := by omega
    refine Or.inl ⟨rfl, h2, ?_⟩
    have h3 := ring_eq H R k h2
    rw [show y - (y - j) = j by omega] at h3
    rw [h3, mul_assoc, ← pow_add] at e
    rcases Nat.lt_or_ge (y - j + d) (orderOf (c * b)) with h4 | h4
    · have := pow_inj (b := b) (c := c) (u := Uc a b c g (k + 1) (y - j) true) (l := 0) h4 (by omega) (by rw [e, pow_zero, mul_one])
      omega
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h4
      rw [hn, pow_add, pow_orderOf_eq_one, one_mul] at e
      have := pow_inj (b := b) (c := c) (u := Uc a b c g (k + 1) (y - j) true) (j := n) (l := 0) (by omega) (by omega) (by rw [e, pow_zero, mul_one])
      omega
  · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k + 2, (t1 k).2.2.2.2.symm⟩
    have ek := (show ∀ k₀ : ZMod 3, k₀ + 1 + 2 = k₀ by decide) k₀
    rw [ek] at hp e
    obtain ⟨rfl, rfl, h1, h2⟩ := Uc_next H xa xb xc T R h0' hj' h0 hj hp.symm
    obtain rfl : j' = y - j := by omega
    refine Or.inr ⟨rfl, h2, ?_⟩
    rw [ring_eq H R k₀ h2] at e
    exact pow_inj d1 (by omega) e

include I

/-- A part of a point without cut edges. -/
lemma run {u : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) {n : ℕ}
    (hn : ∀ d, 0 < d → d < n → ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ d))
    {l : ℕ} (hl : l < n) : Rx a b c g y u (u * (c * b) ^ l) ∧ Rx a b c g y u (u * (c * b) ^ l * c) := by
  have C := R.B.cv3 H xb xc T
  have sg : ∀ {v}, Cut a b c g (fun _ => y - 1) (fun _ => False) v → χ v = 1 := by
    intro v hv
    obtain ⟨k, j, s, -, -, rfl⟩ := cut_Uc H xa xb xc T R hv
    exact chi_Uc H xa xb R xc _ _ _
  refine arc H I C (fun j _ h => ?_) (fun j hj => step_b H I C fun h => ?_) hl
  · obtain ⟨k, hk⟩ := InC.on H C h
    exact Cut.not_P H C hu k (by rw [← hk, p_pow H])
  · obtain ⟨v, hv, -, h2⟩ := InB.pt H C h
    rcases h2 with h2 | h2
    · have := congrArg χ h2
      rw [map_mul, chi_pow xb xc, xc, sg hu, sg hv] at this
      exact absurd this (by decide)
    · rw [← pow_b H] at h2
      exact hn (j + 1) (by omega) hj (mul_right_cancel h2 ▸ hv)

/-- The long run behind a fat cut edge. -/
lemma run_fat {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) (hf : Fat a b c y j s) {l : ℕ}
    (hl : l + y < orderOf (c * b)) : Rx a b c g y (Uc a b c g k j s) (Uc a b c g k j s * (c * b) ^ l) := by
  refine (run H I xa xb xc T R (Uc_cut H xa xb xc T R s h0 hj) (n := orderOf (c * b) - y)
    (fun d d0 d1 h => ?_) (l := l) (by omega)).1
  rcases cut_at H xa xb xc T R h0 hj d0 (by omega) h with ⟨-, -, h1⟩ | ⟨h1, h2, h3⟩
  · omega
  · rcases hf with hf | hf
    · rw [hf] at h1; cases h1
    · exact hf h2

/-- The short run. -/
lemma run_thin {k : ZMod 3} {j : ℕ} (hj : Od a b c y j) {l : ℕ} (hl : l < j) :
    Rx a b c g y (Uc a b c g k j true) (Uc a b c g k j true * (c * b) ^ l) := by
  have t := R.big
  have := hj.2.1
  refine (run H I xa xb xc T R (Uc_cut H xa xb xc T R true hj.1 hj.2.1) (n := j)
    (fun d d0 d1 h => ?_) hl).1
  rcases cut_at H xa xb xc T R hj.1 hj.2.1 d0 (by omega) h with ⟨h1, -⟩ | ⟨-, -, h3⟩
  · cases h1
  · omega

/-- A cut edge with the end of the run before it. -/
lemma before {u v : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) {n : ℕ} (n0 : 0 < n)
    (hn : ∀ d, 0 < d → d < n → ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ d))
    (hv : v = u * (c * b) ^ n) : Rx a b c g y (v * b) u := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [hv, pow_b H]
  exact (run H I xa xb xc T R hu hn (l := n) (by omega)).2.symm

/-- The end of the run before a cut edge: the four cases. -/
lemma prev_cut {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) :
    (Od a b c y (y - j) → Rx a b c g y (Uc a b c g k j false * b) (Uc a b c g (k + 1) (y - j) true)) ∧
    (¬ Od a b c y (y - j) → Rx a b c g y (Uc a b c g k j false * b) (Uc a b c g k j false)) ∧
    ∃ v, Cut a b c g (fun _ => y - 1) (fun _ => False) v ∧
      ((v : G) : G ⧸ D) = Uc a b c g k j s ∧ Rx a b c g y (Uc a b c g k j s * b) v := by
  have t := R.big
  have cu : ∀ s, Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s) :=
    fun s => Uc_cut H xa xb xc T R s h0 hj
  have full : ∀ s, (∀ d, 0 < d → d < orderOf (c * b) →
      ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (Uc a b c g k j s * (c * b) ^ d)) →
      Rx a b c g y (Uc a b c g k j s * b) (Uc a b c g k j s) := fun s h =>
    before H I xa xb xc T R (cu s) (by omega) h (by rw [pow_orderOf_eq_one, mul_one])
  have p1 : Od a b c y (y - j) →
      Rx a b c g y (Uc a b c g k j false * b) (Uc a b c g (k + 1) (y - j) true) := fun h => by
    refine before H I xa xb xc T R (Uc_cut H xa xb xc T R true h.1 h.2.1) h.1 (fun d d0 d1 h' => ?_)
      (by have := ring_eq H R k h; rwa [show y - (y - j) = j by omega] at this)
    rcases cut_at H xa xb xc T R h.1 h.2.1 d0 (by omega) h' with ⟨h1, -⟩ | ⟨-, -, h3⟩
    · cases h1
    · omega
  have p2 : ¬ Od a b c y (y - j) → Rx a b c g y (Uc a b c g k j false * b) (Uc a b c g k j false) :=
    fun h => full false fun d d0 d1 h' => by
      rcases cut_at H xa xb xc T R h0 hj d0 d1 h' with ⟨-, h2, -⟩ | ⟨h1, -⟩
      · exact h h2
      · cases h1
  refine ⟨p1, p2, ?_⟩
  cases s
  · by_cases h : Od a b c y (y - j)
    · refine ⟨_, Uc_cut H xa xb xc T R true h.1 h.2.1, ?_, p1 h⟩
      have := ring_eq H R k h
      rw [show y - (y - j) = j by omega] at this
      rw [this, p_pow H]
    · exact ⟨_, cu false, rfl, p2 h⟩
  · by_cases h : Od a b c y j
    · obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k + 2, (t1 k).2.2.2.2.symm⟩
      have e := ring_eq H R k₀ h
      refine ⟨_, Uc_cut H xa xb xc T R false (k := k₀) (j := y - j) (by omega) (by omega), by
        rw [e, p_pow H], ?_⟩
      refine before H I xa xb xc T R (Uc_cut H xa xb xc T R false (by omega) (by omega))
        (n := orderOf (c * b) - j) (by omega) (fun d d0 d1 h' => ?_) ?_
      · rcases cut_at H xa xb xc T R (by omega) (by omega) d0 (by omega) h' with ⟨-, -, h3⟩ | ⟨h1, -⟩
        · omega
        · cases h1
      · rw [e, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), pow_orderOf_eq_one, mul_one]
    · refine ⟨_, cu true, rfl, full true fun d d0 d1 h' => ?_⟩
      rcases cut_at H xa xb xc T R h0 hj d0 d1 h' with ⟨h1, -⟩ | ⟨-, h2, -⟩
      · cases h1
      · exact h h2

/-- Over a band. -/
lemma cross {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < y) :
    Rx a b c g y (Uc a b c g k j true) (Uc a b c g k j false * b) := by
  have h := (band_ends H I xa xb xc (R.B.cv3 H xb xc T) (k := k) h0 (by omega : j ≤ y - 1)).2.1
  have e1 : Uc a b c g k j true = g k * (c * b) ^ j * b * a := by simp [Uc, W, mul_assoc]
  have e2 : Uc a b c g k j false * b = g k * (c * b) ^ j * a := by
    have : Uc a b c g k j false = g k * (c * b) ^ j * a * b := by simp [Uc, W, mul_assoc]
    rw [this, H.bb]
  rw [e1, e2]; exact h.symm

/-- **The cycle of a cut edge** contains a fat one, or it is a short cycle of a ring. -/
lemma cut_cases (q : ZMod 3) {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) :
    (∃ k' j' s', 0 < j' ∧ j' < y ∧ Fat a b c y j' s' ∧
      Rx a b c g y (Uc a b c g k j s) (Uc a b c g k' j' s')) ∨
    ∃ κ, Od a b c y κ ∧ Od a b c y (y - κ) ∧ y ≤ 2 * κ ∧
      Rx a b c g y (Uc a b c g k j s) (Uc a b c g (q + 1) κ true) := by
  by_cases hf : Fat a b c y j s
  · exact Or.inl ⟨k, j, s, h0, hj, hf, .refl _⟩
  unfold Fat at hf
  push Not at hf
  obtain ⟨hs, ho⟩ := hf
  obtain rfl : s = true := by simpa using hs
  by_cases ho' : Od a b c y (y - j)
  swap
  · exact Or.inl ⟨k, j, false, h0, hj, Or.inl rfl, (cross H I xa xb xc T R h0 hj).trans
      ((prev_cut H I xa xb xc T R (s := true) h0 hj).2.1 ho')⟩
  right
  have st : ∀ k {j}, Od a b c y j → Od a b c y (y - j) →
      Rx a b c g y (Uc a b c g k j true) (Uc a b c g (k + 1) (y - j) true) := fun k j h h' =>
    (cross H I xa xb xc T R h.1 h.2.1).trans
      ((prev_cut H I xa xb xc T R (s := true) h.1 h.2.1).1 h')
  have st2 : ∀ k {j}, Od a b c y j → Od a b c y (y - j) →
      Rx a b c g y (Uc a b c g k j true) (Uc a b c g (k + 2) j true) := fun k j h h' => by
    have h1 := h.2.1
    have h2 := st (k + 1) h' (by rwa [show y - (y - j) = j by omega])
    rw [show y - (y - j) = j by omega, (t1 k).2.2.2.1] at h2
    exact (st k h h').trans h2
  have all : ∀ k k' {j}, Od a b c y j → Od a b c y (y - j) →
      Rx a b c g y (Uc a b c g k j true) (Uc a b c g k' j true) := fun k k' j h h' => by
    rcases t3 k k' with rfl | rfl | rfl
    · exact .refl _
    · have h2 := (st2 k h h').trans (st2 (k + 2) h h')
      rwa [(show ∀ k : ZMod 3, k + 2 + 2 = k + 1 by decide) k] at h2
    · exact st2 k h h'
  rcases Nat.lt_or_ge (2 * j) y with h | h
  · refine ⟨y - j, ho', by rwa [show y - (y - j) = j by omega], by omega, ?_⟩
    exact (st k ho ho').trans (all _ _ ho' (by rwa [show y - (y - j) = j by omega]))
  · exact ⟨j, ho, ho', h, all _ _ ho ho'⟩

/-! ### The curve -/

lemma curve_P (k : ZMod 3) : Rx a b c g y (g 0) (g k) := by
  have C := R.B.cv3 H xb xc T
  have h1 : ∀ k, Rx a b c g y (g k) (g (k + 1)) := fun k => by
    rw [R.B.next k (by simp)]; exact to_nxt H I xa xb xc C k
  rcases t3 0 k with rfl | rfl | rfl
  · exact .refl _
  · exact h1 0
  · have := (h1 0).trans (h1 (0 + 1))
    rwa [(t1 0).2.2.2.1] at this

/-- The long run of the curve at `P_0`. -/
lemma curve_run {l : ℕ} (hl : y < l) (hl' : l < orderOf (c * b)) :
    Rx a b c g y (g 0) (g 0 * (c * b) ^ l) :=
  ShortChains.full_P H I xa xb xc (R.B.cv3 H xb xc T) (p_pow H _ _)
    (behind_inner H xb xc T R.B (by have := R.y2; omega) hl')

/-! ### Which points a cycle meets -/

/-- All elements of an ordinary point are on one cycle. -/
lemma ord_full {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (hx' : (x' : G ⧸ D) = x) :
    Rx a b c g y x x' :=
  full_heal H I xa xb xc (R.B.cv3 H xb xc T) h.1 (fun v hv hv' => by
    obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc T R hv
    exact absurd hv'.symm (h.2 k j s h0 hj)) hx'

/-- **Every cycle** is that of the curve, or it has a fat cut edge, or it is a short cycle of a ring,
or an ordinary point. -/
theorem cyc_cases (q : ZMod 3) (x : G) : Rx a b c g y x (g 0) ∨
    (∃ k' j' s', 0 < j' ∧ j' < y ∧ Fat a b c y j' s' ∧ Rx a b c g y x (Uc a b c g k' j' s')) ∨
    (∃ κ, Od a b c y κ ∧ Od a b c y (y - κ) ∧ y ≤ 2 * κ ∧
      Rx a b c g y x (Uc a b c g (q + 1) κ true)) ∨
    ∃ x' : G, Ord a b c D g y (x' : G ⧸ D) ∧ Rx a b c g y x x' := by
  have C := R.B.cv3 H xb xc T
  obtain ⟨z, z1, -, z3⟩ := rep_reach H I xa xb xc T R.B x
  by_cases hP : ∃ k, (z : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := hP
    exact Or.inl ((z3.trans (ShortChains.full_P H I xa xb xc C hk z1).symm).trans
      (curve_P H I xa xb xc T R k).symm)
  right
  by_cases ho : Ord a b c D g y (z : G ⧸ D)
  · exact Or.inr (Or.inr ⟨z, ho, z3⟩)
  obtain ⟨k, j, s, h0, hj, h⟩ : ∃ k j s, 0 < j ∧ j < y ∧ (z : G ⧸ D) = Uc a b c g k j s := by
    unfold Ord at ho
    push Not at ho hP
    exact ho hP
  obtain ⟨v, hv, -, h1⟩ := to_cut H I xa xb xc T R.B (Uc_cut H xa xb xc T R s h0 hj) h
  obtain ⟨v', hv', h2⟩ : ∃ v', Cut a b c g (fun _ => y - 1) (fun _ => False) v' ∧ Rx a b c g y x v' := by
    rcases h1 with h1 | h1
    · exact ⟨v, hv, z3.trans h1⟩
    · obtain ⟨k', j', s', h0', hj', rfl⟩ := cut_Uc H xa xb xc T R hv
      obtain ⟨v', hv', -, h2⟩ := (prev_cut H I xa xb xc T R (k := k') (s := s') h0' hj').2.2
      exact ⟨v', hv', (z3.trans h1).trans h2⟩
  obtain ⟨k', j', s', h0', hj', rfl⟩ := cut_Uc H xa xb xc T R hv'
  rcases cut_cases H I xa xb xc T R q (k := k') (s := s') h0' hj' with
    ⟨k₁, j₁, s₁, e1, e2, e3, e4⟩ | ⟨κ, e1, e2, e3, e4⟩
  · exact Or.inl ⟨k₁, j₁, s₁, e1, e2, e3, h2.trans e4⟩
  · exact Or.inr (Or.inl ⟨κ, e1, e2, e3, h2.trans e4⟩)

omit I

lemma clo_adj {A : Set (G ⧸ D)} (hA : Clo a b c D g y A) {x x' : G}
    (h : (fac a b c (col0 a b c g (fun _ => y - 1) (fun _ => False))).Adj x x') :
    rep a b c D g (fun _ => y - 1) x ∈ A ↔ rep a b c D g (fun _ => y - 1) x' ∈ A := by
  have C := R.B.cv3 H xb xc T
  have hex : ∀ {x x' : G} {k : ZMod 3} {j : ℕ}, 0 < j → j ≤ y - 1 →
      hx a b x = hx a b (g k * (c * b) ^ j) → hx a b x' = hx a b (g k * (c * b) ^ j) →
      rep a b c D g (fun _ => y - 1) x ∈ A → rep a b c D g (fun _ => y - 1) x' ∈ A := by
    intro x x' k j h0 hj h1 h2 h3
    obtain ⟨s, h1⟩ := rep_hex H xb xc T R.B h0 hj h1
    obtain ⟨s', h2⟩ := rep_hex H xb xc T R.B h0 hj h2
    rw [h1] at h3
    rw [h2]
    by_cases hs : s' = s
    · subst hs; exact h3
    · obtain rfl : s' = !s := by cases s <;> cases s' <;> simp_all
      have := (hA _ h3).2 k j s h0 (by omega) (by rw [Uc, pt_W H])
      rwa [Uc, pt_W H] at this
  -- an element of the curve
  have cur : ∀ {x : G}, InC b c g (fun _ => y - 1) x ∨ InB a b c g (fun _ => y - 1) (fun _ => False) x →
      (∀ k j, 0 < j → j ≤ y - 1 → hx a b x ≠ hx a b (g k * (c * b) ^ j)) →
      rep a b c D g (fun _ => y - 1) x ∉ A := by
    intro x h h'
    have h1 : ¬ Inner b c g (fun _ => y - 1) x := by
      rintro ⟨k, j, h0, hj, h1⟩
      refine h' k j h0 hj ?_
      rcases h1 with rfl | rfl <;> simp only [hx_b H]
    rw [rep_not h1]
    rcases h with h | h
    · obtain ⟨k, hk⟩ := InC.on H C h
      exact fun h2 => (hA _ h2).1 k hk
    · obtain ⟨u, hu, -, h3⟩ := InB.pt H C h
      obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc T R hu
      refine absurd ?_ (h' k j h0 (by omega))
      rw [← hx_Uc H xa xb xc T R k j s]
      rcases h3 with rfl | rfl
      exacts [rfl, hx_b H _]
  obtain ⟨s, hs, rfl, h1, h2⟩ := Invs.adj_iff h
  rcases hs with hs | hs | hs
  · rw [hs] at h1 h2 ⊢
    have h3 : InC b c g (fun _ => y - 1) x ∨ InB a b c g (fun _ => y - 1) (fun _ => False) x := by
      by_contra h3
      push Not at h3
      exact h1 (ShortChains.col_a h3.1 h3.2).symm
    by_cases h4 : ∃ k j, 0 < j ∧ j ≤ y - 1 ∧ hx a b x = hx a b (g k * (c * b) ^ j)
    · obtain ⟨k, j, h0, hj, h4⟩ := h4
      exact ⟨hex h0 hj h4 (by rw [hx_a H, h4]), hex h0 hj (by rw [hx_a H, h4]) h4⟩
    · push Not at h4
      exact iff_of_false (cur h3 h4) (cur (act_a H C h3) (by simpa only [hx_a H] using h4))
  · rw [hs] at h1 h2 ⊢
    by_cases hI : Inner b c g (fun _ => y - 1) x
    · obtain ⟨k, j, h0, hj, hx1⟩ := hI
      have h3 : hx a b x = hx a b (g k * (c * b) ^ j) := by
        rcases hx1 with rfl | rfl <;> simp only [hx_b H]
      exact ⟨hex h0 hj h3 (by rw [hx_b H, h3]), hex h0 hj (by rw [hx_b H, h3]) h3⟩
    · rw [rep_not hI, rep_not fun h => hI ((Inner.mul_b H).1 h), H.pb]
  · rw [hs] at h1 h2 ⊢
    rw [rep_not fun h => h1 (col_c H C (Inner.inC H h)).symm,
      rep_not fun h => h2 (col_c H C (Inner.inC H h)).symm, pc H]

/-- **A cycle that meets a closed set of points stays there.** -/
theorem clo_reach {A : Set (G ⧸ D)} (hA : Clo a b c D g y A) {x x' : G} (h : Rx a b c g y x x')
    (hx' : ∀ k, (x' : G ⧸ D) ≠ g k) (hxA : (x : G ⧸ D) ∈ A) : (x' : G ⧸ D) ∈ A := by
  have key : rep a b c D g (fun _ => y - 1) x ∈ A ↔ rep a b c D g (fun _ => y - 1) x' ∈ A := by
    obtain ⟨w⟩ := h
    clear hx' hxA
    induction w with
    | nil => rfl
    | cons h _ ih => exact (clo_adj H xa xb xc T R hA h).trans ih
  rw [rep_not (not_inner H xb xc T R.B (hA _ hxA).1), rep_not (not_inner H xb xc T R.B hx')] at key
  exact key.1 hxA

/-- Two ordinary points are on different cycles. -/
lemma ord_eq {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (h' : ∀ k, (x' : G ⧸ D) ≠ g k)
    (hr : Rx a b c g y x x') : (x' : G ⧸ D) = x :=
  clo_reach H xa xb xc T R (A := {(x : G ⧸ D)}) (by
    rintro p rfl
    exact ⟨h.1, fun k j s h0 hj e => absurd e (h.2 k j s h0 hj)⟩) hr h' rfl

end

end Dense
