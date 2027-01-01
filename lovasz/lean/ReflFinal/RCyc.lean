import ReflFinal.RCurve
import Dense.RingCyc
import Dense.RingPair

/-! The cycles of the 2-factor: each one is that of the curve, or it has a cut edge with a long run
behind it, or it is an ordinary point. -/

namespace ReflFinal

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc Rx Ord iC iB)
open TheoremD hiding Good Good.const Good.connected
open EvenFull
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n M : ℕ}
  {od : ℕ → Prop}

/-- A cut edge with a long run behind it. -/
def Fat (od : ℕ → Prop) (j : ℕ) (s : Bool) : Prop := s = false ∨ ¬ od j

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y n M od) [Finite G]
include H xa xb xc R

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g (fun _ => y - 1) x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (R.cv H) (Inner.inC H h')
  exact h l hl

include I

/-- A part of a point without cut edges. -/
lemma run {u : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) {N : ℕ}
    (hn : ∀ d, 0 < d → d < N → ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ d))
    {l : ℕ} (hl : l < N) : Rx a b c g y u (u * (c * b) ^ l) ∧ Rx a b c g y u (u * (c * b) ^ l * c) := by
  have C := R.cv H
  have sg : ∀ {v}, Cut a b c g (fun _ => y - 1) (fun _ => False) v → χ v = 1 := by
    intro v hv
    obtain ⟨k, j, s, -, -, rfl⟩ := cut_Uc' H R hv
    exact chi_Uc' H xa xb xc R _ _ _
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
lemma run_fat {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) (hf : Fat od j s) {l : ℕ}
    (hl : l + y ≤ n) (hl' : l + n + y ≤ M) :
    Rx a b c g y (Uc a b c g k j s) (Uc a b c g k j s * (c * b) ^ l) := by
  refine (run H I xa xb xc R (Uc_cut' H R s h0 hj) (N := l + 1)
    (fun d d0 d1 h => ?_) (l := l) (by omega)).1
  obtain ⟨k', j', s', h0', hj', e⟩ := cut_Uc' H R h
  exact R.ct k k' j j' d s s' h0 hj h0' hj' d0 (by omega) (by omega) hf e

/-- A cut edge with the end of the run before it. -/
lemma before {u v : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) {N : ℕ} (n0 : 0 < N)
    (hn : ∀ d, 0 < d → d < N → ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ d))
    (hv : v = u * (c * b) ^ N) : Rx a b c g y (v * b) u := by
  obtain ⟨N, rfl⟩ : ∃ n', N = n' + 1 := ⟨N - 1, by omega⟩
  rw [hv, pow_b H]
  exact (run H I xa xb xc R hu hn (l := N) (by omega)).2.symm

/-- The end of the run before a cut edge is a cut edge. -/
lemma prev_cut {u : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) :
    ∃ v, Cut a b c g (fun _ => y - 1) (fun _ => False) v ∧ (v : G ⧸ D) = u ∧
      Rx a b c g y (u * b) v := by
  have m0 := orderOf_pos (c * b)
  let P : ℕ → Prop := fun l => l < orderOf (c * b) ∧
    Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ l)
  have hP : P (Nat.findGreatest P (orderOf (c * b))) :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le _) ⟨m0, by rwa [pow_zero, mul_one]⟩
  set l := Nat.findGreatest P (orderOf (c * b)) with hl
  refine ⟨_, hP.2, p_pow H _ _, before H I xa xb xc R hP.2 (N := orderOf (c * b) - l)
    (by have := hP.1; omega) (fun d d0 d1 h => ?_) ?_⟩
  · refine Nat.findGreatest_is_greatest (P := P) (n := orderOf (c * b)) (k := l + d) (by omega) (by omega)
      ⟨by omega, ?_⟩
    rwa [pow_add, ← mul_assoc]
  · rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hP.1.le, pow_orderOf_eq_one, mul_one]

/-- Over a band. -/
lemma cross {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < y) :
    Rx a b c g y (Uc a b c g k j true) (Uc a b c g k j false * b) := by
  have h := (band_ends H I xa xb xc (R.cv H) (k := k) h0 (by omega : j ≤ y - 1)).2.1
  have e1 : Uc a b c g k j true = g k * (c * b) ^ j * b * a := by simp [Uc, W, mul_assoc]
  have e2 : Uc a b c g k j false * b = g k * (c * b) ^ j * a := by
    have : Uc a b c g k j false = g k * (c * b) ^ j * a * b := by simp [Uc, W, mul_assoc]
    rw [this, H.bb]
  rw [e1, e2]; exact h.symm

/-- Over a band, the other end. -/
lemma cross' {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < y) (s : Bool) :
    Rx a b c g y (Uc a b c g k j s) (Uc a b c g k j (!s) * b) := by
  cases s
  · have h := (band_ends H I xa xb xc (R.cv H) (k := k) h0 (by omega : j ≤ y - 1)).2.2
    have e1 : Uc a b c g k j false = g k * (c * b) ^ j * a * b := by simp [Uc, W, mul_assoc]
    have e2 : Uc a b c g k j (!false) * b = g k * (c * b) ^ j * b * a * b := by simp [Uc, W, mul_assoc]
    rw [e1, e2]; exact h
  · exact cross H I xa xb xc R h0 hj

/-- **Two cut edges on each cycle**: there is another cut edge on the cycle of a cut edge. -/
lemma partner {k : ZMod 3} {j : ℕ} (s : Bool) (h0 : 0 < j) (hj : j < y) :
    ∃ k' j' s', 0 < j' ∧ j' < y ∧ (k', j', s') ≠ (k, j, s) ∧
      Rx a b c g y (Uc a b c g k j s) (Uc a b c g k' j' s') := by
  obtain ⟨v, hv, h1, h2⟩ := prev_cut H I xa xb xc R (Uc_cut' H R (k := k) (!s) h0 hj)
  obtain ⟨k', j', s', h0', hj', rfl⟩ := cut_Uc' H R hv
  refine ⟨k', j', s', h0', hj', fun h => ?_, (cross' H I xa xb xc R h0 hj s).trans h2⟩
  simp only [Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3⟩ := h
  rw [e1, e2, e3] at h1
  have := (Uc_same' H R hj hj h1).2
  cases s <;> simp at this

/-- **The cycle of a cut edge** contains a fat one. -/
lemma cut_fat {k : ZMod 3} {j : ℕ} {s : Bool} (h0 : 0 < j) (hj : j < y) :
    ∃ k' j' s', 0 < j' ∧ j' < y ∧ Fat od j' s' ∧
      Rx a b c g y (Uc a b c g k j s) (Uc a b c g k' j' s') := by
  by_cases hf : Fat od j s
  · exact ⟨k, j, s, h0, hj, hf, .refl _⟩
  unfold Fat at hf
  push Not at hf
  obtain ⟨hs, ho⟩ := hf
  obtain rfl : s = true := by simpa using hs
  obtain ⟨v, hv, h1, h2⟩ := prev_cut H I xa xb xc R (Uc_cut' H R (k := k) false h0 hj)
  obtain ⟨k', j', s', h0', hj', rfl⟩ := cut_Uc' H R hv
  refine ⟨k', j', s', h0', hj', ?_, (cross H I xa xb xc R h0 hj).trans h2⟩
  by_contra hf
  unfold Fat at hf
  push Not at hf
  obtain ⟨hs', ho'⟩ := hf
  obtain rfl : s' = true := by simpa using hs'
  have key : j + j' = y := by
    rcases t3 k k' with rfl | rfl | rfl
    · exact absurd (Uc_same' H R hj' hj h1).2 (by decide)
    · exact R.mt _ _ _ _ _ hj hj' h0' h1.symm
    · have := R.mt (k + 2) _ _ _ _ hj' hj h0 (by rw [(t1 k).2.2.2.2]; exact h1)
      omega
  refine R.nr j ho ?_
  rwa [show y - j = j' by omega]

/-! ### The curve -/

lemma curve_P (k : ZMod 3) : Rx a b c g y (g 0) (g k) := by
  have C := R.cv H
  have h1 : ∀ k, Rx a b c g y (g k) (g (k + 1)) := fun k => by
    rw [R.B.next k (by simp)]; exact to_nxt H I xa xb xc C k
  rcases t3 0 k with rfl | rfl | rfl
  · exact .refl _
  · exact h1 0
  · have := (h1 0).trans (h1 (0 + 1))
    rwa [(t1 0).2.2.2.1] at this

/-- The long run of the curve at `P_0`. -/
lemma curve_run {l : ℕ} (hl : y < l) (hl' : l < orderOf (c * b)) :
    Rx a b c g y (g 0) (g 0 * (c * b) ^ l) := by
  refine ShortChains.full_P H I xa xb xc (R.cv H) (p_pow H _ _) ?_
  rintro ⟨k, j, h0, hj, h⟩
  have hj : j ≤ y - 1 := hj
  obtain rfl : 0 = k := by
    refine R.B.inj _ _ ?_
    rcases h with h | h <;> have := congrArg (fun x : G => (x : G ⧸ D)) h <;>
      simpa only [H.pb, p_pow H] using this
  rcases h with h | h
  · have := pow_inj hl' (by omega) h; omega
  · have := congrArg χ h
    rw [chi_b xb, chi_pow xb xc, chi_pow xb xc, R.B.sign] at this
    exact absurd this (by decide)

/-! ### Which points a cycle meets -/

/-- Each element is on the cycle of an element of its point that is not inner. -/
lemma rep_reach (x : G) : ∃ z : G, ¬ Inner b c g (fun _ => y - 1) z ∧ (z : G ⧸ D) = rep a b c D g (fun _ => y - 1) x ∧
    Rx a b c g y x z := by
  by_cases h : Inner b c g (fun _ => y - 1) x
  · refine ⟨x * a, ?_, (rep_inner h).symm, step_a H I (R.cv H) (Or.inl (Inner.inC H h))⟩
    obtain ⟨k, j, h0, hj, h1⟩ := h
    refine not_inner H xa xb xc R fun l => ?_
    rcases h1 with rfl | rfl
    exacts [(R.cv H).nbP k j h0 hj false l, (R.cv H).nbP k j h0 hj true l]
  · exact ⟨x, h, (rep_not h).symm, .refl _⟩

/-- From an element of a point with a cut edge one comes to an end of a cut edge. -/
lemma to_cut {u x : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) (hx' : (x : G ⧸ D) = u) :
    ∃ v, Cut a b c g (fun _ => y - 1) (fun _ => False) v ∧ (v : G ⧸ D) = u ∧ (Rx a b c g y x v ∨ Rx a b c g y x (v * b)) := by
  have C := R.cv H
  have hC : ∀ z : G, (z : G ⧸ D) = u → ¬ iC b c g y z := by
    intro z hy h'
    obtain ⟨k, hk⟩ := InC.on H C h'
    exact Cut.not_P H C hu k (hy.symm.trans hk)
  have key : ∀ j : ℕ, ∃ v, Cut a b c g (fun _ => y - 1) (fun _ => False) v ∧ (v : G ⧸ D) = u ∧
      (Rx a b c g y (u * (c * b) ^ j) v ∨ Rx a b c g y (u * (c * b) ^ j) (v * b)) := by
    intro j
    induction j with
    | zero => exact ⟨u, hu, rfl, Or.inl (by rw [pow_zero, mul_one])⟩
    | succ j ih =>
      by_cases h : iB a b c g y (u * (c * b) ^ (j + 1))
      · obtain ⟨v, hv, h1, h2⟩ := InB.pt H C h
        refine ⟨v, hv, by rw [← h1, p_pow H], ?_⟩
        rcases h2 with h2 | h2 <;> rw [h2]
        exacts [Or.inl (.refl _), Or.inr (.refl _)]
      · obtain ⟨v, hv, h1, h2⟩ := ih
        have e1 := step_b H I C h
        rw [pow_b H] at e1
        have e2 := (step_c H I C (hC _ (p_pow H u j))).symm
        exact ⟨v, hv, h1, h2.imp (fun h => (e1.trans e2).trans h) fun h => (e1.trans e2).trans h⟩
  obtain ⟨j, hj, rfl | rfl⟩ := mem_coset H hx'
  · exact key j
  · obtain ⟨v, hv, h1, h2⟩ := key j
    have e2 := (step_c H I C (hC _ (p_pow H u j))).symm
    exact ⟨v, hv, h1, h2.imp (fun h => e2.trans h) fun h => e2.trans h⟩

/-- All elements of an ordinary point are on one cycle. -/
lemma ord_full {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (hx' : (x' : G ⧸ D) = x) :
    Rx a b c g y x x' :=
  full_heal H I xa xb xc (R.cv H) h.1 (fun v hv hv' => by
    obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc' H R hv
    exact absurd hv'.symm (h.2 k j s h0 hj)) hx'

/-- **Every cycle** is that of the curve, or it has a fat cut edge, or it is an ordinary point. -/
theorem cyc_cases (x : G) : Rx a b c g y x (g 0) ∨
    (∃ k' j' s', 0 < j' ∧ j' < y ∧ Fat od j' s' ∧ Rx a b c g y x (Uc a b c g k' j' s')) ∨
    ∃ x' : G, Ord a b c D g y (x' : G ⧸ D) ∧ Rx a b c g y x x' := by
  have C := R.cv H
  obtain ⟨z, z1, -, z3⟩ := rep_reach H I xa xb xc R x
  by_cases hP : ∃ k, (z : G ⧸ D) = g k
  · obtain ⟨k, hk⟩ := hP
    exact Or.inl ((z3.trans (ShortChains.full_P H I xa xb xc C hk z1).symm).trans
      (curve_P H I xa xb xc R k).symm)
  right
  by_cases ho : Ord a b c D g y (z : G ⧸ D)
  · exact Or.inr ⟨z, ho, z3⟩
  left
  obtain ⟨k, j, s, h0, hj, h⟩ : ∃ k j s, 0 < j ∧ j < y ∧ (z : G ⧸ D) = Uc a b c g k j s := by
    unfold Dense.Ord at ho
    push Not at ho hP
    exact ho hP
  obtain ⟨v, hv, -, h1⟩ := to_cut H I xa xb xc R (Uc_cut' H R s h0 hj) h
  obtain ⟨v', hv', h2⟩ : ∃ v', Cut a b c g (fun _ => y - 1) (fun _ => False) v' ∧ Rx a b c g y x v' := by
    rcases h1 with h1 | h1
    · exact ⟨v, hv, z3.trans h1⟩
    · obtain ⟨v', hv', -, h2⟩ := prev_cut H I xa xb xc R hv
      exact ⟨v', hv', (z3.trans h1).trans h2⟩
  obtain ⟨k', j', s', h0', hj', rfl⟩ := cut_Uc' H R hv'
  obtain ⟨k₁, j₁, s₁, e1, e2, e3, e4⟩ := cut_fat H I xa xb xc R (k := k') (s := s') h0' hj'
  exact ⟨k₁, j₁, s₁, e1, e2, e3, h2.trans e4⟩

omit I in
/-- The cycle of an ordinary point stays there. -/
lemma ord_eq {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (hr : Rx a b c g y x x') :
    (x' : G ⧸ D) = x := by
  have C := R.cv H
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons u v w h1 _ ih =>
    have e : (v : G ⧸ D) = u := by
      obtain ⟨s, hs, rfl, h2, -⟩ := Invs.adj_iff h1
      rcases hs with rfl | rfl | rfl
      · refine absurd ?_ h2
        refine (ShortChains.col_a (fun h3 => ?_) (fun h3 => ?_)).symm
        · obtain ⟨k, hk⟩ := InC.on H C h3
          exact h.1 k hk
        · obtain ⟨u', hu', h4, -⟩ := InB.pt H C h3
          obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc' H R hu'
          exact h.2 k j s h0 hj h4
      · exact H.pb _
      · exact pc H _
    rw [ih (by rw [e]; exact h), e]

end

end ReflFinal
