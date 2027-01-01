import ReflReduce.Lift
import ReflMap.Bag

/-! The cycles of the pulled back 2-factor: how far an element moves when its cycle in the quotient closes. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] {a b c : G} {φ : G →* Q} {D : Subgroup Q} {χ : Q →* ℤˣ} {r : Q} {n : ℕ}
  {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- one cycle of the pulled back 2-factor -/
abbrev Rl (a b c : G) (φ : G →* Q) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop) (x y : G) : Prop :=
  (fac a b c (pull a b c (φ a) (φ b) φ (col0 (φ a) (φ b) (φ c) g i neg))).Reachable x y

section
variable (I : Invs a b c) (H : Pts (φ a) (φ b) (φ c) D) (I' : Invs (φ a) (φ b) (φ c)) (xa : χ (φ a) = -1) (xb : χ (φ b) = -1)
  (xc : χ (φ c) = -1) (E : Fl (φ a) (φ b) (φ c) D χ r n) (R : Ring (φ a) (φ b) (φ c) D χ g i neg)
include I H I' xa xb xc E R

lemma up_a {y : G} (h : InC (φ b) (φ c) g i (φ y) ∨ InB (φ a) (φ b) (φ c) g i neg (φ y)) : Rl a b c φ g i neg y (y * a) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl (ShortChains.col0_valid H C) (by simp) ?_
  by_cases h1 : InC (φ b) (φ c) g i (φ y)
  · rw [ShortChains.col_c H C h1]; exact I'.ac
  · rw [ShortChains.col_b H C (h.resolve_left h1)]; exact I'.ab

lemma up_b {y : G} (h : ¬ InB (φ a) (φ b) (φ c) g i neg (φ y)) : Rl a b c φ g i neg y (y * b) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl (ShortChains.col0_valid H C) (by simp) ?_
  by_cases h1 : InC (φ b) (φ c) g i (φ y)
  · rw [ShortChains.col_c H C h1]; exact I'.bc
  · rw [ShortChains.col_a h1 h]; exact I'.ab.symm

lemma up_c {y : G} (h : ¬ InC (φ b) (φ c) g i (φ y)) : Rl a b c φ g i neg y (y * c) := by
  have C := Reflection.cv H xb xc E R
  refine pull_adj I I' rfl rfl rfl (ShortChains.col0_valid H C) (by simp) ?_
  by_cases h1 : InB (φ a) (φ b) (φ c) g i neg (φ y)
  · rw [ShortChains.col_b H C h1]; exact I'.bc.symm
  · rw [ShortChains.col_a h h1]; exact I'.ac.symm

omit H I' xa xb xc E R in
lemma pcb (y : G) (j : ℕ) : y * (c * b) ^ j * c * b = y * (c * b) ^ (j + 1) := by
  rw [pow_succ]; simp only [mul_assoc]

lemma arc_up {y : G} {N : ℕ} (h1 : ∀ j < N, ¬ InC (φ b) (φ c) g i (φ (y * (c * b) ^ j)))
    (h2 : ∀ j, j + 1 < N → ¬ InB (φ a) (φ b) (φ c) g i neg (φ (y * (c * b) ^ j * c))) {j : ℕ} (hj : j < N) :
    Rl a b c φ g i neg y (y * (c * b) ^ j) ∧ Rl a b c φ g i neg y (y * (c * b) ^ j * c) := by
  induction j with
  | zero =>
    have := up_c I H I' xa xb xc E R (h1 0 hj)
    rw [pow_zero, mul_one] at this ⊢
    exact ⟨.refl _, this⟩
  | succ j ih =>
    have h3 := (ih (by omega)).2.trans (up_b I H I' xa xb xc E R (h2 j hj))
    rw [pcb I] at h3
    exact ⟨h3, h3.trans (up_c I H I' xa xb xc E R (h1 _ hj))⟩

variable [Finite Q]

/-- A point that is on no band and not on the curve. -/
lemma up_single {y : G} (hP : ∀ k, (φ y : Q ⧸ D) ≠ g k)
    (hc : ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) ≠ φ y) :
    Rl a b c φ g i neg y (y * (c * b) ^ orderOf (φ c * φ b)) := by
  have C := Reflection.cv H xb xc E R
  have m0 := orderOf_pos (φ c * φ b)
  have e1 : ∀ j : ℕ, ((φ (y * (c * b) ^ j) : Q) : Q ⧸ D) = φ y := fun j => by
    rw [map_mul, map_pow, map_mul, p_pow H]
  have e2 : ∀ j : ℕ, ((φ (y * (c * b) ^ j * c) : Q) : Q ⧸ D) = φ y := fun j => by rw [map_mul, pc H, e1]
  have nb : ∀ j, ¬ InB (φ a) (φ b) (φ c) g i neg (φ (y * (c * b) ^ j * c)) := fun j h => by
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h
    exact hc u hu (by rw [← h1, e2])
  have h1 := (arc_up I H I' xa xb xc E R (y := y) (N := orderOf (φ c * φ b)) (fun j _ h => by
    obtain ⟨k, hk⟩ := ShortChains.InC.on H C h
    exact hP k (by rw [← hk, e1])) (fun j _ => nb j) (j := orderOf (φ c * φ b) - 1) (by omega)).2
  have h2 := h1.trans (up_b I H I' xa xb xc E R (nb _))
  rwa [pcb I, Nat.sub_add_cancel m0] at h2

/-- A turn around a point with one cut. -/
lemma up_cut {y : G} (h : Cut (φ a) (φ b) (φ c) g i neg (φ y))
    (huni : ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) = φ y → v = φ y) :
    Rl a b c φ g i neg y (y * (c * b) ^ orderOf (φ c * φ b) * b * a) := by
  have C := Reflection.cv H xb xc E R
  have m0 := orderOf_pos (φ c * φ b)
  have e1 : ∀ j : ℕ, ((φ (y * (c * b) ^ j) : Q) : Q ⧸ D) = φ y := fun j => by
    rw [map_mul, map_pow, map_mul, p_pow H]
  have e2 : ∀ j : ℕ, ((φ (y * (c * b) ^ j * c) : Q) : Q ⧸ D) = φ y := fun j => by rw [map_mul, pc H, e1]
  have h1 := (arc_up I H I' xa xb xc E R (y := y) (N := orderOf (φ c * φ b)) (fun j _ h' => by
    obtain ⟨k, hk⟩ := ShortChains.InC.on H C h'
    exact Cut.not_P H C h k (by rw [← hk, e1])) (fun j hj h' => by
    obtain ⟨u', hu', h3, h4⟩ := ShortChains.InB.pt H C h'
    obtain rfl := huni _ hu' (by rw [← h3, e2])
    have e : φ (y * (c * b) ^ j * c) = φ y * (φ c * φ b) ^ j * φ c := by simp only [map_mul, map_pow]
    rw [e] at h4
    rcases h4 with h4 | h4
    · exact pow_ne_c xb xc (u := φ y) (v := φ y) rfl (j := 0) (l := j) (by rw [h4]; simp)
    · rw [ShortChains.mul_b_last H (φ y)] at h4
      have := pow_inj (by omega) (by omega) (mul_right_cancel h4)
      omega) (j := orderOf (φ c * φ b) - 1) (by omega)).2
  have e : y * (c * b) ^ (orderOf (φ c * φ b) - 1) * c = y * (c * b) ^ orderOf (φ c * φ b) * b := by
    have := pcb I y (orderOf (φ c * φ b) - 1)
    rw [Nat.sub_add_cancel m0] at this
    rw [← this, mul_assoc _ b b, I.b2, mul_one]
  rw [e] at h1
  refine h1.trans (up_a I H I' xa xb xc E R (Or.inr ⟨φ y, h, Or.inr ?_⟩))
  rw [map_mul, map_mul, map_pow, map_mul, pow_orderOf_eq_one, mul_one]

/-- A cycle through the two ends of a band. -/
lemma up_pair (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) D g i p) (braid : a * b * a = b * a * b) {k : ZMod 2} {j : ℕ} (h0 : 0 < j) (hj : j ≤ i k)
    {z : G} (hz : φ z = g k * (φ c * φ b) ^ j) :
    Rl a b c φ g i neg (z * a * b) (z * a * b * ((c * b) ^ orderOf (φ c * φ b) * (a * b) * (c * b) ^ orderOf (φ c * φ b) * (b * a))) := by
  have C := Reflection.cv H xb xc E R
  set X := (c * b) ^ orderOf (φ c * φ b) with hX
  have pX : φ X = 1 := by rw [hX, map_pow, map_mul, pow_orderOf_eq_one]
  have uni : ∀ u : Q, Cut (φ a) (φ b) (φ c) g i neg u → ∀ v, Cut (φ a) (φ b) (φ c) g i neg v → (v : Q ⧸ D) = u → v = u := by
    intro u hu v hv hvu
    by_contra hne
    obtain ⟨k, j, s, j', s', h0, hj, h0', hj', e1, e2, -⟩ := cut_two H xa xb xc E R hv hu hvu hne
    refine hJ v fun l => ?_
    rcases t2 k l with rfl | rfl
    exacts [⟨_, j, s, h0, hj, e1, rfl⟩, ⟨_, j', s', h0', hj', e2, rfl⟩]
  have br : ∀ y : G, y * b * a * b * a = y * a * b := fun y => by
    have : y * b * a * b * a = y * (b * a * b) * a := by simp only [mul_assoc]
    rw [this, ← braid]; simp only [mul_assoc]; rw [I.a2, mul_one]
  have i1 : InC (φ b) (φ c) g i (φ z) := ⟨k, j, hj, Or.inl hz⟩
  have i2 : InC (φ b) (φ c) g i (φ (z * b)) := by
    obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact ⟨k, l, by omega, Or.inr (by rw [map_mul, hz, pow_b H])⟩
  have c1 : Cut (φ a) (φ b) (φ c) g i neg (φ (z * a * b)) :=
    Or.inl ⟨k, j, h0, hj, Or.inr (by rw [map_mul, map_mul, hz])⟩
  have c2 : Cut (φ a) (φ b) (φ c) g i neg (φ (z * b * a)) :=
    Or.inl ⟨k, j, h0, hj, Or.inl (by rw [map_mul, map_mul, hz])⟩
  have s1 := up_cut I H I' xa xb xc E R c1 (uni _ c1)
  rw [← hX] at s1
  have p1 : φ (z * a * b * X * b * a) = φ z := by
    simp only [map_mul, pX, mul_one]; rw [H.bb, H.aa]
  have s2 := up_b I H I' xa xb xc E R (y := z * a * b * X * b * a) (by rw [p1]; exact fun h => ShortChains.not_both H C h i1)
  have p2 : φ (z * a * b * X * b * a * b) = φ (z * b) := by rw [map_mul, p1, map_mul]
  have s3 := up_a I H I' xa xb xc E R (y := z * a * b * X * b * a * b) (Or.inl (by rw [p2]; exact i2))
  have p3 : φ (z * a * b * X * b * a * b * a) = φ (z * b * a) := by rw [map_mul, p2, ← map_mul]
  have s4 := up_cut I H I' xa xb xc E R (y := z * a * b * X * b * a * b * a) (by rw [p3]; exact c2) (by rw [p3]; exact uni _ c2)
  rw [← hX] at s4
  have := ((s1.trans s2).trans s3).trans s4
  rw [br (z * a * b * X)] at this
  simpa only [mul_assoc] using this

/-- From an entry of the curve to the exit of the point. -/
lemma up_exit {k : ZMod 2} {y : G} (hy : φ y = g k) :
    Rl a b c φ g i neg y (y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a) ∧
      φ (y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a) = nxt (φ a) (φ b) (φ c) g i k := by
  have C := Reflection.cv H xb xc E R
  have t := C.turn k
  set g' := orderOf (φ c * φ b) with hg'
  obtain ⟨w, hw⟩ : ∃ w, w = y * ((c * b) ^ (g' - (i k + 1)))⁻¹ := ⟨_, rfl⟩
  rw [← hw]
  have hwy : w * (c * b) ^ (g' - (i k + 1)) = y := by rw [hw, inv_mul_cancel_right]
  have hw' : φ w = g k * (φ c * φ b) ^ (i k + 1) := by
    have h1 := congrArg φ hwy
    rw [map_mul, map_pow, map_mul, hy] at h1
    have h2 : (φ c * φ b) ^ (g' - (i k + 1)) * (φ c * φ b) ^ (i k + 1) = 1 := by
      rw [← pow_add, show g' - (i k + 1) + (i k + 1) = g' by omega, hg', pow_orderOf_eq_one]
    rw [← h1, mul_assoc, h2, mul_one]
  have hB : ∀ y : Q, (y : Q ⧸ D) = g k → ¬ InB (φ a) (φ b) (φ c) g i neg y := by
    intro y hy h'
    obtain ⟨u, hu, h1, -⟩ := ShortChains.InB.pt H C h'
    exact Cut.not_P H C hu k (h1.symm.trans hy)
  have hC : ∀ j, i k < j → j < g' → ¬ InC (φ b) (φ c) g i (g k * (φ c * φ b) ^ j) := by
    rintro j h1 h2 ⟨k', j', h3, h4⟩
    obtain rfl : k = k' := by
      refine C.inj _ _ ?_
      rcases h4 with h4 | h4 <;> have := congrArg (fun x : Q => (x : Q ⧸ D)) h4 <;>
        simpa only [pc H, p_pow H] using this
    rcases h4 with h4 | h4
    · have := pow_inj h2 (by omega) h4; omega
    · exact pow_ne_c xb xc rfl h4
  have pj : ∀ j : ℕ, φ (w * (c * b) ^ j) = g k * (φ c * φ b) ^ (i k + 1 + j) := fun j => by
    rw [map_mul, map_pow, map_mul, hw', mul_assoc, ← pow_add]
  have h1 := (arc_up I H I' xa xb xc E R (y := w) (N := g' - (i k + 1))
    (fun l hl => by rw [pj]; exact hC _ (by omega) (by omega))
    (fun l _ => hB _ (by rw [map_mul, pc H, pj, p_pow H])) (j := g' - (i k + 1) - 1) (by omega)).2
  have h2 := h1.trans (up_b I H I' xa xb xc E R (hB _ (by rw [map_mul, pc H, pj, p_pow H])))
  rw [pcb I, show g' - (i k + 1) - 1 + 1 = g' - (i k + 1) by omega, hwy] at h2
  have h3 := up_b I H I' xa xb xc E R (y := w) (hB _ (by rw [hw', p_pow H]))
  have h4 : InC (φ b) (φ c) g i (φ (w * b)) := ⟨k, i k, le_rfl, Or.inr (by rw [map_mul, hw', pow_b H])⟩
  exact ⟨(h2.symm.trans h3).trans (up_a I H I' xa xb xc E R (Or.inl h4)), by rw [map_mul, map_mul, hw', nxt]⟩

/-- One point of the curve. -/
lemma up_curve {k : ZMod 2} {y : G} (hy : φ y = g k) :
    (¬ neg k → Rl a b c φ g i neg y (y * (((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a)) ∧
      φ (y * (((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a)) = g (k + 1)) ∧
    (neg k → Rl a b c φ g i neg y (y * (((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a *
        (c * b) ^ orderOf (φ c * φ b) * b * a)) ∧
      φ (y * (((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a * (c * b) ^ orderOf (φ c * φ b) * b * a)) = g (k + 1)) := by
  obtain ⟨h1, h2⟩ := up_exit I H I' xa xb xc E R hy
  constructor
  · intro hn
    rw [← R.next k hn] at h2
    simp only [mul_assoc] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  · intro hn
    have hc : Cut (φ a) (φ b) (φ c) g i neg (nxt (φ a) (φ b) (φ c) g i k) := Or.inr ⟨k, hn, rfl⟩
    have h3 := up_cut I H I' xa xb xc E R (by rw [h2]; exact hc) (by
      rw [h2]
      intro v hv hv'
      rcases cut_form H hv with ⟨k', hn', rfl⟩ | ⟨k', j, s, h0, hj, e, -⟩
      · rw [third2 H xb xc E R hn' hv']
      · exact absurd (Or.inr ⟨k, hn, e.symm.trans hv'⟩) (exOff H xb xc E R h0 hj s))
    have h4 : φ (y * ((c * b) ^ (orderOf (φ c * φ b) - (i k + 1)))⁻¹ * b * a * (c * b) ^ orderOf (φ c * φ b) * b * a) = g (k + 1) := by
      rw [map_mul, map_mul, map_mul, h2, map_pow, map_mul, pow_orderOf_eq_one, mul_one, R.next' k hn]
    have h5 := h1.trans h3
    simp only [mul_assoc] at h5 h4 ⊢
    exact ⟨h5, h4⟩

end

end ReflReduce
