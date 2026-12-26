import NoShort.LoopTri
import NoShort.TheoremI
import HardCase.LoopSides

/-! The loop `(abac)ᵏ` in a finite quotient without short extra relations.

If `f p = tⁿ` with a short word `p`, then `p` commutes with `t` in the quotient, hence with `τ` in
the triangle group, so it is a power of `τ` (`lift`). So everything near the loop looks as in the
triangle group, however long the loop is. -/

open Finset
open Classical

namespace NoShort

universe u
variable {m l : ℕ}

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "τ" => tau m l
local notation "DT" => Subgroup.closure {tb m l, tc m l}
local notation "ET" => Subgroup.closure {ta m l, tc m l}

variable (m l) in
/-- Products with at most `n` letters `a`. -/
def Al (n : ℕ) : Set (Tri m l) := {g | ∃ w ∈ M a' b' c' n, ∃ δ ∈ DT, g = w * δ}

lemma Al_mono {n n' : ℕ} (h : n ≤ n') : Al m l n ⊆ Al m l n' := fun _ ⟨w, hw, r⟩ => ⟨w, M_mono h hw, r⟩
lemma Al_D {δ : Tri m l} (h : δ ∈ DT) : δ ∈ Al m l 0 := ⟨1, rfl, δ, h, by rw [one_mul]⟩
lemma Al_a : a' ∈ Al m l 1 :=
  ⟨1 * 1 * a', step_mem_M rfl (Subgroup.one_mem _), 1, Subgroup.one_mem _, by simp⟩

lemma Al_mul {n n' : ℕ} {g g' : Tri m l} (h : g ∈ Al m l n) (h' : g' ∈ Al m l n') :
    g * g' ∈ Al m l (n + n') := by
  obtain ⟨w', hw', δ', hδ', rfl⟩ := h'
  suffices H : g * w' ∈ Al m l (n + n') by
    obtain ⟨w, hw, δ, hδ, h1⟩ := H
    exact ⟨w, hw, δ * δ', Subgroup.mul_mem _ hδ hδ', by rw [← mul_assoc, h1, mul_assoc]⟩
  clear hδ'
  induction n' generalizing w' with
  | zero => rw [show w' = 1 from hw', mul_one]; exact h
  | succ n' ih =>
    rcases hw' with hw' | ⟨v, hv, ε, hε, rfl⟩
    · exact Al_mono (by omega) (ih _ hw')
    · obtain ⟨w, hw, δ, hδ, h1⟩ := ih _ hv
      refine ⟨w * (δ * ε) * a', step_mem_M hw (Subgroup.mul_mem _ hδ hε), 1, Subgroup.one_mem _, ?_⟩
      rw [mul_one, ← mul_assoc, ← mul_assoc, h1]; simp only [mul_assoc]

lemma Al_inv {n : ℕ} {g : Tri m l} (h : g ∈ Al m l n) : g⁻¹ ∈ Al m l n := by
  obtain ⟨w, hw, δ, hδ, rfl⟩ := h
  suffices H : w⁻¹ ∈ Al m l n by
    rw [mul_inv_rev]
    have := Al_mul (Al_D (Subgroup.inv_mem _ hδ)) H
    rwa [zero_add] at this
  clear hδ
  induction n generalizing w with
  | zero => rw [show w = 1 from hw, inv_one]; exact Al_D (Subgroup.one_mem _)
  | succ n ih =>
    rcases hw with hw | ⟨v, hv, ε, hε, rfl⟩
    · exact Al_mono (by omega) (ih _ hw)
    · rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left ta2]
      have := Al_mul Al_a (Al_mul (Al_D (Subgroup.inv_mem _ hε)) (ih _ hv))
      exact Al_mono (by omega) this

lemma Al_E (hl : 4 ≤ l) {x : Tri m l} (hx : x ∈ ET) : x ∈ Al m l l := by
  obtain ⟨k, hk, h⟩ := (mem_dih ta2 tc2 (by omega) tac).1 hx
  obtain ⟨w, hw, δ, hδ, h1⟩ := pow_ac (a := a') (b := b') (c := c') k
  rcases h with rfl | rfl
  · exact ⟨w, M_mono hk.le hw, δ, hδ, h1⟩
  · exact ⟨w, M_mono hk.le hw, δ * c', Subgroup.mul_mem _ hδ cD, by rw [h1, mul_assoc]⟩

lemma Al_tau : τ ∈ Al m l 2 := by
  have := Al_mul (Al_mul (Al_mul (Al_a (m := m) (l := l)) (Al_D bD)) Al_a) (Al_D cD)
  exact this

/-! ### Different points of the loop in the triangle group -/

section
variable (d : Data m l) (hm : 5 ≤ m) (hl : 4 ≤ l)
include d hm hl

lemma loop_inj {s s' : Tri m l} (hs : s = 1 ∨ s = a') (hs' : s' = 1 ∨ s' = a') (n : ℤ)
    (h : SP s (τ ^ n * s')) : n = 0 ∧ s = s' := by
  have ha := hv_a d hm hl
  have hu := up d hm hl cone_v 0 (by rw [zero_add, pow_zero, pow_one, hv_one, hv_tau]; exact ha.le)
  have xx : ∀ k : ℕ, SP 1 (τ ^ k) → k = 0 := fun k h => by
    by_contra h0
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.pos_of_ne_zero h0)
    have h1 := (hu j).2.1
    rw [zero_add, pow_one, hv_tau] at h1
    have h2 := hw_SP d hm hl v₀ h
    rw [hv_one] at h2
    rw [show Nat.succ 0 = 1 from rfl] at h2
    linarith
  have xy : ∀ k : ℕ, ¬ SP 1 (τ ^ k * a') := fun k h => by
    have h2 := hw_SP d hm hl v₀ h
    rw [hv_one] at h2
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · rw [pow_zero, one_mul] at h2; linarith
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h0
      have h1 := (hu j).2.2.2
      rw [zero_add, pow_one, hv_tau] at h1
      rw [show Nat.succ 0 = 1 from rfl] at h2
      linarith
  have c1 : SP c' (1 : Tri m l) := by unfold SP; rw [mul_one]; exact Subgroup.inv_mem _ cD
  have xyz : ∀ n : ℤ, ¬ SP 1 (τ ^ n * a') := fun n h => by
    by_cases hn : 0 ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [zpow_natCast] at h; exact xy k h
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
      have h1 := (h.left c').trans (c_y _)
      rw [hk, zpow_natCast, mul_one] at h1
      exact xy k (c1.symm.trans h1)
  have yy : ∀ k : ℕ, SP a' (τ ^ k * a') → k = 0 := fun k h => by
    by_contra h0
    have hcone := rl_cone d (show 3 ≤ m by omega) hl a'⁻¹ v₀ cone_v
    have e1 : ∀ g, hw d hm hl (rl d (by omega) hl a'⁻¹ v₀) g = hw d hm hl v₀ (a' * g) := fun g =>
      (hw_left d hm hl v₀ a' g).symm
    have hτ : hw d hm hl v₀ (a' * τ) = hw d hm hl v₀ a' := by
      have : a' * τ = b' * a' * c' := by rw [tau]; simp only [← mul_assoc]; rw [ta2, one_mul]
      rw [this, hw_c, hv_left d hm hl bD]
    rcases Nat.lt_or_ge 1 k with hk | hk
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hk
      have h1 := up_y d hm hl hcone (by rw [e1, e1, ta2, hv_one, hτ]; exact ha.le)
      have h3 := (up d hm hl hcone 1 h1 j).2.2.2
      rw [show 1 + 1 + j = 1 + j + 1 by ring, ← hw_SP d hm hl _ h, e1 a', ta2, hv_one] at h3
      rw [pow_one, e1, hτ] at h1
      linarith
    · obtain rfl : k = 1 := by omega
      have h1 := h.left (b' * a')
      have e3 : b' * a' * (τ ^ 1 * a') = a' * c' * a' := by
        rw [pow_one, tau]; simp only [mul_assoc]
        rw [← mul_assoc a' a', ta2, one_mul, ← mul_assoc b' b', tb2, one_mul]
      rw [e3, mul_assoc, ta2, mul_one] at h1
      apply aca_nD d hm hl
      have := Subgroup.mul_mem _ (bD (m := m) (l := l)) h1
      rwa [mul_inv_cancel_left] at this
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  · refine ⟨?_, rfl⟩
    rw [mul_one] at h
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast] at h; rw [xx k h]; rfl
    · have h1 := (h.left c').trans (c_x _)
      rw [neg_neg, zpow_natCast, mul_one] at h1
      rw [xx k (c1.symm.trans h1)]; rfl
  · exact absurd h (xyz n)
  · exfalso
    refine xyz (-n) ?_
    have := (h.left (τ ^ (-n))).symm
    rwa [mul_one, ← zpow_add, neg_add_cancel, zpow_zero] at this
  · refine ⟨?_, rfl⟩
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · rw [zpow_natCast] at h; rw [yy k h]; rfl
    · have h1 := (h.left (τ ^ (k : ℤ))).symm
      rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast] at h1
      rw [yy k h1]; rfl

end

/-! ### The quotient -/

variable (m l) in
/-- The setting: a finite group without short extra relations, with a parity. -/
structure Quot (N : ℕ) {G : Type u} [Group G] (f : Tri m l →* G) (χ : G →* ℤˣ) : Prop where
  hm : 5 ≤ m
  hl : 4 ≤ l
  hN : 2 * l + 8 ≤ N
  hS : NoShortRel f a' b' c' N
  hf : Function.Surjective f
  hχ : ∀ g, χ (f g) = sgn m l g

namespace Quot
variable {N : ℕ} {G : Type u} [Group G] {f : Tri m l →* G} {χ : G →* ℤˣ} (Q : Quot m l N f χ)
include Q

lemma data : Nonempty (Data m l) := exists_data (by have := Q.hm; omega) Q.hl

lemma short {g : Tri m l} (hg : g ∈ Al m l N) (h : f g = 1) : g = 1 := by
  by_contra h1
  obtain ⟨w, hw, δ, hδ, rfl⟩ := hg
  exact Q.hS _ ⟨h1, 1, one_mem_M N, w, hw, δ, hδ, by simp⟩ h

lemma lift {p : Tri m l} {K : ℕ} (hp : p ∈ Al m l K) (hK : 2 * K + 4 ≤ N) (n : ℤ)
    (h : f p = f τ ^ n) : ∃ i : ℤ, p = τ ^ i := by
  have h1 : p * τ * p⁻¹ * τ⁻¹ = 1 := by
    refine Q.short (Al_mono (by omega) (Al_mul (Al_mul (Al_mul hp Al_tau) (Al_inv hp)) (Al_inv Al_tau))) ?_
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h]
    have : f τ ^ n * f τ = f τ * f τ ^ n := by rw [← zpow_add_one, ← zpow_one_add, add_comm]
    rw [this]; group
  have h2 : p * τ = τ * p := by
    have := mul_inv_eq_one.1 h1
    rwa [mul_inv_eq_iff_eq_mul] at this
  refine central (by have := Q.hm; omega) Q.hl h2 ?_
  have st : sgn m l τ = 1 := by
    have sa : sgn m l a' = -1 := sgn_gen _
    have sb : sgn m l b' = -1 := sgn_gen _
    have sc : sgn m l c' = -1 := sgn_gen _
    simp only [tau, map_mul, sa, sb, sc]; decide
  rw [← Q.hχ, h, map_zpow, Q.hχ, st, one_zpow]

omit Q in
lemma turn_eq : HardCase.turn (f a') (f b') (f c') = f τ := by
  simp only [HardCase.turn, tau, map_mul]

omit Q in
lemma mk_D (g : G) {δ : Tri m l} (hδ : δ ∈ DT) : ((g * f δ : G) : G ⧸ DD f b' c') = g :=
  QuotientGroup.mk_mul_of_mem _ (f_mem f hδ)

omit Q in
/-- The points of the loop. -/
lemma mem_loop [Finite G] {p : G ⧸ DD f b' c'} :
    p ∈ HardCase.loopPoints (f a') (f b') (f c') (DD f b' c') ↔
      ∃ i : ℤ, ∃ s : Tri m l, (s = 1 ∨ s = a') ∧ p = (f τ ^ i * f s : G) := by
  have e1 : ∀ i : ℕ, ((f τ ^ i * f a' * f b' : G) : G ⧸ DD f b' c') = (f τ ^ i * f a' : G) :=
    fun i => mk_D _ bD
  have e2 : ∀ i : ℕ, ((f τ ^ i * f a' * f b' * f a' : G) : G ⧸ DD f b' c') = (f τ ^ (i + 1) : G) :=
    fun i => by
      rw [← mk_D _ (cD (m := m) (l := l)), pow_succ]
      congr 1; simp only [tau, map_mul, mul_assoc]
  constructor
  · rintro ⟨i, h⟩
    rw [turn_eq] at h
    rcases h with h | h | h | h
    · exact ⟨i, 1, Or.inl rfl, by rw [h, map_one, mul_one, zpow_natCast]⟩
    · exact ⟨i, a', Or.inr rfl, by rw [h, zpow_natCast]⟩
    · exact ⟨i, a', Or.inr rfl, by rw [h, zpow_natCast, e1]⟩
    · exact ⟨(i + 1 : ℕ), 1, Or.inl rfl, by rw [h, map_one, mul_one, zpow_natCast, e2]⟩
  · rintro ⟨i, s, hs, rfl⟩
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers (x := f τ)).2 ⟨i, rfl⟩
    refine ⟨j, ?_⟩
    rw [turn_eq]
    simp only at hj
    rcases hs with rfl | rfl
    · left; rw [hj, map_one, mul_one]
    · right; left; rw [hj]

/-- A short word whose point is on the loop has its point on the loop in `Δ`. -/
lemma on_loop {y s : Tri m l} {K : ℕ} (hy : y ∈ Al m l K) (hK : 2 * K + 6 ≤ N) (hs : s = 1 ∨ s = a')
    (n : ℤ) (h : ((f y : G) : G ⧸ DD f b' c') = (f τ ^ n * f s : G)) :
    ∃ j : ℤ, SP y (τ ^ j * s) ∧ f τ ^ j = f τ ^ n := by
  have h1 := QuotientGroup.eq.1 h
  rw [← map_D, Subgroup.mem_map] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  have hs1 : s⁻¹ ∈ Al m l 1 := by
    rcases hs with rfl | rfl
    · exact Al_mono (Nat.zero_le _) (Al_inv (Al_D (Subgroup.one_mem _)))
    · exact Al_inv Al_a
  have h2 : f (y * ε * s⁻¹) = f τ ^ n := by
    rw [map_mul, map_mul, h1, map_inv]; group
  obtain ⟨j, hj⟩ := Q.lift (K := K + 1) (Al_mul (Al_mul hy (Al_D hε)) hs1) (by omega) n h2
  refine ⟨j, ?_, by rw [← h2, hj, map_zpow]⟩
  rw [← hj, inv_mul_cancel_right]
  exact SP.of_mul _ hε

lemma pow_inj {i j : ℤ} {s s' : Tri m l} (hs : s = 1 ∨ s = a') (hs' : s' = 1 ∨ s' = a')
    (h : ((f τ ^ i * f s : G) : G ⧸ DD f b' c') = (f τ ^ j * f s' : G)) : f τ ^ i = f τ ^ j ∧ s = s' := by
  obtain ⟨d⟩ := Q.data
  have h1 : ((f s : G) : G ⧸ DD f b' c') = (f τ ^ (j - i) * f s' : G) := by
    have := congrArg (fun p : G ⧸ DD f b' c' => (f τ ^ i)⁻¹ • p) h
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left] at this
    rw [this, ← mul_assoc, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  have hsA : s ∈ Al m l 1 := by
    rcases hs with rfl | rfl
    · exact Al_mono (Nat.zero_le _) (Al_D (Subgroup.one_mem _))
    · exact Al_a
  obtain ⟨n, h2, h3⟩ := Q.on_loop hsA (by have := Q.hN; have := Q.hl; omega) hs' _ h1
  obtain ⟨rfl, h4⟩ := loop_inj d Q.hm Q.hl hs hs' n h2
  refine ⟨?_, h4⟩
  rw [zpow_zero, zpow_sub] at h3
  exact (mul_inv_eq_one.1 h3.symm).symm

variable [Finite G]

lemma three_le : 3 ≤ orderOf (HardCase.turn (f a') (f b') (f c')) := by
  rw [turn_eq]
  obtain ⟨d⟩ := Q.data
  have h0 : ∀ j : ℕ, 0 < j → j ≤ 2 → f τ ^ j ≠ 1 := fun j h0 h2 h => by
    have hA : τ ^ j ∈ Al m l 4 := by
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · rw [pow_one]; exact Al_mono (by omega) Al_tau
      · rw [pow_two]; exact Al_mul Al_tau Al_tau
    have h3 := Q.short (Al_mono (by have := Q.hN; omega) hA) (by rw [map_pow, h])
    have h4 := (loop_inj d Q.hm Q.hl (Or.inl rfl) (Or.inl rfl) (j : ℤ) (by
      rw [zpow_natCast, h3, mul_one]; exact SP.refl _)).1
    omega
  have h1 := orderOf_pos (f τ)
  by_contra h2
  exact h0 _ h1 (by omega) (pow_orderOf_eq_one _)

lemma two_k : (HardCase.loopPoints (f a') (f b') (f c') (DD f b' c')).ncard =
    2 * orderOf (HardCase.turn (f a') (f b') (f c')) := by
  rw [turn_eq]
  let F : Fin (orderOf (f τ)) × Bool → G ⧸ DD f b' c' := fun p =>
    ((f τ ^ (p.1.1 : ℤ) * f (if p.2 then a' else 1) : G) : G ⧸ DD f b' c')
  have hb : ∀ b : Bool, (if b then a' else (1 : Tri m l)) = 1 ∨ (if b then a' else (1 : Tri m l)) = a' := by
    rintro (_ | _) <;> simp
  have hF : Function.Injective F := by
    rintro ⟨i, b⟩ ⟨j, b₁⟩ h
    obtain ⟨h1, h2⟩ := Q.pow_inj (hb b) (hb b₁) h
    rw [zpow_natCast, zpow_natCast] at h1
    have h3 := pow_injOn_Iio_orderOf (x := f τ) i.2 j.2 h1
    have h4 : b = b₁ := by
      have hne : a' ≠ 1 := fun h => by
        obtain ⟨d⟩ := Q.data
        exact a_nD d Q.hm Q.hl (by rw [h]; exact Subgroup.one_mem _)
      rcases b with _ | _ <;> rcases b₁ with _ | _ <;> simp_all
    rw [Fin.ext h3, h4]
  have hr : HardCase.loopPoints (f a') (f b') (f c') (DD f b' c') = Set.range F := by
    ext p
    rw [mem_loop]
    constructor
    · rintro ⟨i, s, hs, rfl⟩
      obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers (x := f τ)).2 ⟨i, rfl⟩
      simp only at hj
      refine ⟨(⟨j % orderOf (f τ), Nat.mod_lt _ (orderOf_pos _)⟩, decide (s = a')), ?_⟩
      simp only [F]
      rw [zpow_natCast, pow_mod_orderOf, hj]
      congr 3
      rcases hs with rfl | rfl
      · by_cases h : (1 : Tri m l) = a' <;> simp [h]
      · simp
    · rintro ⟨⟨i, b⟩, rfl⟩
      exact ⟨i.1, _, hb b, rfl⟩
  rw [hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hF]
  simp [mul_comm]

omit Q [Finite G] in
/-- Two different points of a triple are the ends of an edge of the hexagon. -/
lemma pair {D : Subgroup G} {A B C : G} (H : HardCase.Pts A B C D) {g : G} {p q : G ⧸ D}
    (hp : p ∈ HardCase.tri A B D g) (hq : q ∈ HardCase.tri A B D g) (hne : p ≠ q) :
    ∃ y ∈ Subgroup.closure ({A, B} : Set G), ((g * y : G) : G ⧸ D) = p ∧ ((g * y * A : G) : G ⧸ D) = q := by
  have hA : A ∈ Subgroup.closure ({A, B} : Set G) := Subgroup.subset_closure (by simp)
  have hB : B ∈ Subgroup.closure ({A, B} : Set G) := Subgroup.subset_closure (by simp)
  have e1 : ∀ g : G, ((g * B : G) : G ⧸ D) = g := H.pb
  have e2 : ∀ g : G, ((g * A * B * A : G) : G ⧸ D) = (g * B * A : G) := H.paba
  have e3 : ∀ g : G, g * A * A = g := H.aa
  simp only [HardCase.tri, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨1, Subgroup.one_mem _, by rw [mul_one], by rw [mul_one]⟩
  · exact ⟨B, hB, e1 g, rfl⟩
  · exact ⟨A, hA, rfl, by rw [e3]⟩
  · exact absurd rfl hne
  · exact ⟨A * B, Subgroup.mul_mem _ hA hB, by rw [← mul_assoc, e1], by rw [← mul_assoc, e2]⟩
  · exact ⟨B * A, Subgroup.mul_mem _ hB hA, by rw [← mul_assoc], by rw [← mul_assoc, e3, e1]⟩
  · refine ⟨A * B * A, Subgroup.mul_mem _ (Subgroup.mul_mem _ hA hB) hA, by rw [← mul_assoc, ← mul_assoc, e2], ?_⟩
    rw [← mul_assoc, ← mul_assoc, e3, e1]
  · exact absurd rfl hne

/-- An element over a point of the loop. -/
lemma overL {g : G} (h : (g : G ⧸ DD f b' c') ∈ HardCase.loopPoints (f a') (f b') (f c') (DD f b' c')) :
    ∃ i : ℤ, ∃ s δ : Tri m l, (s = 1 ∨ s = a') ∧ δ ∈ DT ∧ g = f τ ^ i * f (s * δ) := by
  obtain ⟨i, s, hs, h⟩ := mem_loop.1 h
  have h1 := QuotientGroup.eq.1 h.symm
  rw [← map_D, Subgroup.mem_map] at h1
  obtain ⟨δ, hδ, h1⟩ := h1
  exact ⟨i, s, δ, hs, hδ, by rw [map_mul, h1]; group⟩

omit Q in
lemma nat_pow (e : ℤ) : ∃ j : ℕ, HardCase.turn (f a') (f b') (f c') ^ j = f τ ^ e := by
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers (x := f τ)).2 ⟨e, rfl⟩
  exact ⟨j, by rw [turn_eq]; exact hj⟩

lemma s_mem {s : Tri m l} (hs : s = 1 ∨ s = a') : s ∈ Al m l 1 := by
  rcases hs with rfl | rfl
  · exact Al_mono (Nat.zero_le _) (Al_D (Subgroup.one_mem _))
  · exact Al_a

lemma ring (H : HardCase.Pts (f a') (f b') (f c') (DD f b' c')) (g : G)
    (h : ∃ p ∈ HardCase.tri (f a') (f b') (DD f b' c') g, ∃ q ∈ HardCase.tri (f a') (f b') (DD f b' c') g,
      p ≠ q ∧ p ∈ HardCase.loopPoints (f a') (f b') (f c') (DD f b' c') ∧
        q ∈ HardCase.loopPoints (f a') (f b') (f c') (DD f b' c')) :
    ∃ i : ℕ, (HardCase.turn (f a') (f b') (f c') ^ i)⁻¹ * g ∈ Subgroup.closure {f a', f b'} := by
  obtain ⟨d⟩ := Q.data
  obtain ⟨p, hp, q, hq, hne, hp1, hq1⟩ := h
  obtain ⟨y, hy, rfl, rfl⟩ := pair H hp hq hne
  obtain ⟨i, s, δ, hs, hδ, h1⟩ := Q.overL hp1
  obtain ⟨j, s', hs', h2⟩ := mem_loop.1 hq1
  rw [h1] at h2
  have h3 : ((f (s * δ * a') : G) : G ⧸ DD f b' c') = (f τ ^ (j - i) * f s' : G) := by
    have := congrArg (fun p : G ⧸ DD f b' c' => (f τ ^ i)⁻¹ • p) h2
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc, inv_mul_cancel_left] at this
    rw [map_mul, this, ← mul_assoc, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  obtain ⟨n, h4, -⟩ := Q.on_loop (K := 2) (Al_mul (Al_mul (Q.s_mem hs) (Al_D hδ)) Al_a)
    (by have := Q.hN; have := Q.hl; omega) hs' _ h3
  obtain ⟨e, he⟩ := ring_tri d Q.hm Q.hl hs hs' hδ n h4
  obtain ⟨k, hk⟩ := nat_pow (f := f) (i + e)
  refine ⟨k, ?_⟩
  have h5 := Subgroup.mem_map_of_mem f he
  rw [MonoidHom.map_closure, Set.image_pair, map_mul, map_inv, map_zpow] at h5
  have h6 := Subgroup.mul_mem _ h5 (Subgroup.inv_mem _ hy)
  have h7 : (f τ ^ e)⁻¹ * f (s * δ) * y⁻¹ = (f τ ^ (i + e))⁻¹ * g := by
    have : f (s * δ) = (f τ ^ i)⁻¹ * (g * y) := by rw [h1]; group
    rw [this, zpow_add]; group
  rwa [h7, ← hk] at h6

lemma loopF : HardCase.LoopF (f a') (f b') (f c') (DD f b' c') := by
  obtain ⟨d⟩ := Q.data
  have hN := Q.hN
  have lE : ∀ x ∈ Subgroup.closure ({f a', f c'} : Set G), ∃ x' ∈ ET, f x' = x := fun x hx => by
    rw [← Set.image_pair, ← MonoidHom.map_closure, Subgroup.mem_map] at hx
    exact hx
  have sh : ∀ (i j : ℤ) (y s : Tri m l), ((f τ ^ i * f y : G) : G ⧸ DD f b' c') = (f τ ^ j * f s : G) →
      ((f y : G) : G ⧸ DD f b' c') = (f τ ^ (j - i) * f s : G) := fun i j y s h => by
    have := congrArg (fun p : G ⧸ DD f b' c' => (f τ ^ i)⁻¹ • p) h
    simp only [MulAction.Quotient.smul_mk, smul_eq_mul, inv_mul_cancel_left] at this
    rw [this, ← mul_assoc, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro i x hx h
    obtain ⟨x, hxE, rfl⟩ := lE x hx
    obtain ⟨j, s, hs, h⟩ := mem_loop.1 h
    rw [turn_eq, ← zpow_natCast] at h
    obtain ⟨n, h1, -⟩ := Q.on_loop (Al_E Q.hl hxE) (by omega) hs _ (sh _ _ _ _ h)
    simp only [← map_mul]
    rcases face_zero d Q.hm Q.hl hs hxE n h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro i x hx h
    obtain ⟨x, hxE, rfl⟩ := lE x hx
    obtain ⟨j, s, hs, h⟩ := mem_loop.1 h
    rw [turn_eq, ← zpow_natCast, mul_assoc, ← map_mul] at h
    obtain ⟨n, h1, -⟩ := Q.on_loop (K := l) (by
      have := Al_mul (Al_D (bD (m := m) (l := l))) (Al_E Q.hl hxE); rwa [zero_add] at this)
      (by omega) hs _ (sh _ _ _ _ h)
    simp only [← map_mul]
    rcases face_one d Q.hm Q.hl hs hxE n h1 with rfl | rfl | rfl | rfl <;> simp
  · intro g h1 h2 x hx hg hgx
    obtain ⟨x, hxE, rfl⟩ := lE x hx
    obtain ⟨i, s, δ, hs, hδ, rfl⟩ := Q.overL hg
    obtain ⟨j, s', hs', h⟩ := mem_loop.1 hgx
    rw [mul_assoc, ← map_mul] at h
    obtain ⟨n, h3, -⟩ := Q.on_loop (K := 1 + 0 + l) (Al_mul (Al_mul (Q.s_mem hs) (Al_D hδ)) (Al_E Q.hl hxE))
      (by omega) hs' _ (sh _ _ _ _ h)
    rcases face_pair d Q.hm Q.hl hs hs' hδ hxE n h3 with rfl | rfl | ⟨e, he⟩
    · left; exact map_one f
    · right; rfl
    · exfalso
      obtain ⟨k, hk⟩ := nat_pow (f := f) (i + e)
      rcases he with he | he
      · refine h1 k ?_
        have h5 := Subgroup.mem_map_of_mem f he
        rw [MonoidHom.map_closure, Set.image_pair, map_mul, map_inv, map_zpow] at h5
        rw [hk, zpow_add]
        convert h5 using 1; group
      · refine h2 k ?_
        have h5 := Subgroup.mem_map_of_mem f he
        rw [MonoidHom.map_closure, Set.image_pair, map_mul, map_inv, map_mul, map_zpow] at h5
        rw [hk, zpow_add]
        convert h5 using 1; group

end Quot
end NoShort
