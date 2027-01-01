import SquareNormal.Factor

/-! Parity: if the number of lines is odd and the order of `t` is even, then `(b * c) ^ s` is an odd
power of `t`. This is the transfer of the homomorphism that counts `t` modulo 2. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog)
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma zpow_parity (ho : Even (orderOf t)) {i j : ℤ} (h : t ^ i = t ^ j) : Even i ↔ Even j := by
  have h1 := orderOf_dvd_sub_iff_zpow_eq_zpow.2 h
  have h2 : (2 : ℤ) ∣ i - j := (by exact_mod_cast ho.two_dvd : (2 : ℤ) ∣ orderOf t).trans h1
  rw [Int.even_iff, Int.even_iff]; omega

theorem odd_i₀ [Fintype G] {s : ℕ} (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {i₀ : ℤ}
    (hi₀ : ρ ^ (s : ℤ) = t ^ i₀) (ho : Even (orderOf t)) (hn : Odd (Fintype.card (Line a b c))) :
    Odd i₀ := by
  by_contra hi
  rw [Int.not_odd_iff_even] at hi
  set P : Subgroup G := Subgroup.closure ({b, c, t ^ 2} : Set G) with hP
  have bP : b ∈ P := Subgroup.subset_closure (by simp)
  have cP : c ∈ P := Subgroup.subset_closure (by simp)
  have t2P : t ^ 2 ∈ P := Subgroup.subset_closure (by simp)
  have evP : ∀ k : ℤ, Even k → t ^ k ∈ P := by
    rintro k ⟨m, rfl⟩
    have : t ^ (m + m) = (t ^ 2) ^ m := by rw [← zpow_natCast, ← zpow_mul]; congr 1; push_cast; ring
    rw [this]; exact Subgroup.zpow_mem _ t2P _
  have tP : t ∉ P := by
    intro h
    obtain ⟨m, z, hz, h | h⟩ := H.closure_form (Subgroup.pow_mem _ (Subgroup.mem_zpowers t) 2) h
    · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have e1 : ρ ^ m = t ^ (1 - 2 * j) := by
        rw [zpow_sub, zpow_one, zpow_mul, eq_mul_inv_iff_mul_eq, zpow_ofNat]
        exact h.symm
      have e2 : ρ ^ m ∈ E a b := by rw [e1]; exact H.zE (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _)
      obtain ⟨q, rfl⟩ := (hs m).1 e2
      rw [zpow_mul, hi₀, ← zpow_mul] at e1
      have := (H.zpow_parity ho e1).1 (hi.mul_right q)
      rw [Int.even_iff] at this; omega
    · have hz' : z ∈ Subgroup.zpowers t := by
        refine (Subgroup.zpowers_le.2 ?_) hz
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers t) 2
      have e1 : ρ ^ m = b * (t * z⁻¹) := by
        rw [eq_comm, ← mul_assoc, mul_inv_eq_iff_eq_mul, h, ← mul_assoc, ← mul_assoc, H.bb, one_mul]
      exact H.ρ_ne_b m (Subgroup.mul_mem _ (Subgroup.mem_zpowers _) (Subgroup.inv_mem _ hz')) e1
  have alt : ∀ d ∈ D a b c, (d * t ∈ P ↔ d ∉ P) := by
    intro d hd
    constructor
    · intro h h'
      exact tP ((Subgroup.mul_mem_cancel_left _ h').1 h)
    · intro h
      obtain ⟨m, z, hz, hd⟩ := H.D_form hd
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have hm : ∀ q : ℤ, Even q → d * t ^ (-k) * t ^ q ∈ P := by
        intro q hq
        refine Subgroup.mul_mem _ ?_ (evP q hq)
        rcases hd with rfl | rfl
        · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ bP cP) _
        · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
          exact Subgroup.mul_mem _ bP (Subgroup.zpow_mem _ (Subgroup.mul_mem _ bP cP) _)
      rcases Int.even_or_odd k with hk | hk
      · refine absurd ?_ h
        have := hm k hk
        rwa [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one] at this
      · have := hm (k + 1) hk.add_one
        rwa [mul_assoc, ← zpow_add, neg_add_cancel_left, zpow_one] at this
  -- a function that changes by 1 under `t` and not under `b`, `c`
  have hout : ∀ u : G, (u : Line a b c).out⁻¹ * u ∈ D a b c := fun u =>
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  let h : G → ZMod 2 := fun u => if (u : Line a b c).out⁻¹ * u ∈ P then 0 else 1
  have hr : ∀ u, ∀ d ∈ D a b c, h (u * d) = if (u : Line a b c).out⁻¹ * u * d ∈ P then 0 else 1 := by
    intro u d hd
    have : ((u * d : G) : Line a b c) = u := by
      rw [eq_comm, QuotientGroup.eq, inv_mul_cancel_left]; exact hd
    simp only [h, this, mul_assoc]
  have hb : ∀ u, h (u * b) = h u := fun u => by
    rw [hr u b H.bD]; simp only [h, Subgroup.mul_mem_cancel_right _ bP]
  have hc : ∀ u, h (u * c) = h u := fun u => by
    rw [hr u c H.cD]; simp only [h, Subgroup.mul_mem_cancel_right _ cP]
  have ht : ∀ u, h (u * t) = h u + 1 := fun u => by
    rw [hr u t H.tD]
    simp only [h, alt _ (hout u)]
    by_cases h1 : (u : Line a b c).out⁻¹ * u ∈ P
    · simp [h1]
    · simp only [h1, not_false_eq_true, ite_true, ite_false]; decide
  -- the change under a left multiplication depends only on the line
  have inv : ∀ d ∈ D a b c, ∀ x u, h (x * (u * d)) - h (u * d) = h (x * u) - h u := by
    intro d hd
    induction hd using Subgroup.closure_induction with
    | mem d hd =>
      intro x u
      rcases hd with h1 | h1 | h1 <;> rw [h1, ← mul_assoc]
      · rw [hb, hb]
      · rw [hc, hc]
      · have e : ∀ v, h (v * (a * b * a)) = h v + 1 := by
          intro v
          rw [← ht v, ← hb (v * (a * b * a))]; simp only [mul_assoc]
        rw [e, e]; ring
    | one => intro x u; rw [mul_one]
    | mul d d' _ _ h1 h2 => intro x u; rw [← mul_assoc u, h2, h1]
    | inv d _ h1 =>
      intro x u
      have := h1 x (u * d⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
  let θ : G → ZMod 2 := fun x => ∑ p : Line a b c, (h (x * p.out) - h p.out)
  have θ_mul : ∀ x y, θ (x * y) = θ x + θ y := by
    intro x y
    have h1 : ∀ p : Line a b c, h (x * (y * p.out)) - h (y * p.out) =
        h (x * (y • p).out) - h (y • p).out := by
      intro p
      have e : ((y * p.out : G) : Line a b c) = y • p := by
        nth_rw 2 [← QuotientGroup.out_eq' p]; rfl
      have h2 : (y • p).out⁻¹ * (y * p.out) ∈ D a b c := by
        have := hout (y * p.out)
        rwa [e] at this
      have := inv _ h2 x (y • p).out
      rwa [mul_inv_cancel_left] at this
    have h2 : ∑ p : Line a b c, (h (x * (y * p.out)) - h (y * p.out)) = θ x := by
      rw [Finset.sum_congr rfl fun p _ => h1 p]
      exact Equiv.sum_comp (MulAction.toPerm y) fun q : Line a b c => h (x * q.out) - h q.out
    rw [← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_assoc]; ring
  have θt : θ t = 1 := by
    have h1 : ∀ p : Line a b c, h (t * p.out) - h p.out = 1 := by
      intro p
      -- `t * p.out` is `p.out` times an odd power of `t`
      have hz : ∀ (k : ℤ) u, h (u * t ^ k) = h u + k := by
        intro k
        induction k using Int.induction_on with
        | zero => intro u; simp
        | succ k ih => intro u; rw [zpow_add_one, ← mul_assoc, ht, ih]; push_cast; ring
        | pred k ih =>
          intro u
          have := ht (u * t ^ (-(k : ℤ) - 1))
          rw [mul_assoc u, ← zpow_add_one, sub_add_cancel, ih] at this
          rw [eq_sub_of_add_eq this.symm]; push_cast; ring
      obtain ⟨j, hj⟩ := H.t_conj p.out⁻¹
      obtain ⟨j', hj'⟩ := H.t_conj p.out
      have hjo : Odd j := by
        rw [← Int.not_even_iff_odd]
        intro hev
        have e : t ^ (1 : ℤ) = t ^ (j * j') := by
          rw [mul_comm, zpow_mul, ← hj', conj_zpow, ← hj]; group
        have := (H.zpow_parity ho e).2 (hev.mul_right j')
        revert this; decide
      have e : t * p.out = p.out * t ^ j := by rw [← hj]; group
      rw [e, hz, add_sub_cancel_left]
      obtain ⟨q, rfl⟩ := hjo
      push_cast
      rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    have : θ t = ∑ _p : Line a b c, (1 : ZMod 2) := Finset.sum_congr rfl fun p _ => h1 p
    rw [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    obtain ⟨q, hq⟩ := hn
    rw [hq]; push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
  rw [θ_mul, θ_mul, θ_mul] at θt
  have : θ a + θ b + θ a + θ b = 0 := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    linear_combination (θ a + θ b) * h2
  rw [this] at θt
  exact absurd θt (by decide)

end Setup
end SquareNormal
