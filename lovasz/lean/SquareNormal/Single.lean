import SquareNormal.Central
import SquareNormal.OneLine

/-! If `c` commutes with `t = (a * b) ^ 2` and there is only one line, that is `a ∈ ⟨b, c, t⟩`, there is a
Hamilton cycle: either the Cayley graph is bipartite, or `a` is a power of `b * c` times a power of `t`. In the
second case `(a * c) ^ 2` is a power of `t` and `(a * c) ^ 4 = 1`, and the theorem on powers of two applies to
`a, c, b`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Setup
variable {a b c : G} (H : Setup a b c) (X : Cen a b c)
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

lemma rt_mul {x y : G} (hx : Rt a b c x) (hy : Rt a b c y) : Rt a b c (x * y) := by
  obtain ⟨m, z, hz, rfl⟩ := hx
  obtain ⟨m', z', hz', rfl⟩ := hy
  obtain ⟨w, hw, e⟩ := H.z_swap hz (ρ ^ m')
  refine ⟨m + m', w * z', Subgroup.mul_mem _ hw hz', ?_⟩
  rw [zpow_add, mul_assoc (ρ ^ m) z, ← mul_assoc z, e]; simp only [mul_assoc]

lemma rt_inv {x : G} (hx : Rt a b c x) : Rt a b c x⁻¹ := by
  obtain ⟨m, z, hz, rfl⟩ := hx
  obtain ⟨w, hw, e⟩ := H.z_swap (Subgroup.inv_mem _ hz) (ρ ^ (-m))
  exact ⟨-m, w, hw, by rw [mul_inv_rev, ← zpow_neg, e]⟩

/-- `c` commutes with the powers of `t`. -/
lemma cz {z : G} (hz : z ∈ Subgroup.zpowers t) : c * z * c⁻¹ = z := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
  rw [← conj_zpow, X.ct]

/-- The theorem if `a ∈ ⟨b, c, t⟩`. -/
theorem ham_of_one [Fintype G] (haD : a ∈ D a b c) : Ham a b c := by
  have top : ∀ g : G, g ∈ D a b c := by
    have h : Subgroup.closure ({a, b, c} : Set G) ≤ D a b c := by
      refine (Subgroup.closure_le _).2 ?_
      rintro x (h | h | h) <;> rw [h]
      exacts [haD, H.bD, H.cD]
    rw [H.gen] at h
    exact fun g => h (Subgroup.mem_top g)
  by_cases hra : Rt a b c a
  · obtain ⟨m, z, hz, ha⟩ := hra
    have hcρ : c * ρ * c⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.rcc]
    have h1 : c * a * c⁻¹ = ρ ^ (-m) * z := by
      have e : c * (ρ ^ m * z) * c⁻¹ = (c * ρ ^ m * c⁻¹) * (c * z * c⁻¹) := by group
      rw [← conj_zpow, hcρ, H.cz X hz, inv_zpow, ← zpow_neg] at e
      rw [← e, ← ha]
    have h2 : (a * c) ^ 2 = a * (c * a * c⁻¹) := by rw [H.ci, pow_two]; simp only [mul_assoc]
    have hw : (a * c) ^ 2 ∈ Subgroup.zpowers t := by
      have e : a * (ρ ^ (-m) * z) = (ρ ^ m * z * (ρ ^ m)⁻¹) * z := by
        calc a * (ρ ^ (-m) * z) = (ρ ^ m * z) * (ρ ^ (-m) * z) := by rw [← ha]
          _ = _ := by rw [zpow_neg]; group
      rw [h2, h1, e]; exact Subgroup.mul_mem _ (H.z_conj hz _) hz
    have h3 : (a * c) ^ 2 = ((a * c) ^ 2)⁻¹ := by
      have e1 := H.cz X hw
      have e2 : c * (a * c) ^ 2 * c⁻¹ = ((a * c) ^ 2)⁻¹ := by
        rw [pow_two, mul_inv_rev, mul_inv_rev, H.ai, H.ci]
        simp only [← mul_assoc, H.rcc]
      exact e1.symm.trans e2
    have h4 : (a * c) ^ 2 ^ 2 = 1 := by
      rw [show (2 : ℕ) ^ 2 = 2 * 2 by norm_num, pow_mul]
      nth_rw 1 [pow_two ((a * c) ^ 2), h3]; exact inv_mul_cancel _
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h4)
    have hN : b * (a * c) ^ 2 * b ∈ Subgroup.zpowers ((a * c) ^ 2) := by
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hw
      have : b * (a * c) ^ 2 * b⁻¹ = ((a * c) ^ 2)⁻¹ := by
        rw [← hi, ← conj_zpow, H.btb, inv_zpow]
      rw [H.bi] at this
      rw [this]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
    have o2 : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun {x} h1 h2 =>
      orderOf_eq_prime (by rw [pow_two]; exact h1) h2
    have hab : a ≠ b := fun h => H.aE (by rw [h]; exact Subgroup.subset_closure (by simp))
    have hset : ({a, c, b} : Set G) = {a, b, c} := by ext x; simp; tauto
    have := hamilton_power_of_two a c b (o2 H.aa H.a1) (o2 H.cc H.c1) (o2 H.bb H.b1) H.ac hab
      (by rw [hset]; exact H.gen) hk hN
    rwa [hset] at this
  · have fa : ∀ g, Rt a b c (g * a) ↔ ¬ Rt a b c g := by
      intro g
      constructor
      · intro h1 h2
        refine hra ?_
        have := H.rt_mul X (H.rt_inv X h2) h1
        rwa [inv_mul_cancel_left] at this
      · intro h
        have h1 := (H.rt_b X (top g)).2 h
        have h2 : Rt a b c (b * a) := by
          by_contra h2; exact hra ((H.rt_xor X haD).2 h2)
        have := H.rt_mul X h1 h2
        rwa [← mul_assoc, H.rbb] at this
    have fl : ∀ g, ∀ s ∈ ({a, b, c} : Set G), (Rt a b c (g * s) ↔ ¬ Rt a b c g) := by
      intro g s hs
      rcases hs with h | h | h <;> rw [h]
      exacts [fa g, H.rt_b X (top g), H.rt_c X (top g)]
    have hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite := by
      refine ⟨SimpleGraph.Coloring.mk (fun g => if Rt a b c g then (0 : Fin 2) else 1) ?_⟩
      intro g g' hadj
      obtain ⟨-, s, hs, h | h⟩ := (SimpleGraph.mulCayley_adj' _ _ _).1 hadj
      · rw [← h]
        have := fl g s hs
        by_cases h1 : Rt a b c g <;> simp [this, h1]
      · rw [h]
        have := fl g' s hs
        by_cases h1 : Rt a b c g' <;> simp [this, h1]
    obtain ⟨σ, σa, σb, σc⟩ := exists_sign ⟨H.aa, H.a1⟩ ⟨H.bb, H.b1⟩ ⟨H.cc, H.c1⟩ H.gen hbip
    exact H.ham_of_mem ⟨X.ct, X.o3, σa, σb, σc⟩ haD

/-- **All cases but one.** -/
theorem ham_of_cen [Fintype G]
    (h : a ∈ D a b c ∨ Even (Fintype.card (Line a b c)) ∨ a * c * b * c * a ∉ D a b c) : Ham a b c := by
  by_cases haD : a ∈ D a b c
  · exact H.ham_of_one X haD
  · exact H.ham_of_lines X haD (h.resolve_left haD)

end Setup
end SquareNormal
