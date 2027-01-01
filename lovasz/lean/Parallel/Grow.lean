import Parallel.Double

/-! The cycle grows until it contains everything. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S U : Set C}

/-- If `U` is not everything, it can be enlarged. -/
theorem step [Finite C] {e M : ℕ} (H : Hyp x r e) (hr : orderOf r = e * M) (hM : 48 * e < M)
    (gen : ∀ V : Set C, V.Nonempty → (∀ g ∈ V, g * x ∈ V) → (∀ g ∈ V, g * r ∈ V) → V = Set.univ)
    (G : Good x r e S U) (hne : U.Nonempty) (hU : U ≠ Set.univ) :
    ∃ S' U', Good x r e S' U' ∧ U ⊂ U' := by
  have x4 := H.x4
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have fin : ∀ {S' U' : Set C} {g : C}, Good x r e S' U' → U ⊆ U' → g ∉ U → g ∈ U' →
      ∃ S' U', Good x r e S' U' ∧ U ⊂ U' := fun {S' U' g} h1 h2 h3 h4 =>
    ⟨S', U', h1, h2, fun h => h3 (h h4)⟩
  by_cases hA : ∃ g ∈ U, g * x ^ 2 ∉ U
  · obtain ⟨g, hg, hg2⟩ := hA
    by_cases h1 : g * x ∈ U <;> by_cases h3 : g * x ^ 3 ∈ U
    · -- three old lines
      have e1 : g * x ^ 3 * x ^ 1 = g := by rw [mul_assoc, ← pow_add, x4, mul_one]
      have e2 : g * x ^ 3 * x ^ 2 = g * x := by
        rw [mul_assoc, ← pow_add, show 3 + 2 = 4 + 1 from rfl, pow_add, x4, one_mul, pow_one]
      have e3 : g * x ^ 3 * x ^ 3 = g * x ^ 2 := by
        rw [mul_assoc, ← pow_add, show 3 + 3 = 4 + 2 from rfl, pow_add, x4, one_mul]
      obtain ⟨S', U', h, h4, h5⟩ := single H hr hM G (g * x ^ 3) 3 (by decide) (fun s => by
        fin_cases s
        · simp [h3]
        · show g * x ^ 3 * x ^ 1 ∈ U ↔ _
          rw [e1]; simp [hg]
        · show g * x ^ 3 * x ^ 2 ∈ U ↔ _
          rw [e2]; simp only [h1, true_iff]; decide
        · show g * x ^ 3 * x ^ 3 ∈ U ↔ _
          rw [e3]; simp only [hg2, false_iff]; decide)
      have := h5 3; rw [v3, e3] at this
      exact fin h h4 hg2 this
    · obtain ⟨S', U', h, h4, h5⟩ := single H hr hM G g 2 (by decide) (fun s => by
        fin_cases s
        · simp [hg]
        · show g * x ^ 1 ∈ U ↔ _
          rw [pow_one]; simp only [h1, true_iff]; decide
        · show g * x ^ 2 ∈ U ↔ _
          simp [hg2]
        · show g * x ^ 3 ∈ U ↔ _
          simp only [h3, false_iff]; decide)
      exact fin h h4 hg2 (h5 2)
    · have e1 : g * x ^ 3 * x ^ 1 = g := by rw [mul_assoc, ← pow_add, x4, mul_one]
      have e2 : g * x ^ 3 * x ^ 2 = g * x := by
        rw [mul_assoc, ← pow_add, show 3 + 2 = 4 + 1 from rfl, pow_add, x4, one_mul, pow_one]
      have e3 : g * x ^ 3 * x ^ 3 = g * x ^ 2 := by
        rw [mul_assoc, ← pow_add, show 3 + 3 = 4 + 2 from rfl, pow_add, x4, one_mul]
      obtain ⟨S', U', h, h4, h5⟩ := single H hr hM G (g * x ^ 3) 2 (by decide) (fun s => by
        fin_cases s
        · simp [h3]
        · show g * x ^ 3 * x ^ 1 ∈ U ↔ _
          rw [e1]; simp only [hg, true_iff]; decide
        · show g * x ^ 3 * x ^ 2 ∈ U ↔ _
          rw [e2]; simp [h1]
        · show g * x ^ 3 * x ^ 3 ∈ U ↔ _
          rw [e3]; simp only [hg2, false_iff]; decide)
      have := h5 3; rw [v3, e3] at this
      exact fin h h4 hg2 this
    · obtain ⟨S', U', h, h4, h5⟩ := single H hr hM G g 1 (by decide) (fun s => by
        fin_cases s
        · simp [hg]
        · show g * x ^ 1 ∈ U ↔ _
          rw [pow_one]; simp [h1]
        · show g * x ^ 2 ∈ U ↔ _
          simp only [hg2, false_iff]; decide
        · show g * x ^ 3 ∈ U ↔ _
          simp only [h3, false_iff]; decide)
      exact fin h h4 hg2 (h5 2)
  · push Not at hA
    obtain ⟨g0, hg0, hg0x⟩ : ∃ g ∈ U, g * x ∈ U := by
      rcases G.start with h | ⟨g, h, h'⟩
      · exact h
      · exact absurd (hA g h) h'
    set E := Subgroup.closure ({r, x ^ 2} : Set C) with hE
    have rE : r ∈ E := Subgroup.subset_closure (by simp)
    have xE : x ^ 2 ∈ E := Subgroup.subset_closure (by simp)
    have x2 : ∀ g, g * x ^ 2 ∈ U ↔ g ∈ U := fun g => by
      refine ⟨fun h => ?_, hA g⟩
      have := hA _ h
      rwa [mul_assoc, ← pow_add, x4, mul_one] at this
    have UE : ∀ h ∈ E, ∀ g, g * h ∈ U ↔ g ∈ U := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact G.line
        · exact x2
      | one => simp
      | mul y z _ _ h1 h2 => intro g; rw [← mul_assoc, h2, h1]
      | inv y _ h1 => intro g; rw [← h1]; simp
    obtain ⟨p, hp, hpx⟩ : ∃ p ∈ U, p * x ∉ U := by
      by_contra hcon
      push Not at hcon
      exact hU (gen U hne hcon fun g hg => (G.line g).2 hg)
    have hxE : x ∉ E := fun h => hpx ((UE x h p).2 hp)
    have h1e : 1 < e := by
      rcases Nat.lt_or_ge 1 e with h | h
      · exact h
      · exfalso
        have he1 : e = 1 := by have := H.he; omega
        have hc := H.cen
        rw [he1, pow_one] at hc
        apply H.nor
        have h1 : x ^ 2 * r * x ^ 2 = r * (x ^ 2 * x ^ 2) := by
          rw [((show Commute x r from hc).pow_left 2).eq, mul_assoc]
        rw [h1, ← pow_add, x4, mul_one]
        exact Subgroup.mem_zpowers r
    have hj2 : x * r ^ 1 * x ∉ E := by
      intro one
      rw [pow_one] at one
      have conj : ∀ h ∈ E, x⁻¹ * h * x ∈ E := by
        have xi : x⁻¹ = x ^ 2 * x := by
          rw [inv_eq_iff_mul_eq_one, ← pow_succ, ← pow_succ']; exact x4
        intro h hh
        induction hh using Subgroup.closure_induction with
        | mem y hy =>
          rcases hy with rfl | rfl
          · rw [xi]
            have : x ^ 2 * x * y * x = x ^ 2 * (x * y * x) := by simp only [mul_assoc]
            rw [this]; exact mul_mem xE one
          · have : x⁻¹ * x ^ 2 * x = x ^ 2 := by group
            rw [this]; exact xE
        | one => simp
        | mul y z _ _ h1 h2 =>
          have : x⁻¹ * (y * z) * x = x⁻¹ * y * x * (x⁻¹ * z * x) := by group
          rw [this]; exact mul_mem h1 h2
        | inv y _ h1 =>
          have : x⁻¹ * y⁻¹ * x = (x⁻¹ * y * x)⁻¹ := by group
          rw [this]; exact inv_mem h1
      have cov : {h : C | h ∈ E ∨ x⁻¹ * h ∈ E} = Set.univ := by
        apply gen
        · exact ⟨1, Or.inl (one_mem _)⟩
        · rintro g (h | h)
          · right; rw [← mul_assoc]; exact conj g h
          · left
            have : g * x = x ^ 2 * (x⁻¹ * (x⁻¹ * g) * x) := by group
            rw [this]; exact mul_mem xE (conj _ h)
        · rintro g (h | h)
          · left; exact mul_mem h rE
          · right; rw [← mul_assoc]; exact mul_mem h rE
      apply hU
      rw [Set.eq_univ_iff_forall]
      intro g
      have : g0⁻¹ * g ∈ {h : C | h ∈ E ∨ x⁻¹ * h ∈ E} := by rw [cov]; trivial
      rcases this with h | h
      · have := (UE _ h g0).2 hg0; rwa [mul_inv_cancel_left] at this
      · have := (UE _ h (g0 * x)).2 hg0x
        rwa [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left] at this
    have hj1 : x ^ 2 * r ^ 1 * x ^ 2 ∉ Subgroup.zpowers r := by rw [pow_one]; exact H.nor
    have h03 : p * x ^ 3 ∉ U := fun h => hpx (by
      have := hA _ h
      rwa [mul_assoc, ← pow_add, show 3 + 2 = 4 + 1 from rfl, pow_add, x4, one_mul, pow_one] at this)
    obtain ⟨S', U', h, h4, h5⟩ := double H hr hM G p one_pos h1e hj1 hxE hj2 hp (hA _ hp) hpx h03
      (by rw [x2, G.line_pow]; exact hpx)
      (by rw [show x ^ 3 = x * x ^ 2 from pow_succ' x 2, ← mul_assoc, x2])
    exact fin h h4 hpx h5

/-- **Everything on one cycle.** -/
theorem one_cycle [Finite C] {e M : ℕ} (H : Hyp x r e) (hr : orderOf r = e * M) (hM : 48 * e < M)
    (gen : ∀ V : Set C, V.Nonempty → (∀ g ∈ V, g * x ∈ V) → (∀ g ∈ V, g * r ∈ V) → V = Set.univ) :
    ∃ S, ∃ hS : Inv x S, ∀ u v, (sw x r S hS).SameCycle u v := by
  have start : Good x r e ∅ (Subgroup.zpowers r : Set C) := by
    have hinv : Inv x (∅ : Set C) := fun g => by simp
    have hz : ∀ k : ℕ, (sw x r ∅ hinv ^ k) 1 = r ^ k := fun k => by
      have := run (r := r) hinv (g := 1) (d := k) (by simp) k le_rfl
      simpa using this
    refine ⟨hinv, fun g => ?_, Set.empty_subset _, ?_, ?_, ?_⟩
    · simp only [SetLike.mem_coe]
      exact Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers r)
    · have key : ∀ u ∈ (Subgroup.zpowers r : Set C), (sw x r ∅ hinv).SameCycle 1 u := by
        intro u hu
        have h1 := (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2 hu
        obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 h1
        rw [← hz k]
        exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
      intro u hu v hv
      exact (key u hu).symm.trans (key v hv)
    · intro g; simp
    · exact Or.inr ⟨1, one_mem _, by rw [one_mul]; exact H.x2⟩
  have main : ∀ n : ℕ, ∀ S U : Set C, Good x r e S U → U.Nonempty → Uᶜ.ncard ≤ n →
      ∃ S', Good x r e S' Set.univ := by
    intro n
    induction n with
    | zero =>
      intro S U G _ hn
      have : U = Set.univ := by
        rw [← Set.compl_empty_iff]
        exact (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
      rw [this] at G; exact ⟨S, G⟩
    | succ n ih =>
      intro S U G hne hn
      by_cases hU : U = Set.univ
      · rw [hU] at G; exact ⟨S, G⟩
      · obtain ⟨S', U', G', h⟩ := step H hr hM gen G hne hU
        refine ih S' U' G' (hne.mono h.1) ?_
        have h1 : U'ᶜ ⊂ Uᶜ := compl_lt_compl_iff_lt.2 h
        have := Set.ncard_lt_ncard h1 (Set.toFinite _)
        omega
  obtain ⟨S, G⟩ := main _ _ _ start ⟨1, one_mem _⟩ le_rfl
  exact ⟨S, G.inv, fun u v => G.one u trivial v trivial⟩

end Parallel
