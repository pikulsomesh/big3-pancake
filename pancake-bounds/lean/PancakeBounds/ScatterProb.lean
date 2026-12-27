import PancakeBounds.RestartRandom

/-!
# Means over the choices of a finite set of rows

`Ex f` is the mean of `f` over all functions `α → Fin K`. `Ex_mul`: the product rule for functions of different places. `Ex_none`: the probability that no
place of `H` has the value `0`.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.FT.Restart Finset

variable {α : Type} [Fintype α] [DecidableEq α] {K : ℕ}

def Ex (f : (α → Fin K) → ℚ) : ℚ := (∑ ω, f ω) / Fintype.card (α → Fin K)

/-- `f` looks only at the places in `A` -/
def On (f : (α → Fin K) → ℚ) (A : Set α) : Prop := ∀ ω ω', (∀ a ∈ A, ω a = ω' a) → f ω = f ω'

theorem On.mono {f : (α → Fin K) → ℚ} {A B : Set α} (h : On f A) (hAB : A ⊆ B) : On f B := fun ω ω' h' => h ω ω' fun a ha => h' a (hAB ha)
theorem On.mul {f g : (α → Fin K) → ℚ} {A : Set α} (h : On f A) (h' : On g A) : On (fun ω => f ω * g ω) A := fun ω ω' e => by
  show f ω * g ω = f ω' * g ω'
  rw [h ω ω' e, h' ω ω' e]
theorem On.add {f g : (α → Fin K) → ℚ} {A : Set α} (h : On f A) (h' : On g A) : On (fun ω => f ω + g ω) A := fun ω ω' e => by
  show f ω + g ω = f ω' + g ω'
  rw [h ω ω' e, h' ω ω' e]

theorem card_pos' (hK : 0 < K) : (0 : ℚ) < Fintype.card (α → Fin K) := by
  have : Nonempty (α → Fin K) := ⟨fun _ => ⟨0, hK⟩⟩
  exact_mod_cast Fintype.card_pos

theorem Ex_add (f g : (α → Fin K) → ℚ) : Ex (fun ω => f ω + g ω) = Ex f + Ex g := by unfold Ex; rw [sum_add_distrib, add_div]
theorem Ex_sub (f g : (α → Fin K) → ℚ) : Ex (fun ω => f ω - g ω) = Ex f - Ex g := by unfold Ex; rw [sum_sub_distrib, sub_div]
theorem Ex_smul (c : ℚ) (f : (α → Fin K) → ℚ) : Ex (fun ω => c * f ω) = c * Ex f := by unfold Ex; rw [← mul_sum, mul_div_assoc]
theorem Ex_const (hK : 0 < K) (c : ℚ) : Ex (fun _ : α → Fin K => c) = c := by
  unfold Ex; rw [sum_const, nsmul_eq_mul, card_univ]; field_simp [(card_pos' (α := α) hK).ne']
theorem Ex_mono {f g : (α → Fin K) → ℚ} (h : ∀ ω, f ω ≤ g ω) : Ex f ≤ Ex g :=
  div_le_div_of_nonneg_right (sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)
theorem Ex_sum {κ : Type*} (s : Finset κ) (f : κ → (α → Fin K) → ℚ) : Ex (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, Ex (f k) := by
  unfold Ex; rw [sum_comm, sum_div]
theorem Ex_nonneg {f : (α → Fin K) → ℚ} (h : ∀ ω, 0 ≤ f ω) : 0 ≤ Ex f := div_nonneg (sum_nonneg fun ω _ => h ω) (Nat.cast_nonneg _)

theorem exists_ge (hK : 0 < K) (f : (α → Fin K) → ℚ) : ∃ ω, Ex f ≤ f ω := by
  by_contra h
  push Not at h
  have h1 : ∑ ω, f ω < ∑ _ω : α → Fin K, Ex f := sum_lt_sum_of_nonempty ⟨fun _ => ⟨0, hK⟩, mem_univ _⟩ fun ω _ => h ω
  rw [sum_const, nsmul_eq_mul, card_univ] at h1
  have : (Fintype.card (α → Fin K) : ℚ) * Ex f = ∑ ω, f ω := by unfold Ex; rw [mul_div_cancel₀ _ (card_pos' (α := α) hK).ne']
  linarith

/-- **The product rule.** -/
theorem Ex_mul (hK : 0 < K) {f g : (α → Fin K) → ℚ} {A B : Set α} (hf : On f A) (hg : On g B) (h : Disjoint A B) :
    Ex (fun ω => f ω * g ω) = Ex f * Ex g := by
  classical
  let mix : (α → Fin K) → (α → Fin K) → α → Fin K := fun ω ω' a => if a ∈ A then ω a else ω' a
  have h1 : ∑ x : (α → Fin K) × (α → Fin K), f x.1 * g x.2 = ∑ x : (α → Fin K) × (α → Fin K), f x.1 * g x.1 := by
    refine sum_nbij' (fun x => (mix x.1 x.2, mix x.2 x.1)) (fun x => (mix x.1 x.2, mix x.2 x.1)) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨ω, ω'⟩ -
      refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> by_cases ha : a ∈ A <;> simp [mix, ha]
    · rintro ⟨ω, ω'⟩ -
      refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> by_cases ha : a ∈ A <;> simp [mix, ha]
    · rintro ⟨ω, ω'⟩ -
      show f ω * g ω' = f (mix ω ω') * g (mix ω ω')
      rw [hf (mix ω ω') ω fun a ha => by simp [mix, ha], hg (mix ω ω') ω' fun a ha => by
        simp [mix, Set.disjoint_right.1 h ha]]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  simp only [← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, card_univ] at h1
  have h0 := (card_pos' (α := α) hK).ne'
  have h2 : ∑ x, f x * (((Fintype.card (α → Fin K) : ℕ) : ℚ) * g x) = Fintype.card (α → Fin K) * ∑ x, f x * g x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
  unfold Ex
  rw [div_mul_div_comm, h1, h2, div_eq_div_iff h0 (mul_ne_zero h0 h0)]
  ring

open Classical in
theorem Ex_one (hK : 0 < K) (a : α) : Ex (fun ω : α → Fin K => ind ((ω a).val = 0)) = 1 / K := by
  have h1 := cut_mean hK a
  have h0 := card_pos' (α := α) hK
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  unfold Ex
  rw [div_eq_div_iff h0.ne' hK'.ne', one_mul, ← h1, mul_comm]

open Classical in
theorem Ex_none (hK : 0 < K) (H : Finset α) : Ex (fun ω : α → Fin K => ind (∀ a ∈ H, (ω a).val ≠ 0)) = (1 - 1 / K) ^ H.card := by
  induction H using Finset.induction_on with
  | empty => simp [ind_pos, Ex_const hK]
  | insert a H ha ih =>
    have e : (fun ω : α → Fin K => ind (∀ b ∈ insert a H, (ω b).val ≠ 0)) = fun ω => (1 - ind ((ω a).val = 0)) * ind (∀ b ∈ H, (ω b).val ≠ 0) := by
      funext ω
      by_cases h1 : (ω a).val = 0
      · rw [ind_pos h1, ind_neg (fun h => h a (mem_insert_self _ _) h1)]; ring
      · rw [ind_neg h1]
        by_cases h2 : ∀ b ∈ H, (ω b).val ≠ 0
        · rw [ind_pos h2, ind_pos fun b hb => by
            rcases mem_insert.1 hb with rfl | hb
            exacts [h1, h2 b hb]]; ring
        · rw [ind_neg h2, ind_neg fun h => h2 fun b hb => h b (mem_insert_of_mem hb)]; ring
    rw [e, Ex_mul hK (A := {a}) (B := (H : Set α)) (fun ω ω' h => by rw [h a rfl]) (fun ω ω' h => by
      congr 1; exact propext ⟨fun h' b hb => by rw [← h b hb]; exact h' b hb, fun h' b hb => by rw [h b hb]; exact h' b hb⟩)
      (by simpa using ha), ih, Ex_sub, Ex_const hK, Ex_one hK, card_insert_of_notMem ha, pow_succ]
    ring

end Pancake.FT.Scat
