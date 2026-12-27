import PancakeBounds.ScatterShare
import Mathlib.Data.List.NodupEquivFin

/-!
# Theorem A: pairs of stacks with a share of pancakes far from short cycles
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Pancake.FT.Scat
open Pancake.Rows Pancake.FT.Game Pancake.FT Pancake.FT.Restart Finset Equiv

theorem sorted_full (n : ℕ) : Full (sorted n) := by
  have e : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
  exact ⟨by rw [e]; exact List.nodup_finRange n, fun a => by rw [e]; exact List.mem_finRange a⟩

/-- the case where one stack is sorted and the other has all pancakes the right way up -/
theorem clear_sorted {θ : ℚ} (hθ : 0 < θ) : ∃ (R : ℕ) (δ C : ℚ), 0 < δ ∧ ∀ (n : ℕ) (P : Stack (Fin n)), Full P → (∀ x ∈ P, x.2 = true) →
    θ * n ≤ {a | Clear P (sorted n) R a}.ncard →
    ∃ (k : ℕ) (T : Stack (Fin n)), Turned ∅ (sorted n) T ∧ SReach k P T ∧ (k : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨R, δ, C, hδ, main⟩ := share (show 0 < θ / 2 by linarith)
  obtain ⟨C₃, mix⟩ := Lay.mixed_two 1 (by norm_num)
  set c := {w : List (Bool × Bool) | w.length ≤ R}.ncard * 7 with hc
  have q0 : 0 ≤ (1 + δ) * (2 * c / θ) := by positivity
  refine ⟨R, δ, max C 0 + max C₃ 0 + (1 + δ) * (2 * c / θ), hδ, ?_⟩
  intro n P hP hpos h
  have m1 := le_max_left C 0; have m2 := le_max_right C 0
  have m3 := le_max_left C₃ 0; have m4 := le_max_right C₃ 0
  obtain ⟨p, hp⟩ := exists_suc hP
  by_cases hn : (c : ℚ) ≤ θ / 2 * n
  · obtain ⟨k, T, h1, h2, h3⟩ := main n P p hP hpos hp (by
      have s1 : {a | Clear P (sorted n) R a} ⊆ Sg p (finRotate n) (Nc P) R ∪ {a | ¬ ∀ g : FG, g.norm ≤ R → Nc P (lf p (finRotate n) g a)} := by
        intro a ha
        by_cases h' : ∀ g : FG, g.norm ≤ R → Nc P (lf p (finRotate n) g a)
        · exact .inl (clear_free hp h' ha)
        · exact .inr h'
      have s2 := (Set.ncard_le_ncard s1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have s3 := s2.trans (Nat.add_le_add_left (inside_card hP R) _)
      rw [← hc] at s3
      have s4 : ({a | Clear P (sorted n) R a}.ncard : ℚ) ≤ (Sg p (finRotate n) (Nc P) R).ncard + c := by exact_mod_cast s3
      linarith)
    exact ⟨k, T, h1, h2, by linarith⟩
  · obtain ⟨k, T, h1, h2, h3⟩ := mix (Fin n) ∅ P (sorted n) hP (sorted_full n)
    refine ⟨k, T, h1, h2, ?_⟩
    rw [Set.ncard_empty, Set.compl_empty, Set.ncard_univ, Nat.card_fin] at h3
    have h4 : (n : ℚ) ≤ 2 * c / θ := by rw [le_div_iff₀ hθ]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 + δ by linarith)
    push_cast at h3
    linarith

section
variable {α β : Type} {P Q : Stack α} {P' Q' : Stack β} (e : β ≃ α)

theorem below_map (h : P.map Prod.fst = (P'.map Prod.fst).map e) (a b : β) : Below P (e a) (e b) ↔ Below P' a b := by
  constructor
  · rintro ⟨A, B, h'⟩
    refine ⟨A.map e.symm, B.map e.symm, ?_⟩
    rw [h] at h'
    have := congrArg (List.map e.symm) h'
    simpa [Function.comp_def] using this
  · rintro ⟨A, B, h'⟩
    exact ⟨A.map e, B.map e, by rw [h, h']; simp⟩

theorem walk_map (h : P.map Prod.fst = (P'.map Prod.fst).map e) (h' : Q.map Prod.fst = (Q'.map Prod.fst).map e) (w : List (Bool × Bool)) (a b : β) :
    Walk P' Q' w a b → Walk P Q w (e a) (e b) := by
  induction w generalizing a with
  | nil => intro h; exact congrArg e h
  | cons x w ih =>
    rintro ⟨c, h1, h2⟩
    refine ⟨e c, ?_, ih c h2⟩
    rcases x with ⟨_ | _, _ | _⟩
    · exact (below_map e h' _ _).2 h1
    · exact (below_map e h' _ _).2 h1
    · exact (below_map e h _ _).2 h1
    · exact (below_map e h _ _).2 h1
end

/-- **Theorem A.** `P` and `Q` are two stacks of the same pancakes; the signs of `Q` are free (`Turned ∅`), so `k` flips bring the
order of `P` to the order of `Q`. If at least a share `θ` of the pancakes is not on a closed walk of at most `R` steps without a step back,
then `k ≤ (4/3 - δ) n + C`. `R`, `δ`, `C` depend on `θ` only. -/
theorem theoremA {θ : ℚ} (hθ : 0 < θ) : ∃ (R : ℕ) (δ C : ℚ), 0 < δ ∧ ∀ (α : Type) [Fintype α] (P Q : Stack α), Full P → Full Q →
    θ * Fintype.card α ≤ {a | Clear P Q R a}.ncard →
    ∃ (k : ℕ) (Q' : Stack α), Turned ∅ Q Q' ∧ SReach k P Q' ∧ (k : ℚ) ≤ (4 / 3 - δ) * Fintype.card α + C := by
  classical
  obtain ⟨R, δ, C, hδ, main⟩ := clear_sorted hθ
  refine ⟨R, δ, C, hδ, ?_⟩
  intro α _ P Q hP hQ h
  obtain ⟨n, e, he⟩ : ∃ (n : ℕ) (e : Fin n ≃ α), Q.map Prod.fst = (List.finRange n).map e :=
    ⟨_, List.Nodup.getEquivOfForallMemList _ hQ.1 hQ.2, (List.map_get_finRange _).symm⟩
  have hs : (sorted n).map Prod.fst = List.finRange n := by simp [sorted, Function.comp_def]
  have hcard : Fintype.card α = n := by rw [← Fintype.card_congr e, Fintype.card_fin]
  rw [hcard] at h ⊢
  let P' : Stack (Fin n) := P.map fun x => (e.symm x.1, true)
  have hP' : P.map Prod.fst = (P'.map Prod.fst).map e := by simp [P', Function.comp_def]
  have e1 : P'.map Prod.fst = (P.map Prod.fst).map e.symm := by simp [P', Function.comp_def]
  have fP : Full P' := ⟨by rw [e1]; exact hP.1.map e.symm.injective, fun a => by rw [e1]; exact List.mem_map.2 ⟨e a, hP.2 _, by simp⟩⟩
  have hsub : {a | Clear P Q R a}.ncard ≤ {a | Clear P' (sorted n) R a}.ncard := by
    refine Set.ncard_le_ncard_of_injOn e.symm ?_ e.symm.injective.injOn (Set.toFinite _)
    intro a ha w h1 h2 h3 h4
    have := walk_map e hP' (by rw [he, hs]) w _ _ h4
    rw [Equiv.apply_symm_apply] at this
    exact ha w h1 h2 h3 this
  obtain ⟨k, T, h1, h2, h3⟩ := main n P' fP (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; rfl) (h.trans (by exact_mod_cast hsub))
  -- back to `P` with its signs
  let Y : Fin n → Stack α := fun i => [(e i, decide ((e i, true) ∈ P))]
  have hu : ∀ x ∈ P, decide ((x.1, true) ∈ P) = x.2 := by
    rintro ⟨a, b⟩ hx
    cases b with
    | true => simpa using hx
    | false =>
      simp only [decide_eq_false_iff_not]
      intro h'
      have := List.inj_on_of_nodup_map hP.1 hx h' rfl
      simp at this
  have hYP : flat Y P' = P := by
    have : ∀ P₁ : Stack α, (∀ x ∈ P₁, x ∈ P) → flat Y (P₁.map fun x => (e.symm x.1, true)) = P₁ := by
      intro P₁
      induction P₁ with
      | nil => intro _; rfl
      | cons x P₁ ih =>
        intro hx
        have h1 := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
        have h2 := hu x (hx x List.mem_cons_self)
        simp only [flat, List.map_cons, List.flatMap_cons] at h1 ⊢
        rw [h1]
        simp [Y, sgn, h2]
    exact this P fun _ h => h
  have hY1 : ∀ T : Stack (Fin n), (flat Y T).map Prod.fst = (T.map Prod.fst).map e := by
    intro T
    induction T with
    | nil => rfl
    | cons x T ih =>
      simp only [flat, List.flatMap_cons, List.map_append, List.map_cons] at ih ⊢
      rw [ih]
      rcases x with ⟨i, _ | _⟩ <;> simp [Y, sgn, rv]
  have h4 := Burnt.reach_flat Y h2
  rw [hYP] at h4
  refine ⟨k, flat Y T, Lay.turned_of hQ ?_ fun x _ hx => absurd hx (Set.notMem_empty _), h4, h3⟩
  rw [hY1, h1.map_fst, hs, he]

/-- the same with prefix flips of stacks without signs -/
theorem theoremA_flips {θ : ℚ} (hθ : 0 < θ) : ∃ (R : ℕ) (δ C : ℚ), 0 < δ ∧ ∀ (α : Type) [Fintype α] (P Q : Stack α), Full P → Full Q →
    θ * Fintype.card α ≤ {a | Clear P Q R a}.ncard →
    ∃ ks : List ℕ, flips ks (P.map Prod.fst) = Q.map Prod.fst ∧ (ks.length : ℚ) ≤ (4 / 3 - δ) * Fintype.card α + C := by
  obtain ⟨R, δ, C, hδ, main⟩ := theoremA hθ
  refine ⟨R, δ, C, hδ, fun α _ P Q hP hQ h => ?_⟩
  obtain ⟨k, Q', h1, h2, h3⟩ := main α P Q hP hQ h
  obtain ⟨ks, h4, h5⟩ := h2.reach
  exact ⟨ks, by rw [h5, h1.map_fst], le_trans (by exact_mod_cast h4) h3⟩

end Pancake.FT.Scat
