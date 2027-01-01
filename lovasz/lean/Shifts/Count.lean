import Shifts.SymplecticType
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting orbits

`indep`: for pairwise commuting elements `e` of `D`, no two of which are twins, the functions
`z ↦ [z does not commute with e]` on `D` are linearly independent over the rational numbers.
-/

open scoped Classical

namespace Shifts

variable {G : Type*} [Group G] {D : Set G}

/-- The set of weights that are orthogonal to all the functions is closed under multiplication by these
functions. -/
lemma Sympl.mult (hD : Sympl D) {W : Finset G} (hW : ∀ e ∈ W, e ∈ D)
    (hcomm : ∀ e ∈ W, ∀ e' ∈ W, Commute e e') {c : G → ℚ}
    (hc : ∀ z ∈ D, ∑ e ∈ W, (if Commute e z then 0 else c e) = 0) {z₀ z : G} (hz₀ : z₀ ∈ D) (hz : z ∈ D) :
    ∑ e ∈ W, (if Commute e z₀ then 0 else if Commute e z then 0 else c e) = 0 := by
  -- first when `z` and `z₀` do not commute
  have key : ∀ z ∈ D, ¬ Commute z z₀ →
      ∑ e ∈ W, (if Commute e z₀ then 0 else if Commute e z then 0 else c e) = 0 := by
    intro z hz h
    have h1 := hc z hz
    have h2 := hc z₀ hz₀
    have h3 := hc _ (hD.mem3 hz hz₀)
    have h4 : ∀ e ∈ W, 2 * (if Commute e z₀ then 0 else if Commute e z then 0 else c e) =
        (if Commute e z then 0 else c e) + (if Commute e z₀ then 0 else c e) -
          (if Commute e (z * z₀ * z) then 0 else c e) := by
      intro e he
      have h5 := hD.add hz hz₀ (hW e he) h
      by_cases a : Commute e z <;> by_cases b : Commute e z₀ <;> simp [a, b, h5]; ring
    have h6 : 2 * ∑ e ∈ W, (if Commute e z₀ then 0 else if Commute e z then 0 else c e) = 0 := by
      rw [Finset.mul_sum, Finset.sum_congr rfl h4, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        h1, h2, h3]; norm_num
    linarith
  by_cases h : Commute z z₀
  · by_cases hex : ∃ e₀ ∈ W, ¬ Commute e₀ z₀ ∧ ¬ Commute e₀ z
    · obtain ⟨e₀, he₀, a, b⟩ := hex
      have h1 : ¬ Commute (e₀ * z * e₀) z₀ := fun h' => a (((hD.add (hW _ he₀) hz hz₀ b).1 h'.symm).2 h.symm).symm
      refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) (key _ (hD.mem3 (hW _ he₀) hz) h1)
      have h2 := hD.add (hW _ he₀) hz (hW e he) b
      have h3 : Commute e (e₀ * z * e₀) ↔ Commute e z := by
        rw [h2]; exact ⟨fun h => h.1 (hcomm e he e₀ he₀), fun h => ⟨fun _ => h, fun _ => hcomm e he e₀ he₀⟩⟩
      simp only [h3]
    · push Not at hex
      refine Finset.sum_eq_zero fun e he => ?_
      by_cases a : Commute e z₀
      · simp [a]
      · simp [hex e he a]
  · exact key z hz h

/-- **Independence.** -/
theorem Sympl.indep (hD : Sympl D) (c : G → ℚ) : ∀ (n : ℕ) (W : Finset G), W.card = n →
    (∀ e ∈ W, e ∈ D) → (∀ e ∈ W, ∀ e' ∈ W, Commute e e') →
    (∀ e ∈ W, ∀ e' ∈ W, e ≠ e' → ∃ z ∈ D, ¬ (Commute e z ↔ Commute e' z)) →
    (∀ e ∈ W, ∃ z ∈ D, ¬ Commute e z) →
    (∀ z ∈ D, ∑ e ∈ W, (if Commute e z then 0 else c e) = 0) → ∀ e ∈ W, c e = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hWn hW hcomm hsep hnc hc e he
    by_cases h1 : ∃ e' ∈ W, e ≠ e'
    · obtain ⟨e', he', hne⟩ := h1
      obtain ⟨z₀, hz₀, hs⟩ := hsep e he e' he' hne
      -- the two parts
      have part : ∀ U : Finset G, U ⊂ W → (∀ z ∈ D, ∑ e ∈ U, (if Commute e z then 0 else c e) = 0) →
          ∀ e ∈ U, c e = 0 := fun U hU hz =>
        ih _ (hWn ▸ Finset.card_lt_card hU) U rfl (fun e he => hW e (hU.1 he))
          (fun e he e' he' => hcomm e (hU.1 he) e' (hU.1 he'))
          (fun e he e' he' => hsep e (hU.1 he) e' (hU.1 he')) (fun e he => hnc e (hU.1 he)) hz
      have s1 : ∀ z ∈ D, ∑ e ∈ W.filter (fun e => ¬ Commute e z₀), (if Commute e z then 0 else c e) = 0 := by
        intro z hz
        rw [Finset.sum_filter]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (hD.mult hW hcomm hc hz₀ hz)
        by_cases a : Commute e z₀ <;> simp [a]
      have s2 : ∀ z ∈ D, ∑ e ∈ W.filter (fun e => Commute e z₀), (if Commute e z then 0 else c e) = 0 := by
        intro z hz
        have h2 := Finset.sum_filter_add_sum_filter_not W (fun e => Commute e z₀)
          (fun e => if Commute e z then 0 else c e)
        rw [s1 z hz, add_zero, hc z hz] at h2
        exact h2
      have t : ∀ p : G → Prop, ∀ a ∈ W, ¬ p a → W.filter p ⊂ W := fun p a ha hp =>
        Finset.filter_ssubset.2 ⟨a, ha, hp⟩
      by_cases a : Commute e z₀
      · have b : ¬ Commute e' z₀ := fun b => hs ⟨fun _ => b, fun _ => a⟩
        exact part _ (t _ e' he' b) s2 e (Finset.mem_filter.2 ⟨he, a⟩)
      · have b : Commute e' z₀ := by
          by_contra b; exact hs ⟨fun h => absurd h a, fun h => absurd h b⟩
        have t1 : W.filter (fun e => ¬ Commute e z₀) ⊂ W :=
          Finset.filter_ssubset.2 ⟨e', he', fun h => h b⟩
        exact part _ t1 s1 e (Finset.mem_filter.2 ⟨he, a⟩)
    · push Not at h1
      obtain ⟨z, hz, hez⟩ := hnc e he
      have h2 := hc z hz
      have h3 : W = {e} := Finset.eq_singleton_iff_unique_mem.2 ⟨he, fun a ha => (h1 a ha).symm⟩
      rw [h3, Finset.sum_singleton, ite_eq_right hez] at h2
      exact h2

/-- A linear system with fewer equations than unknowns has a nonzero solution. -/
lemma exists_solution {A B : Type*} [Fintype A] [Fintype B] (h : Fintype.card B < Fintype.card A)
    (m : A → B → ℚ) : ∃ c : A → ℚ, c ≠ 0 ∧ ∀ b, ∑ a, c a * m a b = 0 := by
  let f : (A → ℚ) →ₗ[ℚ] (B → ℚ) :=
    { toFun := fun c b => ∑ a, c a * m a b
      map_add' := fun c c' => by
        ext b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext b; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have h1 : LinearMap.ker f ≠ ⊥ := f.ker_ne_bot_of_finrank_lt (by simpa using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 h1
  exact ⟨c, hc0, fun b => congrFun (LinearMap.mem_ker.1 hc) b⟩

end Shifts

#print axioms Shifts.Sympl.indep
#print axioms Shifts.exists_solution
