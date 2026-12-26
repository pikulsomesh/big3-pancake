import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Squares: a choice of one of the two matchings in each 4-cycle that keeps everything
connected. Connected means here that only constant functions satisfy the conditions. -/

open Finset

namespace TwoGen

/-- Partners in the matchings `01, 23` and `12, 30` of a 4-cycle. -/
def m4 (c : Bool) : Fin 4 → Fin 4 := if c then ![1, 0, 3, 2] else ![3, 2, 1, 0]

lemma m4_m4 (c : Bool) (i : Fin 4) : m4 c (m4 c i) = i := by revert c i; decide

lemma sq_id : ∀ f g : Fin 4 → ZMod 2, (∀ i, f (m4 true i) = f i) → (∀ i, g (m4 false i) = g i) →
    ∑ i, f i * g i = 0 → (∀ i, f i = f 0) ∨ (∀ i, g i = g 0) := by decide

lemma sq_zero : ∀ (c : Bool) (f g : Fin 4 → ZMod 2), (∀ i, f (m4 c i) = f i) →
    (∀ i, g (m4 c i) = g i) → ∑ i, f i * g i = 0 := by decide

lemma m4_const {X : Type*} {f : Fin 4 → X} (h : ∀ i, f i = f 0) (c : Bool) (i : Fin 4) :
    f (m4 c i) = f i := by rw [h, h i]

/-- `W` is a class of functions, any two of them orthogonal. If only constants lie in `W` and are
constant on each square, then one matching in each square can be chosen so that only constants lie
in `W` and are constant on the chosen edges. -/
theorem four_choice {V Q : Type*} [Fintype V] [Fintype Q] [DecidableEq Q] (e : Q × Fin 4 ≃ V)
    (W : (V → ZMod 2) → Prop) (hW : ∀ f g, W f → W g → ∑ x, f x * g x = 0)
    (hC : ∀ f, W f → (∀ q i, f (e (q, i)) = f (e (q, 0))) → ∀ x y, f x = f y) :
    ∃ c : Q → Bool, ∀ f, W f → (∀ q i, f (e (q, m4 (c q) i)) = f (e (q, i))) →
      ∀ x y, f x = f y := by
  have key : ∀ s : Finset Q, ∃ c : Q → Bool, ∀ f, W f →
      (∀ q ∈ s, ∀ i, f (e (q, m4 (c q) i)) = f (e (q, i))) →
      (∀ q ∉ s, ∀ i, f (e (q, i)) = f (e (q, 0))) → ∀ x y, f x = f y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => true, fun f h1 _ h3 => hC f h1 fun q => h3 q (by simp)⟩
    | insert q₀ s hq ih =>
      obtain ⟨c, hc⟩ := ih
      by_contra hcon
      push Not at hcon
      obtain ⟨f, f1, f2, f3, xf, yf, nf⟩ := hcon (Function.update c q₀ true)
      obtain ⟨g, g1, g2, g3, xg, yg, ng⟩ := hcon (Function.update c q₀ false)
      have old : ∀ (b : Bool) (f : V → ZMod 2),
          (∀ q ∈ insert q₀ s, ∀ i, f (e (q, m4 (Function.update c q₀ b q) i)) = f (e (q, i))) →
          ∀ q ∈ s, ∀ i, f (e (q, m4 (c q) i)) = f (e (q, i)) := by
        intro b f h q hqs i
        have := h q (mem_insert_of_mem hqs) i
        rwa [Function.update_of_ne (by rintro rfl; exact hq hqs)] at this
      have new : ∀ (f : V → ZMod 2), (∀ q ∉ insert q₀ s, ∀ i, f (e (q, i)) = f (e (q, 0))) →
          (∀ i, f (e (q₀, i)) = f (e (q₀, 0))) → ∀ q ∉ s, ∀ i, f (e (q, i)) = f (e (q, 0)) := by
        intro f h h' q hqs i
        by_cases e : q = q₀
        · subst e; exact h' i
        · exact h q (by simp [e, hqs]) i
      have hsum := hW f g f1 g1
      rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single q₀] at hsum
      · have hf0 := f2 q₀ (mem_insert_self _ _)
        have hg0 := g2 q₀ (mem_insert_self _ _)
        rw [Function.update_self] at hf0 hg0
        rcases sq_id (fun i => f (e (q₀, i))) (fun i => g (e (q₀, i))) hf0 hg0 hsum with h | h
        · exact nf (hc f f1 (old _ f f2) (new f f3 h) _ _)
        · exact ng (hc g g1 (old _ g g2) (new g g3 h) _ _)
      · intro q _ hne
        by_cases hqs : q ∈ s
        · exact sq_zero (c q) (fun i => f (e (q, i))) (fun i => g (e (q, i)))
            (old _ f f2 q hqs) (old _ g g2 q hqs)
        · have h : q ∉ insert q₀ s := by simp [hne, hqs]
          exact sq_zero true (fun i => f (e (q, i))) (fun i => g (e (q, i)))
            (m4_const (f := fun i => f (e (q, i))) (f3 q h) _)
            (m4_const (f := fun i => g (e (q, i))) (g3 q h) _)
      · simp
  obtain ⟨c, hc⟩ := key univ
  exact ⟨c, fun f h1 h2 => hc f h1 (fun q _ => h2 q) (by simp)⟩

end TwoGen
