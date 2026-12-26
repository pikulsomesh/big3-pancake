import TwoGen.Even

/-! A generator `a` of order 4, and a subgroup `K` of index two that does not contain `b`. All
cosets of `⟨b⟩` get the matching whose edges go from `g` in `K` to `g * b`. The chosen edges connect
the cosets of `⟨a⟩` as soon as an explicit subgroup is all of `K`. The order of `b` is arbitrary (it
is even, because `b` is not in `K`). -/

open Finset SimpleGraph Subgroup

namespace TwoGen

variable {G : Type*} [Group G] [Fintype G]

omit [Fintype G] in
/-- A function that does not change under right multiplication of elements of `K` by the generators
of a subgroup of `K` does not change under the whole subgroup. -/
lemma const_of_closure {K : Subgroup G} {S : Set G} (hS : S ⊆ K) {f : G → ZMod 2}
    (hf : ∀ s ∈ S, ∀ g ∈ K, f (g * s) = f g) {h : G} (hh : h ∈ closure S) :
    ∀ g ∈ K, f (g * h) = f g := by
  have hK : closure S ≤ K := (closure_le K).2 hS
  induction hh using closure_induction with
  | mem s hs => exact hf s hs
  | one => intro g _; rw [mul_one]
  | mul x y hx _ ihx ihy =>
    intro g hg
    rw [← mul_assoc, ihy _ (K.mul_mem hg (hK hx)), ihx g hg]
  | inv x hx ih =>
    intro g hg
    have := ih (g * x⁻¹) (K.mul_mem hg (K.inv_mem (hK hx)))
    rw [inv_mul_cancel_right] at this
    exact this.symm

/-- **A subgroup of index two without `b`.** Let `a` have order 4. If `a` is not in `K` and
`a ^ 2`, `b * a` generate `K`, or if `a` is in `K` and `a`, `b * a * b⁻¹` generate `K`, then the
Cayley graph has a Hamilton cycle. -/
theorem hamilton_four_sign [DecidableEq G] (a b : G) (K : Subgroup G) (hK : K.index = 2)
    (ha : orderOf a = 4) (hb : b ∉ K) (h1 : a ≠ b) (h2 : a * b ≠ 1)
    (h : (a ∉ K ∧ closure {a ^ 2, b * a} = K) ∨ (a ∈ K ∧ closure {a, b * a * b⁻¹} = K)) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have hb1 : b ≠ 1 := by rintro rfl; exact hb K.one_mem
  have m1 : ∀ x y, x * y ∈ K ↔ (x ∈ K ↔ y ∈ K) := fun x y => mul_mem_iff_of_index_two hK
  have hbi : b⁻¹ ∉ K := fun h => hb (K.inv_mem_iff.1 h)
  let β : G → G := fun g => if g ∈ K then g * b else g * b⁻¹
  have b1 : ∀ g ∈ K, β g = g * b := fun g hg => ite_eq_left hg
  have b2 : ∀ g, g ∉ K → β g = g * b⁻¹ := fun g hg => ite_eq_right hg
  refine finish_four (β := β) ha hb1 h1 h2 (fun g => ?_) (fun g => ?_) fun f hf1 hf2 => ?_
  · by_cases hg : g ∈ K
    · rw [b1 g hg, b2 _ (by rw [m1]; tauto), mul_inv_cancel_right]
    · rw [b2 g hg, b1 _ (by rw [m1]; tauto), inv_mul_cancel_right]
  · by_cases hg : g ∈ K
    · exact Or.inl (b1 g hg)
    · right; rw [b2 g hg, inv_mul_cancel_right]
  have e1 : ∀ g ∈ K, f (g * b) = f g := fun g hg => by rw [← b1 g hg, hf2]
  have e2 : ∀ g, g ∉ K → f (g * b⁻¹) = f g := fun g hg => by rw [← b2 g hg, hf2]
  -- `f` is constant on `K`, and every other element has the value of an element of `K`
  suffices key : (∀ k ∈ K, f k = f 1) ∧ ∀ g, g ∉ K → ∃ k ∈ K, f g = f k by
    have all : ∀ g, f g = f 1 := fun g => by
      by_cases hg : g ∈ K
      · exact key.1 g hg
      · obtain ⟨k, hk, hk'⟩ := key.2 g hg
        rw [hk', key.1 k hk]
    exact fun x y => (all x).trans (all y).symm
  rcases h with ⟨haK, hc⟩ | ⟨haK, hc⟩
  · refine ⟨fun k hk => ?_, fun g hg => ⟨g * a, by rw [m1]; tauto, (hf1 g).symm⟩⟩
    rw [← hc] at hk
    have := const_of_closure (K := K) (S := {a ^ 2, b * a}) (f := f)
      (by rw [← hc]; exact subset_closure) (by
        rintro s (rfl | rfl) g hg
        · rw [pow_two, ← mul_assoc, hf1, hf1]
        · rw [← mul_assoc, hf1, e1 g hg]) hk 1 K.one_mem
    rwa [one_mul] at this
  · refine ⟨fun k hk => ?_, fun g hg => ⟨g * b⁻¹, by rw [m1]; tauto, (e2 g hg).symm⟩⟩
    rw [← hc] at hk
    have := const_of_closure (K := K) (S := {a, b * a * b⁻¹}) (f := f)
      (by rw [← hc]; exact subset_closure) (by
        rintro s (rfl | rfl) g hg
        · exact hf1 g
        · have h3 : g * b ∉ K := by rw [m1]; tauto
          have h4 : g * b * a ∉ K := by rw [m1]; tauto
          rw [← mul_assoc, ← mul_assoc, e2 _ h4, hf1, e1 g hg]) hk 1 K.one_mem
    rwa [one_mul] at this

end TwoGen
