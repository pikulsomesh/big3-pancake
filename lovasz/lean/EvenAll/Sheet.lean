import Explode.Double

/-! Sheets of the double cover. A set of vertices that takes one of the two vertices over almost
every point and is cut by few triples does not exist if there are enough points with one vertex, or
if the exchange `κ` has a square root among the symmetries. -/

namespace EvenAll

universe u

open Finset HardCase Explode
open Classical

set_option linter.unusedSectionVars false

/-- the number of triples that meet `A` and its complement -/
noncomputable def cutc {X T : Type u} [Fintype T] (τ : T → Finset X) (A : Finset X) : ℕ :=
  (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

/-- the vertices over points that miss `S` -/
noncomputable def out {V V' : Type u} [Fintype V'] (π : V' → V) (S : Finset V') : Finset V' :=
  univ.filter fun x => π x ∉ S.image π

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {n u : ℕ}

lemma cutc_inter (A B : Finset V') : cutc τ (A ∩ B) ≤ cutc τ A + cutc τ B := by
  unfold cutc
  refine (card_le_card fun t ht => ?_).trans (card_union_le _ _)
  obtain ⟨-, ⟨x, hx, hxA⟩, y, hy, hyA⟩ := mem_filter.1 ht
  rw [mem_inter] at hxA
  by_cases h : y ∈ A
  · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨x, hx, hxA.2⟩, y, hy,
      fun h' => hyA (mem_inter.2 ⟨h, h'⟩)⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨x, hx, hxA.1⟩, y, hy, h⟩)

/-- A symmetry of the system of triples does not increase cuts. -/
lemma cutc_image {χ : V' → V'} {χT : T → T} (hT : Function.Surjective χT)
    (htau : ∀ t, τ (χT t) = (τ t).image χ) (hi : Function.Injective χ) (A : Finset V') :
    cutc τ (A.image χ) ≤ cutc τ A := by
  unfold cutc
  refine le_trans (card_le_card fun t ht => ?_) (card_image_le (f := χT))
  obtain ⟨t', rfl⟩ := hT t
  obtain ⟨-, ⟨x, hx, hxA⟩, y, hy, hyA⟩ := mem_filter.1 ht
  rw [htau, mem_image] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ⟨x', hx', ?_⟩, y', hy', ?_⟩)
  · obtain ⟨z, hz, h⟩ := mem_image.1 hxA
    rwa [← hi h]
  · exact fun h => hyA (mem_image_of_mem _ h)

/-- Counting vertices by their points. -/
lemma card_filter_fib (E : Dbl σ w τ π κ kT) (hw : ∀ x, w x = 1 ∨ w x = 2) (P : V → Prop)
    [DecidablePred P] :
    (univ.filter fun x => P (π x)).card = ∑ W ∈ univ.filter P, w W := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := univ.filter P) fun x hx => by
    simpa using (mem_filter.1 hx).2]
  refine sum_congr rfl fun W hW => ?_
  rw [← E.fib hw W]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · rintro rfl; exact ⟨(mem_filter.1 hW).2, rfl⟩

lemma card_out (E : Dbl σ w τ π κ kT) (hw : ∀ x, w x = 1 ∨ w x = 2) (S : Finset V') :
    (out π S).card = ∑ W ∈ (S.image π)ᶜ, w W := by
  have := card_filter_fib E hw (fun W => W ∉ S.image π)
  rw [out]
  convert this using 2
  all_goals (ext W; simp)

lemma sum_image_out (E : Dbl σ w τ π κ kT) (hw : ∀ x, w x = 1 ∨ w x = 2) (S : Finset V') :
    ∑ W ∈ S.image π, w W + (out π S).card = Fintype.card V' := by
  rw [card_out E hw, sum_add_sum_compl, E.card hw]

lemma mem_out {S : Finset V'} {x : V'} : x ∈ out π S ↔ ∀ y ∈ S, π y ≠ π x := by
  simp only [out, mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]

lemma out_kappa (E : Dbl σ w τ π κ kT) {S : Finset V'} {x : V'} : κ x ∈ out π S ↔ x ∈ out π S := by
  simp only [mem_out, E.pk]

/-- Over a point with two vertices, `out` means that neither vertex is in the set. -/
lemma mem_out_two (E : Dbl σ w τ π κ kT) {S : Finset V'} {x : V'} (h : w (π x) = 2) :
    x ∈ out π S ↔ x ∉ S ∧ κ x ∉ S := by
  rw [mem_out]
  constructor
  · intro h1
    exact ⟨fun h2 => h1 x h2 rfl, fun h2 => h1 _ h2 (E.pk x)⟩
  · rintro ⟨h1, h2⟩ y hy hxy
    rcases (E.two x y h hxy.symm).2 with rfl | rfl
    exacts [h1 hy, h2 hy]

/-- A vertex over a point with one vertex is in `out A` or in `out Aᶜ`. -/
lemma one_bad (E : Dbl σ w τ π κ kT) {x : V'} (h : w (π x) = 1) (A : Finset V') :
    x ∈ out π A ∨ x ∈ out π Aᶜ := by
  by_cases hx : x ∈ A
  · right
    rw [mem_out]
    intro y hy hxy
    rw [E.one x y h hxy.symm] at hy
    exact mem_compl.1 hy hx
  · left
    rw [mem_out]
    intro y hy hxy
    rw [E.one x y h hxy.symm] at hy
    exact hx hy

/-- A good vertex: its point has two vertices, and exactly one of them is in `A`. -/
lemma good (E : Dbl σ w τ π κ kT) (hw : ∀ x, w x = 1 ∨ w x = 2) {A : Finset V'} {x : V'}
    (h1 : x ∉ out π A) (h2 : x ∉ out π Aᶜ) : w (π x) = 2 ∧ (x ∈ A ↔ κ x ∉ A) := by
  have hw2 : w (π x) = 2 := by
    rcases hw (π x) with h | h
    · rcases one_bad E h A with h' | h'
      exacts [absurd h' h1, absurd h' h2]
    · exact h
  refine ⟨hw2, ?_⟩
  rw [mem_out_two E hw2] at h1 h2
  simp only [mem_compl, not_not] at h2
  tauto

end EvenAll
