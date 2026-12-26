import FaceSmall.Sets
import Mathlib.Combinatorics.Hall.Basic

/-! Lemma C of `lovasz/FACE_SMALL.md`: a matching between two sets of points gives many triples that
meet both sets. König's theorem is replaced by Hall's theorem with some extra points. -/

namespace FaceSmall

universe u

open Finset
open Classical

/-- Hall's theorem for matchings that may miss `|A| - k` points. -/
lemma matching {V : Type u} (A B : Finset V) (E : V → V → Prop) (k : ℕ) (hk : k ≤ A.card)
    (h : ∀ S ⊆ A, S.card + k ≤ A.card + (B.filter fun y => ∃ x ∈ S, E x y).card) :
    ∃ I ⊆ A, ∃ f : V → V, k ≤ I.card ∧ (∀ x ∈ I, f x ∈ B ∧ E x (f x)) ∧
      ∀ x ∈ I, ∀ y ∈ I, f x = f y → x = y := by
  let t : A → Finset (V ⊕ Fin (A.card - k)) := fun x => (B.filter (E x.1)).disjSum univ
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have h1 : (B.filter fun y => ∃ x ∈ s.map (Function.Embedding.subtype _), E x y).disjSum
        (univ : Finset (Fin (A.card - k))) ⊆ s.biUnion t := by
      intro z hz
      rcases mem_disjSum.1 hz with ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
      · obtain ⟨hyB, x, hx, hE⟩ := mem_filter.1 hy
        obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
        exact mem_biUnion.2 ⟨x', hx', mem_disjSum.2 (Or.inl ⟨y, mem_filter.2 ⟨hyB, hE⟩, rfl⟩)⟩
      · exact mem_biUnion.2 ⟨x₀, hx₀, mem_disjSum.2 (Or.inr ⟨i, hi, rfl⟩)⟩
    have h2 := card_le_card h1
    rw [card_disjSum, card_univ, Fintype.card_fin] at h2
    have h3 := h (s.map (Function.Embedding.subtype _)) fun x hx => by
      obtain ⟨x, -, rfl⟩ := mem_map.1 hx; exact x.2
    rw [card_map] at h3
    omega
  obtain ⟨g, hg, hgt⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  let f : V → V := fun x => if hx : x ∈ A then (g ⟨x, hx⟩).elim id (fun _ => x) else x
  let I := A.filter fun x => ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft
  have hf : ∀ x ∈ I, ∃ hx : x ∈ A, g ⟨x, hx⟩ = Sum.inl (f x) := by
    intro x hx
    obtain ⟨-, hx, h1⟩ := mem_filter.1 hx
    refine ⟨hx, ?_⟩
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 h1
    simp only [f, hx, dite_true, hy, Sum.elim_inl, id]
  refine ⟨I, filter_subset _ _, f, ?_, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · -- at most `|A| - k` points go to the extra points
    have h1 : (A.filter fun x => ¬ ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft).card ≤ A.card - k := by
      have h2 : ∀ x ∈ A.filter (fun x => ¬ ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft),
          ∃ i : Fin (A.card - k), ∃ hx : x ∈ A, g ⟨x, hx⟩ = Sum.inr i := by
        intro x hx
        obtain ⟨hxA, h1⟩ := mem_filter.1 hx
        rcases hgx : g ⟨x, hxA⟩ with y | i
        · exact absurd ⟨hxA, by rw [hgx]; rfl⟩ h1
        · exact ⟨i, hxA, hgx⟩
      rcases (A.filter fun x => ¬ ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft).eq_empty_or_nonempty with
        h0 | ⟨x₀, hx₀⟩
      · rw [h0, card_empty]; exact Nat.zero_le _
      have : Nonempty (Fin (A.card - k)) := ⟨(h2 x₀ hx₀).choose⟩
      choose! r hr using h2
      refine le_of_le_of_eq ?_ ((card_univ (α := Fin (A.card - k))).trans (Fintype.card_fin _))
      refine card_le_card_of_injOn r (fun _ _ => mem_coe.2 (mem_univ _)) fun x hx y hy hxy => ?_
      obtain ⟨h1, h2⟩ := hr x hx
      obtain ⟨h3, h4⟩ := hr y hy
      have := hg (h2.trans ((congrArg Sum.inr hxy).trans h4.symm))
      exact congrArg Subtype.val this
    have h2 := card_filter_add_card_filter_not (s := A)
      (fun x => ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft)
    change k ≤ (A.filter fun x => ∃ hx : x ∈ A, (g ⟨x, hx⟩).isLeft).card
    omega
  · obtain ⟨hxA, h1⟩ := hf x hx
    have h2 := hgt ⟨x, hxA⟩
    rw [h1] at h2
    exact mem_filter.1 (inl_mem_disjSum.1 h2)
  · obtain ⟨hxA, h1⟩ := hf x hx
    obtain ⟨hyA, h2⟩ := hf y hy
    have := hg (h1.trans ((congrArg Sum.inl hxy).trans h2.symm))
    exact congrArg Subtype.val this

/-- **Lemma C**, for an abstract system: every edge lies on at least `w` triples. -/
lemma meet_ge {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V}
    (h3 : ∀ t, (τ t).card = 3) (A B : Finset V) (hAB : Disjoint A B) (E : V → V → Prop) {k w : ℕ}
    (hE : ∀ x y, E x y → w ≤ (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card) (hk : k ≤ A.card)
    (h : ∀ S ⊆ A, S.card + k ≤ A.card + (B.filter fun y => ∃ x ∈ S, E x y).card) :
    k * w ≤ meet τ A B := by
  obtain ⟨I, hI, f, hc, hf, hinj⟩ := matching A B E k hk h
  have h1 : (I.biUnion fun x => univ.filter fun t => x ∈ τ t ∧ f x ∈ τ t).card ≤ meet τ A B := by
    refine card_le_card fun t ht => ?_
    obtain ⟨x, hx, ht⟩ := mem_biUnion.1 ht
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, ⟨x, h1, hI hx⟩, _, h2, (hf x hx).1⟩
  rw [card_biUnion] at h1
  · refine le_trans ?_ h1
    refine (Nat.mul_le_mul_right w hc).trans ?_
    rw [← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => hE _ _ (hf x hx).2
  · intro x hx y hy hxy
    refine disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨-, a1, a2⟩ := mem_filter.1 ht
    obtain ⟨-, a3, a4⟩ := mem_filter.1 ht'
    have b1 := disjoint_left.1 hAB (hI hx)
    have b2 := disjoint_left.1 hAB (hI hy)
    have b3 := (hf x hx).1
    have b4 := (hf y hy).1
    have h4 : ({x, y, f x, f y} : Finset V) ⊆ τ t := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have h5 := card_le_card h4
    rw [h3, card_insert_of_notMem, card_insert_of_notMem, card_pair] at h5
    · omega
    · exact fun e => hxy (hinj x hx y hy e)
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => b2 (e ▸ b3), fun e => b2 (e ▸ b4)⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hxy, fun e => b1 (e ▸ b3), fun e => b1 (e ▸ b4)⟩

end FaceSmall
