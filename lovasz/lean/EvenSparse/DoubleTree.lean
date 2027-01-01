import EvenSparse.Double
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! The cut condition for doubled lines, and the tree. -/

namespace EvenSparse

open Finset Classical

attribute [-instance] Subtype.instDecidableEq

universe u

section
variable {Pt Ln V : Type u} [Fintype Pt] [Fintype Ln] [Fintype V] {tr₀ : Ln → Finset Pt} {X : Finset Pt}
  {β : Pt → Pt} {pts : V → Finset Pt} {vt : Ln → Bool → Pt → V} {M B : ℕ}
  (N : Dbl tr₀ X β pts vt M B)
include N

/-- Points with vertices on both sides. -/
lemma Dbl.split_ne {A : Finset V} {p : Pt} (h1 : ∃ v ∈ A, p ∈ pts v) (h2 : ∃ v ∉ A, p ∈ pts v) : β p ≠ p :=
  fun h => by
    obtain ⟨v, hv, h3⟩ := h1
    obtain ⟨w, hw, h4⟩ := h2
    exact hw (N.circ v w p h3 h4 h ▸ hv)

/-- Many split points give many crossing triples. -/
lemma Dbl.cut_split (A : Finset V) (S : Finset Pt)
    (hS : ∀ p ∈ S, (∃ v ∈ A, p ∈ pts v) ∧ ∃ v ∉ A, p ∈ pts v) :
    S.card * M ≤ 3 * (univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A).card +
      S.card * (2 * X.card) + 3 * (B * M) := by
  set Cr := univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A with hCr
  let F : Finset Ln := univ.filter fun t => Disjoint (tr₀ t) X ∧ ∀ q ∈ tr₀ t, β q ≠ q
  let F' : Finset Ln := Cr.image fun t => t.1.1
  have h1 : ∀ p ∈ S, M ≤ (F'.filter fun t => p ∈ tr₀ t).card + (F.filter fun t => p ∈ tr₀ t).card + 2 * X.card := by
    intro p hp
    obtain ⟨⟨v, hv, h1⟩, w, hw, h2⟩ := hS p hp
    have hX := N.off v p h1
    have h3 := N.good p hX
    have h5 := card_filter_add_card_filter_not (s := univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X)
      fun t => ∀ q ∈ tr₀ t, β q ≠ q
    rw [filter_filter, filter_filter] at h5
    have h6 : (univ.filter fun t => (p ∈ tr₀ t ∧ Disjoint (tr₀ t) X) ∧ ∀ q ∈ tr₀ t, β q ≠ q).card ≤
        (F.filter fun t => p ∈ tr₀ t).card := by
      refine card_le_card fun t ht => ?_
      obtain ⟨-, ⟨h7, h8⟩, h9⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h8, h9⟩, h7⟩
    have h7 : (univ.filter fun t => (p ∈ tr₀ t ∧ Disjoint (tr₀ t) X) ∧ ¬ ∀ q ∈ tr₀ t, β q ≠ q) ⊆
        F'.filter fun t => p ∈ tr₀ t := by
      intro t ht
      obtain ⟨-, ⟨h7, h8⟩, h9⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨?_, h7⟩
      push Not at h9
      obtain ⟨q, q1, q2⟩ := h9
      obtain ⟨σ, hσ⟩ := N.all t h8 p h7 v h1
      obtain ⟨σ', hσ'⟩ := N.all t h8 p h7 w h2
      have e : vt t σ q = vt t σ' q := N.circ _ _ q (N.mem t h8 _ q q1) (N.mem t h8 _ q q1) q2
      have cr : ∀ σ, vt t σ q ∈ dtr tr₀ X vt (⟨t, h8⟩, σ) ∧ vt t σ p ∈ dtr tr₀ X vt (⟨t, h8⟩, σ) := fun σ =>
        ⟨mem_image_of_mem _ q1, mem_image_of_mem _ h7⟩
      by_cases hq : vt t σ q ∈ A
      · exact mem_image.2 ⟨(⟨t, h8⟩, σ'), mem_filter.2 ⟨mem_univ _, ⟨_, (cr σ').1, e ▸ hq⟩, _, (cr σ').2,
          hσ' ▸ hw⟩, rfl⟩
      · exact mem_image.2 ⟨(⟨t, h8⟩, σ), mem_filter.2 ⟨mem_univ _, ⟨_, (cr σ).2, hσ ▸ hv⟩, _, (cr σ).1,
          hq⟩, rfl⟩
    have := card_le_card h7
    omega
  have h2 : ∀ F' : Finset Ln, ∑ p ∈ S, (F'.filter fun t => p ∈ tr₀ t).card ≤ 3 * F'.card := by
    intro F'
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := F') fun p t => p ∈ tr₀ t
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [this]
    refine (sum_le_card_nsmul _ _ 3 fun t _ => ?_).trans (by rw [smul_eq_mul, mul_comm])
    rw [← N.card3 t]
    exact card_le_card fun p hp => (mem_filter.1 hp).2
  have h3 : F'.card ≤ Cr.card := card_image_le
  have h4 := sum_le_sum h1
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h4
  have h5 := h2 F'
  have h6 := h2 F
  have h7 : F.card ≤ B * M := N.few
  omega

/-- The cut condition. -/
lemma Dbl.cut (hM : 10 ^ 9 ≤ M) (hX : 10 ^ 4 * (X.card + 1) ≤ M) (hB : 10 ^ 5 * B ≤ M) (A : Finset V)
    (h1 : 2 * M ≤ 100 * A.card) (h2 : 2 * M ≤ 100 * Aᶜ.card) :
    M * M ≤ 10 ^ 4 * (univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A).card := by
  set Cr := univ.filter fun t => (∃ x ∈ dtr tr₀ X vt t, x ∈ A) ∧ ∃ x ∈ dtr tr₀ X vt t, x ∉ A with hCr
  let S : Finset Pt := univ.filter fun p => (∃ v ∈ A, p ∈ pts v) ∧ ∃ v ∉ A, p ∈ pts v
  have hS := N.cut_split A S fun p hp => (mem_filter.1 hp).2
  by_cases hs : M ≤ 1000 * S.card
  · -- many split points
    have h7 : 10 ^ 5 * (B * M) ≤ M * M := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hB
    have h3 : S.card * (2 * X.card) * 2 ≤ S.card * M := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
    have h4 : M * M ≤ 1000 * S.card * M := Nat.mul_le_mul_right _ hs
    have h5 : 10 ^ 9 * M ≤ M * M := Nat.mul_le_mul_right _ hM
    have h6 : 1000 * S.card * M = 1000 * (S.card * M) := by ring
    rw [h6] at h4
    change _ ≤ 10 ^ 4 * Cr.card
    rw [← hCr] at hS
    generalize S.card * M = y at *
    generalize S.card * (2 * X.card) = y' at *
    generalize B * M = y₃ at *
    generalize M * M = y'' at *
    omega
  push Not at hs
  -- the points with all vertices in `A`
  let C : Finset Pt := univ.filter fun p => (∃ v ∈ A, p ∈ pts v) ∧ ¬ ∃ v ∉ A, p ∈ pts v
  let C' : Finset Pt := univ.filter fun p => (∃ v ∉ A, p ∈ pts v) ∧ ¬ ∃ v ∈ A, p ∈ pts v
  have hX' : 2 * X.card < M := by omega
  have cnt : ∀ (A' : Finset V) (Y : Finset Pt), (∀ v ∈ A', ∀ p ∈ pts v, p ∈ Y) → A'.card ≤ Y.card * 2 := by
    intro A' Y h
    have := card_mul_le_card_mul (s := A') (t := Y) (fun v p => p ∈ pts v) (m := 1) (n := 2)
      (fun v hv => by
        obtain ⟨p, hp⟩ := N.ne v
        exact card_pos.2 ⟨p, mem_filter.2 ⟨h v hv p hp, hp⟩⟩)
      (fun p _ => (card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hv).2⟩).trans
        (N.at2 hX' p))
    omega
  have a1 := cnt A (C ∪ S) fun v hv p hp => by
    by_cases h : ∃ v ∉ A, p ∈ pts v
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
  have a2 := cnt Aᶜ (C' ∪ S) fun v hv p hp => by
    have hv := mem_compl.1 hv
    by_cases h : ∃ v ∈ A, p ∈ pts v
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨v, hv, hp⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨v, hv, hp⟩, h⟩)
  -- a set of points between
  obtain ⟨C₁, c1, c2, c3⟩ : ∃ C₁, C ⊆ C₁ ∧ C₁ ⊆ C ∪ S ∧ M ≤ 100 * C₁.card ∧ M ≤ 100 * C₁ᶜ.card := by
    have hb := N.big
    by_cases h : M ≤ 100 * C.card
    · refine ⟨C, subset_rfl, subset_union_left, h, ?_⟩
      have : C' ∪ S ⊆ Cᶜ := fun p hp => mem_compl.2 fun h => by
        rcases mem_union.1 hp with h3 | h3
        · exact (mem_filter.1 h3).2.2 (mem_filter.1 h).2.1
        · exact (mem_filter.1 h).2.2 (mem_filter.1 h3).2.2
      have := card_le_card this
      omega
    · obtain ⟨C₁, c1, c2, c3⟩ := exists_subsuperset_card_eq (s := C) (t := C ∪ S) (n := (M + 99) / 100)
        subset_union_left (by omega) (by omega)
      refine ⟨C₁, c1, c2, by omega, ?_⟩
      rw [card_compl]; omega
  have h3 := N.cut₀ C₁ c3.1 c3.2
  set W := univ.filter fun t => (∃ p ∈ tr₀ t, p ∈ C₁) ∧ ∃ p ∈ tr₀ t, p ∉ C₁ with hW
  have h4 : W ⊆ Cr.image (fun t => t.1.1) ∪ (X ∪ S).biUnion fun p => univ.filter fun t => p ∈ tr₀ t := by
    intro t ht
    obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 ht
    by_cases h : ∃ r ∈ tr₀ t, r ∈ X ∪ S
    · obtain ⟨r, r1, r2⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨r, r2, mem_filter.2 ⟨mem_univ _, r1⟩⟩)
    push Not at h
    have hd : Disjoint (tr₀ t) X := disjoint_left.2 fun r h1 h2 => h r h1 (mem_union_left _ h2)
    have m1 := N.mem t hd true p p1
    have m2 := N.mem t hd true q q1
    refine mem_union_left _ (mem_image.2 ⟨(⟨t, hd⟩, true), mem_filter.2 ⟨mem_univ _,
      ⟨_, mem_image_of_mem _ p1, ?_⟩, _, mem_image_of_mem _ q1, fun h5 => ?_⟩, rfl⟩)
    · have : p ∈ C := (mem_union.1 (c2 p2)).resolve_right fun h' => h p p1 (mem_union_right _ h')
      by_contra h5
      exact (mem_filter.1 this).2.2 ⟨_, h5, m1⟩
    · refine q2 (c1 (mem_filter.2 ⟨mem_univ _, ⟨_, h5, m2⟩, fun h6 => ?_⟩))
      exact h q q1 (mem_union_right _ (mem_filter.2 ⟨mem_univ _, ⟨_, h5, m2⟩, h6⟩))
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  have h6 : ((X ∪ S).biUnion fun p => univ.filter fun t => p ∈ tr₀ t).card ≤ (X.card + S.card) * M :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ M fun p _ => (N.deg p).le).trans
      (Nat.mul_le_mul_right _ (card_union_le _ _)))
  have h7 : (Cr.image fun t => t.1.1).card ≤ Cr.card := card_image_le
  have h8 : 900 * ((X.card + S.card) * M) ≤ M * M := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h9 : 10 ^ 9 * M ≤ M * M := Nat.mul_le_mul_right _ hM
  change _ ≤ 10 ^ 4 * Cr.card
  generalize (X.card + S.card) * M = y at *
  generalize M * M = y'' at *
  omega

/-- **The tree on the vertices.** -/
theorem Dbl.tree (hM : 10 ^ 9 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → V)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', z i s = z j s' → i = j ∧ s = s')
    (hX : 10 ^ 6 * (X.card + R.card + 1) ≤ M) (hB : 10 ^ 5 * B ≤ M)
    (hodd : Odd (Fintype.card V - R.card)) :
    ∃ S : Finset ({t : Ln // Disjoint (tr₀ t) X} × Bool), 2 * S.card + 1 = Fintype.card V - R.card ∧
      ∀ Q : Setoid V, (∀ t ∈ S, ∀ p ∈ dtr tr₀ X vt t, ∀ q ∈ dtr tr₀ X vt t, Q p q) →
        (∀ i ∈ R, Q (z i false) (z i true)) → ∀ p q, Q p q := by
  have hX' : 2 * X.card < M := by omega
  refine flat_tree (m := 2 * M) (n := 4 * X.card + 4) N.dcard3 (by omega) (fun p => ?_) (fun p => ?_)
    (fun p q h => ?_) R z hdis (by omega) ?_ (fun A h1 h2 => ?_) hodd
  · exact (N.degs p).1
  · exact (N.degs p).2
  · exact N.cod h
  · -- each point has a vertex
    have h1 := card_mul_le_card_mul (s := Xᶜ) (t := (univ : Finset V)) (fun p v => p ∈ pts v) (m := 1) (n := 2)
      (fun p hp => by
        have h2 := N.good p (mem_compl.1 hp)
        obtain ⟨t, ht⟩ := card_pos.1 (by omega :
          0 < (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X).card)
        obtain ⟨-, h3, h4⟩ := mem_filter.1 ht
        exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, N.mem t h4 true p h3⟩⟩)
      (fun v _ => (card_le_card fun p hp => (mem_filter.1 hp).2).trans (N.pc v))
    have h2 := N.big
    rw [card_compl, card_univ] at h1
    omega
  · have h3 := N.cut hM (by omega) hB A h1 h2
    have h4 : 10 ^ 9 * M ≤ M * M := Nat.mul_le_mul_right _ hM
    have h5 : (10 ^ 6 * R.card) * (10 ^ 6 * R.card) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    rw [show (10 ^ 6 * R.card) * (10 ^ 6 * R.card) = 10 ^ 12 * (R.card * R.card) by ring] at h5
    rw [show 32 * R.card * R.card = 32 * (R.card * R.card) by ring]
    generalize M * M = y at *
    generalize R.card * R.card = y' at *
    omega

end

end EvenSparse
