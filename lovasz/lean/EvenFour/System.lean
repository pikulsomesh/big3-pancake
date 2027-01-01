import EvenFour.Faces
import EvenFour.Count

/-! The system of triples for the count, from a labelling of the points by cycles. -/

namespace EvenFour

universe u

open Finset HardCase TheoremD PathTheorem Explode VertexLink
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- the hexagons, as sets of points, that do not meet `P` -/
def T0 (a b : G) (D : Subgroup G) : Type u := {f : Fc a b D // ((1 : G) : G ⧸ D) ∉ f.1}

noncomputable instance : Fintype (T0 a b D) := @Fintype.ofFinite _ (Finite.of_injective _ Subtype.val_injective)

/-- the hexagon -/
def T0.pr (t : T0 a b D) : Fc a b D := t.1

/-- a hexagon that does not meet `P` -/
def T0.mk' (f : Fc a b D) (h : ((1 : G) : G ⧸ D) ∉ f.1) : T0 a b D := ⟨f, h⟩

lemma T0.pr_inj : Function.Injective (T0.pr (a := a) (b := b) (D := D)) := fun _ _ h => Subtype.ext h

variable (H : Four a b c D)
include H

lemma tri_at {e : G} {f : Fc a b D} (hp : (e : G ⧸ D) ∈ f.1) : f = fc a b D e ∨ f = fc a b D (e * c) := by
  obtain ⟨g, rfl⟩ := fc_surj f
  exact (at_pt H hp).imp fc_eq.2 fc_eq.2

lemma mem_e (e : G) : (e : G ⧸ D) ∈ (fc a b D e).1 ∧ (e : G ⧸ D) ∈ (fc a b D (e * c)).1 := by
  have : ((e * c : G) : G ⧸ D) = e := QuotientGroup.mk_mul_of_mem e H.c_mem
  simp [fc, tri, this]

/-- A neighbour of `P` is on only one hexagon that does not meet `P`. -/
lemma one_face {p q : G ⧸ D} (h : Pr a b D p q) {f f' : Fc a b D} (hf : p ∈ f.1) (hf' : p ∈ f'.1)
    (h0 : ((1 : G) : G ⧸ D) ∉ f.1) (h0' : ((1 : G) : G ⧸ D) ∉ f'.1) : f = f' := by
  obtain ⟨g, hg⟩ := h.exTri H.toPts
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective p
  have h1 : (e : G ⧸ D) ∈ (fc a b D g).1 := by change _ ∈ tri a b D g; rw [hg]; simp
  have h2 : ((1 : G) : G ⧸ D) ∈ (fc a b D g).1 := by change _ ∈ tri a b D g; rw [hg]; simp
  have n1 : f ≠ fc a b D g := fun h => h0 (h ▸ h2)
  have n2 : f' ≠ fc a b D g := fun h => h0' (h ▸ h2)
  rcases tri_at H hf with i | i <;> rcases tri_at H hf' with j | j <;> rcases tri_at H h1 with k | k <;>
    first
    | exact i.trans j.symm
    | exact absurd (i.trans k.symm) n1
    | exact absurd (j.trans k.symm) n2

/-- The number of hexagons at a point that do not meet `P`. -/
lemma two_le (p : G ⧸ D) (hp : p ≠ ((1 : G) : G ⧸ D)) :
    2 ≤ (univ.filter fun t : T0 a b D => p ∈ t.1.1).card + if p ∈ nbrs a D then 1 else 0 := by
  obtain ⟨e, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨m1, m2⟩ := mem_e H e
  have hne : fc a b D e ≠ fc a b D (e * c) := fun h => tri_ne H e (fc_eq.1 h)
  have nb : ∀ g, (e : G ⧸ D) ∈ (fc a b D g).1 → ((1 : G) : G ⧸ D) ∈ (fc a b D g).1 → (e : G ⧸ D) ∈ nbrs a D := by
    intro g h1 h2
    obtain ⟨x, h3, h4, -⟩ := flag2 H.toPts h2 h1 (Ne.symm hp)
    exact ⟨x, by have := QuotientGroup.eq.1 h3.symm; simpa using this, h4.symm⟩
  by_cases h1 : ((1 : G) : G ⧸ D) ∈ (fc a b D e).1
  · by_cases h2 : ((1 : G) : G ⧸ D) ∈ (fc a b D (e * c)).1
    · exact absurd (fc_eq.2 (tri_unique H.toPts H.nrm hp m1 h1 m2 h2)) hne
    · rw [ite_eq_left (nb e m1 h1)]
      have : 0 < (univ.filter fun t : T0 a b D => (e : G ⧸ D) ∈ t.1.1).card :=
        card_pos.2 ⟨T0.mk' _ h2, mem_filter.2 ⟨mem_univ _, m2⟩⟩
      omega
  · by_cases h2 : ((1 : G) : G ⧸ D) ∈ (fc a b D (e * c)).1
    · rw [ite_eq_left (nb _ m2 h2)]
      have : 0 < (univ.filter fun t : T0 a b D => (e : G ⧸ D) ∈ t.1.1).card :=
        card_pos.2 ⟨T0.mk' _ h1, mem_filter.2 ⟨mem_univ _, m1⟩⟩
      omega
    · refine le_trans ?_ (Nat.le_add_right _ _)
      have h3 : ({T0.mk' _ h1, T0.mk' _ h2} : Finset (T0 a b D)) ⊆
          univ.filter fun t : T0 a b D => (e : G ⧸ D) ∈ t.1.1 := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact mem_filter.2 ⟨mem_univ _, m1⟩
        · exact mem_filter.2 ⟨mem_univ _, m2⟩
      refine le_trans ?_ (card_le_card h3)
      have h5 : T0.mk' _ h1 ≠ T0.mk' _ h2 := fun h => hne (congrArg T0.pr h)
      rw [card_pair h5]

lemma card_T0 : 2 * (Nat.card (G ⧸ D) - 1) ≤ 3 * Fintype.card (T0 a b D) + 4 := by
  have h1 : 3 * Fintype.card (T0 a b D) =
      ∑ p ∈ univ.erase ((1 : G) : G ⧸ D), (univ.filter fun t : T0 a b D => p ∈ t.1.1).card := by
    simp only [card_filter]
    rw [sum_comm, mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun t _ => ?_
    obtain ⟨⟨f, g, rfl⟩, h⟩ := t
    rw [← card_filter, ← H.tri_card g]
    congr 1; ext p; simp only [mem_filter, mem_erase, mem_univ, and_true]
    exact ⟨fun hp => ⟨fun h' => h (h' ▸ hp), hp⟩, fun h => h.2⟩
  have h2 : ∑ p ∈ univ.erase ((1 : G) : G ⧸ D), (if p ∈ nbrs a D then 1 else 0) ≤ 4 := by
    rw [← card_filter, ← H.deg4, Set.ncard_eq_toFinset_card']
    exact card_le_card fun p hp => by simpa using (mem_filter.1 hp).2
  have h3 : ∑ _p ∈ univ.erase ((1 : G) : G ⧸ D), 2 ≤ _ := sum_le_sum fun p hp => two_le H p (ne_of_mem_erase hp)
  rw [sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card] at h3
  omega

variable {V : Type u} [Fintype V] {σ : T0 a b D → Finset V} (χ : G ⧸ D → V)

/-- the labels of two points -/
noncomputable def MM (a b : G) (D : Subgroup G) (χ : G ⧸ D → V) : Finset V :=
  univ.filter fun x => ∃ p q, Pr a b D p q ∧ χ p = x ∧ χ q = x

/-- **The system.** Every point other than `P` has a label, and two points have the same label only if they
are a pair of neighbours of `P`. -/
theorem sys_of (hσ : ∀ t, σ t = t.1.1.image χ) (h3 : ∀ t, (σ t).card = 3)
    (hsurj : ∀ x, ∃ p, p ≠ ((1 : G) : G ⧸ D) ∧ χ p = x)
    (hfib : ∀ p q, p ≠ ((1 : G) : G ⧸ D) → q ≠ ((1 : G) : G ⧸ D) → χ p = χ q → p ≠ q → Pr a b D p q) :
    Sys4 σ (MM a b D χ) := by
  have mσ : ∀ {x t}, x ∈ σ t ↔ ∃ p ∈ t.1.1, χ p = x := fun {x t} => by rw [hσ, mem_image]
  have ne1 : ∀ (t : T0 a b D) p, p ∈ t.1.1 → p ≠ ((1 : G) : G ⧸ D) := fun t p hp h => t.2 (h ▸ hp)
  have Pne : ∀ {p q}, Pr a b D p q → p ≠ ((1 : G) : G ⧸ D) := fun h => (h.ne H.toPts).2
  -- points with the label of a pair
  have fib2 : ∀ {p q r}, Pr a b D p q → χ p = χ q → r ≠ ((1 : G) : G ⧸ D) → χ r = χ p → r = p ∨ r = q := by
    intro p q r h h1 h2 h4
    by_contra hcon
    push Not at hcon
    exact hcon.2 (((hfib p r (Pne h) h2 h4.symm hcon.1.symm)).unique H.toPts H.nrm h)
  refine ⟨h3, fun x => ?_, fun m hm => ?_, fun R hR => ?_, ?_⟩
  · -- degrees
    by_cases hx : ∃ p q, Pr a b D p q ∧ χ p = x ∧ χ q = x
    · obtain ⟨p, q, h, rfl, h1⟩ := hx
      have hsub : (univ.filter fun t => χ p ∈ σ t) ⊆
          (univ.filter fun t : T0 a b D => p ∈ t.1.1) ∪ univ.filter fun t : T0 a b D => q ∈ t.1.1 := by
        intro t ht
        obtain ⟨r, hr, h2⟩ := mσ.1 (mem_filter.1 ht).2
        rcases fib2 h h1.symm (ne1 t r hr) h2 with rfl | rfl
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hr⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hr⟩)
      have one : ∀ {p q}, Pr a b D p q → (univ.filter fun t : T0 a b D => p ∈ t.1.1).card ≤ 1 := fun h =>
        card_le_one.2 fun t ht t' ht' => Subtype.ext
          (one_face H h (mem_filter.1 ht).2 (mem_filter.1 ht').2 t.2 t'.2)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (one h) (one (h.symm H.toPts))))
    · push Not at hx
      obtain ⟨p, hp, rfl⟩ := hsurj x
      obtain ⟨e, he⟩ := QuotientGroup.mk_surjective p
      have : ((univ.filter fun t => χ p ∈ σ t).image T0.pr) ⊆
          {fc a b D e, fc a b D (e * c)} := by
        intro f hf
        obtain ⟨t, ht, rfl⟩ := mem_image.1 hf
        obtain ⟨r, hr, h2⟩ := mσ.1 (mem_filter.1 ht).2
        have : r = p := by
          by_contra hne
          exact hx r _ (hfib r _ (ne1 t r hr) hp h2 hne) h2 rfl
        rw [this, ← he] at hr
        simp only [mem_insert, mem_singleton]
        exact tri_at H hr
      have h4 := card_le_card this
      rw [card_image_of_injective _ T0.pr_inj] at h4
      exact h4.trans card_le_two
  · obtain ⟨-, p, q, h, rfl, -⟩ := mem_filter.1 hm
    obtain ⟨t, ht⟩ : ∃ t : T0 a b D, p ∈ t.1.1 := by
      have := two_le H p (Pne h)
      have : 0 < (univ.filter fun t : T0 a b D => p ∈ t.1.1).card := by split_ifs at this <;> omega
      obtain ⟨t, ht⟩ := card_pos.1 this
      exact ⟨t, (mem_filter.1 ht).2⟩
    exact ⟨t, mσ.2 ⟨p, ht, rfl⟩⟩
  · -- cuts
    have h1 := cut_pts H (R.image T0.pr) (by rwa [card_image_of_injective _ T0.pr_inj])
      (fun f hf => by obtain ⟨t, -, rfl⟩ := mem_image.1 hf; exact t.2)
    rw [card_image_of_injective _ T0.pr_inj, image_biUnion] at h1
    set W := R.biUnion fun t => t.1.1 with hW
    have h2 : W.card ≤ (R.biUnion σ).card +
        ((MM a b D χ).filter fun m => ∀ t, m ∈ σ t → t ∈ R).card := by
      have hmap : ∀ p ∈ W, χ p ∈ R.biUnion σ := fun p hp => by
        obtain ⟨t, ht, hp⟩ := mem_biUnion.1 hp
        exact mem_biUnion.2 ⟨t, ht, mσ.2 ⟨p, hp, rfl⟩⟩
      have hW1 : ∀ p ∈ W, p ≠ ((1 : G) : G ⧸ D) := fun p hp => by
        obtain ⟨t, _, hp⟩ := mem_biUnion.1 hp; exact ne1 t p hp
      rw [card_eq_sum_card_fiberwise hmap]
      refine le_trans (sum_le_sum (g := fun x => 1 + if x ∈ (MM a b D χ).filter fun m =>
        ∀ t, m ∈ σ t → t ∈ R then 1 else 0) fun x _ => ?_) ?_
      · by_cases h4 : (W.filter fun p => χ p = x).card ≤ 1
        · exact h4.trans (Nat.le_add_right _ _)
        push Not at h4
        obtain ⟨p, hp', q, hq, hne⟩ := one_lt_card.1 h4
        obtain ⟨hp, rfl⟩ := mem_filter.1 hp'
        obtain ⟨hqW, h5⟩ := mem_filter.1 hq
        have h6 := hfib p q (hW1 p hp) (hW1 q hqW) h5.symm hne
        have h7 : (W.filter fun r => χ r = χ p) ⊆ {p, q} := by
          intro r hr
          obtain ⟨hr, h8⟩ := mem_filter.1 hr
          simpa using fib2 h6 h5.symm (hW1 r hr) h8
        have h8 : χ p ∈ (MM a b D χ).filter fun m => ∀ t, m ∈ σ t → t ∈ R := by
          refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p, q, h6, rfl, h5⟩, fun t ht => ?_⟩
          obtain ⟨r, hr, h9⟩ := mσ.1 ht
          have key : ∀ {r r'}, Pr a b D r r' → r ∈ t.1.1 → r ∈ W → t ∈ R := fun h hr hrW => by
            obtain ⟨t', ht', hr'⟩ := mem_biUnion.1 hrW
            rwa [show t = t' from Subtype.ext (one_face H h hr hr' t.2 t'.2)]
          rcases fib2 h6 h5.symm (ne1 t r hr) h9 with rfl | rfl
          · exact key h6 hr hp
          · exact key (h6.symm H.toPts) hr hqW
        rw [ite_eq_left h8]
        exact (card_le_card h7).trans card_le_two
      · rw [sum_add_distrib, ← card_eq_sum_ones, ← card_filter]
        exact Nat.add_le_add_left (card_le_card fun x hx => (mem_filter.1 hx).2) _
    unfold ll
    have h1' : 3 * R.card + 4 ≤ 2 * W.card := h1
    omega
  · -- the total
    have h1 := card_T0 H
    have h2 : Fintype.card V + (MM a b D χ).card ≤ Nat.card (G ⧸ D) - 1 := by
      have e : (univ.erase ((1 : G) : G ⧸ D)).card = Nat.card (G ⧸ D) - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Nat.card_eq_fintype_card]
      rw [← e, card_eq_sum_card_fiberwise (f := χ) (t := univ) fun _ _ => mem_coe.2 (mem_univ _), ← card_univ,
        card_eq_sum_ones, MM, card_filter, ← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · obtain ⟨p, q, h, rfl, h'⟩ := h
        have h4 : ({p, q} : Finset (G ⧸ D)) ⊆ (univ.erase ((1 : G) : G ⧸ D)).filter fun r => χ r = χ p := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl
          · exact mem_filter.2 ⟨mem_erase.2 ⟨Pne h, mem_univ _⟩, rfl⟩
          · exact mem_filter.2 ⟨mem_erase.2 ⟨Pne (h.symm H.toPts), mem_univ _⟩, h'⟩
        have := card_le_card h4
        rwa [card_pair (h.ne H.toPts).1] at this
      · obtain ⟨p, hp, h4⟩ := hsurj x
        exact card_pos.2 ⟨p, mem_filter.2 ⟨mem_erase.2 ⟨hp, mem_univ _⟩, h4⟩⟩
    omega

end EvenFour
