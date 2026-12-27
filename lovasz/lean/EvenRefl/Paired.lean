import EvenRefl.Tree

/-! The tree on the points that are neither `D` nor a neighbour of `D`, some of them joined in pairs. -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders Finset BagTree
open ShortChains (Common)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- The points that are neither `D` nor a neighbour of `D`. -/
def Outer (a : G) (D : Subgroup G) (p : G ⧸ D) : Prop :=
  p ≠ ((1 : G) : G ⧸ D) ∧ ¬ BagTree.Nb a D ((1 : G) : G ⧸ D) p

lemma nb_symm (H : Pts a b c D) {p q : G ⧸ D} (h : BagTree.Nb a D p q) : BagTree.Nb a D q p := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x * a, h2, by rw [H.aa]; exact h1⟩

theorem tree_pairs [Fintype G] (H : Pts a b c D) (E : Fl a b c D χ r n)
    (hD : Nat.card D = 2 * orderOf (c * b)) {J : ℕ} (hJ : Common a D J)
    (hJm : 10 ^ 6 * J ≤ orderOf (c * b)) (hm0 : 10 ^ 6 ≤ orderOf (c * b))
    {σ : Type*} (R : Finset σ) (z : σ → Bool → G ⧸ D) (hz : ∀ t ∈ R, ∀ s, Outer a D (z t s))
    (hdis : ∀ t ∈ R, ∀ t' ∈ R, ∀ s s', z t s = z t' s' → t = t' ∧ s = s')
    (hR : R.card ≤ 4 * orderOf (c * b))
    (near : ∀ p, Outer a D p → 4000 * {q | BagTree.Nb a D p q ∧ ∃ t ∈ R, ∃ s, q = z t s}.ncard ≤
      orderOf (c * b))
    (hodd : Odd (Nat.card {p // Outer a D p} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, Outer a D p) ∧
      2 * S.card + 1 = Nat.card {p // Outer a D p} - R.card ∧
      ∀ Q : Setoid (G ⧸ D), (∀ e ∈ S, Q (e : G ⧸ D) (e * a : G) ∧ Q (e : G ⧸ D) (e * b * a : G)) →
        (∀ t ∈ R, Q (z t false) (z t true)) → ∀ p q, Outer a D p → Outer a D q → Q p q := by
  set m := orderOf (c * b) with hm
  let V : Type u := {p // Outer a D p ∧ ∀ t ∈ R, p ≠ z t true}
  have cV : Nat.card V = Nat.card {p // Outer a D p} - R.card := by
    have h1 : Nat.card {p // Outer a D p} = (univ.filter fun p => Outer a D p).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card V = ((univ.filter fun p => Outer a D p) \ R.image fun t => z t true).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
      exact and_congr_right fun _ => ⟨fun h t ht h' => h t ht h'.symm, fun h t ht h' => h t ht h'.symm⟩
    rw [h1, h2, card_sdiff_of_subset, card_image_of_injOn]
    · exact fun t ht t' ht' h => (hdis t ht t' ht' _ _ h).1
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
      exact mem_filter.2 ⟨mem_univ _, hz t ht _⟩
  rw [← cV] at hodd ⊢
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Nat.card_of_isEmpty] at hodd
    exact absurd hodd (by decide)
  obtain ⟨w₀⟩ := hne
  have zf : ∀ t ∈ R, Outer a D (z t false) ∧ ∀ t' ∈ R, z t false ≠ z t' true := fun t ht =>
    ⟨hz t ht _, fun t' ht' h => absurd (hdis t ht t' ht' _ _ h).2 (by simp)⟩
  let bag : G ⧸ D → V := fun p => if h : Outer a D p ∧ ∀ t ∈ R, p ≠ z t true then ⟨p, h⟩ else
    if h : ∃ t ∈ R, p = z t true then ⟨z h.choose false, zf _ h.choose_spec.1⟩ else w₀
  let X₀ : Finset (G ⧸ D) := univ.filter fun p => ¬ Outer a D p
  have hX : ∀ {p}, p ∉ X₀ ↔ Outer a D p := fun {p} => by simp [X₀]
  have b1 : ∀ p, Outer a D p → (∀ t ∈ R, p ≠ z t true) → (bag p).1 = p := fun p h h' => by
    simp only [bag, dite_eq_left (show Outer a D p ∧ ∀ t ∈ R, p ≠ z t true from ⟨h, h'⟩)]
  have b2 : ∀ t ∈ R, (bag (z t true)).1 = z t false := fun t ht => by
    have h : ∃ t' ∈ R, z t true = z t' true := ⟨t, ht, rfl⟩
    have h1 : ¬ (Outer a D (z t true) ∧ ∀ t' ∈ R, z t true ≠ z t' true) := fun h => h.2 t ht rfl
    simp only [bag, dite_eq_right h1, dite_eq_left h]
    rw [← (hdis t ht _ h.choose_spec.1 _ _ h.choose_spec.2).1]
  have b3 : ∀ t ∈ R, (bag (z t false)).1 = z t false := fun t ht => b1 _ (zf t ht).1 (zf t ht).2
  -- two points of a bag
  have key : ∀ p q, Outer a D p → Outer a D q → p ≠ q → bag p = bag q →
      ∃ t ∈ R, ∃ s, p = z t s ∧ q = z t (!s) := by
    intro p q hp hq hne h
    have h := congrArg Subtype.val h
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht] at h
      refine ⟨t, ht, true, rfl, ?_⟩
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact absurd (by rw [(hdis t ht t' ht' _ _ h).1]) hne
      · push Not at h2
        rw [b1 q hq h2] at h; exact h.symm
    · push Not at h1
      rw [b1 p hp h1] at h
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact ⟨t', ht', false, h, rfl⟩
      · push Not at h2
        rw [b1 q hq h2] at h; exact absurd h hne
  have B : Bags3 a D X₀ bag m := by
    refine ⟨fun w => ⟨w.1, hX.2 w.2.1, Subtype.ext (b1 _ w.2.1 w.2.2)⟩, fun w => ?_, fun p hp => ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      obtain ⟨p, q, s, hp, hq, hs, h1, h2, h3⟩ := (Set.two_lt_ncard_iff (Set.toFinite _)).1 hcon
      obtain ⟨t, ht, i, e1, e2⟩ := key p q (hX.1 hp.1) (hX.1 hq.1) h1 (hp.2.trans hq.2.symm)
      obtain ⟨t', ht', i', e3, e4⟩ := key p s (hX.1 hp.1) (hX.1 hs.1) h2 (hp.2.trans hs.2.symm)
      obtain ⟨rfl, rfl⟩ := hdis t ht t' ht' _ _ (e1.symm.trans e3)
      exact h3 (e2.trans e4.symm)
    · have hp := hX.1 hp
      have h : {q | BagTree.Nb a D p q ∧ (q ∈ X₀ ∨ ∃ r, r ∉ X₀ ∧ r ≠ q ∧ bag r = bag q)} ⊆
          {q | ShortChains.Nb a D p q ∧ ShortChains.Nb a D ((1 : G) : G ⧸ D) q} ∪
            {q | BagTree.Nb a D p q ∧ ∃ t ∈ R, ∃ s, q = z t s} := by
        rintro q ⟨h1, h2⟩
        by_cases hq : Outer a D q
        · obtain ⟨r, hr, hrq, hb⟩ := h2.resolve_left (hX.2 hq)
          obtain ⟨t, ht, s, h3, h4⟩ := key r q (hX.1 hr) hq hrq hb
          exact Or.inr ⟨h1, t, ht, _, h4⟩
        · left
          refine ⟨h1, ?_⟩
          by_contra h3
          refine hq ⟨fun h4 => hp.2 (nb_symm H (h4 ▸ h1)), h3⟩
      have h1 := (Set.ncard_le_ncard h (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      have h2 := hJ _ _ hp.1
      have h3 := near p hp
      omega
    · have h : X₀ ⊆ insert ((1 : G) : G ⧸ D)
          (univ.filter fun q => BagTree.Nb a D ((1 : G) : G ⧸ D) q) := by
        intro p hp
        by_cases h1 : p = ((1 : G) : G ⧸ D)
        · exact mem_insert.2 (Or.inl h1)
        · refine mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, ?_⟩)
          by_contra h2
          exact hX.2 ⟨h1, h2⟩ hp
      have h1 := (card_le_card h).trans (card_insert_le _ _)
      rw [nb_card H E hD] at h1
      omega
    · have h : {s : (G ⧸ D) × (G ⧸ D) | s.1 ∉ X₀ ∧ s.2 ∉ X₀ ∧ s.1 ≠ s.2 ∧ bag s.1 = bag s.2} ⊆
          (((R ×ˢ (univ : Finset Bool)).image fun t => (z t.1 t.2, z t.1 (!t.2)) :
            Finset ((G ⧸ D) × (G ⧸ D))) : Set ((G ⧸ D) × (G ⧸ D))) := by
        rintro ⟨p, q⟩ ⟨h1, h2, h3, h4⟩
        obtain ⟨t, ht, s, h5, h6⟩ := key p q (hX.1 h1) (hX.1 h2) h3 h4
        exact mem_coe.2 (mem_image.2 ⟨(t, s), mem_product.2 ⟨ht, mem_univ _⟩, Prod.ext h5.symm h6.symm⟩)
      have h1 := Set.ncard_le_ncard h (Set.toFinite _)
      rw [Set.ncard_coe_finset] at h1
      have h2 := h1.trans card_image_le
      rw [card_product, card_univ, Fintype.card_bool] at h2
      omega
  obtain ⟨S, s1, s2, s3⟩ := exists_tree3 H E B hJ hJm hD hm hm0 hodd
  refine ⟨S, fun e he p hp => hX.1 ((s1 e he).1 p hp), s3, fun Q hQ hQ' p q hp hq => ?_⟩
  have b4 : ∀ p, Outer a D p → Q p (bag p).1 := by
    intro p hp
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht]; exact Q.symm (hQ' t ht)
    · push Not at h1
      rw [b1 p hp h1]
  have h := s2 (Q.comap Subtype.val) (fun e he => by
    have k : ∀ p ∈ tri a b D e, Q p (bag p).1 := fun p hp => b4 p (hX.1 ((s1 e he).1 p hp))
    have k1 := k (e : G ⧸ D) (by simp [tri])
    have k2 := k ((e * a : G) : G ⧸ D) (by simp [tri])
    have k3 := k ((e * b * a : G) : G ⧸ D) (by simp [tri])
    exact ⟨Q.trans (Q.symm k1) (Q.trans (hQ e he).1 k2),
      Q.trans (Q.symm k1) (Q.trans (hQ e he).2 k3)⟩) (bag p) (bag q)
  exact Q.trans (b4 p hp) (Q.trans h (Q.symm (b4 q hq)))

end EvenRefl
