import Mathlib.Combinatorics.Enumerative.DoubleCounting
import EvenSparse.Count
import ReflSharp.NoNormal

/-! The tree with vertices joined in advance, as in `EvenSparse`, if a vertex loses at most a quarter of
its triples. -/

namespace ReflSharp

open Finset HardCase
attribute [-instance] Subtype.instDecidableEq
open OddOrders (tt)
open Classical

/-- **The tree.** `P` are vertices with about `m` triples each, two of them in at most 8 common triples.
The vertices `z i false` and `z i true`, `i ∈ R`, are joined in advance. -/
theorem flat_tree {P T : Type u} [Fintype P] [Fintype T] {tr : T → Finset P} {m n : ℕ}
    (card3 : ∀ t, (tr t).card = 3) (hm : 1000000 ≤ m)
    (deg_le : ∀ p, (univ.filter fun t => p ∈ tr t).card ≤ m)
    (deg_ge : ∀ p, m ≤ (univ.filter fun t => p ∈ tr t).card + n)
    (cod : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 8)
    {ι : Type*} (R : Finset ι) (z : ι → Bool → P)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', z i s = z j s' → i = j ∧ s = s')
    (hn : 4 * (n + 16 * R.card) ≤ m) (hR : 50 * R.card ≤ m) (tot : m ≤ 2 * Fintype.card P)
    (cut : ∀ A : Finset P, m ≤ 32 * A.card → m ≤ 32 * Aᶜ.card →
      1000 * m + 16 * R.card * R.card ≤
        (univ.filter fun t => (∃ x ∈ tr t, x ∈ A) ∧ ∃ x ∈ tr t, x ∉ A).card)
    (hodd : Odd (Fintype.card P - R.card)) :
    ∃ S : Finset T, 2 * S.card + 1 = Fintype.card P - R.card ∧
      ∀ Q : Setoid P, (∀ t ∈ S, ∀ p ∈ tr t, ∀ q ∈ tr t, Q p q) → (∀ i ∈ R, Q (z i false) (z i true)) →
        ∀ p q, Q p q := by
  let Z : Finset P := R.image (fun i => z i false) ∪ R.image fun i => z i true
  have mZ : ∀ {p}, p ∈ Z ↔ ∃ i ∈ R, ∃ s, p = z i s := by
    intro p
    simp only [Z, mem_union, mem_image]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      exacts [⟨i, hi, _, rfl⟩, ⟨i, hi, _, rfl⟩]
    · rintro ⟨i, hi, _ | _, rfl⟩
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr ⟨i, hi, rfl⟩]
  have cZ : Z.card ≤ 2 * R.card := (card_union_le _ _).trans (by
    have h1 := card_image_le (s := R) (f := fun i => z i false)
    have h2 := card_image_le (s := R) (f := fun i => z i true)
    omega)
  let V : Type u := {p : P // ∀ i ∈ R, p ≠ z i true}
  have cV : Fintype.card V = Fintype.card P - R.card := by
    have h1 : Fintype.card V = (univ \ R.image fun i => z i true).card := by
      rw [Fintype.card_subtype]; congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
      exact forall₂_congr fun i _ => ne_comm
    rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injOn]
    exact fun i hi j hj h => (hdis i hi j hj _ _ h).1
  have zf : ∀ i ∈ R, ∀ j ∈ R, z i false ≠ z j true := fun i hi j hj h =>
    absurd (hdis i hi j hj _ _ h).2 (by simp)
  let bag : P → V := fun p => if h : ∀ i ∈ R, p ≠ z i true then ⟨p, h⟩ else
    ⟨z (by push Not at h; exact h.choose) false, by
      push Not at h; exact zf _ h.choose_spec.1⟩
  have b1 : ∀ p (h : ∀ i ∈ R, p ≠ z i true), bag p = ⟨p, h⟩ := fun p h => dite_eq_left h
  have b2 : ∀ i ∈ R, (bag (z i true)).1 = z i false := fun i hi => by
    have h : ¬ ∀ j ∈ R, z i true ≠ z j true := fun h => h i hi rfl
    have h' : ∃ j ∈ R, z i true = z j true := ⟨i, hi, rfl⟩
    simp only [bag, dite_eq_right h]
    rw [← (hdis i hi _ h'.choose_spec.1 _ _ h'.choose_spec.2).1]
  have bs : ∀ x : V, bag x.1 = x := fun x => b1 _ x.2
  -- the points of a bag
  have key : ∀ p (x : V), bag p = x ↔ p = x.1 ∨ ∃ i ∈ R, x.1 = z i false ∧ p = z i true := by
    intro p x
    by_cases h : ∀ i ∈ R, p ≠ z i true
    · rw [b1 p h]
      refine ⟨fun h' => Or.inl (congrArg Subtype.val h'), ?_⟩
      rintro (h' | ⟨i, hi, -, h'⟩)
      exacts [Subtype.ext h', absurd h' (h i hi)]
    · push Not at h
      obtain ⟨i, hi, rfl⟩ := h
      constructor
      · intro h'; exact Or.inr ⟨i, hi, by rw [← h', b2 i hi], rfl⟩
      · rintro (h' | ⟨j, hj, h1, h2⟩)
        · exact absurd h'.symm (x.2 i hi)
        · obtain ⟨rfl, -⟩ := hdis i hi j hj _ _ h2
          exact Subtype.ext (by rw [b2 i hi, h1])
  have bZ : ∀ p q, bag p = bag q → p ≠ q → p ∈ Z ∧ q ∈ Z := by
    intro p q h hne
    have h1 := (key p (bag q)).1 h
    have h2 := (key q (bag q)).1 rfl
    rcases h1 with h1 | ⟨i, hi, h1, h3⟩ <;> rcases h2 with h2 | ⟨j, hj, h2, h4⟩
    · exact absurd (h1.trans h2.symm) hne
    · exact ⟨mZ.2 ⟨j, hj, _, h1.trans h2⟩, mZ.2 ⟨j, hj, _, h4⟩⟩
    · exact ⟨mZ.2 ⟨i, hi, _, h3⟩, mZ.2 ⟨i, hi, _, h2.trans h1⟩⟩
    · exact ⟨mZ.2 ⟨i, hi, _, h3⟩, mZ.2 ⟨j, hj, _, h4⟩⟩
  -- the triples with at most one paired vertex
  let U : T → Prop := fun t => ∀ p ∈ tr t, ∀ q ∈ tr t, p ∈ Z → q ∈ Z → p = q
  let T' : Type u := {t : T // U t}
  let τ : T' → Finset V := fun t => (tr t.1).image bag
  have binj : ∀ t : T', Set.InjOn bag (tr t.1 : Set P) := fun t p hp q hq h => by
    by_contra hne
    obtain ⟨h1, h2⟩ := bZ p q h hne
    exact hne (t.2 p hp q hq h1 h2)
  have lost : ∀ p, (univ.filter fun t => p ∈ tr t ∧ ¬ U t).card ≤ 8 * Z.card := by
    intro p
    have h : (univ.filter fun t => p ∈ tr t ∧ ¬ U t) ⊆
        (Z.erase p).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      simp only [U] at h2
      push Not at h2
      obtain ⟨q, hq, q', hq', z1, z2, hne⟩ := h2
      by_cases h4 : q = p
      · exact mem_biUnion.2 ⟨q', mem_erase.2 ⟨fun h => hne (h4.trans h.symm), z2⟩,
          mem_filter.2 ⟨mem_univ _, h1, hq'⟩⟩
      · exact mem_biUnion.2 ⟨q, mem_erase.2 ⟨h4, z1⟩, mem_filter.2 ⟨mem_univ _, h1, hq⟩⟩
    refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 8 fun q hq =>
      cod p q (ne_of_mem_erase hq).symm).trans ?_))
    rw [smul_eq_mul, mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card (erase_subset _ _))
  -- the weights
  let w : V → ℕ := fun x => if ∃ i ∈ R, x.1 = z i false then 2 else 1
  let F : P → Finset T' := fun p => univ.filter fun t => p ∈ tr t.1
  have F1 : ∀ p, (F p).card ≤ m := fun p => by
    refine le_trans ?_ (deg_le p)
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 ht)).2⟩)
  have F2 : ∀ p, m ≤ (F p).card + (n + 16 * R.card) := fun p => by
    have h1 := deg_ge p
    have h2 : (univ.filter fun t => p ∈ tr t) ⊆ (F p).image Subtype.val ∪
        univ.filter fun t => p ∈ tr t ∧ ¬ U t := fun t ht => by
      have ht := (mem_filter.1 ht).2
      by_cases h : U t
      · exact mem_union_left _ (mem_image.2 ⟨⟨t, h⟩, mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, ht, h⟩)
    have h3 := (card_le_card h2).trans (card_union_le _ _)
    have h4 := card_image_le (s := F p) (f := Subtype.val)
    have h5 := lost p
    omega
  have mτ : ∀ (x : V) (t : T'), x ∈ τ t ↔ x.1 ∈ tr t.1 ∨ ∃ i ∈ R, x.1 = z i false ∧ z i true ∈ tr t.1 := by
    intro x t
    simp only [τ, mem_image]
    constructor
    · rintro ⟨p, hp, h⟩
      rcases (key p x).1 h with rfl | ⟨i, hi, h1, rfl⟩
      exacts [Or.inl hp, Or.inr ⟨i, hi, h1, hp⟩]
    · rintro (h | ⟨i, hi, h1, h2⟩)
      exacts [⟨_, h, bs x⟩, ⟨_, h2, (key _ x).2 (Or.inr ⟨i, hi, h1, rfl⟩)⟩]
  have w1 : ∀ x, ¬ (∃ i ∈ R, x.1 = z i false) → w x = 1 ∧
      (univ.filter fun t => x ∈ τ t) = F x.1 := fun x h => ⟨ite_eq_right h, by
    ext t; simp only [F, mem_filter, mem_univ, true_and, mτ]
    exact ⟨fun h' => h'.resolve_right fun ⟨i, hi, h1, _⟩ => h ⟨i, hi, h1⟩, Or.inl⟩⟩
  have w2 : ∀ x : V, ∀ i ∈ R, x.1 = z i false → w x = 2 ∧
      (univ.filter fun t => x ∈ τ t).card = (F (z i false)).card + (F (z i true)).card := by
    intro x i hi hx
    refine ⟨ite_eq_left ⟨i, hi, hx⟩, ?_⟩
    rw [← card_union_of_disjoint]
    · congr 1
      ext t; simp only [F, mem_filter, mem_univ, true_and, mτ, mem_union, hx]
      refine or_congr_right ⟨fun ⟨j, hj, h1, h2⟩ => ?_, fun h => ⟨i, hi, rfl, h⟩⟩
      rw [(hdis i hi j hj _ _ h1).1]; exact h2
    · refine disjoint_left.2 fun t h1 h2 => ?_
      have h3 := t.2 _ (mem_filter.1 h1).2 _ (mem_filter.1 h2).2 (mZ.2 ⟨i, hi, _, rfl⟩)
        (mZ.2 ⟨i, hi, _, rfl⟩)
      exact zf i hi i hi h3
  have cod' : ∀ p q, p ≠ q → (univ.filter fun t : T' => p ∈ tr t.1 ∧ q ∈ tr t.1).card ≤ 8 :=
    fun p q h => by
      refine le_trans (card_le_card_of_injOn Subtype.val (fun t ht => ?_)
        Subtype.val_injective.injOn) (cod p q h)
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 ht)).2⟩)
  have c3 : ∀ t, (τ t).card = 3 := fun t => by
    rw [card_image_of_injOn (binj t)]; exact card3 t.1
  have hM : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hx : ((n + 16 * R.card : ℕ) : ℚ) / m ≤ 1 / 4 := by
    rw [div_le_iff₀ hM]
    have : (4 : ℚ) * (n + 16 * R.card : ℕ) ≤ m := by exact_mod_cast hn
    linarith
  have hx0 : (0 : ℚ) ≤ ((n + 16 * R.card : ℕ) : ℚ) / m := by positivity
  have hexc : ∑ x, (w x - 1) ≤ R.card := by
    have h1 : ∀ x : V, w x - 1 = if ∃ i ∈ R, x.1 = z i false then 1 else 0 := fun x => by
      simp only [w]; split_ifs <;> rfl
    rw [sum_congr rfl fun x _ => h1 x, ← card_filter]
    refine le_trans (card_le_card_of_injOn (t := R.image fun i => z i false) Subtype.val
      (fun x hx => ?_) Subtype.val_injective.injOn) card_image_le
    obtain ⟨-, i, hi, h⟩ := mem_filter.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_image.2 ⟨i, hi, h.symm⟩)
  have H : SysN τ w m (n + 16 * R.card) 8 R.card 4 (2 * ((n + 16 * R.card : ℕ) : ℚ) / m) := by
    refine ⟨c3, hm, hn, le_rfl, le_rfl, fun k W h1 h2 _ => by omega, by positivity, ?_, ?_, fun x => ?_,
      hexc, fun x => ?_, fun x => ?_, fun x y hxy => ?_, ?_, fun A h1 h2 => ?_⟩
    · rw [mul_div_assoc]; linarith
    · rw [mul_div_assoc]
      nlinarith [mul_nonneg hx0 (sub_nonneg.2 hx)]
    · simp only [w]; split_ifs <;> omega
    · by_cases h : ∃ i ∈ R, x.1 = z i false
      · obtain ⟨i, hi, h⟩ := h
        obtain ⟨h1, h2⟩ := w2 x i hi h
        have := F1 (z i false); have := F1 (z i true)
        rw [h1, h2]; omega
      · obtain ⟨h1, h2⟩ := w1 x h
        rw [h1, h2, mul_one]; exact F1 _
    · by_cases h : ∃ i ∈ R, x.1 = z i false
      · obtain ⟨i, hi, h⟩ := h
        obtain ⟨h1, h2⟩ := w2 x i hi h
        have := F2 (z i false); have := F2 (z i true)
        rw [h1, h2]; omega
      · obtain ⟨h1, h2⟩ := w1 x h
        rw [h1, h2, mul_one, mul_one]; exact F2 _
    · -- two vertices
      have one : ∀ x y : V, x ≠ y → ¬ (∃ i ∈ R, x.1 = z i false) →
          (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 8 * w y := by
        intro x y hxy hx
        by_cases hy : ∃ i ∈ R, y.1 = z i false
        · obtain ⟨i, hi, hy⟩ := hy
          rw [(w2 y i hi hy).1]
          have h : (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) ⊆
              (univ.filter fun t : T' => x.1 ∈ tr t.1 ∧ z i false ∈ tr t.1) ∪
                univ.filter fun t : T' => x.1 ∈ tr t.1 ∧ z i true ∈ tr t.1 := by
            intro t ht
            obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
            have h1 := ((mτ x t).1 h1).resolve_right fun ⟨j, hj, h, _⟩ => hx ⟨j, hj, h⟩
            rcases (mτ y t).1 h2 with h2 | ⟨j, hj, h3, h2⟩
            · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1, hy ▸ h2⟩)
            · rw [← (hdis i hi j hj _ _ (hy.symm.trans h3)).1] at h2
              exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
          have h3 := cod' x.1 (z i false) fun h => hxy (Subtype.ext (h.trans hy.symm))
          have h4 := cod' x.1 (z i true) (x.2 i hi)
          have := (card_le_card h).trans (card_union_le _ _)
          omega
        · rw [(w1 y hy).1]
          refine le_trans (card_le_card fun t ht => ?_)
            ((cod' x.1 y.1 fun h => hxy (Subtype.ext h)).trans (by norm_num))
          obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
          exact mem_filter.2 ⟨mem_univ _, ((mτ x t).1 h1).resolve_right fun ⟨j, hj, h, _⟩ =>
            hx ⟨j, hj, h⟩, ((mτ y t).1 h2).resolve_right fun ⟨j, hj, h, _⟩ => hy ⟨j, hj, h⟩⟩
      have nz : ∀ (t : T') (x : V), ∀ i ∈ R, x.1 = z i false → ∀ y : V, ∀ j ∈ R, y.1 = z j false →
          x ≠ y → ¬ (x ∈ τ t ∧ y ∈ τ t) := by
        intro t x i hi hx y j hj hy hxy ht
        have hz : ∀ x : V, ∀ i ∈ R, x.1 = z i false → x ∈ τ t → ∃ s, z i s ∈ tr t.1 := by
          intro x i hi hx h
          rcases (mτ x t).1 h with h | ⟨j, hj, h1, h⟩
          · exact ⟨false, hx ▸ h⟩
          · exact ⟨true, by rw [(hdis i hi j hj _ _ (hx.symm.trans h1)).1]; exact h⟩
        obtain ⟨s, h1⟩ := hz x i hi hx ht.1
        obtain ⟨s', h2⟩ := hz y j hj hy ht.2
        have h3 := t.2 _ h1 _ h2 (mZ.2 ⟨i, hi, _, rfl⟩) (mZ.2 ⟨j, hj, _, rfl⟩)
        obtain ⟨rfl, -⟩ := hdis i hi j hj _ _ h3
        exact hxy (Subtype.ext (hx.trans hy.symm))
      by_cases hx : ∃ i ∈ R, x.1 = z i false
      · by_cases hy : ∃ i ∈ R, y.1 = z i false
        · obtain ⟨i, hi, hx⟩ := hx
          obtain ⟨j, hj, hy⟩ := hy
          have h0 : (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) = ∅ := by
            rw [filter_eq_empty_iff]
            intro t _ ht
            exact absurd ht (nz t x i hi hx y j hj hy hxy)
          rw [h0, card_empty]; exact Nat.zero_le _
        · have := one y x (Ne.symm hxy) hy
          rw [(w1 y hy).1, mul_one]
          simpa only [and_comm] using this
      · rw [(w1 x hx).1, mul_one]; exact one x y hxy hx
    · rw [cV]
      have : R.card ≤ Fintype.card P := by
        have h1 := card_le_univ (R.image fun i => z i true)
        rwa [card_image_of_injOn fun i hi j hj h => (hdis i hi j hj _ _ h).1] at h1
      omega
    · -- the cut
      let A' : Finset P := univ.filter fun p => bag p ∈ A
      have hA : ∀ B : Finset V, B.card ≤ (univ.filter fun p => bag p ∈ B).card := fun B =>
        card_le_card_of_injOn Subtype.val (fun x hx => mem_coe.2 (mem_filter.2 ⟨mem_univ _, by
          rw [bs]; exact mem_coe.1 hx⟩)) Subtype.val_injective.injOn
      have hAc : A'ᶜ = univ.filter fun p => bag p ∈ Aᶜ := by ext p; simp [A']
      have h3 := cut A' (le_trans (le_of_le_of_eq h1 (by ring) : m ≤ 32 * _) (Nat.mul_le_mul_left _ (hA A)))
        (le_trans (le_of_le_of_eq h2 (by ring) : m ≤ 32 * _) (Nat.mul_le_mul_left _ (by rw [hAc]; exact hA _)))
      have h4 : (univ.filter fun t => (∃ x ∈ tr t, x ∈ A') ∧ ∃ x ∈ tr t, x ∉ A') ⊆
          (univ.filter fun t : T' => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).image Subtype.val ∪
            Z.biUnion fun p => univ.filter fun t => p ∈ tr t ∧ ¬ U t := by
        intro t ht
        obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 ht
        by_cases h : U t
        · refine mem_union_left _ (mem_image.2 ⟨⟨t, h⟩, mem_filter.2 ⟨mem_univ _,
            ⟨_, mem_image_of_mem _ p1, (mem_filter.1 p2).2⟩, _, mem_image_of_mem _ q1, fun h' =>
              q2 (mem_filter.2 ⟨mem_univ _, h'⟩)⟩, rfl⟩)
        · have h' := h
          simp only [U] at h'
          push Not at h'
          obtain ⟨q, hq, -, -, z1, -, -⟩ := h'
          exact mem_union_right _ (mem_biUnion.2 ⟨q, z1, mem_filter.2 ⟨mem_univ _, hq, h⟩⟩)
      have h5 := (card_le_card h4).trans (card_union_le _ _)
      have h6 : (Z.biUnion fun p => univ.filter fun t => p ∈ tr t ∧ ¬ U t).card * 2 ≤ Z.card * (8 * Z.card) := by
        refine Finset.card_mul_le_card_mul (fun t p => p ∈ tr t ∧ ¬ U t) (fun t ht => ?_) fun p _ => ?_
        · obtain ⟨p₀, -, ht⟩ := mem_biUnion.1 ht
          have h := (mem_filter.1 ht).2.2
          have h' := h
          simp only [U] at h'
          push Not at h'
          obtain ⟨q, hq, q', hq', z1, z2, hne⟩ := h'
          refine (card_pair hne).symm.le.trans (card_le_card fun x hx => ?_)
          rw [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [mem_filter.2 ⟨z1, hq, h⟩, mem_filter.2 ⟨z2, hq', h⟩]
        · refine (card_le_card fun t ht => ?_).trans (lost p)
          simp only [bipartiteBelow, mem_filter] at ht
          exact mem_filter.2 ⟨mem_univ _, ht.2⟩
      have h7 : Z.card * (8 * Z.card) ≤ 2 * (16 * R.card * R.card) :=
        (Nat.mul_le_mul cZ (Nat.mul_le_mul_left _ cZ)).trans (le_of_eq (by ring))
      have h8 := card_image_le (s := univ.filter fun t : T' => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A)
        (f := Subtype.val)
      omega
  rw [← cV] at hodd ⊢
  rcases forest_or_normal Graphic.graphicParity τ c3 hodd with ⟨S, s1, s2⟩ | ⟨⟨N⟩⟩
  swap
  · exact (no_normal H (by omega) N).elim
  refine ⟨S.image Subtype.val, by rw [card_image_of_injective _ Subtype.val_injective]; exact s2,
    fun Q h1 h2 p q => ?_⟩
  have h3 : classes (joinS τ (S : Set T')) = 1 := by
    rw [IsForest, Nat.card_eq_fintype_card] at s1; omega
  have h4 := (Nat.card_eq_one_iff_unique.1 h3).1
  have hb : ∀ p, Q p (bag p).1 := fun p => by
    rcases (key p (bag p)).1 rfl with h | ⟨i, hi, h5, h6⟩
    · conv_lhs => rw [h]
    · rw [h5]
      conv_lhs => rw [h6]
      exact Q.symm (h2 i hi)
  have h5 : joinS τ (S : Set T') ≤ Q.comap Subtype.val := by
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨t, ht, hx, hy⟩
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    exact Q.trans (Q.symm (hb p)) (Q.trans (h1 t.1 (mem_image_of_mem _ (mem_coe.1 ht)) p hp q hq) (hb q))
  have h6 : (joinS τ (S : Set T')) (bag p) (bag q) :=
    Quotient.exact (Subsingleton.elim (Quotient.mk _ _) (Quotient.mk _ _))
  exact Q.trans (hb p) (Q.trans (h5 h6) (Q.symm (hb q)))

end ReflSharp
