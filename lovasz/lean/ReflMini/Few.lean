import ReflMini.NotAll
import ReflMini.FewNum

/-! What the single bags of a block give, if they have at most 16 points. -/

namespace ReflMini

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

/-- the points of some parts -/
noncomputable def psum (N : Normal (ta tr bag)) (S : Finset N.P) : Finset P := univ.filter fun p => pa N p ∈ S

lemma mem_psum {N : Normal (ta tr bag)} {S : Finset N.P} {p : P} : p ∈ psum N S ↔ pa N p ∈ S := by simp [psum]

lemma sum_psum (N : Normal (ta tr bag)) (S : Finset N.P) (f : P → ℕ) :
    ∑ p ∈ psum N S, f p = ∑ Y ∈ S, ∑ p ∈ pts N Y, f p := by
  rw [← sum_fiberwise_of_maps_to (g := pa N) (t := S) fun p hp => mem_psum.1 hp]
  refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_filter, mem_psum, mem_pts]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

lemma card_psum (N : Normal (ta tr bag)) (S : Finset N.P) : (psum N S).card = ∑ Y ∈ S, (pts N Y).card := by
  simp only [card_eq_sum_ones]; exact sum_psum N S _

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- Points of a line with three parts are in different parts. -/
lemma in3_inj {B : Finset N.P} {t : TU tr bag} (h : In3 N B t) {p q : P} (hp : p ∈ tr t.1) (hq : q ∈ tr t.1)
    (e : pa N p = pa N q) : p = q := by
  have h1 := h.1
  rw [im_eq] at h1
  exact card_image_iff.1 (h1.trans (H.card3 t.1).symm) hp hq e

/-- Block lines at a part, both other points are in `X`. -/
lemma cT_one {B : Finset N.P} {X : Finset P} (hX : ∀ p, pa N p ∈ B → p ∈ X) (Y : N.P) :
    cT N B Y ≤ 1 * ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card := by
  have h0 : cT N B Y ≤ (univ.filter fun t => In3 N B t ∧ Y ∈ im N t).card := by
    rw [cT, card_filter]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · simp [h]
    by_cases h' : Y ∈ im N t
    · simp [h, h', ct_one (ta_card H.card3) N h' h.1]
    · simp [h', ct_zero N h']
  rw [one_mul]
  refine h0.trans (le_trans ?_ (sum_le_sum fun p _ => both_nX H (X \ pts N Y) p))
  refine le_trans ?_ (card_biUnion_le (s := pts N Y)
    (t := fun p => (At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ X \ pts N Y))
  refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
  have h2' := h2
  rw [im_eq] at h2'
  obtain ⟨p, hp, hpY⟩ := mem_image.1 h2'
  refine mem_biUnion.2 ⟨p, (mem_pts N).2 hpY, mem_filter.2 ⟨mem_At.2 hp, fun q hq hne => ?_⟩⟩
  refine mem_sdiff.2 ⟨hX q (h1.2 ?_), fun h => hne (in3_inj H N h1 hq hp (((mem_pts N).1 h).trans hpY.symm))⟩
  rw [im_eq]; exact mem_image_of_mem _ hq

/-- Block lines at a part, another point is in `X`. -/
lemma cT_two {B : Finset N.P} {X : Finset P} {Y : N.P}
    (hX : ∀ t, In3 N B t → Y ∈ im N t → ∃ Z ∈ im N t, Z ≠ Y ∧ ∀ q, pa N q = Z → q ∈ X) :
    cT N B Y ≤ 2 * ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card := by
  have h0 : cT N B Y ≤ (univ.filter fun t => In3 N B t ∧ Y ∈ im N t).card := by
    rw [cT, card_filter]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · simp [h]
    by_cases h' : Y ∈ im N t
    · simp [h, h', ct_one (ta_card H.card3) N h' h.1]
    · simp [h', ct_zero N h']
  have hl : ∀ p, lnk tr (X \ pts N Y) p ≤ 2 * (nX tr (X \ pts N Y) p).card := by
    intro p
    refine le_trans (card_le_card fun t ht => ?_) (H.lnk_le' (nX tr (X \ pts N Y) p) p)
    obtain ⟨h1, q, h2, h3, h4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨h1, q, h2, h3, mem_nX.2 ⟨h4, t, mem_At.1 h1, h2, h3⟩⟩
  rw [mul_sum]
  refine h0.trans (le_trans ?_ (sum_le_sum fun p _ => hl p))
  refine le_trans ?_ (card_biUnion_le (s := pts N Y)
    (t := fun p => (At tr p).filter fun t => ∃ q ∈ tr t, q ≠ p ∧ q ∈ X \ pts N Y))
  refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
  obtain ⟨Z, hZ, hne, hZX⟩ := hX t h1 h2
  rw [im_eq] at h2 hZ
  obtain ⟨p, hp, hpY⟩ := mem_image.1 h2
  obtain ⟨q, hq, hqZ⟩ := mem_image.1 hZ
  refine mem_biUnion.2 ⟨p, (mem_pts N).2 hpY, mem_filter.2 ⟨mem_At.2 hp, q, hq, ?_, mem_sdiff.2 ⟨hZX q hqZ, ?_⟩⟩⟩
  · rintro rfl; exact hne (hqZ.symm.trans hpY)
  · intro h; exact hne (hqZ.symm.trans ((mem_pts N).1 h))

/-- The kinds of single bags. -/
lemma kind_single {Y : N.P} (h1 : sz N Y = 1) :
    (pts N Y = C ∧ cn N L M₀ M₁ P₀ Y 0 = 1) ∨ (cn N L M₀ M₁ P₀ Y 0 = 0 ∧ (∀ p ∈ pts N Y, p ∉ C) ∧
      ((pts N Y).card = 1 ∨ ((pts N Y).card = 2 ∧
        ∀ X, ∑ p ∈ pts N Y, (nX tr X p).card ≤ X.card + L))) := by
  obtain ⟨v, hv, hp⟩ := single H N h1
  have hs := sz_eq H N Y
  rw [h1, Fin.sum_univ_five] at hs
  have hk : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
    card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
  by_cases h0 : kd tr bag L M₀ M₁ P₀ v = 0
  · left
    rw [h0] at hk
    exact ⟨by rw [hp, kd_zero h0, H.fC], by omega⟩
  right
  have hb := fun X => nX_bag H h0 X
  rw [hp]
  refine ⟨?_, fb_ne H h0, ?_⟩
  · rcases H.kind v with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [k] at hk
    · exact absurd k h0
    all_goals omega
  · rcases H.kind v with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
    · exact absurd k h0
    · obtain ⟨y, x, x', y0, y1, -⟩ := h
      have : 0 < (M₀ ∩ M₁).card := card_pos.2 ⟨y, mem_inter.2 ⟨y0, y1⟩⟩
      have := H.cJ; have := H.ok.nums
      omega
    · exact Or.inr ⟨h.card.1, hb⟩
    · exact Or.inr ⟨h.card.1, hb⟩
    · exact Or.inl h.card

/-- A point that is not in `C` is on lines with at most three points of `C`. -/
lemma nX_C3 {y : P} (hy : y ∉ C) : (nX tr C y).card ≤ 3 := by
  by_contra hcon
  have h4 := H.C4
  have hL := H.ok.nums
  have he : nX tr C y = C := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have h0 : P₀ ∈ nX tr C y := by rw [he]; exact H.h0
  obtain ⟨-, t, t1, t2, t3⟩ := mem_nX.1 h0
  have h5 := H.co P₀ y t t2 t1 t3 (C.erase P₀)
  rw [filter_true_of_mem] at h5
  · have := card_erase_add_one H.h0
    rw [he] at hcon
    omega
  · intro x hx
    obtain ⟨x1, x2⟩ := mem_erase.1 hx
    constructor
    · by_cases h : x = P₁
      · obtain ⟨t', a, b⟩ := H.adj
        exact ⟨t', a, h ▸ b, x1⟩
      · obtain ⟨⟨t', a, b⟩, -⟩ := H.cn x x2 x1 h
        exact ⟨t', a, b, x1⟩
    · have : x ∈ nX tr C y := by rw [he]; exact x2
      exact (mem_nX.1 this).2

/-- **The single bags of a block together.** -/
lemma few {B S : Finset N.P} (hSB : S ⊆ B) (hS : ∀ Y ∈ S, sz N Y = 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y)) {X E : Finset P} {κ e e' : ℕ}
    (hXE : X = psum N S ∪ E) (he : E.card ≤ e)
    (hE : ∀ U : Finset P, ∑ u ∈ E, (nX tr U u).card ≤ e' * (U.card + 2))
    (hκ : ∀ Y ∈ S, cT N B Y ≤ κ * ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card) :
    ∃ (s p c : ℕ) (A' B' : ℚ), s + p + c = S.card ∧ c = ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 ∧
      0 ≤ B' ∧ A' ≤ s * m ∧ s + 2 * p + 2 * c ≤ (psum N S).card ∧ (psum N S).card ≤ s + 2 * p + 4 * c ∧
      A' ≤ κ * (s * ((psum N S).card + e - 1)) ∧ A' ≤ κ * (s * (s + 2 * p + 3 * c + e - 1)) ∧ B' ≤ κ * (p * ((psum N S).card + e)) ∧
      A' + B' ≤ κ * ((s + 2 * p) * (s + 2 * p + 2) / 2 + (s + 2 * p + 2) * (2 * c + e')) ∧
      (s + p) * m - A' - 23 / 42 * B' ≤ ∑ Y ∈ S, x Y := by
  obtain rfl : L = 2 := by have := H.ok.nums; omega
  have hm : (23 : ℚ) ≤ m := (nine H).1
  have hk := fun Y (hY : Y ∈ S) => kind_single H N (hS Y hY)
  set S0 := S.filter fun Y => cn N 2 M₀ M₁ P₀ Y 0 = 1 with hS0
  set S3 := S.filter fun Y => ¬ cn N 2 M₀ M₁ P₀ Y 0 = 1 with hS3
  set S1 := S3.filter fun Y => (pts N Y).card = 1 with hS1
  set S2 := S3.filter fun Y => ¬ (pts N Y).card = 1 with hS2
  have f0 : ∀ Y ∈ S0, Y ∈ S ∧ pts N Y = C := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    exact ⟨h1, ((hk Y h1).resolve_right fun h => by have := h.1; omega).1⟩
  have f3 : ∀ Y ∈ S3, Y ∈ S ∧ (∀ p ∈ pts N Y, p ∉ C) ∧ ((pts N Y).card = 1 ∨ ((pts N Y).card = 2 ∧
        ∀ X, ∑ p ∈ pts N Y, (nX tr X p).card ≤ X.card + 2)) := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    exact ⟨h1, ((hk Y h1).resolve_left fun h => h2 h.2).2⟩
  have f1 : ∀ Y ∈ S1, Y ∈ S ∧ (∀ p ∈ pts N Y, p ∉ C) ∧ (pts N Y).card = 1 := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    exact ⟨(f3 Y h1).1, (f3 Y h1).2.1, h2⟩
  have f2 : ∀ Y ∈ S2, Y ∈ S ∧ (∀ p ∈ pts N Y, p ∉ C) ∧ (pts N Y).card = 2 ∧
        ∀ X, ∑ p ∈ pts N Y, (nX tr X p).card ≤ X.card + 2 := fun Y hY => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hY
    exact ⟨(f3 Y h1).1, (f3 Y h1).2.1, (f3 Y h1).2.2.resolve_left h2⟩
  have split : ∀ f : N.P → ℚ, ∑ Y ∈ S, f Y = ∑ Y ∈ S0, f Y + (∑ Y ∈ S1, f Y + ∑ Y ∈ S2, f Y) := fun f => by
    rw [hS1, hS2, sum_filter_add_sum_filter_not, hS0, hS3, sum_filter_add_sum_filter_not]
  have splitn : ∀ f : N.P → ℕ, ∑ Y ∈ S, f Y = ∑ Y ∈ S0, f Y + (∑ Y ∈ S1, f Y + ∑ Y ∈ S2, f Y) := fun f => by
    rw [hS1, hS2, sum_filter_add_sum_filter_not, hS0, hS3, sum_filter_add_sum_filter_not]
  have split3 : ∀ f : N.P → ℕ, ∑ Y ∈ S3, f Y = ∑ Y ∈ S1, f Y + ∑ Y ∈ S2, f Y := fun f => by
    rw [hS1, hS2, sum_filter_add_sum_filter_not]
  have c0 : S0.card = ∑ Y ∈ S, cn N 2 M₀ M₁ P₀ Y 0 := by
    rw [hS0, card_filter]
    refine sum_congr rfl fun Y hY => ?_
    rcases hk Y hY with h | h
    · rw [if_pos h.2, h.2]
    · rw [if_neg (by have := h.1; omega), h.1]
  have hc4 := H.C4
  have hc2 : 2 ≤ C.card := by
    rw [← card_pair H.h01]
    exact card_le_card fun p hp => by
      rcases mem_insert.1 hp with rfl | hp
      · exact H.h0
      · rw [mem_singleton.1 hp]; exact H.h1
  have q1 : ∑ Y ∈ S1, (pts N Y).card = S1.card := by
    rw [sum_congr rfl fun Y hY => (f1 Y hY).2.2, sum_const, smul_eq_mul, mul_one]
  have q2 : ∑ Y ∈ S2, (pts N Y).card = S2.card * 2 := by
    rw [sum_congr rfl fun Y hY => (f2 Y hY).2.2.1, sum_const, smul_eq_mul]
  have q0 : ∑ Y ∈ S0, (pts N Y).card = S0.card * C.card := by
    rw [sum_congr rfl fun Y hY => by rw [(f0 Y hY).2], sum_const, smul_eq_mul]
  have hq : (psum N S3).card = S1.card + 2 * S2.card := by rw [card_psum, split3, q1, q2]; ring
  have ha : (psum N S).card = S0.card * C.card + (S1.card + 2 * S2.card) := by
    rw [card_psum, splitn, q0, q1, q2]; ring
  have a1 := Nat.mul_le_mul_left S0.card hc4
  have a2 := Nat.mul_le_mul_left S0.card hc2
  have hXc : X.card ≤ (psum N S).card + e := by
    rw [hXE]; exact (card_union_le _ _).trans (Nat.add_le_add_left he _)
  have hsub : ∀ Y ∈ S, pts N Y ⊆ X := fun Y hY p hp => by
    rw [hXE]; exact mem_union_left _ (mem_psum.2 (by rw [(mem_pts N).1 hp]; exact hY))
  have r1 : ∀ Y ∈ S1, cT N B Y + κ ≤ κ * ((psum N S).card + e) := by
    intro Y hY
    obtain ⟨h1, -, h3⟩ := f1 Y hY
    have h4 := hκ Y h1
    have h5 := card_sdiff_add_card_eq_card (hsub Y h1)
    obtain ⟨y, hy⟩ := card_eq_one.1 h3
    have h6 : ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card + 1 ≤ (psum N S).card + e := by
      have := nX_card_le (tr := tr) (X \ pts N Y) y
      have h7 : ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card = (nX tr (X \ pts N Y) y).card := by
        conv_lhs => rw [show ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card =
          ∑ p ∈ ({y} : Finset P), (nX tr (X \ pts N Y) p).card from sum_congr hy fun _ _ => rfl]
        rw [sum_singleton]
      omega
    have := Nat.mul_le_mul_left κ h6
    rw [mul_add, mul_one] at this
    omega
  have r1' : ∀ Y ∈ S1, cT N B Y + κ ≤ κ * (S1.card + 2 * S2.card + 3 * S0.card + e) := by
    intro Y hY
    obtain ⟨h1, hyC, h3⟩ := f1 Y hY
    have h4 := hκ Y h1
    obtain ⟨y, hy⟩ := card_eq_one.1 h3
    have hyY : y ∈ pts N Y := by rw [hy]; exact mem_singleton_self y
    have hy3 : y ∈ psum N S3 := mem_psum.2 (by rw [(mem_pts N).1 hyY]; exact (mem_filter.1 hY).1)
    have h7 : ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card = (nX tr (X \ pts N Y) y).card := by
      conv_lhs => rw [show ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card =
        ∑ p ∈ ({y} : Finset P), (nX tr (X \ pts N Y) p).card from sum_congr hy fun _ _ => rfl]
      rw [sum_singleton]
    have h8 : X ⊆ (psum N S3 ∪ psum N S0) ∪ E := by
      rw [hXE]
      refine union_subset_union_left fun p hp => ?_
      have h := mem_psum.1 hp
      by_cases h2 : cn N 2 M₀ M₁ P₀ (pa N p) 0 = 1
      · exact mem_union_right _ (mem_psum.2 (mem_filter.2 ⟨h, h2⟩))
      · exact mem_union_left _ (mem_psum.2 (mem_filter.2 ⟨h, h2⟩))
    have b0 : (nX tr (X \ pts N Y) y).card ≤ (nX tr ((psum N S3 ∪ psum N S0) ∪ E) y).card :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans h8))
    have b1 := nX_union (tr := tr) (psum N S3 ∪ psum N S0) E y
    have b2 := nX_union (tr := tr) (psum N S3) (psum N S0) y
    have b3 := nX_card_lt (tr := tr) hy3
    have b4 := (nX_card_le (tr := tr) E y).trans he
    have b5 : (nX tr (psum N S0) y).card ≤ 3 * S0.card := by
      rcases S0.eq_empty_or_nonempty with h | ⟨Z, hZ⟩
      · rw [h, show psum N (∅ : Finset N.P) = ∅ by simp [psum]]; simp [nX]
      · have c1 : 1 ≤ S0.card := card_pos.2 ⟨Z, hZ⟩
        have c2 : psum N S0 ⊆ C := fun p hp => by
          have h := (f0 _ (mem_psum.1 hp)).2
          rw [← h]; exact (mem_pts N).2 rfl
        have c3 : (nX tr (psum N S0) y).card ≤ (nX tr C y).card := card_le_card (filter_subset_filter _ c2)
        have c4 := nX_C3 H (hyC y hyY)
        omega
    have h6 : ∑ p ∈ pts N Y, (nX tr (X \ pts N Y) p).card + 1 ≤ S1.card + 2 * S2.card + 3 * S0.card + e := by
      omega
    have := Nat.mul_le_mul_left κ h6
    rw [mul_add, mul_one] at this
    omega
  have r2 : ∀ Y ∈ S2, cT N B Y ≤ κ * ((psum N S).card + e) := by
    intro Y hY
    obtain ⟨h1, -, h3, h6⟩ := f2 Y hY
    have h5 := card_sdiff_add_card_eq_card (hsub Y h1)
    have := h6 (X \ pts N Y)
    exact (hκ Y h1).trans (Nat.mul_le_mul_left κ (by omega))
  have r3 : ∑ Y ∈ S3, cT N B Y ≤ κ * (∑ p ∈ psum N S3, (nX tr X p).card) := by
    rw [sum_psum, mul_sum]
    refine sum_le_sum fun Y hY => (hκ Y (f3 Y hY).1).trans (Nat.mul_le_mul_left κ (sum_le_sum fun p _ => ?_))
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have r4 : ∑ p ∈ psum N S3, (nX tr X p).card ≤ ∑ p ∈ psum N S3, (nX tr (psum N S3) p).card +
      S0.card * (2 * ((psum N S3).card + 2)) + e' * ((psum N S3).card + 2) := by
    have h1 : X ⊆ (psum N S3 ∪ psum N S0) ∪ E := by
      rw [hXE]
      refine union_subset_union_left fun p hp => ?_
      have h := mem_psum.1 hp
      by_cases h2 : cn N 2 M₀ M₁ P₀ (pa N p) 0 = 1
      · exact mem_union_right _ (mem_psum.2 (mem_filter.2 ⟨h, h2⟩))
      · exact mem_union_left _ (mem_psum.2 (mem_filter.2 ⟨h, h2⟩))
    have h2 : ∀ p, (nX tr X p).card ≤ (nX tr (psum N S3) p).card + (nX tr (psum N S0) p).card + (nX tr E p).card :=
      fun p => by
        have a1 := card_le_card (filter_subset_filter (fun x => ∃ t, p ∈ tr t ∧ x ∈ tr t ∧ x ≠ p) h1)
        have a2 := nX_union (tr := tr) (psum N S3 ∪ psum N S0) E p
        have a3 := nX_union (tr := tr) (psum N S3) (psum N S0) p
        change (nX tr X p).card ≤ (nX tr _ p).card at a1
        omega
    have h3 := sum_le_sum fun p (_ : p ∈ psum N S3) => h2 p
    rw [sum_add_distrib, sum_add_distrib, nX_swap _ (psum N S0), nX_swap _ E] at h3
    have h4 := hE (psum N S3)
    have h5 : ∑ u ∈ psum N S0, (nX tr (psum N S3) u).card ≤ S0.card * (2 * ((psum N S3).card + 2)) := by
      rw [sum_psum, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun Y hY => by rw [(f0 Y hY).2]; exact nX_C H _
    omega
  have r5 := nX_sum H (psum N S3)
  rw [split3] at r3
  refine ⟨S1.card, S2.card, S0.card, ∑ Y ∈ S1, (cT N B Y : ℚ), ∑ Y ∈ S2, (cT N B Y : ℚ), ?_, c0, by positivity,
    ?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · have := splitn fun _ => 1
    simp only [← card_eq_sum_ones] at this; omega
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun Y hY => ?_
    have h1 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by exact_mod_cast cT_le N B Y
    have h2 := ct_le H N Y
    rw [(f1 Y hY).2.2] at h2
    push_cast at h1 h2 ⊢; linarith
  · rw [mul_left_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun Y hY => ?_
    have : ((cT N B Y + κ : ℕ) : ℚ) ≤ (κ * ((psum N S).card + e) : ℕ) := by exact_mod_cast r1 Y hY
    push_cast at this ⊢; linarith
  · rw [mul_left_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun Y hY => ?_
    have : ((cT N B Y + κ : ℕ) : ℚ) ≤ (κ * (S1.card + 2 * S2.card + 3 * S0.card + e) : ℕ) := by exact_mod_cast r1' Y hY
    push_cast at this ⊢; linarith
  · rw [mul_left_comm, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun Y hY => ?_
    exact_mod_cast r2 Y hY
  · have h1 : ((∑ Y ∈ S1, cT N B Y + ∑ Y ∈ S2, cT N B Y : ℕ) : ℚ) ≤ (κ * ∑ p ∈ psum N S3, (nX tr X p).card : ℕ) := by
      exact_mod_cast r3
    have h2 : ((∑ p ∈ psum N S3, (nX tr X p).card : ℕ) : ℚ) ≤ ((∑ p ∈ psum N S3, (nX tr (psum N S3) p).card +
      S0.card * (2 * ((psum N S3).card + 2)) + e' * ((psum N S3).card + 2) : ℕ) : ℚ) := by exact_mod_cast r4
    have h3 : ((2 * ∑ p ∈ psum N S3, (nX tr (psum N S3) p).card : ℕ) : ℚ) ≤
      ((psum N S3).card * ((psum N S3).card + 2) : ℕ) := by exact_mod_cast r5
    rw [hq] at h2 h3
    push_cast at h1 h2 h3 ⊢
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith
  · rw [split x]
    have h0 : 0 ≤ ∑ Y ∈ S0, x Y := sum_nonneg fun Y hY =>
      ((hx Y (hSB (f0 Y hY).1)).one (hS Y (f0 Y hY).1)).1
    have h1 : ∑ Y ∈ S1, ((m : ℚ) - cT N B Y) ≤ ∑ Y ∈ S1, x Y := sum_le_sum fun Y hY => by
      obtain ⟨g1, g2, g3⟩ := f1 Y hY
      have := (hx Y (hSB g1)).one' (hS Y g1) g2
      rw [g3] at this
      norm_num at this
      rw [div_self (by linarith), one_mul] at this
      linarith
    have h2 : ∑ Y ∈ S2, ((m : ℚ) - 23 / 42 * cT N B Y) ≤ ∑ Y ∈ S2, x Y := sum_le_sum fun Y hY => by
      obtain ⟨g1, g2, g3, -⟩ := f2 Y hY
      have := (hx Y (hSB g1)).one' (hS Y g1) g2
      rw [g3] at this
      have g4 : (m / ((2 : ℕ) * (m - 2 * ((2 : ℕ) - 1))) : ℚ) ≤ 23 / 42 := by
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have g5 := mul_le_mul_of_nonneg_right g4 (show (0 : ℚ) ≤ cT N B Y by positivity)
      linarith
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at h1 h2
    rw [← mul_sum] at h2
    linarith

end

end ReflMini
