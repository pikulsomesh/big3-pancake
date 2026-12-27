import Sparse.Blocks

/-! Lemma 6 of `SPARSE.md`: a bad block has many pure parts. -/

namespace Sparse

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

section
variable (H : SysS τ w Z m v) (N : Normal τ)
include H

/-- Triples at `x` that meet `F`. -/
lemma meet {x : V} (hx : x ∉ Z) {F : Finset V} (hF : ∀ y ∈ F, y ∉ Z ∧ y ≠ x) {S : Finset T} {k : ℕ}
    (hS : ∀ t ∈ S, x ∈ τ t ∧ k ≤ (F.filter fun y => y ∈ τ t).card) : k * S.card ≤ 6 * F.card := by
  have h1 : ∑ t ∈ S, (F.filter fun y => y ∈ τ t).card ≤
      ∑ y ∈ F, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun y _ => ?_
    rw [← card_filter, ← card_filter]
    refine card_le_card fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_univ _, (hS t h1).1, h2⟩
  have h2 : S.card * k ≤ ∑ t ∈ S, (F.filter fun y => y ∈ τ t).card := by
    rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun t ht => (hS t ht).2
  have h3 : ∑ y ∈ F, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ F.card * 6 := by
    rw [← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y hx (hF y hy).1 (hF y hy).2.symm
  rw [mul_comm k, mul_comm 6]; omega

/-- the parts of a block that are not pure -/
noncomputable def Oo (Z : Finset V) (B : Finset N.P) : Finset N.P := B.filter fun Y => ¬ Pur N Z Y

lemma pay_split {B : Finset N.P} (_hB : B ∈ big N) : ∑ Y ∈ B, pay N Z m B Y =
    ∑ x ∈ AA N Z B, (cL N (N.π x) : ℚ) + ∑ Y ∈ Oo N Z B, pay N Z m B Y := by
  rw [Oo, ← sum_filter_add_sum_filter_not B fun Y => Pur N Z Y]
  congr 1
  symm
  refine sum_bij (fun x _ => N.π x) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun Y hY => ?_) fun x hx => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hx; exact mem_filter.2 ⟨h1, h2⟩
  · exact one_inj N (mem_filter.1 hy).2.2.1 h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hY
    obtain ⟨x, rfl⟩ := N.surj Y
    exact ⟨x, mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩
  · rw [pay_pur N (mem_filter.1 hx).2.2]

/-- The two other bags of a triple of the block, when they are not pure. -/
lemma others {B : Finset N.P} {t : T} {x : V} (hx : x ∈ τ t) (hB : In3 N B t)
    (hn : ∀ y ∈ τ t, y ≠ x → y ∉ AA N Z B) : ∃ y₁ ∈ τ t, ∃ y₂ ∈ τ t, y₁ ≠ x ∧ y₂ ≠ x ∧
      N.π y₁ ≠ N.π y₂ ∧ N.π y₁ ∈ Oo N Z B ∧ N.π y₂ ∈ Oo N Z B := by
  have h2 : ((im N t).erase (N.π x)).card = 2 := by
    rw [card_erase_of_mem (show N.π x ∈ im N t from mem_image_of_mem _ hx), hB.1]
  obtain ⟨Y₁, Y₂, hne, he⟩ := card_eq_two.1 h2
  have m1 : Y₁ ∈ (im N t).erase (N.π x) := by rw [he]; simp
  have m2 : Y₂ ∈ (im N t).erase (N.π x) := by rw [he]; simp
  obtain ⟨a1, b1⟩ := mem_erase.1 m1
  obtain ⟨a2, b2⟩ := mem_erase.1 m2
  obtain ⟨y₁, h1, rfl⟩ := (mem_im N).1 b1
  obtain ⟨y₂, h2, rfl⟩ := (mem_im N).1 b2
  have k : ∀ y ∈ τ t, N.π y ≠ N.π x → N.π y ∈ Oo N Z B := fun y hy h =>
    mem_filter.2 ⟨hB.2 (mem_image_of_mem _ hy), fun hp =>
      hn y hy (fun h' => h (by rw [h'])) (mem_filter.2 ⟨mem_univ _, hB.2 (mem_image_of_mem _ hy), hp⟩)⟩
  exact ⟨y₁, h1, y₂, h2, fun h => a1 (by rw [h]), fun h => a2 (by rw [h]), hne, k _ h1 a1, k _ h2 a2⟩

/-- At a pure bag at most two hexagons have both other points in parts that are not pure. -/
lemma twelve {B : Finset N.P} (hB : B ∈ big N) (hI : ∑ Y ∈ B, pay N Z m B Y < 12 * ((m : ℚ) - 1))
    {x : V} (hx : x ∈ AA N Z B) :
    (univ.filter fun t => x ∈ τ t ∧ In3 N B t ∧ ∀ y ∈ τ t, y ≠ x → y ∉ AA N Z B).card ≤ 12 := by
  have hm := (m1 H).2
  set S := univ.filter fun t => x ∈ τ t ∧ In3 N B t ∧ ∀ y ∈ τ t, y ≠ x → y ∉ AA N Z B with hS
  have hxO : ∀ y, N.π y ∈ Oo N Z B → y ≠ x := fun y hy h => by
    rw [h] at hy; exact (mem_filter.1 hy).2 (mem_filter.1 hx).2.2
  have hO : ∀ O' ⊆ Oo N Z B, ∑ Y ∈ O', pay N Z m B Y ≤ ∑ Y ∈ Oo N Z B, pay N Z m B Y := fun O' h =>
    sum_le_sum_of_subset_of_nonneg h fun Y hY _ => pay_nonneg H N hB (mem_filter.1 hY).1
  have hI' : ∑ Y ∈ Oo N Z B, pay N Z m B Y < 12 * ((m : ℚ) - 1) := by
    rw [pay_split H N hB] at hI
    have : (0 : ℚ) ≤ ∑ x ∈ AA N Z B, (cL N (N.π x) : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  -- small parts
  have small : ∀ O' ⊆ Oo N Z B, (∀ Y ∈ O', ¬ ((∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y)) →
      3 * ((m : ℚ) - 1) * ((univ.filter fun x => N.π x ∈ O').card : ℕ) - 6 * O'.card ≤
        ∑ Y ∈ O', pay N Z m B Y ∧ (O'.card : ℚ) * (3 * (m - 1)) ≤ ∑ Y ∈ O', pay N Z m B Y := by
    intro O' h h'
    have k := fun Y (hY : Y ∈ O') => pay_small H N hB (mem_filter.1 (h hY)).1 (mem_filter.1 (h hY)).2 (h' Y hY)
    constructor
    · rw [fib_card, Nat.cast_sum, mul_sum]
      refine le_trans (le_of_eq ?_) (sum_le_sum fun Y hY => (k Y hY).1)
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    · rw [← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun Y hY => (k Y hY).2
  by_cases hl : ∃ Y₀ ∈ Oo N Z B, (∃ z ∈ Z, N.π z = Y₀) ∨ 3 ≤ sz N Y₀
  · -- a large part
    obtain ⟨Y₀, hY₀, hl⟩ := hl
    have h1 := pay_large H N (B := B) hl
    have h0 : (0 : ℚ) ≤ tw N Z B Y₀ := Nat.cast_nonneg _
    rw [← add_sum_erase _ _ hY₀] at hI'
    set O' := (Oo N Z B).erase Y₀ with hO'
    have h2 : ∑ Y ∈ O', pay N Z m B Y < 6 * ((m : ℚ) - 1) := by linarith
    have h3 : ∀ Y ∈ O', ¬ ((∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y) := fun Y hY h => by
      have h4 := pay_large H N (B := B) h
      have h5 : (0 : ℚ) ≤ tw N Z B Y := Nat.cast_nonneg _
      have h6 : pay N Z m B Y ≤ ∑ Y ∈ O', pay N Z m B Y := single_le_sum (f := fun Y => pay N Z m B Y)
        (fun Y hY => pay_nonneg H N hB (mem_filter.1 (show Y ∈ Oo N Z B from mem_of_mem_erase hY)).1) hY
      linarith
    obtain ⟨h4, h5⟩ := small O' (erase_subset _ _) h3
    have h6 : O'.card < 2 := by
      by_contra h
      have : (2 : ℚ) ≤ O'.card := by exact_mod_cast not_lt.1 h
      nlinarith
    have h6' : (O'.card : ℚ) ≤ 1 := by exact_mod_cast (by omega : O'.card ≤ 1)
    have h7 : (univ.filter fun x => N.π x ∈ O').card < 3 := by
      by_contra h
      have : (3 : ℚ) ≤ (univ.filter fun x => N.π x ∈ O').card := by exact_mod_cast not_lt.1 h
      nlinarith
    have h8 := meet H (AA_Z N hx) (F := univ.filter fun x => N.π x ∈ O') (S := S) (k := 1)
      (fun y hy => ⟨fun h => h3 _ (mem_filter.1 hy).2 (Or.inl ⟨y, h, rfl⟩),
        hxO y (mem_of_mem_erase (mem_filter.1 hy).2)⟩) fun t ht => by
        obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 ht
        refine ⟨k1, ?_⟩
        obtain ⟨y₁, p1, y₂, p2, -, -, p3, p4, p5⟩ := others H N k1 k2 k3
        by_cases h : N.π y₁ = Y₀
        · exact card_pos.2 ⟨y₂, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
            mem_erase.2 ⟨fun h' => p3 (h.trans h'.symm), p5⟩⟩, p2⟩⟩
        · exact card_pos.2 ⟨y₁, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, mem_erase.2 ⟨h, p4⟩⟩, p1⟩⟩
    omega
  · push Not at hl
    have h3 : ∀ Y ∈ Oo N Z B, ¬ ((∃ z ∈ Z, N.π z = Y) ∨ 3 ≤ sz N Y) := fun Y hY h => by
      obtain ⟨h1, h2⟩ := hl Y hY
      rcases h with ⟨z, hz, h⟩ | h
      · exact h1 z hz h
      · omega
    obtain ⟨h4, h5⟩ := small _ (Subset.refl _) h3
    have h6 : (Oo N Z B).card < 4 := by
      by_contra h
      have : (4 : ℚ) ≤ (Oo N Z B).card := by exact_mod_cast not_lt.1 h
      nlinarith
    have h6' : ((Oo N Z B).card : ℚ) ≤ 3 := by exact_mod_cast (by omega : (Oo N Z B).card ≤ 3)
    have h7 : (univ.filter fun x => N.π x ∈ Oo N Z B).card < 5 := by
      by_contra h
      have : (5 : ℚ) ≤ (univ.filter fun x => N.π x ∈ Oo N Z B).card := by exact_mod_cast not_lt.1 h
      nlinarith
    have h8 := meet H (AA_Z N hx) (F := univ.filter fun x => N.π x ∈ Oo N Z B) (S := S) (k := 2)
      (fun y hy => ⟨fun h => h3 _ (mem_filter.1 hy).2 (Or.inl ⟨y, h, rfl⟩), hxO y (mem_filter.1 hy).2⟩)
      fun t ht => by
        obtain ⟨-, k1, k2, k3⟩ := mem_filter.1 ht
        refine ⟨k1, ?_⟩
        obtain ⟨y₁, p1, y₂, p2, -, -, p3, p4, p5⟩ := others H N k1 k2 k3
        exact one_lt_card.2 ⟨y₁, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p4⟩, p1⟩, y₂,
          mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p5⟩, p2⟩, fun h => p3 (by rw [h])⟩
    omega

/-- the income of a pure bag -/
lemma inc_ge {B : Finset N.P} (hB : B ∈ big N) (hI : ∑ Y ∈ B, pay N Z m B Y < 12 * ((m : ℚ) - 1))
    {x : V} (hx : x ∈ AA N Z B) : 6 * (m - 1) ≤ cL N (N.π x) + 12 + 6 * ((AA N Z B).card - 1) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := mem_filter.1 hx
  have hxZ := AA_Z N hx
  have hdeg := H.deg_ge x hxZ
  have h5 : (univ.filter fun t => x ∈ τ t) ⊆
      (univ.filter fun t => ct N (N.π x) t = 1 ∧ (im N t).card = 2) ∪
      ((univ.filter fun t => x ∈ τ t ∧ In3 N B t ∧ ∀ y ∈ τ t, y ≠ x → y ∉ AA N Z B) ∪
        ((AA N Z B).erase x).biUnion fun y => univ.filter fun t => x ∈ τ t ∧ y ∈ τ t) := by
    intro t ht
    have ht := (mem_filter.1 ht).2
    have hxi : N.π x ∈ im N t := mem_image_of_mem _ ht
    have c1 : ct N (N.π x) t = 1 := by
      have := ct_le_sz' N (N.π x) t
      have := (ct_pos N).2 hxi
      omega
    have c2 := card_pos.2 ⟨_, hxi⟩
    have c3 : (im N t).card ≤ 3 := card_image_le.trans (H.card3 t).le
    have c4 : (im N t).card ≠ 1 := by
      intro h
      obtain ⟨Y, hY⟩ := card_eq_one.1 h
      have := sum_ct H.card3 N t
      rw [hY, mem_singleton] at hxi
      rw [hY, sum_singleton, ← hxi, c1] at this
      omega
    rcases (by omega : (im N t).card = 2 ∨ (im N t).card = 3) with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, c1, h⟩)
    refine mem_union_right _ ?_
    have h6 := in3 N H.card3 hB ht hx h
    by_cases h7 : ∀ y ∈ τ t, y ≠ x → y ∉ AA N Z B
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ht, h6, h7⟩)
    · push Not at h7
      obtain ⟨y, hy, hyx, hyA⟩ := h7
      exact mem_union_right _ (mem_biUnion.2 ⟨y, mem_erase.2 ⟨hyx, hyA⟩, mem_filter.2 ⟨mem_univ _, ht, hy⟩⟩)
  have h6 := (card_le_card h5).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have h7 := twelve H N hB hI hx
  have h8 : (((AA N Z B).erase x).biUnion fun y => univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
      ((AA N Z B).card - 1) * 6 := by
    rw [← card_erase_of_mem hx, ← smul_eq_mul]
    exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun y hy =>
      H.cod x y hxZ (AA_Z N (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm)
  have h9 : cL N (N.π x) = (univ.filter fun t => ct N (N.π x) t = 1 ∧ (im N t).card = 2).card := by
    rw [cL, card_filter]
  unfold dg at hdeg
  omega

/-- **Lemma 6.** -/
lemma six {B : Finset N.P} (hB : B ∈ big N)
    (hI : ∑ Y ∈ B, pay N Z m B Y < 6 * ((m : ℚ) - 1) * ((B.card : ℚ) - wt B.card)) :
    m - 4 ≤ (AA N Z B).card := by
  have hm := (m1 H).2
  have hB3 := (mem_filter.1 hB).2
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨
        wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hI2 : ∑ Y ∈ B, pay N Z m B Y < 12 * ((m : ℚ) - 1) := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hI <;> linarith
  by_contra hc
  set β := (AA N Z B).card with hβ
  have hcard : β + (Oo N Z B).card = B.card := by
    rw [hβ, AA_card, Oo, card_filter_add_card_filter_not]
  have hOp : ((Oo N Z B).card : ℚ) * (3 * (m - 1)) ≤ ∑ Y ∈ Oo N Z B, pay N Z m B Y := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun Y hY => pay_half H N hB (mem_filter.1 hY).1 (mem_filter.1 hY).2
  have hAp : (β : ℚ) * (6 * (m - 1) - 12 - 6 * (β - 1)) ≤ ∑ x ∈ AA N Z B, (cL N (N.π x) : ℚ) := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have h1 := inc_ge H N hB hI2 hx
    have h2 : 1 ≤ β := card_pos.2 ⟨x, hx⟩
    have h3 : ((6 * (m - 1) : ℕ) : ℚ) ≤ ((cL N (N.π x) + 12 + 6 * (β - 1) : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at h3
    rw [(m1 H).1, Nat.cast_sub h2] at h3
    push_cast at h3
    linarith
  rw [pay_split H N hB] at hI hI2
  have hOc : (0 : ℚ) ≤ (Oo N Z B).card := Nat.cast_nonneg _
  have o4 : (Oo N Z B).card < 4 := by
    by_contra h
    have h1 : (4 : ℚ) ≤ (Oo N Z B).card := by exact_mod_cast not_lt.1 h
    have : (0 : ℚ) ≤ ∑ x ∈ AA N Z B, (cL N (N.π x) : ℚ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  rcases (by omega : β = 0 ∨ β = 1 ∨ β = 2 ∨ 3 ≤ β) with h | h | h | h
  · -- three parts that are not pure
    have h0 : ∑ x ∈ AA N Z B, (cL N (N.π x) : ℚ) = 0 := by
      rw [card_eq_zero.1 (hβ.symm.trans h), sum_empty]
    have h1 : (Oo N Z B).card = 3 := by omega
    rw [h0, zero_add] at hI
    rw [h1] at hOp
    push_cast at hOp
    rcases hδ with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at hI; linarith
    · omega
  · rw [h] at hAp
    push_cast at hAp
    rcases hδ with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at hI
    · have h1 : (2 : ℚ) ≤ (Oo N Z B).card := by exact_mod_cast (by omega : 2 ≤ (Oo N Z B).card)
      nlinarith
    · have h1 : (3 : ℚ) ≤ (Oo N Z B).card := by exact_mod_cast (by omega : 3 ≤ (Oo N Z B).card)
      nlinarith
  · rw [h] at hAp
    push_cast at hAp
    rcases hδ with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at hI
    · nlinarith
    · have h1 : (2 : ℚ) ≤ (Oo N Z B).card := by exact_mod_cast (by omega : 2 ≤ (Oo N Z B).card)
      nlinarith
  · have h1 : (3 : ℚ) ≤ β := by exact_mod_cast h
    have h2 : (β : ℚ) + 5 ≤ m := by exact_mod_cast (by omega : β + 5 ≤ m)
    have h3 : 0 ≤ ((β : ℚ) - 3) * (m - 5 - β) := mul_nonneg (by linarith) (by linarith)
    have : (0 : ℚ) ≤ ∑ Y ∈ Oo N Z B, pay N Z m B Y := by nlinarith
    nlinarith

end

end Sparse
