import SmallM.Blocks

/-! Lemma 2 of `SMALL_M.md`: a block with few points in its one-bag parts gets enough. -/

namespace SmallM

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Sparse
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v N₀ : ℕ}

section
variable (H : SysM τ w Z m v N₀) (h7 : 5 ≤ m)
include H h7

/-- **(3)**: many hexagons leave a small set. -/
lemma cr_ge {A : Finset V} (hA : ∀ x ∈ A, x ∉ Z) : (4 * m - 5) * ww w A ≤ 4 * cr τ Z A + 6 * Xs m (ww w A) := by
  have hx := H.dens A hA
  have h1 : (4 * m - 5) * ww w A + ∑ x ∈ A, cz τ Z x ≤ 4 * ∑ x ∈ A, dg τ x := by
    rw [ww, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have h2 := H.cz2 x (hA x hx)
    rcases H.w12 x with h | h
    · rcases H.deg1 x (hA x hx) h with h' | h'
      · rw [h, h']; omega
      · rw [h, h', H.bad2 x (hA x hx) h h']; omega
    · rw [h, H.deg2 x (hA x hx) h]; omega
  have e1 : ∑ x ∈ A, dg τ x = ∑ t, (A.filter fun x => x ∈ τ t).card := sum_dg' A
  have e2 : ∑ x ∈ A, cz τ Z x = ∑ t, (A.filter fun x => x ∈ τ t).card * zt τ Z t := by
    have : ∀ x, cz τ Z x = ∑ t, if x ∈ τ t then zt τ Z t else 0 := fun x => by
      rw [cz, card_filter]; refine sum_congr rfl fun t _ => ?_
      unfold zt; by_cases h1 : x ∈ τ t <;> simp [h1]
    simp only [this]; rw [swap]; simp only [sum_const, smul_eq_mul]
  have h2 : 4 * ∑ x ∈ A, dg τ x ≤ ∑ x ∈ A, cz τ Z x + 4 * cr τ Z A + 6 * xx τ A := by
    rw [e1, e2, cr, card_filter, xx, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    obtain ⟨s, d, F⟩ := facts H A hA
    have h3 := F.three t
    rw [← sg_pg H] at h3
    set a := (A.filter fun x => x ∈ τ t).card with ha
    have hz1 : zt τ Z t ≤ 1 := by unfold zt; split_ifs <;> omega
    by_cases h : (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ∉ Z
    · rw [ite_eq_left h]
      have hz : zt τ Z t ≤ 1 := by unfold zt; split_ifs <;> omega
      obtain ⟨-, y, hy, hyA, hyZ⟩ := h
      have h4 : a + zt τ Z t ≤ 2 := by
        have : a < 3 := by
          rw [← H.card3 t]
          exact card_lt_card ((ssubset_iff_of_subset fun x hx => (mem_filter.1 hx).2).2 ⟨y, hy, fun h => hyA (mem_filter.1 h).1⟩)
        unfold zt
        split_ifs with hzz
        · obtain ⟨z, hz, hzZ⟩ := hzz
          have h5 : (A.filter fun x => x ∈ τ t) ⊆ ((τ t).erase y).erase z := fun x hx => by
            obtain ⟨h1, h2⟩ := mem_filter.1 hx
            exact mem_erase.2 ⟨fun h => hA x h1 (by rw [h]; exact hzZ), mem_erase.2 ⟨fun h => hyA (by rw [← h]; exact h1), h2⟩⟩
          have h6 := card_le_card h5
          rw [card_erase_of_mem (mem_erase.2 ⟨fun h => hyZ (by rw [← h]; exact hzZ), hz⟩), card_erase_of_mem hy, H.card3] at h6
          omega
        · omega
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with h | h | h <;> rw [h] at h4 ⊢ <;> omega
    · rw [ite_eq_right h]
      by_cases h0 : a = 0
      · rw [h0]; omega
      have h4 : 3 ≤ a + zt τ Z t := by
        obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
        have h5 : ∀ y ∈ τ t, y ∉ A → y ∈ Z := fun y hy hyA => by
          by_contra hyZ; exact h ⟨⟨x, (mem_filter.1 hx).2, (mem_filter.1 hx).1⟩, y, hy, hyA, hyZ⟩
        have h6 : τ t ⊆ (A.filter fun x => x ∈ τ t) ∪ (τ t).filter fun x => x ∈ Z := fun y hy => by
          by_cases hyA : y ∈ A
          · exact mem_union_left _ (mem_filter.2 ⟨hyA, hy⟩)
          · exact mem_union_right _ (mem_filter.2 ⟨hy, h5 y hy hyA⟩)
        have h7 := (card_le_card h6).trans (card_union_le _ _)
        rw [H.card3] at h7
        refine h7.trans (Nat.add_le_add_left ?_ _)
        unfold zt
        split_ifs with hz
        · exact card_le_one.2 fun y hy z hz => H.Z1 t y (mem_filter.1 hy).1 z (mem_filter.1 hz).1 (mem_filter.1 hy).2 (mem_filter.1 hz).2
        · rw [filter_eq_empty_iff.2 fun y hy hh => hz ⟨y, hy, hh⟩]; rfl
      rcases (by omega : a = 1 ∨ a = 2 ∨ a = 3) with h | h | h <;> rw [h] at h3 h4 ⊢ <;> omega
  omega

lemma cr_fge {A : Finset V} (hA : ∀ x ∈ A, x ∉ Z) {y : ℕ} (h : fge m (ww w A) y) : y ≤ 4 * cr τ Z A := by
  have := cr_ge H h7 hA; unfold fge at h; omega

end

section
variable (H : SysM τ w Z m v N₀) (N : Normal τ)
include H

/-- the parts of a triple of the block -/
lemma parts_t {B : Finset N.P} {t : T} (h : In3 N B t) :
    sg τ w (AA N Z B) t + pg τ w (AA N Z B) t + ((JJ N Z B).filter fun Y => Y ∈ im N t).card = 3 := by
  suffices hh : sg τ w (AA N Z B) t + pg τ w (AA N Z B) t + ((JJ N Z B).filter fun Y => Y ∈ im N t).card = (im N t).card from hh.trans h.1
  rw [← sg_pg H, ← card_image_of_injOn (s := (AA N Z B).filter fun x => x ∈ τ t) (f := N.π)
    fun x hx y hy hxy => AA_inj N (mem_filter.1 hx).1 (mem_filter.1 hy).1 hxy, ← card_union_of_disjoint]
  · congr 1; ext Y
    simp only [mem_union, mem_image, mem_filter]
    constructor
    · rintro (⟨x, ⟨-, hx⟩, rfl⟩ | h)
      · exact mem_image_of_mem _ hx
      · exact h.2
    · intro hY
      by_cases hp : Pur N Z Y
      · obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hY
        exact Or.inl ⟨x, ⟨(mem_AA N).2 ⟨h.2 hY, hp⟩, hx⟩, rfl⟩
      · exact Or.inr ⟨mem_filter.2 ⟨h.2 hY, hp⟩, hY⟩
  · rw [disjoint_left]
    intro Y hY hY'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hY
    exact (mem_filter.1 (mem_filter.1 hY').1).2 ((mem_AA N).1 (mem_filter.1 hx).1).2

/-- the value of a triple of the block -/
noncomputable def vv (τ : T → Finset V) (w : V → ℕ) (Z : Finset V) (m : ℕ) (N : Normal τ) (B : Finset N.P) (t : T) : ℕ :=
  if In3 N B t then 2 * (m - 1) * sg τ w (AA N Z B) t + m * pg τ w (AA N Z B) t +
    (if 1 ≤ sg τ w (AA N Z B) t then 2 else 0) else 0

/-- What the one-bag parts pay, in terms of the values. -/
lemma CC_val (h7 : 5 ≤ m) (B : Finset N.P) :
    2 * (m : ℚ) * ((m - 1) * (AA N Z B).card) ≤ 2 * m * CC N Z m B + (∑ t, vv τ w Z m N B t : ℕ) := by
  have hm1 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hm : (5 : ℚ) ≤ m := by exact_mod_cast h7
  set A := AA N Z B with hA
  set κ : V → ℕ := fun x => if w x = 2 then m else if dg τ x = m then 2 * (m - 1) else 2 * m with hκ
  have h1 : 2 * (m : ℚ) * ((m - 1) * A.card) = 2 * m * CC N Z m B + ∑ x ∈ A, (κ x : ℚ) * tq N B x := by
    rw [CC, ← hA, mul_sum, ← sum_add_distrib, mul_comm ((m : ℚ) - 1), ← nsmul_eq_mul, ← sum_const, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    have hz := AA_Z N hx
    have g0 : (dg τ x : ℚ) ≠ 0 := by have := (dg_pos H h7 hz).1; exact_mod_cast (by omega : dg τ x ≠ 0)
    suffices h : (κ x : ℚ) * dg τ x = 2 * m * (m - 1) by
      have : (κ x : ℚ) = 2 * m * (m - 1) / dg τ x := by rw [← h]; field_simp
      rw [this]; field_simp; ring
    simp only [hκ]
    rcases H.w12 x with h | h
    · rw [ite_eq_right (by omega)]
      rcases H.deg1 x hz h with h' | h'
      · rw [ite_eq_left h', h']; push_cast; rw [hm1]; ring
      · rw [ite_eq_right (by omega), h']; push_cast; rw [hm1]
    · rw [ite_eq_left h, H.deg2 x hz h]; push_cast; rw [hm1]; ring
  have h2 : ∑ x ∈ A, κ x * tq N B x ≤ ∑ t, vv τ w Z m N B t := by
    have e : ∑ x ∈ A, κ x * tq N B x = ∑ t, if In3 N B t then ∑ x ∈ A.filter (fun x => x ∈ τ t), κ x else 0 := by
      have : ∀ x, κ x * tq N B x = ∑ t, if x ∈ τ t then (if In3 N B t then κ x else 0) else 0 := fun x => by
        rw [tq, card_filter, mul_sum]
        refine sum_congr rfl fun t _ => ?_
        by_cases h1 : x ∈ τ t <;> by_cases h2 : In3 N B t <;> simp [h1, h2]
      simp only [this]; rw [swap]
      refine sum_congr rfl fun t _ => ?_
      split_ifs <;> simp
    rw [e]
    refine sum_le_sum fun t _ => ?_
    rw [vv]
    by_cases h3 : In3 N B t
    swap
    · rw [ite_eq_right h3, ite_eq_right h3]
    rw [ite_eq_left h3, ite_eq_left h3]
    set F := A.filter fun x => x ∈ τ t with hF
    have hFm : ∀ {x}, x ∈ F → x ∉ Z ∧ x ∈ τ t := fun h => ⟨AA_Z N (mem_filter.1 h).1, (mem_filter.1 h).2⟩
    have k1 : ∑ x ∈ F, κ x ≤ ∑ x ∈ F, (2 * (m - 1) * (if w x = 1 then 1 else 0) + m * (if w x = 2 then 1 else 0) +
        2 * (if w x = 1 ∧ dg τ x = m - 1 then 1 else 0)) := by
      refine sum_le_sum fun x hx => ?_
      simp only [hκ]
      rcases H.w12 x with h | h
      · rcases H.deg1 x (hFm hx).1 h with h' | h'
        · simp [h, h']
        · simp [h, h', show m - 1 ≠ m by omega]; omega
      · simp [h]
    refine k1.trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter, ← card_filter,
      hF, filter_filter, filter_filter, filter_filter]
    refine Nat.add_le_add_left ?_ _
    have k2 : (A.filter fun x => x ∈ τ t ∧ w x = 1 ∧ dg τ x = m - 1).card ≤ 1 := card_le_one.2 fun x hx y hy => by
      obtain ⟨a1, a2, a3, a4⟩ := mem_filter.1 hx
      obtain ⟨b1, b2, b3, b4⟩ := mem_filter.1 hy
      exact H.bad1 t x a2 y b2 (AA_Z N a1) (AA_Z N b1) a3 b3 a4 b4
    have k3 : (A.filter fun x => x ∈ τ t ∧ w x = 1 ∧ dg τ x = m - 1).card ≤ sg τ w A t :=
      card_le_card fun x hx => by
        obtain ⟨a1, a2, a3, -⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨a1, a2, a3⟩
    have k4 : 2 * (A.filter fun x => x ∈ τ t ∧ w x = 1 ∧ dg τ x = m - 1).card ≤ if 1 ≤ sg τ w A t then 2 else 0 := by
      split_ifs with h4 <;> omega
    convert k4
  have h3 : (∑ x ∈ A, (κ x : ℚ) * tq N B x) ≤ (∑ t, vv τ w Z m N B t : ℕ) := by exact_mod_cast h2
  linarith

omit N in
/-- Two bags are on at most one common triple. -/
lemma pairs_le {Q R : Finset V} (hQ : ∀ x ∈ Q, x ∉ Z) (hR : ∀ x ∈ R, x ∉ Z) (hQR : Disjoint Q R) :
    ∑ t, (Q.filter fun x => x ∈ τ t).card * (R.filter fun x => x ∈ τ t).card ≤ Q.card * R.card := by
  have e : ∀ t, (Q.filter fun x => x ∈ τ t).card * (R.filter fun x => x ∈ τ t).card =
      ∑ x ∈ Q, ∑ y ∈ R, if x ∈ τ t ∧ y ∈ τ t then 1 else 0 := fun t => by
    rw [card_filter, card_filter, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : x ∈ τ t <;> by_cases h2 : y ∈ τ t <;> simp [h1, h2]
  simp only [e]
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ R.card fun x hx => ?_).trans (by rw [smul_eq_mul])
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ 1 fun y hy => ?_).trans (by rw [smul_eq_mul, mul_one])
  rw [← card_filter]
  exact H.cod x y (hQ x hx) (hR y hy) fun h => disjoint_left.1 hQR hx (h ▸ hy)

/-- **The values of the triples with at least two bags in one-bag parts.** -/
lemma val_two (h7 : 5 ≤ m) {B : Finset N.P} {s d : ℕ} (F : Facts τ w Z m (AA N Z B) s d) :
    ∃ p y e1 e2 xs : T → ℕ,
      (∀ t, (∀ Y ∈ JJ N Z B, ∀ Y' ∈ JJ N Z B, ∀ Y'' ∈ JJ N Z B, Y = Y' ∨ Y = Y'' ∨ Y' = Y'') →
        vv τ w Z m N B t ≤ 2 * m * p t + m * y t + (m - 2) * xs t + 2 * m * e1 t + m * e2 t) ∧
      (∀ t, JJ N Z B = ∅ → vv τ w Z m N B t ≤ 2 * m * p t + (m - 2) * xs t) ∧
      ∑ t, p t ≤ min (Xs m (s + 2 * d)) (Xs m s + min (lc m * s) (s * d) + min (pc m * d / 2) (d * (d - 1) / 2)) ∧
      ∑ t, y t ≤ min (Xs m (s + 2 * d)) (Xs m s + min (lc m * s) (s * d)) ∧ ∑ t, xs t ≤ Xs m s ∧
      (∀ t, p t ≤ sg τ w (AA N Z B) t + pg τ w (AA N Z B) t - 1) ∧
      (∀ t, e1 t ≤ 1 ∧ e2 t ≤ 1 ∧ (1 ≤ e1 t + e2 t → In3 N B t ∧ ((JJ N Z B).filter fun Y => Y ∈ im N t).card = 2 ∧ p t = 0 ∧
        e1 t = sg τ w (AA N Z B) t ∧ e2 t = pg τ w (AA N Z B) t ∧ e1 t + e2 t = 1)) := by
  set A := AA N Z B with hA
  set σ := sg τ w A with hσ
  set π := pg τ w A with hπ
  have f3 : ∑ t, σ t * π t ≤ lc m * s := (Nat.le_add_left _ _).trans F.f3
  have f4 : ∑ t, π t * (π t - 1) ≤ pc m * d := (Nat.le_add_left _ _).trans F.f4'
  have f5 : ∑ t, σ t * π t ≤ s * d := F.f5
  have f6 : ∑ t, π t * (π t - 1) ≤ d * (d - 1) := F.f6
  have f7 : ∑ t, (σ t - 1) ≤ Xs m s := F.f7
  have f8 : ∑ t, (σ t + π t - 1) ≤ Xs m (s + 2 * d) := F.f8
  have three : ∀ t, σ t + π t ≤ 3 := fun t => (Nat.le_add_right _ _).trans (F.three t)
  refine ⟨fun t => if In3 N B t then σ t + π t - 1 else 0, fun t => if In3 N B t ∧ 1 ≤ σ t ∧ 2 ≤ σ t + π t then 1 else 0,
    fun t => if In3 N B t ∧ σ t = 1 ∧ π t = 0 then 1 else 0, fun t => if In3 N B t ∧ σ t = 0 ∧ π t = 1 then 1 else 0,
    fun t => σ t - 1, fun t ht => ?_, fun t ht => ?_, le_min ?_ ?_, le_min ?_ ?_, f7, fun t => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · simp only [vv]
    by_cases h : In3 N B t
    swap
    · simp [h]
    have h1 := parts_t H N h
    have h2 : ((JJ N Z B).filter fun Y => Y ∈ im N t).card ≤ 2 := by
      by_contra hc
      obtain ⟨Y, Y', Y'', a1, a2, a3, a4, a5, a6⟩ := two_lt_card_iff.1 (not_le.1 hc)
      rcases ht Y (mem_filter.1 a1).1 Y' (mem_filter.1 a2).1 Y'' (mem_filter.1 a3).1 with h | h | h
      exacts [a4 h, a5 h, a6 h]
    change σ t + π t + _ = 3 at h1
    change (if In3 N B t then 2 * (m - 1) * σ t + m * π t + (if 1 ≤ σ t then 2 else 0) else 0) ≤ _
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rcases (by omega : (σ t = 0 ∧ π t = 1) ∨ (σ t = 1 ∧ π t = 0) ∨ (σ t = 0 ∧ π t = 2) ∨ (σ t = 1 ∧ π t = 1) ∨
      (σ t = 2 ∧ π t = 0) ∨ (σ t = 0 ∧ π t = 3) ∨ (σ t = 1 ∧ π t = 2) ∨ (σ t = 2 ∧ π t = 1) ∨ (σ t = 3 ∧ π t = 0)) with
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, h] <;> omega
  · simp only [vv]
    by_cases h : In3 N B t
    swap
    · simp [h]
    have h1 := parts_t H N h
    rw [ht, filter_empty, card_empty] at h1
    change σ t + π t + _ = 3 at h1
    change (if In3 N B t then 2 * (m - 1) * σ t + m * π t + (if 1 ≤ σ t then 2 else 0) else 0) ≤ _
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rcases (by omega : (σ t = 0 ∧ π t = 3) ∨ (σ t = 1 ∧ π t = 2) ∨ (σ t = 2 ∧ π t = 1) ∨ (σ t = 3 ∧ π t = 0)) with
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b, h] <;> omega
  · exact (sum_le_sum fun t _ => by split_ifs <;> omega).trans f8
  · have h1 : ∑ t, (if In3 N B t then σ t + π t - 1 else 0) ≤ ∑ t, (σ t - 1) + ∑ t, σ t * π t + ∑ t, (π t * (π t - 1) / 2) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      have := three t
      split_ifs
      · rcases (by omega : σ t = 0 ∨ σ t = 1 ∨ σ t = 2 ∨ σ t = 3) with a | a | a | a <;>
        rcases (by omega : π t = 0 ∨ π t = 1 ∨ π t = 2 ∨ π t = 3) with b | b | b | b <;> simp [a, b]
      · exact Nat.zero_le _
    have h2 : 2 * ∑ t, (π t * (π t - 1) / 2) ≤ ∑ t, π t * (π t - 1) := by
      rw [mul_sum]; exact sum_le_sum fun t _ => by omega
    have h3 : ∑ t, σ t * π t ≤ min (lc m * s) (s * d) := le_min f3 f5
    have h4 : ∑ t, (π t * (π t - 1) / 2) ≤ min (pc m * d / 2) (d * (d - 1) / 2) := le_min (by omega) (by omega)
    refine h1.trans ?_; omega
  · exact (sum_le_sum fun t _ => by split_ifs <;> omega).trans f8
  · have h1 : ∑ t, (if In3 N B t ∧ 1 ≤ σ t ∧ 2 ≤ σ t + π t then 1 else 0) ≤ ∑ t, (σ t - 1) + ∑ t, σ t * π t := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      split_ifs with h
      · by_cases h2 : 2 ≤ σ t
        · omega
        · have : 1 ≤ σ t * π t := Nat.mul_pos (by omega) (by omega)
          omega
      · exact Nat.zero_le _
    have h3 : ∑ t, σ t * π t ≤ min (lc m * s) (s * d) := le_min f3 f5
    refine h1.trans ?_; omega
  · change (if _ then _ else _) ≤ σ t + π t - 1
    split_ifs <;> omega
  · beta_reduce; split_ifs <;> omega
  · beta_reduce; split_ifs <;> omega
  · intro h
    by_cases h1 : In3 N B t ∧ σ t = 1 ∧ π t = 0
    · obtain ⟨a, b, c⟩ := h1
      have h2 := parts_t H N a
      change σ t + π t + _ = 3 at h2
      refine ⟨a, by omega, ?_⟩
      change _ ∧ _ = σ t ∧ _ = π t ∧ _
      simp [a, b, c]
    by_cases h2 : In3 N B t ∧ σ t = 0 ∧ π t = 1
    · obtain ⟨a, b, c⟩ := h2
      have h2 := parts_t H N a
      change σ t + π t + _ = 3 at h2
      refine ⟨a, by omega, ?_⟩
      change _ ∧ _ = σ t ∧ _ = π t ∧ _
      simp [a, b, c]
    simp only [h1, h2, ite_false] at h
    omega

set_option maxHeartbeats 1000000 in
/-- **Lemma 2.** -/
lemma small (h7 : 5 ≤ m) (h20 : m ≤ 20) {B : Finset N.P} (hB : B ∈ big N) (hN : ww w (AA N Z B) ≤ Nm m) :
    need B.card * ((m : ℚ) - 1) ≤ ∑ Y ∈ B, pay N Z m B Y := by
  obtain ⟨hm1, hm⟩ := m1 H h7 h20
  have hAZ : ∀ x ∈ AA N Z B, x ∉ Z := fun x hx => AA_Z N hx
  by_cases hf : fge m (ww w (AA N Z B)) (32 * (m - 1))
  · have := cr_fge H h7 hAZ hf
    exact large N H h7 h20 hB (by omega)
  by_cases h3 : 3 ≤ (JJ N Z B).card ∨ (JJ N Z B).card = 2 ∧ B.card % 2 = 1
  · exact many_parts N H h7 h20 hB h3
  obtain ⟨h3, h3'⟩ := not_or.1 h3
  obtain ⟨s, d, F⟩ := facts H (AA N Z B) hAZ
  rw [F.ww] at hf hN
  have hN36 : Nm m ≤ 40 := by unfold Nm bn; split_ifs <;> omega
  have hP := P2 m (mem_range.2 (by omega)) s (mem_range.2 (by omega)) d (mem_range.2 (by omega)) h7 hN hf
  obtain ⟨P1, P2, P3⟩ := hP
  have hcard := card_AJ N (Z := Z) B
  have hB3 : 3 ≤ B.card := (mem_filter.1 hB).2
  rw [F.card] at hcard
  obtain ⟨p, y, e1, e2, xs, v1, v0, sp, sy, sx, hp, he⟩ := val_two H N h7 F
  have hval := CC_val H N h7 B
  rw [F.card] at hval
  have hC0 := CC_nonneg N H h7 (B := B)
  have hM : ((2 * m * ((s + d) * (m - 1)) : ℕ) : ℚ) = 2 * m * ((m - 1) * (s + d : ℕ)) := by
    push_cast; rw [hm1]; ring
  rw [← hM] at hval
  -- triples with no or one other part
  have main : (JJ N Z B).card ≤ 1 → ∑ t, vv τ w Z m N B t ≤ V1 m s d := fun hj => by
    have h1 : ∀ t, vv τ w Z m N B t ≤ 2 * m * p t + m * y t + (m - 2) * xs t := fun t => by
      have h2 := v1 t fun Y hY Y' hY' _ _ => Or.inl (card_le_one.1 hj Y hY Y' hY')
      have h3 : e1 t + e2 t = 0 := by
        by_contra hc
        have h4 := ((he t).2.2 (by omega)).2.1
        have := card_filter_le (JJ N Z B) fun Y => Y ∈ im N t
        omega
      rw [show e1 t = 0 by omega, show e2 t = 0 by omega] at h2; omega
    refine (sum_le_sum fun t _ => h1 t).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, V1]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ sp) (Nat.mul_le_mul_left _ sy)) (Nat.mul_le_mul_left _ sx)
  -- from the numbers to the payment
  have fin : ∀ k W : ℕ, ∑ t, vv τ w Z m N B t ≤ W → W + 2 * m * k ≤ 2 * m * ((s + d) * (m - 1)) → (k : ℚ) ≤ CC N Z m B := by
    intro k W h1 h2
    have h3 : ((∑ t, vv τ w Z m N B t : ℕ) : ℚ) + 2 * m * k ≤ (2 * m * ((s + d) * (m - 1)) : ℕ) := by
      exact_mod_cast (Nat.add_le_add_right h1 _).trans h2
    have h4 : 2 * (m : ℚ) * k ≤ 2 * m * CC N Z m B := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  rw [pay_split]
  rcases (by omega : (JJ N Z B).card = 0 ∨ (JJ N Z B).card = 1 ∨ (JJ N Z B).card = 2) with h | h | h
  · have hJ := card_eq_zero.1 h
    rw [hJ, sum_empty, add_zero]
    rcases Nat.mod_two_eq_zero_or_one (s + d) with h0 | h0
    · rw [need, ite_eq_right (by omega)]
      have h1 : ∑ t, vv τ w Z m N B t ≤ 2 * m * min (Xs m (s + 2 * d)) (Xs m s + min (lc m * s) (s * d) + min (pc m * d / 2) (d * (d - 1) / 2)) + (m - 2) * Xs m s := by
        refine (sum_le_sum fun t _ => v0 t hJ).trans ?_
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ sp) (Nat.mul_le_mul_left _ sx)
      have h2 := fin (2 * (m - 1)) _ h1 (by
        have := P3 (by omega) h0
        have e : 2 * m * (2 * (m - 1)) = 4 * m * (m - 1) := by ring
        rw [e]; exact this)
      push_cast at h2; rw [hm1] at h2; linarith
    · rw [need, ite_eq_left (by omega)]
      have h2 := fin m _ (main (by omega)) (P1 (by omega) h0)
      linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYm : Y ∈ JJ N Z B := by rw [hY]; exact mem_singleton_self Y
    have hpay := (pay_ge N H h7 h20 hB hYm).1
    rw [hY, sum_singleton]
    rcases Nat.mod_two_eq_zero_or_one (s + d) with h0 | h0
    · rw [need, ite_eq_left (by omega)]
      have h2 := fin 6 _ (main (by omega)) (by have := (P2 (by omega) h0).1; omega)
      push_cast at h2; linarith
    · rw [need, ite_eq_right (by omega)]
      have h2 := fin m _ (main (by omega)) (P1 (by omega) h0)
      linarith
  · have hodd : B.card % 2 = 0 := by have := fun h' => h3' ⟨h, h'⟩; omega
    rw [need, ite_eq_right (by omega)]
    obtain ⟨Y, Y', hne, hY⟩ := card_eq_two.1 h
    have hYm : Y ∈ JJ N Z B := by rw [hY]; simp
    have hYm' : Y' ∈ JJ N Z B := by rw [hY]; simp
    rw [hY, sum_pair hne]
    obtain ⟨Pa, Pb⟩ := P2 (by omega) (by omega)
    have hv1 : ∀ t, vv τ w Z m N B t ≤ 2 * m * p t + m * y t + (m - 2) * xs t + 2 * m * e1 t + m * e2 t := fun t => by
      refine v1 t fun a ha b hb c hc => ?_
      rw [hY, mem_insert, mem_singleton] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp
    -- a bag of a part outside `AA` on such a triple
    have hit : ∀ t, 1 ≤ e1 t + e2 t → ∀ Y ∈ JJ N Z B, ¬ Spc N Z Y → 1 ≤ ((Fw N Z Y).filter fun x => x ∈ τ t).card := by
      intro t ht Y hYJ hs
      have h1 := ((he t).2.2 ht).2.1
      have h2 : (JJ N Z B).filter (fun Y => Y ∈ im N t) = JJ N Z B :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      rw [← h2] at hYJ
      obtain ⟨x, hx, hx'⟩ := (mem_im N).1 (mem_filter.1 hYJ).2
      exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hx', fun hz => hs ⟨x, hz, hx'⟩⟩, hx⟩⟩
    have hFZ : ∀ Y : N.P, ∀ x ∈ Fw N Z Y, x ∉ Z := fun Y x hx => (mem_filter.1 hx).2.2
    have hF2 : ∀ Y : N.P, ¬ Spc N Z Y ∧ sz N Y = 2 → (Fw N Z Y).card = 2 := fun Y h => by
      rw [← h.2, sz_split N (Z := Z), Fz_empty N h.1, card_empty, add_zero]
    have hq : ∀ Y, ¬ Spc N Z Y ∧ sz N Y = 2 → ((m : ℚ) - 2 ≤ pay N Z m B Y) := fun Y h => by
      rw [pay_two N H h7 h20 h.1 h.2]
      have : (cQ N Y : ℚ) ≤ 1 := by exact_mod_cast (cQ_le N H h7 h20 h.1 h.2.le).1
      linarith
    -- one of the parts has two bags
    have one : ∀ Y ∈ JJ N Z B, ¬ Spc N Z Y ∧ sz N Y = 2 → (1 : ℚ) ≤ CC N Z m B := by
      intro Y hYJ h2
      refine (by exact_mod_cast le_rfl : (1 : ℚ) ≤ ((1 : ℕ) : ℚ)).trans (fin 1 (min (V2 m s d) (V3 m s d)) ?_ (by omega))
      set S := (AA N Z B).filter fun x => w x = 1 with hS
      set P := (AA N Z B).filter fun x => w x = 2 with hP
      have hdisj : Disjoint (AA N Z B) (Fw N Z Y) := disjoint_left.2 fun x hx hx' => by
        have h3 := ((pur_iff N).1 ((mem_AA N).1 hx).2).2
        rw [(mem_filter.1 hx').2.1] at h3; omega
      have hw1 : S.card = s ∧ P.card = d := by
        have a1 : S.card + P.card = s + d := by
          rw [← F.card, ← card_filter_add_card_filter_not (s := AA N Z B) fun x => w x = 1]
          congr 2; exact filter_congr fun x _ => by rcases H.w12 x with h | h <;> simp [h]
        have a2 : S.card + 2 * P.card = s + 2 * d := by
          rw [← F.ww, ww, ← sum_filter_add_sum_filter_not (AA N Z B) fun x => w x = 1, card_eq_sum_ones]
          congr 1
          · exact sum_congr rfl fun x hx => (mem_filter.1 hx).2.symm
          · have : (AA N Z B).filter (fun x => ¬ w x = 1) = P :=
              filter_congr fun x _ => by rcases H.w12 x with h | h <;> simp [h]
            rw [this, mul_comm, ← smul_eq_mul, ← sum_const]
            exact sum_congr rfl fun x hx => (mem_filter.1 hx).2.symm
        omega
      have b1 : ∑ t, e1 t ≤ 2 * s := by
        have := pairs_le H (Q := S) (R := Fw N Z Y) (fun x hx => hAZ x (mem_filter.1 hx).1) (hFZ Y)
          (disjoint_of_subset_left (filter_subset _ _) hdisj)
        rw [hw1.1, hF2 Y h2] at this
        refine (sum_le_sum fun t _ => ?_).trans (this.trans (by omega))
        by_cases h0 : e1 t = 0
        · rw [h0]; exact Nat.zero_le _
        have h4 := hit t (by omega) Y hYJ h2.1
        have h5 := ((he t).2.2 (by omega)).2.2.2.1
        have h6 : (S.filter fun x => x ∈ τ t).card = e1 t := by
          rw [h5, sg, hS, filter_filter]; congr 1; exact filter_congr fun x _ => and_comm
        rw [h6]; exact Nat.le_mul_of_pos_right _ h4
      have b2 : ∑ t, e2 t ≤ 2 * d := by
        have := pairs_le H (Q := P) (R := Fw N Z Y) (fun x hx => hAZ x (mem_filter.1 hx).1) (hFZ Y)
          (disjoint_of_subset_left (filter_subset _ _) hdisj)
        rw [hw1.2, hF2 Y h2] at this
        refine (sum_le_sum fun t _ => ?_).trans (this.trans (by omega))
        by_cases h0 : e2 t = 0
        · rw [h0]; exact Nat.zero_le _
        have h4 := hit t (by omega) Y hYJ h2.1
        have h5 := ((he t).2.2 (by omega)).2.2.2.2.1
        have h6 : (P.filter fun x => x ∈ τ t).card = e2 t := by
          rw [h5, pg, hP, filter_filter]; congr 1; exact filter_congr fun x _ => and_comm
        rw [h6]; exact Nat.le_mul_of_pos_right _ h4
      have h2' := h2
      have bU : ∑ t, (((AA N Z B ∪ Fw N Z Y).filter fun x => x ∈ τ t).card - 1) ≤ Xs m (s + 2 * d + 4) := by
        have h3 := H.dens (AA N Z B ∪ Fw N Z Y) fun x hx => (mem_union.1 hx).elim (hAZ x) (hFZ Y x)
        have h4 : ww w (AA N Z B ∪ Fw N Z Y) ≤ s + 2 * d + 4 := by
          rw [ww, sum_union hdisj]
          refine Nat.add_le_add F.ww.le ?_
          refine (sum_le_card_nsmul _ _ 2 fun x _ => by rcases H.w12 x with h | h <;> omega).trans ?_
          rw [hF2 Y h2]; norm_num
        exact h3.trans (Xs_mono h4)
      have b3 : ∑ t, (p t + e1 t + e2 t) ≤ Xs m (s + 2 * d + 4) := by
        refine le_trans (sum_le_sum fun t _ => ?_) bU
        rw [filter_union, card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right (filter_subset _ _) hdisj)),
          sg_pg H]
        by_cases h0 : e1 t + e2 t = 0
        · have := hp t; omega
        · have h4 := hit t (by omega) Y hYJ h2.1
          obtain ⟨-, -, h5, h6, h7, h8⟩ := (he t).2.2 (by omega)
          omega
      have b4 : ∑ t, (p t + e1 t) ≤ Xs m (s + 2 * d + 4) :=
        (sum_le_sum fun t _ => Nat.le_add_right _ _).trans b3
      rw [sum_add_distrib, sum_add_distrib] at b3
      rw [sum_add_distrib] at b4
      refine le_min ((sum_le_sum fun t _ => hv1 t).trans ?_) ?_
      swap
      · -- the other bound
        let σ := sg τ w (AA N Z B)
        let ρ := pg τ w (AA N Z B)
        have c1 : ∑ t, (if In3 N B t then (if σ t + ρ t = 1 then 1 else σ t + ρ t - 1) else 0) ≤ Xs m (s + 2 * d + 4) := by
          refine le_trans (sum_le_sum fun t _ => ?_) bU
          rw [filter_union, card_union_of_disjoint (disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right (filter_subset _ _) hdisj)),
            sg_pg H]
          change _ ≤ σ t + ρ t + _ - 1
          split_ifs with h0 h1
          · have h3 := parts_t H N h0
            change σ t + ρ t + _ = 3 at h3
            have h2 : (JJ N Z B).filter (fun Y => Y ∈ im N t) = JJ N Z B :=
              eq_of_subset_of_card_le (filter_subset _ _) (by omega)
            have hYJ' := hYJ
            rw [← h2] at hYJ'
            obtain ⟨x, hx, hx'⟩ := (mem_im N).1 (mem_filter.1 hYJ').2
            have : 0 < ((Fw N Z Y).filter fun x => x ∈ τ t).card :=
              card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hx', fun hz => h2'.1 ⟨x, hz, hx'⟩⟩, hx⟩⟩
            omega
          · omega
          · exact Nat.zero_le _
        have c2 : ∑ t, σ t ≤ m * s := F.f1
        have c3 : ∑ t, (σ t + ρ t - 1) ≤ Xs m (s + 2 * d) := F.f8
        have c4 : ∀ t, vv τ w Z m N B t ≤ m * (σ t + (σ t + ρ t - 1) + if In3 N B t then (if σ t + ρ t = 1 then 1 else σ t + ρ t - 1) else 0) := fun t => by
          simp only [vv]
          by_cases h0 : In3 N B t
          swap
          · simp [h0]
          have h3 : σ t + ρ t ≤ 3 := (Nat.le_add_right _ _).trans (F.three t)
          rw [ite_eq_left h0, ite_eq_left h0]
          change 2 * (m - 1) * σ t + m * ρ t + (if 1 ≤ σ t then 2 else 0) ≤ _
          obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
          rcases (by omega : (σ t = 0 ∧ ρ t = 0) ∨ (σ t = 0 ∧ ρ t = 1) ∨ (σ t = 1 ∧ ρ t = 0) ∨ (σ t = 0 ∧ ρ t = 2) ∨ (σ t = 1 ∧ ρ t = 1) ∨
            (σ t = 2 ∧ ρ t = 0) ∨ (σ t = 0 ∧ ρ t = 3) ∨ (σ t = 1 ∧ ρ t = 2) ∨ (σ t = 2 ∧ ρ t = 1) ∨ (σ t = 3 ∧ ρ t = 0)) with
            ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> simp [a, b] <;> omega
        refine (sum_le_sum fun t _ => c4 t).trans ?_
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, V3]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add c2 c3) c1)
      have e : ∑ t, (2 * m * p t + m * y t + (m - 2) * xs t + 2 * m * e1 t + m * e2 t) =
          m * (∑ t, p t + ∑ t, e1 t + ∑ t, e2 t) + m * (∑ t, p t + ∑ t, e1 t) + m * ∑ t, y t + (m - 2) * ∑ t, xs t := by
        simp only [sum_add_distrib, ← mul_sum]; ring
      rw [e, V2]
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (le_min b3 ?_))
        (Nat.mul_le_mul_left _ (le_min b4 ?_))) (Nat.mul_le_mul_left _ sy)) (Nat.mul_le_mul_left _ sx) <;> omega
    rcases (pay_ge N H h7 h20 hB hYm).2 with h2 | h2 <;> rcases (pay_ge N H h7 h20 hB hYm').2 with h4 | h4
    · -- both parts have two bags
      have h5 : ∑ t, vv τ w Z m N B t ≤ V1 m s d + 8 * m := by
        have b1 : ∑ t, (e1 t + e2 t) ≤ 4 := by
          have := pairs_le H (Q := Fw N Z Y) (R := Fw N Z Y') (hFZ Y) (hFZ Y')
            (disjoint_left.2 fun x hx hx' => hne ((mem_filter.1 hx).2.1.symm.trans (mem_filter.1 hx').2.1))
          rw [hF2 Y h2, hF2 Y' h4] at this
          refine (sum_le_sum fun t _ => ?_).trans this
          by_cases h0 : e1 t + e2 t = 0
          · rw [h0]; exact Nat.zero_le _
          · have h6 := hit t (by omega) Y hYm h2.1
            have h7 := hit t (by omega) Y' hYm' h4.1
            have h8 := ((he t).2.2 (by omega)).2.2.2.2.2
            rw [h8]; exact Nat.mul_pos h6 h7
        have h1 : ∀ t, vv τ w Z m N B t ≤ 2 * m * p t + m * y t + (m - 2) * xs t + 2 * m * (e1 t + e2 t) := fun t =>
          (hv1 t).trans (by nlinarith [Nat.zero_le (m * e2 t)])
        refine (sum_le_sum fun t _ => h1 t).trans ?_
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, V1]
        have := Nat.mul_le_mul_left (2 * m) b1
        refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ sp) (Nat.mul_le_mul_left _ sy))
          (Nat.mul_le_mul_left _ sx)) (by omega)
      have h6 := fin 2 _ h5 (by omega)
      push_cast at h6
      have := hq Y h2; have := hq Y' h4; linarith
    · have := one Y hYm h2
      obtain ⟨s, s1, s0, -⟩ := pay_large N H h7 h20 hB h4
      have := hq Y h2; linarith
    · have := one Y' hYm' h4
      obtain ⟨s, s1, s0, -⟩ := pay_large N H h7 h20 hB h2
      have := hq Y' h4; linarith
    · obtain ⟨s, s1, s0, -⟩ := pay_large N H h7 h20 hB h2
      obtain ⟨s', s1', s0', -⟩ := pay_large N H h7 h20 hB h4
      rw [s1, s1']; linarith

end

end SmallM
