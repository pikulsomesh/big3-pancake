import ReflTiny.Small
import ReflTiny.Small8
import ReflTiny.SmallE
import ReflTiny.Small9

/-! What the single bags of a block give, if they have few points. -/

namespace ReflTiny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- The lines from the three points of a bag with a point in both bands. -/
lemma tri_lnk {v : V} (h : TJ bag M₀ M₁ v) (X : Finset P) : ∑ p ∈ fb bag v, lnk tr X p ≤ 4 * X.card + 2 * L := by
  have h3 := h.card.1
  obtain ⟨y, x, x', -, -, h2, h4, -, -, e⟩ := h
  have hx : x ∈ fb bag v := by rw [e]; simp
  have h5 := H.mt x (mem_union_left _ h2) fun h => h4 (mem_inter.1 h).2
  obtain ⟨t, ht⟩ := card_pos.1 (show 0 < mates tr bag x by omega)
  obtain ⟨t1, q, t2, t3, t4⟩ := mem_filter.1 ht
  have hq : q ∈ (fb bag v).erase x := mem_erase.2 ⟨t3, mem_fb.2 (t4.trans (mem_fb.1 hx))⟩
  rw [← add_sum_erase _ _ hx, ← add_sum_erase _ _ hq]
  have h6 := H.pr₂ x q t (mem_At.1 t1) t2 t3.symm X
  have h7 : ∑ p ∈ ((fb bag v).erase x).erase q, lnk tr X p ≤ 1 * (2 * X.card) := by
    have : (((fb bag v).erase x).erase q).card = 1 := by rw [card_erase_of_mem hq, card_erase_of_mem hx, h3]
    rw [← this, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun p _ => H.lnk_le' X p
  omega

/-- the values for the kinds of single bags -/
lemma val_single {B S O : Finset N.P} (hSO : S ∪ O = B) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    {Y : N.P} (hYS : Y ∈ S) (h1 : sz N Y = 1) {x : ℚ} (hx : Sh tr bag m L W C M₀ M₁ P₀ N B Y x) {n : ℚ}
    (hn : n = ((univ.filter fun p => pa N p ∈ S).card : ℚ) + e) :
    (∀ τ : ℚ, (τ = 6 * n - 18 ∨ τ = 4 * n - 12 + 2 * L) → cn N L M₀ M₁ P₀ Y 4 * (m - 2 * (n - 1)) +
      (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
      cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ) ≤ x) ∧
    (pts N Y).card ≤ cn N L M₀ M₁ P₀ Y 4 + 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) +
      3 * cn N L M₀ M₁ P₀ Y 1 + 4 * cn N L M₀ M₁ P₀ Y 0 ∧ 3 * cn N L M₀ M₁ P₀ Y 1 ≤ (pts N Y).card := by
  have hm : (41 : ℚ) ≤ m := (nine H).1
  obtain ⟨v, hv, hp⟩ := single H N h1
  have hs := sz_eq H N Y
  rw [h1, Fin.sum_univ_five] at hs
  have hk : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
    card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
  obtain ⟨X, hX, hT⟩ := T_pts H N hSO hO hYS
  have hX' : (X.card + (pts N Y).card : ℚ) ≤ n := by rw [hn]; exact_mod_cast hX
  have hC : kd tr bag L M₀ M₁ P₀ v ≠ 0 → ∀ p ∈ pts N Y, p ∉ C := fun h p h' => by
    rw [hp] at h'; exact fb_ne H h p h'
  rw [hp] at hT hX' ⊢
  rcases H.kind v with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [k] at hk
  · have e4 : cn N L M₀ M₁ P₀ Y 4 = 0 := by omega
    have e3 : cn N L M₀ M₁ P₀ Y 3 = 0 := by omega
    have e2 : cn N L M₀ M₁ P₀ Y 2 = 0 := by omega
    have e1 : cn N L M₀ M₁ P₀ Y 1 = 0 := by omega
    rw [e1, e2, e3, e4]
    have := (hx.one h1).1
    have := (fb_card H v).1
    refine ⟨fun τ hτ => ?_, by omega, by omega⟩
    simpa using (hx.one h1).1
  · have e4 : cn N L M₀ M₁ P₀ Y 4 = 0 := by omega
    have e3 : cn N L M₀ M₁ P₀ Y 3 = 0 := by omega
    have e2 : cn N L M₀ M₁ P₀ Y 2 = 0 := by omega
    have e1 : cn N L M₀ M₁ P₀ Y 1 = 1 := by omega
    have k2 := hx.one' h1 (hC (by rw [k]; decide))
    rw [hp, h.card.1] at k2
    rw [h.card.1] at hX'
    have hT' : ∑ p ∈ fb bag v, lnk tr X p ≤ 3 * (2 * X.card) := by
      rw [← h.card.1, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ => H.lnk_le' X p
    have hT2 : (cT N B Y : ℚ) ≤ 6 * X.card := by exact_mod_cast (by omega : cT N B Y ≤ 6 * X.card)
    rw [e1, e2, e3, e4, h.card.1]
    refine ⟨fun τ hτ => ?_, by omega, by omega⟩
    have h0 : (0 : ℚ) ≤ m / (3 * m - 12) := div_nonneg (by linarith) (by linarith)
    have hT3 : (cT N B Y : ℚ) ≤ 4 * X.card + 2 * L := by exact_mod_cast hT.trans (tri_lnk H h X)
    have := mul_le_mul_of_nonneg_left (show (cT N B Y : ℚ) ≤ τ by
      push_cast at hX'; rcases hτ with rfl | rfl <;> linarith) h0
    push_cast at k2 ⊢
    rw [show (3 * (m - 2 * (3 - 1)) : ℚ) = 3 * m - 12 by ring] at k2
    linarith
  all_goals try
    have e4 : cn N L M₀ M₁ P₀ Y 4 = 0 := by omega
    have e3 : cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3 = 1 := by omega
    have e3' : (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3 : ℚ) = 1 := by exact_mod_cast e3
    have e1 : cn N L M₀ M₁ P₀ Y 1 = 0 := by omega
    have k2 := hx.one' h1 (hC (by rw [k]; decide))
    rw [hp, h.card.1] at k2
    rw [h.card.1] at hX'
    have hT2 : (cT N B Y : ℚ) ≤ 2 * X.card + 2 * L := by
      obtain ⟨y, y', hne, -, -, -, -, e, hl⟩ := h
      rw [e, sum_pair hne] at hT
      exact_mod_cast hT.trans (hl X)
    rw [e1, e3', e4, h.card.1]
    refine ⟨fun τ hτ => ?_, by omega, by omega⟩
    have h0 : (0 : ℚ) ≤ m / (2 * m - 4) := div_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left (show (cT N B Y : ℚ) ≤ 2 * n - 4 + 2 * L by push_cast at hX'; linarith) h0
    push_cast at k2 ⊢
    rw [show (2 * (m - 2 * (2 - 1)) : ℚ) = 2 * m - 4 by ring] at k2
    linarith
  · have e4 : cn N L M₀ M₁ P₀ Y 4 = 1 := by omega
    have e3 : cn N L M₀ M₁ P₀ Y 3 = 0 := by omega
    have e2 : cn N L M₀ M₁ P₀ Y 2 = 0 := by omega
    have e1 : cn N L M₀ M₁ P₀ Y 1 = 0 := by omega
    have k2 := hx.one' h1 (hC (by rw [k]; decide))
    rw [hp, h.card] at k2
    rw [h.card] at hX'
    have hT' : ∑ p ∈ fb bag v, lnk tr X p ≤ 1 * (2 * X.card) := by
      rw [← h.card, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun p _ => H.lnk_le' X p
    have hT2 : (cT N B Y : ℚ) ≤ 2 * X.card := by exact_mod_cast (by omega : cT N B Y ≤ 2 * X.card)
    rw [e1, e2, e3, e4, h.card]
    refine ⟨fun τ hτ => ?_, by omega, by omega⟩
    push_cast at k2 hX' ⊢
    rw [show (1 * (m - 2 * (1 - 1)) : ℚ) = m by ring, div_self (by linarith)] at k2
    linarith

/-- The single bags of a block together. -/
lemma sum_single {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L W C M₀ M₁ P₀ N B Y (x Y)) {n : ℚ}
    (hn : n = ((univ.filter fun p => pa N p ∈ S).card : ℚ) + e) :
    ∃ s p j c : ℕ, s + p + j + c = S.card ∧ c = ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 ∧
      j = ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 1 ∧
      (univ.filter fun p => pa N p ∈ S).card ≤ s + 2 * p + 3 * j + 4 * c ∧
      3 * j ≤ (univ.filter fun p => pa N p ∈ S).card ∧
      ∀ τ : ℚ, (τ = 6 * n - 18 ∨ τ = 4 * n - 12 + 2 * L) → s * (m - 2 * (n - 1)) + p * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
        j * (m - m / (3 * m - 12) * τ) ≤ ∑ Y ∈ S, x Y := by
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have key := fun Y (hY : Y ∈ S) => val_single H N hSO hO hY (hS Y hY) (hx Y (hSB hY)) hn
  have e1 : (univ.filter fun p => pa N p ∈ S).card = ∑ Y ∈ S, (pts N Y).card := by
    rw [card_eq_sum_card_fiberwise (f := pa N) (t := S) fun p hp => by simpa using hp]
    refine sum_congr rfl fun Y hY => ?_
    congr 1; ext p
    simp only [mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  refine ⟨∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 4, ∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3),
    ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 1, ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · rw [card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun Y hY => ?_
    have hs := sz_eq H N Y
    rw [hS Y hY, Fin.sum_univ_five] at hs
    omega
  · rw [e1, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => (key Y hY).2.1
  · rw [e1, mul_sum]
    exact sum_le_sum fun Y hY => (key Y hY).2.2
  · intro τ hτ
    push_cast
    rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => (key Y hY).1 τ hτ

omit H in
lemma mu {m k : ℚ} (c d : ℚ) (hk : k ≤ m) (hc : 0 < c * k - d) (hc' : 0 ≤ c) (hd : 0 ≤ d) :
    m / (c * m - d) ≤ k / (c * k - d) := by
  have h1 := mul_le_mul_of_nonneg_left hk hc'
  rw [div_le_div_iff₀ (by linarith) hc]
  have := mul_le_mul_of_nonneg_left hk hd
  linarith

/-- The values with numbers in place of the fractions. -/
lemma conv {s p j : ℕ} {n F τ : ℚ} (k : ℚ) (hk : k ≤ m) (hk5 : 5 ≤ k) (hn0 : 0 ≤ n) (hj : 3 * (j : ℚ) ≤ n)
    (hτ : (τ = 6 * n - 18 ∨ τ = 4 * n - 12 + 2 * L))
    (h : s * (m - 2 * (n - 1)) + p * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
        j * (m - m / (3 * m - 12) * τ) ≤ F) :
    s * (m - 2 * (n - 1)) + p * (m - k / (2 * k - 4) * (2 * n - 4 + 2 * L)) +
        j * (m - k / (3 * k - 12) * τ) ≤ F := by
  have hL : (2 : ℚ) ≤ L := by exact_mod_cast H.ok.nums.2.2.1
  have h1 := mul_le_mul_of_nonneg_right (mu 2 4 hk (by linarith) (by norm_num) (by norm_num))
    (show (0 : ℚ) ≤ 2 * n - 4 + 2 * L by linarith)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ p by positivity)
  have h3 : (j : ℚ) * (m / (3 * m - 12) * τ) ≤ j * (k / (3 * k - 12) * τ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · have : (1 : ℚ) ≤ j := by exact_mod_cast hj0
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mu 3 12 hk (by linarith) (by norm_num) (by norm_num)) (by rcases hτ with rfl | rfl <;> linarith)) (by positivity)
  linarith

/-- **Few points.** -/
lemma few_pay {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L W C M₀ M₁ P₀ N B Y (x Y))
    (hk : (univ.filter fun p => pa N p ∈ S).card < kk m L) :
    (2 ≤ S.card → 8 ≤ ∑ Y ∈ S, x Y) ∧ (3 ≤ S.card → (m : ℚ) + 8 ≤ ∑ Y ∈ S, x Y) ∧
      (4 ≤ S.card → (2 * m : ℚ) ≤ ∑ Y ∈ S, x Y) := by
  obtain ⟨s, p, j, c, h1, h2, h3, h4, h4', h5⟩ := sum_single H N hSO hS (e := 0) (Or.inl hO) x hx rfl
  simp only [Nat.cast_zero, add_zero] at h5
  have hc : c ≤ 1 := by
    rw [h2]; exact (sum_le_sum_of_subset (subset_univ S)).trans ((sum_cn N 0).le.trans gc0)
  have hj : j + 2 ≤ L := by
    have h6 : j ≤ gc tr bag L M₀ M₁ P₀ 1 := by
      rw [h3]; exact (sum_le_sum_of_subset (subset_univ S)).trans (sum_cn N 1).le
    have := gc1 H
    omega
  rw [← h1]
  generalize (univ.filter fun p => pa N p ∈ S).card = a at *
  have a0 : (0 : ℚ) ≤ a := by positivity
  have h4q : (3 * j : ℚ) ≤ a := by exact_mod_cast h4'
  have cv := fun k hk hk5 τ hτ => conv (L := L) H k hk hk5 a0 h4q hτ (h5 τ hτ)
  clear h5 h2 h3
  generalize ∑ Y ∈ S, x Y = F at *
  unfold kk at hk
  rcases H.ok with ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩
  · norm_num at hk
    have cv := cv 41 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    obtain ⟨r1, r2, r3⟩ := small2 (n := a) (V1 := m - 2 * ((a : ℚ) - 1)) (V2 := m - 41 / (2 * 41 - 4) * (2 * a - 4 + 2 * (2 : ℕ)))
      (V3 := m - 41 / (3 * 41 - 12) * (6 * a - 18))
      m1 m2 hc (by omega) h4 (by omega) rfl le_rfl (by norm_num) (by norm_num; linarith)
    exact ⟨fun h => (r1 h).trans cv, fun h => (r2 h).trans cv, fun h => (r3 h).trans cv⟩
  · rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)] at hk
    have cv := cv 59 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    obtain ⟨r1, r2, r3⟩ := small4 (n := a) (V1 := m - 2 * ((a : ℚ) - 1)) (V2 := m - 59 / (2 * 59 - 4) * (2 * a - 4 + 2 * (4 : ℕ)))
      (V3 := m - 59 / (3 * 59 - 12) * (6 * a - 18))
      m1 m2 hc (by omega) h4 (by omega) rfl le_rfl (by norm_num; linarith) (by norm_num)
    exact ⟨fun h => (r1 h).trans cv, fun h => (r2 h).trans cv, fun h => (r3 h).trans cv⟩
  · norm_num at hk
    have cv := cv 105 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    obtain ⟨r1, r2, r3⟩ := small8 (n := a) (V1 := m - 2 * ((a : ℚ) - 1)) (V2 := m - 105 / (2 * 105 - 4) * (2 * a - 4 + 2 * (8 : ℕ)))
      (V3 := m - 105 / (3 * 105 - 12) * (6 * a - 18))
      m1 m2 hc (by omega) h4 (by omega) rfl le_rfl (by norm_num; linarith) (by norm_num)
    exact ⟨fun h => (r1 h).trans cv, fun h => (r2 h).trans cv, fun h => (r3 h).trans cv⟩
  · rw [if_neg (by norm_num), if_pos rfl, if_pos m2] at hk
    have cv := cv 51 (by exact_mod_cast m1) (by norm_num) _ (Or.inr rfl)
    obtain ⟨r1, r2, r3⟩ := small9 (n := a) (V1 := m - 2 * ((a : ℚ) - 1)) (V2 := m - 51 / (2 * 51 - 4) * (2 * a - 4 + 2 * (4 : ℕ)))
      (V3 := m - 51 / (3 * 51 - 12) * (4 * a - 12 + 2 * (4 : ℕ)))
      m1 m2 hc (by omega) h4 (by omega) rfl le_rfl (by norm_num; linarith) (by norm_num; linarith)
    exact ⟨fun h => (r1 h).trans cv, fun h => (r2 h).trans cv, fun h => (r3 h).trans cv⟩

/-- **Few points, two other parts.** -/
lemma few_pay' {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {Z : N.P} (hZ : Z ∈ O)
    (hO : O.card = 2) (hZ2 : sz N Z = 2) (hdis : Disjoint S O)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L W C M₀ M₁ P₀ N B Y (x Y))
    (hk : (univ.filter fun p => pa N p ∈ S).card < kk m L) (hS2 : 2 ≤ S.card) :
    16 ≤ ∑ Y ∈ S, x Y := by
  obtain ⟨s, p, j, c, h1, h2, h3, h4, h4', h5⟩ :=
    sum_single H N hSO hS (e := (pts N Z).card) (Or.inr ⟨Z, hZ, hO, le_rfl⟩) x hx rfl
  have hc : c ≤ 1 := by
    rw [h2]; exact (sum_le_sum_of_subset (subset_univ S)).trans ((sum_cn N 0).le.trans gc0)
  have hj : j + 2 ≤ L := by
    have h6 : j ≤ gc tr bag L M₀ M₁ P₀ 1 := by
      rw [h3]; exact (sum_le_sum_of_subset (subset_univ S)).trans (sum_cn N 1).le
    have := gc1 H
    omega
  have he : (pts N Z).card ≤ 7 ∧ (L = 2 → (pts N Z).card ≤ 6) := by
    have k1 := two_pts H N Z hZ2
    have k2 := cn0 H N Z
    have k3 := cn1 H N Z
    have k4 := sz_eq H N Z
    rw [hZ2, Fin.sum_univ_five] at k4
    omega
  rw [← h1] at hS2
  generalize (pts N Z).card = e at *
  generalize (univ.filter fun p => pa N p ∈ S).card = a at *
  have a0 : (0 : ℚ) ≤ (a : ℚ) + e := by positivity
  have h4q : (3 * j : ℚ) ≤ (a : ℚ) + e := by
    exact_mod_cast (by omega : 3 * j ≤ a + e)
  have cv := fun k hk hk5 τ hτ => conv (L := L) H k hk hk5 a0 h4q hτ (h5 τ hτ)
  clear h5 h2 h3
  generalize ∑ Y ∈ S, x Y = F at *
  have ae : (0 : ℚ) ≤ a := by positivity
  have ee : (0 : ℚ) ≤ e := by positivity
  unfold kk at hk
  rcases H.ok with ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩ | ⟨rfl, -, m1, m2⟩
  · norm_num at hk
    have cv := cv 41 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    exact (small2' (n := a + e) (V1 := m - 2 * ((a : ℚ) + e - 1))
      (V2 := m - 41 / (2 * 41 - 4) * (2 * (a + e) - 4 + 2 * (2 : ℕ)))
      (V3 := m - 41 / (3 * 41 - 12) * (6 * (a + e) - 18))
      m1 m2 hc (by omega) h4 (by omega) (he.2 rfl) le_rfl le_rfl (by norm_num) (by norm_num; linarith) hS2).trans cv
  · rw [if_neg (by norm_num), if_pos rfl, if_neg (by omega)] at hk
    have cv := cv 59 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    exact (small4' (n := a + e) (V1 := m - 2 * ((a : ℚ) + e - 1))
      (V2 := m - 59 / (2 * 59 - 4) * (2 * (a + e) - 4 + 2 * (4 : ℕ)))
      (V3 := m - 59 / (3 * 59 - 12) * (6 * (a + e) - 18))
      m1 m2 hc (by omega) h4 (by omega) he.1 le_rfl le_rfl (by norm_num; linarith) (by norm_num) hS2).trans cv
  · norm_num at hk
    have cv := cv 105 (by exact_mod_cast m1) (by norm_num) _ (Or.inl rfl)
    exact (small8' (n := a + e) (V1 := m - 2 * ((a : ℚ) + e - 1))
      (V2 := m - 105 / (2 * 105 - 4) * (2 * (a + e) - 4 + 2 * (8 : ℕ)))
      (V3 := m - 105 / (3 * 105 - 12) * (6 * (a + e) - 18))
      m1 m2 hc (by omega) h4 (by omega) he.1 le_rfl le_rfl (by norm_num; linarith) (by norm_num) hS2).trans cv
  · rw [if_neg (by norm_num), if_pos rfl, if_pos m2] at hk
    have cv := cv 51 (by exact_mod_cast m1) (by norm_num) _ (Or.inr rfl)
    exact (small9' (n := a + e) (V1 := m - 2 * ((a : ℚ) + e - 1))
      (V2 := m - 51 / (2 * 51 - 4) * (2 * (a + e) - 4 + 2 * (4 : ℕ)))
      (V3 := m - 51 / (3 * 51 - 12) * (4 * (a + e) - 12 + 2 * (4 : ℕ)))
      m1 m2 hc (by omega) h4 (by omega) he.1 le_rfl le_rfl (by norm_num; linarith) (by norm_num; linarith) hS2).trans cv

end

end ReflTiny
