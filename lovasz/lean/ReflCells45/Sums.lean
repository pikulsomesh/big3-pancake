import ReflCells45.Small
import ReflCells45.Mid

/-! What the single bags of a block give, if they have few points. -/

namespace ReflCells45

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
    {Y : N.P} (hYS : Y ∈ S) (h1 : sz N Y = 1) {x : ℚ} (hx : Sh tr bag m L C M₀ M₁ P₀ N B Y x) {n : ℚ}
    (hn : n = ((univ.filter fun p => pa N p ∈ S).card : ℚ) + e) :
    (∀ τ : ℚ, (τ = 6 * n - 18 ∨ τ = 4 * n - 12 + 2 * L) → cn N L M₀ M₁ P₀ Y 4 * (m - 2 * (n - 1)) +
      (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
      cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ) ≤ x) ∧
    (pts N Y).card ≤ cn N L M₀ M₁ P₀ Y 4 + 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) +
      3 * cn N L M₀ M₁ P₀ Y 1 + 4 * cn N L M₀ M₁ P₀ Y 0 ∧ cn N L M₀ M₁ P₀ Y 4 + 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) +
      3 * cn N L M₀ M₁ P₀ Y 1 ≤ (pts N Y).card := by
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

/-- The single bags with one point together: the lines between them are counted once more exactly. -/
lemma ones_sum {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y)) {n : ℚ}
    (hn : n = ((univ.filter fun p => pa N p ∈ S).card : ℚ) + e) {s : ℕ} {S1 : Finset N.P} (hs : s = S1.card)
    (h1S : S1 ⊆ S) (h1 : ∀ Y ∈ S1, (pts N Y).card = 1 ∧ ∀ p ∈ pts N Y, p ∉ C) :
    s * m - s * (2 * n - s + L) ≤ ∑ Y ∈ S1, x Y := by
  have hm : (41 : ℚ) ≤ m := (nine H).1
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  obtain ⟨K, hK, hT⟩ := T_fix H N hSO hO
  set A := univ.filter fun p => pa N p ∈ S with hA
  set U := univ.filter fun p => pa N p ∈ S1 with hU
  have hUA : U ⊆ A ∪ K := fun p hp => mem_union_left _ (mem_filter.2 ⟨mem_univ _, h1S (mem_filter.1 hp).2⟩)
  have sumU : ∀ f : P → ℕ, ∑ p ∈ U, f p = ∑ Y ∈ S1, ∑ p ∈ pts N Y, f p := by
    intro f
    rw [← sum_fiberwise_of_maps_to (g := pa N) (t := S1) fun p hp => (mem_filter.1 hp).2]
    refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
    ext p
    simp only [hU, mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  have hUs : U.card = s := by
    rw [hs, card_eq_sum_ones, sumU, card_eq_sum_ones]
    exact sum_congr rfl fun Y hY => by rw [← card_eq_sum_ones]; exact (h1 Y hY).1
  have k1 : ∑ Y ∈ S1, cT N B Y ≤ 2 * ∑ p ∈ U, (nX tr (A ∪ K) p).card := by
    rw [sumU, mul_sum]
    refine sum_le_sum fun Y hY => (hT Y (h1S hY)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun p _ => le_trans (card_le_card fun t ht => ?_) (H.lnk_le' (nX tr (A ∪ K) p) p)
    obtain ⟨a1, q, a2, a3, a4⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨a1, q, a2, a3, mem_nX.2 ⟨(mem_sdiff.1 a4).1, t, mem_At.1 a1, a2, a3⟩⟩
  have k2 : ∑ p ∈ U, (nX tr (A ∪ K) p).card ≤ ∑ p ∈ U, (nX tr U p).card + U.card * ((A ∪ K) \ U).card := by
    rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    have e : A ∪ K = U ∪ ((A ∪ K) \ U) := (union_sdiff_of_subset hUA).symm
    calc (nX tr (A ∪ K) p).card = (nX tr (U ∪ ((A ∪ K) \ U)) p).card := by rw [← e]
      _ ≤ (nX tr U p).card + (nX tr ((A ∪ K) \ U) p).card := by
          rw [nX, filter_union]; exact card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left (card_le_card (filter_subset _ _)) _
  have k3 := nX_sum H U
  have k4 : ((A ∪ K) \ U).card + s ≤ A.card + e := by
    have := card_sdiff_add_card_eq_card hUA
    have := card_union_le A K
    omega
  have k5 := Nat.mul_le_mul_left s k4
  rw [hUs] at k2 k3
  have k6 : (∑ Y ∈ S1, (cT N B Y : ℚ)) ≤ s * (2 * n - s + L) := by
    have k7 : ∑ Y ∈ S1, cT N B Y + 2 * (s * s) ≤ s * (s + L) + 2 * (s * (A.card + e)) := by
      rw [mul_add] at k5; omega
    have k8 : (∑ Y ∈ S1, (cT N B Y : ℚ)) + 2 * (s * s) ≤ s * (s + L) + 2 * (s * (A.card + e)) := by exact_mod_cast k7
    rw [hn]; linarith
  have k9 : ∑ Y ∈ S1, ((m : ℚ) - cT N B Y) ≤ ∑ Y ∈ S1, x Y := sum_le_sum fun Y hY => by
    obtain ⟨g1, g2⟩ := h1 Y hY
    have := (hx Y (hSB (h1S hY))).one' (hS Y (h1S hY)) g2
    rw [g1] at this
    push_cast at this
    rw [show (1 * (m - 2 * (1 - 1)) : ℚ) = m by ring, div_self (by linarith), one_mul] at this
    exact this
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← hs] at k9
  linarith

/-- The single bags of a block together. -/
lemma sum_single {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {e : ℕ}
    (hO : O.card ≤ 1 ∨ ∃ Z ∈ O, O.card = 2 ∧ (pts N Z).card ≤ e)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y)) {n : ℚ}
    (hn : n = ((univ.filter fun p => pa N p ∈ S).card : ℚ) + e) :
    ∃ s p j c : ℕ, s + p + j + c = S.card ∧ c = ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 ∧
      j = ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 1 ∧
      (univ.filter fun p => pa N p ∈ S).card ≤ s + 2 * p + 3 * j + 4 * c ∧
      s + 2 * p + 3 * j ≤ (univ.filter fun p => pa N p ∈ S).card ∧
      ∀ τ : ℚ, (τ = 6 * n - 18 ∨ τ = 4 * n - 12 + 2 * L) → s * (m - 2 * (n - 1)) + p * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
        j * (m - m / (3 * m - 12) * τ) ≤ ∑ Y ∈ S, x Y ∧ s * m - s * (2 * n - s + L) + p * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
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
  · rw [e1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => (key Y hY).2.2
  · intro τ hτ
    push_cast
    constructor
    · rw [sum_mul, sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun Y hY => (key Y hY).1 τ hτ
    · have c4 : ∀ Y ∈ S, cn N L M₀ M₁ P₀ Y 4 = 1 ∨ cn N L M₀ M₁ P₀ Y 4 = 0 := fun Y hY => by
        have hs := sz_eq H N Y
        rw [hS Y hY, Fin.sum_univ_five] at hs
        omega
      have e6 : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 4 = (S.filter fun Y => cn N L M₀ M₁ P₀ Y 4 = 1).card := by
        rw [card_filter]
        refine sum_congr rfl fun Y hY => ?_
        rcases c4 Y hY with h | h <;> simp [h]
      have h1 := ones_sum H N hSO hS hO x hx hn e6 (filter_subset _ _) fun Y hY => by
        obtain ⟨hY, h⟩ := mem_filter.1 hY
        have hs := sz_eq H N Y
        rw [hS Y hY, Fin.sum_univ_five] at hs
        obtain ⟨v, hv, hp⟩ := single H N (hS Y hY)
        have hk : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
          card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
        have k0 : kd tr bag L M₀ M₁ P₀ v ≠ 0 := fun h0 => by rw [h0] at hk; omega
        refine ⟨?_, by rw [hp]; exact fb_ne H k0⟩
        rw [hp]
        rcases H.kind v with ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [k] at hk <;>
          first | exact h.card | omega
      have h2 : ∑ Y ∈ S.filter (fun Y => ¬ cn N L M₀ M₁ P₀ Y 4 = 1), ((cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
          cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ)) ≤ ∑ Y ∈ S.filter (fun Y => ¬ cn N L M₀ M₁ P₀ Y 4 = 1), x Y := by
        refine sum_le_sum fun Y hY => ?_
        obtain ⟨hY, h⟩ := mem_filter.1 hY
        have := (key Y hY).1 τ hτ
        rw [(c4 Y hY).resolve_left h, Nat.cast_zero, zero_mul, zero_add] at this
        exact this
      have h3 : ∑ Y ∈ S.filter (fun Y => cn N L M₀ M₁ P₀ Y 4 = 1), ((cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
          cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ)) = (0 : ℚ) := by
        refine sum_eq_zero fun Y hY => ?_
        obtain ⟨hY, h⟩ := mem_filter.1 hY
        have hs := sz_eq H N Y
        rw [hS Y hY, Fin.sum_univ_five] at hs
        rw [show cn N L M₀ M₁ P₀ Y 1 = 0 by omega, show cn N L M₀ M₁ P₀ Y 2 = 0 by omega, show cn N L M₀ M₁ P₀ Y 3 = 0 by omega]
        simp
      have h4 := sum_filter_add_sum_filter_not S (fun Y => cn N L M₀ M₁ P₀ Y 4 = 1) x
      have h5 := sum_filter_add_sum_filter_not S (fun Y => cn N L M₀ M₁ P₀ Y 4 = 1) fun Y => ((cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
          cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ) : ℚ)
      have h6 : ∑ Y ∈ S, ((cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
          cn N L M₀ M₁ P₀ Y 1 * (m - m / (3 * m - 12) * τ) : ℚ) =
          (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3 : ℚ)) * (m - m / (2 * m - 4) * (2 * n - 4 + 2 * L)) +
          (∑ Y ∈ S, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) * (m - m / (3 * m - 12) * τ) := by
        rw [sum_add_distrib, sum_mul, sum_mul]
      rw [h3, zero_add, h6] at h5
      rw [← h4]
      push_cast at h1
      linarith

/-- **Few points, at most one other part.** -/
lemma few_pay {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) (hO : O.card ≤ 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y))
    (hk : (univ.filter fun p => pa N p ∈ S).card < 19) :
    (2 ≤ S.card → 8 ≤ ∑ Y ∈ S, x Y) ∧ (3 ≤ S.card → (m : ℚ) + 8 ≤ ∑ Y ∈ S, x Y) := by
  obtain ⟨s, p, j, c, h1, h2, h3, h4, h4', h5⟩ := sum_single H N hSO hS (e := 0) (Or.inl hO) x hx rfl
  have h6 := (h5 _ (Or.inr rfl)).1
  simp only [Nat.cast_zero, add_zero] at h6
  have hc : c ≤ 1 := by
    rw [h2]; exact (sum_le_sum_of_subset (subset_univ S)).trans ((sum_cn N 0).le.trans gc0)
  have hj : j + 2 ≤ L := by
    have h6 : j ≤ gc tr bag L M₀ M₁ P₀ 1 := by
      rw [h3]; exact (sum_le_sum_of_subset (subset_univ S)).trans (sum_cn N 1).le
    have := gc1 H
    omega
  rw [← h1]
  clear h5 h2 h3
  obtain ⟨rfl, -, rfl⟩ := H.ok
  have := small (F := ∑ Y ∈ S, x Y) hc (by omega) h4 (by omega) (by
    refine le_trans (le_of_eq ?_) h6
    push_cast; ring)
  exact ⟨this.1, fun h => by have := this.2 h; push_cast; linarith⟩

/-- **Few points, two other parts.** -/
lemma few_pay' {B S O : Finset N.P} (hSO : S ∪ O = B) (hS : ∀ Y ∈ S, sz N Y = 1) {Z : N.P} (hZ : Z ∈ O)
    (hO : O.card = 2) (hZ2 : sz N Z = 2) (hdis : Disjoint S O)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y))
    (hk : (univ.filter fun p => pa N p ∈ S).card < 19) (hS2 : 2 ≤ S.card) :
    16 ≤ ∑ Y ∈ S, x Y := by
  obtain ⟨s, p, j, c, h1, h2, h3, h4, h4', h5⟩ :=
    sum_single H N hSO hS (e := (pts N Z).card) (Or.inr ⟨Z, hZ, hO, le_rfl⟩) x hx rfl
  have h6 := (h5 _ (Or.inr rfl)).2
  have hZS : Z ∉ S := fun h => disjoint_left.1 hdis h hZ
  have hc : c + cn N L M₀ M₁ P₀ Z 0 ≤ 1 := by
    have := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 0) (subset_univ (insert Z S))).trans ((sum_cn N 0).le.trans gc0)
    rw [sum_insert hZS, ← h2] at this; omega
  have hj : j + cn N L M₀ M₁ P₀ Z 1 + 2 ≤ L := by
    have := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 1) (subset_univ (insert Z S))).trans (sum_cn N 1).le
    rw [sum_insert hZS, ← h3] at this
    have := gc1 H
    omega
  have he := two_pts H N Z hZ2
  rw [← h1] at hS2
  clear h5 h2 h3
  obtain ⟨rfl, -, rfl⟩ := H.ok
  exact small' (F := ∑ Y ∈ S, x Y) (by omega) (by omega) h4 h4' (by omega)
    (e := (pts N Z).card) (by omega) hS2 (by
      refine le_trans (le_of_eq ?_) h6
      push_cast; ring)

/-- **Few points, no other part**: here every block line has its three points in the single bags. -/
lemma few_pay0 {B S : Finset N.P} (hSB : S = B) (hS : ∀ Y ∈ S, sz N Y = 1)
    (x : N.P → ℚ) (hx : ∀ Y ∈ B, Sh tr bag m L C M₀ M₁ P₀ N B Y (x Y))
    (hk : (univ.filter fun p => pa N p ∈ S).card < 19) (h4 : 4 ≤ S.card) :
    (2 * m : ℚ) ≤ ∑ Y ∈ S, x Y := by
  subst hSB
  set A := univ.filter fun p => pa N p ∈ S with hA
  have cT1 : ∀ Y ∈ S, cT N S Y ≤ (pts N Y).card * (A \ pts N Y).card := by
    intro Y hY
    have h0 : cT N S Y ≤ (univ.filter fun t => In3 N S t ∧ Y ∈ im N t).card := by
      rw [cT, card_filter]
      refine sum_le_sum fun t _ => ?_
      by_cases h : In3 N S t
      swap
      · simp [h]
      by_cases h' : Y ∈ im N t
      · simp [h, h', ct_one (ta_card H.card3) N h' h.1]
      · simp [h', ct_zero N h']
    have h1 : ∀ p ∈ pts N Y, ((At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ A \ pts N Y).card ≤ (A \ pts N Y).card :=
      fun p _ => (both_nX H (A \ pts N Y) p).trans (card_le_card (filter_subset _ _))
    refine h0.trans (le_trans ?_ (sum_le_card_nsmul _ _ _ h1))
    refine le_trans ?_ (card_biUnion_le (s := pts N Y)
      (t := fun p => (At tr p).filter fun t => ∀ q ∈ tr t, q ≠ p → q ∈ A \ pts N Y))
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) fun t _ t' _ h => Subtype.ext h
    obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
    have h2' := h2
    rw [im_eq] at h2'
    obtain ⟨p, hp, hpY⟩ := mem_image.1 h2'
    have inj : ∀ q ∈ tr t.1, pa N q = pa N p → q = p := by
      have h3 := h1.1
      rw [im_eq] at h3
      exact fun q hq e => card_image_iff.1 (h3.trans (H.card3 t.1).symm) hq hp e
    refine mem_biUnion.2 ⟨p, (mem_pts N).2 hpY, mem_filter.2 ⟨mem_At.2 hp, fun q hq hne => ?_⟩⟩
    refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h1.2 ?_⟩, fun h => hne (inj q hq (((mem_pts N).1 h).trans hpY.symm))⟩
    rw [im_eq]; exact mem_image_of_mem _ hq
  have hcard : A.card = ∑ Y ∈ S, (pts N Y).card := by
    rw [card_eq_sum_card_fiberwise (f := pa N) (t := S) fun p hp => by simpa [hA] using hp]
    refine sum_congr rfl fun Y hY => ?_
    congr 1; ext p
    simp only [hA, mem_filter, mem_univ, true_and, mem_pts]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩
  -- the bags that are not `C`
  have cn01 : ∀ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = 0 ∨ cn N L M₀ M₁ P₀ Y 0 = 1 := fun Y _ => by have := cn0 H N Y; omega
  have hpt : ∀ Y ∈ S, 1 ≤ (pts N Y).card ∧ (pts N Y).card ≤ 3 + cn N L M₀ M₁ P₀ Y 0 ∧
      (cn N L M₀ M₁ P₀ Y 0 = 0 → ∀ p ∈ pts N Y, p ∉ C) := by
    intro Y hY
    obtain ⟨v, hv, hp⟩ := single H N (hS Y hY)
    have hk : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
      card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
    rw [hp]
    have a1 := fb_card H v
    by_cases k0 : kd tr bag L M₀ M₁ P₀ v = 0
    · rw [k0] at hk
      exact ⟨a1.2, by omega, fun h => by omega⟩
    · exact ⟨a1.2, (fb_card' H k0).trans (Nat.le_add_right _ _), fun _ => fb_ne H k0⟩
  have hx0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y hY).one (hS Y hY)).1
  have hc : ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 ≤ 1 :=
    (sum_le_sum_of_subset (subset_univ S)).trans ((sum_cn N 0).le.trans gc0)
  have hxb : ∀ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = 0 → (45 - 45 / 41 * ((A.card : ℚ) - 1)) ≤ x Y := by
    intro Y hY h0
    obtain ⟨b1, b2, b3⟩ := hpt Y hY
    have b2 : (pts N Y).card ≤ 3 := by omega
    have b4 := (hx Y hY).one' (hS Y hY) (b3 h0)
    have b5 : pts N Y ⊆ A := fun p hp => mem_filter.2 ⟨mem_univ _, by rw [(mem_pts N).1 hp]; exact hY⟩
    have b6 := card_sdiff_add_card_eq_card b5
    have b7 := cT1 Y hY
    have b8 : ((A \ pts N Y).card : ℚ) = A.card - (pts N Y).card := by rw [← b6]; push_cast; ring
    have b9 : (cT N S Y : ℚ) ≤ (pts N Y).card * (A.card - (pts N Y).card) := by rw [← b8]; exact_mod_cast b7
    have b10 : ((pts N Y).card : ℚ) ≤ A.card := by exact_mod_cast card_le_card b5
    obtain ⟨-, -, rfl⟩ := H.ok
    clear b7 b8 b6
    generalize (A.card : ℚ) = α at *
    generalize (cT N S Y : ℚ) = τ at *
    interval_cases (pts N Y).card <;> norm_num at b4 b9 b10 ⊢ <;> linarith
  -- count
  set S0 := S.filter fun Y => cn N L M₀ M₁ P₀ Y 0 = 0 with hS0
  have e1 : S0.card + ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = S.card := by
    rw [hS0, card_filter, ← sum_add_distrib, card_eq_sum_ones]
    refine sum_congr rfl fun Y hY => ?_
    rcases cn01 Y hY with h | h <;> simp [h]
  have e2 : S0.card * (45 - 45 / 41 * ((A.card : ℚ) - 1)) ≤ ∑ Y ∈ S, x Y := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum S0 x _ fun Y hY => hxb Y (mem_filter.1 hY).1 (mem_filter.1 hY).2).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y hY _ => hx0 Y hY
  have e3 : A.card ≤ 3 * S.card + ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 := by
    rw [hcard]
    refine (sum_le_sum fun Y hY => (hpt Y hY).2.1).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, smul_eq_mul]; ring
  obtain ⟨-, -, rfl⟩ := H.ok
  push_cast
  generalize ∑ Y ∈ S, x Y = F at *
  generalize ∑ Y ∈ S, cn N L M₀ M₁ P₀ Y 0 = c at *
  have hk' : (A.card : ℚ) ≤ 18 := by exact_mod_cast (by omega : A.card ≤ 18)
  by_cases h5 : 4 ≤ S0.card
  · have h5' : (4 : ℚ) ≤ S0.card := by exact_mod_cast h5
    have := mul_le_mul_of_nonneg_right h5' (show (0 : ℚ) ≤ 45 - 45 / 41 * ((A.card : ℚ) - 1) by linarith)
    linarith
  · have h6 : S0.card = 3 := by omega
    have h7 : (A.card : ℚ) ≤ 13 := by exact_mod_cast (by omega : A.card ≤ 13)
    rw [h6] at e2
    push_cast at e2
    linarith

end

end ReflCells45
