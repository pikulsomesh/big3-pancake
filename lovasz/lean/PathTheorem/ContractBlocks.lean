import PathTheorem.ContractCounts

/-! The accounting for the Contraction Lemma of `lovasz/CYCLES.md`. -/

namespace PathTheorem

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

section Arith
variable {m b C T T₁ T₂ t : ℚ}

/-- What the cut bounds give for the singles of a block without the special part. -/
def CutA (m b C T : ℚ) : Prop :=
  (3 * b ≤ 2 * m ∧ 9 * m * b - 6 * b ^ 2 + 6 * b ≤ 2 * C + 2 * T) ∨
    23 * m ^ 2 + 18 * m ≤ 18 * C + 12 * T ∨ 16 * m ≤ C

/-- What the cut bounds give for the singles of a block with the special part. -/
def CutB (m b C T t : ℚ) : Prop :=
  (3 * b ≤ 2 * m ∧ 9 * m * b - 6 * b ^ 2 + 6 * b ≤ 2 * C + 2 * T + 2 * t) ∨
    7 * m ^ 2 ≤ 6 * C + 6 * T + 6 * t

lemma arith0 (hm : 18 ≤ m) (hb : 3 ≤ b) (h : CutA m b C 0) : 12 * m ≤ C := by
  rcases h with ⟨h1, h2⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h1)]
  · nlinarith
  · linarith

lemma arith1 (hm : 18 ≤ m) (hb : 3 ≤ b) (h : CutA m b C T) (h1 : T ≤ 12 * b) (h2 : T ≤ 12 * m) :
    6 * m + 8 ≤ C := by
  rcases h with ⟨h3, h4⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith
  · linarith

lemma arith1' (hm : 18 ≤ m) (hb : 2 ≤ b) (h : CutA m b C T) (h1 : T ≤ 12 * b) (h2 : T ≤ 12 * m) :
    8 ≤ C := by
  rcases h with ⟨h3, h4⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith
  · linarith

lemma arith2 (hm : 18 ≤ m) (hb : 3 ≤ b) (h : CutA m b C T) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (h1 : T + 3 * b ≤ 3 * b ^ 2) : 6 * m ≤ C + 2 / 7 * T := by
  rcases h with ⟨h3, h4⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith
  · linarith

lemma arith3 (hm : 18 ≤ m) (hb : 2 ≤ b) (h : CutA m b C (T₁ + T₂)) (hT : 0 ≤ T₂) (hC : 0 ≤ C)
    (h1 : T₁ ≤ 12 * b) (h2 : T₁ ≤ 12 * m) : 8 ≤ C + 2 / 7 * T₂ := by
  by_cases h5 : 28 ≤ T₂
  · linarith
  push Not at h5
  rcases h with ⟨h3, h4⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith
  · linarith

lemma arith4 (hm : 18 ≤ m) (hb : 2 ≤ b) (h : CutA m b C (T₁ + T₂))
    (h1 : T₁ ≤ 12 * b) (h2 : T₁ ≤ 12 * m) (h1' : T₂ ≤ 12 * b) (h2' : T₂ ≤ 12 * m) : 16 ≤ C := by
  rcases h with ⟨h3, h4⟩ | h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith
  · linarith

lemma arith5 (hm : 18 ≤ m) (hb : 3 ≤ b) (h : CutB m b C 0 t) (hC : 0 ≤ C) :
    6 * m ≤ C + 2 / 3 * t := by
  rcases h with ⟨h3, h4⟩ | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith

lemma arith6 (hm : 18 ≤ m) (hb : 2 ≤ b) (h : CutB m b C T t) (hC : 0 ≤ C)
    (h1 : T ≤ 12 * b) (h2 : T ≤ 12 * m) : 8 ≤ C + 2 / 3 * t := by
  by_cases h5 : 12 ≤ t
  · linarith
  push Not at h5
  rcases h with ⟨h3, h4⟩ | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 h3)]
  · nlinarith

/-- A part of size `k ≥ 3`. -/
lemma arith7 {k q L : ℚ} (hm : 18 ≤ m) (hk : k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k)
    (hL : 0 ≤ L) (hT : 0 ≤ T) (h1 : 2 * q + L + T ≤ 6 * m * k)
    (h2 : q + 3 * k ≤ 3 * k ^ 2) :
    2 / 7 * T ≤ 6 * m * (k - 2) + 4 / 3 * (L - q) := by
  rcases hk with rfl | rfl | rfl | hk
  · linarith
  · linarith
  · linarith
  · nlinarith

end Arith

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m l : ℕ} {bl : V → ℕ}
  (H : CSys τ s m l bl) (N : Normal τ)

/-- incidences of a part with triples -/
noncomputable def kY (Y : N.P) : ℕ := ∑ t, ct N Y t

/-- the single points of a block -/
noncomputable def sing (s : V) (B : Finset N.P) : Finset N.P :=
  B.filter fun Y => Y ≠ N.π s ∧ sz N Y = 1

/-- the other parts of a block, without the special one -/
noncomputable def ord (s : V) (B : Finset N.P) : Finset N.P := (B \ sing N s B).erase (N.π s)

/-- edges to the contracted set -/
noncomputable def zeta (bl : V → ℕ) (s : V) (A : Finset V) (τ : T → Finset V) : ℕ :=
  ∑ x ∈ A, (zc τ s x + 2 * bl x)

def Heavy (m l : ℕ) (bl : V → ℕ) (s : V) (B : Finset N.P) : Prop :=
  3 * (m * m) < zeta bl s (pts N (sing N s B)) τ ∨
    3 * (Fintype.card V + l) < 2 * m + 3 * (sing N s B).card + 3

/-- What a part gives to a block. -/
noncomputable def don (m l : ℕ) (bl : V → ℕ) (s : V) (Y : N.P) (B : Finset N.P) : ℚ :=
  if Y = N.π s then 2 / 3 * cS N s B + if Heavy N m l bl s B then (6 * m : ℚ) else 0
  else if sz N Y = 1 then -(6 * m - kY N Y + cT N B Y)
  else if sz N Y = 2 then if cL N Y < cQ N Y then -8 else 0
  else 2 / 7 * cT N B Y

lemma sing_star {B : Finset N.P} : N.π s ∉ sing N s B := fun h => (mem_filter.1 h).2.1 rfl

lemma s_notMem {B : Finset N.P} : s ∉ pts N (sing N s B) := fun h =>
  sing_star N ((mem_pts N).1 h)

lemma card_sing {B : Finset N.P} : (pts N (sing N s B)).card = (sing N s B).card := by
  rw [card_pts, card_eq_sum_ones]
  exact sum_congr rfl fun Y hY => (mem_filter.1 hY).2.2

lemma mem_ord {B : Finset N.P} {Y : N.P} :
    Y ∈ ord N s B ↔ Y ∈ B ∧ Y ≠ N.π s ∧ 2 ≤ sz N Y := by
  have := sz_pos N Y
  simp only [ord, sing, mem_erase, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, by by_contra h; exact h3 ⟨h2, h1, by omega⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, h1, fun h => by omega⟩

lemma card_block (B : Finset N.P) :
    B.card = (sing N s B).card + (ord N s B).card + if N.π s ∈ B then 1 else 0 := by
  have h1 := card_sdiff_add_card_eq_card (show sing N s B ⊆ B from filter_subset _ _)
  by_cases h : N.π s ∈ B
  · have h2 := card_erase_add_one (mem_sdiff.2 ⟨h, sing_star N (B := B)⟩)
    rw [ite_eq_left h]; unfold ord; omega
  · rw [ite_eq_right h, ord, erase_eq_of_notMem (fun h' => h (mem_sdiff.1 h').1)]; omega

lemma sum_block (B : Finset N.P) (f : N.P → ℚ) :
    ∑ Y ∈ B, f Y = ∑ Y ∈ sing N s B, f Y + ∑ Y ∈ ord N s B, f Y +
      if N.π s ∈ B then f (N.π s) else 0 := by
  rw [← sum_sdiff (show sing N s B ⊆ B from filter_subset _ _)]
  by_cases h : N.π s ∈ B
  · rw [ite_eq_left h, ord, ← sum_erase_add _ _ (mem_sdiff.2 ⟨h, sing_star N (B := B)⟩)]; ring
  · rw [ite_eq_right h, ord, erase_eq_of_notMem (fun h' => h (mem_sdiff.1 h').1)]; ring

include H

lemma sum_deg_le {Y : N.P} (hY : Y ≠ N.π s) : kY N Y ≤ 6 * m * sz N Y := by
  rw [kY, ← sum_deg N Y, mul_comm]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  have := H.deg x fun h => hY (by rw [← (mem_filter.1 hx).2, h])
  omega

lemma sum_deg_ge {Y : N.P} (hY : Y ≠ N.π s) : 9 * m * sz N Y ≤ 2 * kY N Y := by
  rw [kY, ← sum_deg N Y, mul_sum, mul_comm]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  have hx' : x ≠ s := fun h => hY (by rw [← (mem_filter.1 hx).2, h])
  have h1 := H.deg x hx'
  have h2 := H.zx x hx'
  have h3 := H.hlm
  omega

lemma sum_sing (B : Finset N.P) :
    ∑ Y ∈ sing N s B, don N m l bl s Y B = -(6 * m * (sing N s B).card : ℚ) + cC N B (sing N s B) := by
  have h1 : (cC N B (sing N s B) : ℚ) = ∑ Y ∈ sing N s B, ((kY N Y : ℚ) - cT N B Y) := by
    have : cC N B (sing N s B) + ∑ Y ∈ sing N s B, cT N B Y = ∑ Y ∈ sing N s B, kY N Y := by
      have e1 : ∑ Y ∈ sing N s B, cT N B Y =
        ∑ t, ∑ Y ∈ sing N s B, if In3 N B t then ct N Y t else 0 := sum_comm
      have e2 : ∑ Y ∈ sing N s B, kY N Y = ∑ t, ∑ Y ∈ sing N s B, ct N Y t := sum_comm
      rw [e1, e2, cC, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : In3 N B t <;> simp [h]
    rw [sum_sub_distrib, eq_sub_iff_add_eq]
    exact_mod_cast this
  rw [h1, sum_congr rfl (g := fun Y => -(6 * m : ℚ) + ((kY N Y : ℚ) - cT N B Y)) (fun Y hY => ?_),
    sum_add_distrib, sum_const, nsmul_eq_mul]
  · ring
  · obtain ⟨-, h2, h3⟩ := mem_filter.1 hY
    rw [don, ite_eq_right h2, ite_eq_left h3]; ring

lemma don_ord {B : Finset N.P} {Y : N.P} (hY : Y ∈ ord N s B) : -8 ≤ don N m l bl s Y B := by
  obtain ⟨-, h1, h2⟩ := (mem_ord N).1 hY
  rw [don, ite_eq_right h1, ite_eq_right (by omega)]
  split_ifs
  · norm_num
  · norm_num
  · have : (0 : ℚ) ≤ cT N B Y := by positivity
    linarith

lemma don_big {B : Finset N.P} {Y : N.P} (hY : Y ∈ ord N s B) (h : 3 ≤ sz N Y) :
    don N m l bl s Y B = 2 / 7 * cT N B Y := by
  obtain ⟨-, h1, h2⟩ := (mem_ord N).1 hY
  rw [don, ite_eq_right h1, ite_eq_right (by omega), ite_eq_right (by omega)]

lemma cut_basic (B : Finset N.P) :
    (3 * (sing N s B).card ≤ 2 * m → 9 * (m * (sing N s B).card) + 6 * (sing N s B).card ≤
      2 * cC N B (sing N s B) + 2 * ∑ Y ∈ ord N s B, cT N B Y + 2 * cS N s B +
        6 * ((sing N s B).card * (sing N s B).card)) ∧
    (2 * m ≤ 3 * (sing N s B).card →
      2 * m + 3 * (sing N s B).card + 3 ≤ 3 * (Fintype.card V + l) →
      16 * (m * m) ≤ 6 * cC N B (sing N s B) + 6 * ∑ Y ∈ ord N s B, cT N B Y + 6 * cS N s B +
        3 * zeta bl s (pts N (sing N s B)) τ) := by
  have h1 := cutS H.card3 N (s := s) (B := B) (S := sing N s B) (sing_star N)
  change _ ≤ _ + 2 * ∑ Y ∈ ord N s B, cT N B Y + _ + _ at h1
  have hs := s_notMem (s := s) N (B := B)
  have h2 : zeta bl s (pts N (sing N s B)) τ =
      ∑ x ∈ pts N (sing N s B), zc τ s x + 2 * ∑ x ∈ pts N (sing N s B), bl x := by
    rw [zeta, sum_add_distrib, mul_sum]
  constructor
  · intro _
    have h3 := H.c1 _ hs
    rw [card_sing] at h3
    have h4 : zeta bl s (pts N (sing N s B)) τ ≤ (sing N s B).card * (6 * l) := by
      rw [← card_sing N]
      exact sum_le_card_nsmul _ _ _ fun x hx => H.zx x fun h => hs (h ▸ hx)
    have h5 : (sing N s B).card * (6 * l) ≤ (sing N s B).card * (3 * m) :=
      Nat.mul_le_mul_left _ (by have := H.hlm; omega)
    have h6 : (sing N s B).card * (3 * m) = 3 * (m * (sing N s B).card) := by ring
    omega
  · intro h3 h4
    have h5 := H.c2 _ hs (by rwa [card_sing]) (by rwa [card_sing])
    omega

lemma cutA {B : Finset N.P} (hB : N.π s ∉ B) :
    CutA m (sing N s B).card (cC N B (sing N s B)) (∑ Y ∈ ord N s B, cT N B Y : ℕ) := by
  obtain ⟨h1, h2⟩ := cut_basic H N B
  have h0 := cS_zero (s := s) N hB
  have h3 := z_le_C (s := s) N (S := sing N s B) hB
  have hs := s_notMem (s := s) N (B := B)
  have h4 := H.blsum _ hs
  have h5 : zeta bl s (pts N (sing N s B)) τ =
      ∑ x ∈ pts N (sing N s B), zc τ s x + 2 * ∑ x ∈ pts N (sing N s B), bl x := by
    rw [zeta, sum_add_distrib, mul_sum]
  rw [h0] at h1 h2
  have hm := H.hm
  have hl := H.hl
  have hlm := H.hlm
  set b := (sing N s B).card
  set C := cC N B (sing N s B)
  set U := ∑ Y ∈ ord N s B, cT N B Y
  have hmq : (18 : ℚ) ≤ m := by exact_mod_cast hm
  have hlq : (2 : ℚ) ≤ l := by exact_mod_cast hl
  have hlmq : 2 * (l : ℚ) ≤ m := by exact_mod_cast hlm
  by_cases c1 : 3 * b ≤ 2 * m
  · left
    have h6 := h1 c1
    refine ⟨by exact_mod_cast c1, ?_⟩
    have h6' : (9 * (m * b) + 6 * b : ℚ) ≤ 2 * C + 2 * U + 6 * (b * b) := by exact_mod_cast h6
    linarith
  right
  by_cases c2 : 2 * m + 3 * b + 3 ≤ 3 * (Fintype.card V + l)
  · left
    have h6 := h2 (by omega) c2
    have h7 : 16 * (m * m) + 18 * l ≤ 9 * C + 6 * U + 18 * (l * l) := by omega
    have h7' : (16 * (m * m) + 18 * l : ℚ) ≤ 9 * C + 6 * U + 18 * (l * l) := by exact_mod_cast h7
    nlinarith
  · right
    have h6 := H.c3 _ hs
    rw [card_sing] at h6
    change _ ≤ zeta bl s (pts N (sing N s B)) τ + _ at h6
    have h7 : 12 * (l * m) + 6 * l + 6 * (l * b) + 12 * l ≤ C + 6 * (l * l) +
      6 * (l * (Fintype.card V + l)) := by change _ + 6 * (l * b) + _ ≤ _ at h6; omega
    have h7' : (12 * (l * m) + 6 * l + 6 * (l * b) + 12 * l : ℚ) ≤ C + 6 * (l * l) +
      6 * (l * (Fintype.card V + l)) := by exact_mod_cast h7
    have c2' : (3 * (Fintype.card V + l) + 1 : ℚ) ≤ 2 * m + 3 * b + 3 := by
      exact_mod_cast (by omega : 3 * (Fintype.card V + l) + 1 ≤ 2 * m + 3 * b + 3)
    have h8 := mul_le_mul_of_nonneg_left c2' (show (0 : ℚ) ≤ 2 * l by linarith)
    nlinarith [mul_nonneg (sub_nonneg.2 hlq) (sub_nonneg.2 hlmq)]

lemma cutB {B : Finset N.P} (hB : ¬ Heavy N m l bl s B) :
    CutB m (sing N s B).card (cC N B (sing N s B)) (∑ Y ∈ ord N s B, cT N B Y : ℕ) (cS N s B) := by
  obtain ⟨h1, h2⟩ := cut_basic H N B
  unfold Heavy at hB
  push Not at hB
  by_cases c1 : 3 * (sing N s B).card ≤ 2 * m
  · left
    have h6 := h1 c1
    refine ⟨by exact_mod_cast c1, ?_⟩
    have h6' : (9 * (m * (sing N s B).card) + 6 * (sing N s B).card : ℚ) ≤
      2 * cC N B (sing N s B) + 2 * (∑ Y ∈ ord N s B, cT N B Y : ℕ) + 2 * cS N s B +
        6 * ((sing N s B).card * (sing N s B).card) := by exact_mod_cast h6
    linarith
  · right
    have h6 := h2 (by omega) hB.2
    have h7 : 7 * (m * m) ≤ 6 * cC N B (sing N s B) + 6 * ∑ Y ∈ ord N s B, cT N B Y +
      6 * cS N s B := by have := hB.1; omega
    have h7' : (7 * (m * m) : ℚ) ≤ 6 * cC N B (sing N s B) + 6 * (∑ Y ∈ ord N s B, cT N B Y : ℕ) +
      6 * cS N s B := by exact_mod_cast h7
    linarith

lemma T_deg {Y : N.P} (B : Finset N.P) : cT N B Y ≤ kY N Y := by
  refine sum_le_sum fun t _ => ?_
  split_ifs <;> omega

/-- The two bounds for the triples of a block at a pair. -/
lemma T_pair {B : Finset N.P} {Y : N.P} (hY : Y ∈ ord N s B) (h2 : sz N Y = 2) (Y' : N.P)
    (hB : ∀ X ∈ B, X ∈ sing N s B ∨ X = Y ∨ X = Y') :
    (cT N B Y : ℚ) ≤ 12 * (sing N s B).card ∧ (cT N B Y : ℚ) ≤ 12 * m := by
  obtain ⟨-, h1, -⟩ := (mem_ord N).1 hY
  have h3 := T_le H.card3 N H.codeg (sing_star N) h1 (fun h => by
    have := (mem_filter.1 h).2.2; omega) hB
  have h4 := (T_deg H N B).trans (sum_deg_le H N h1)
  rw [card_sing, h2] at h3
  rw [h2] at h4
  constructor
  · exact_mod_cast (by omega : cT N B Y ≤ 12 * (sing N s B).card)
  · exact_mod_cast (by omega : cT N B Y ≤ 12 * m)

lemma mem_block {B : Finset N.P} {X : N.P} (hX : X ∈ B) :
    X ∈ sing N s B ∨ X ∈ ord N s B ∨ X = N.π s := by
  by_cases h : X = N.π s
  · exact Or.inr (Or.inr h)
  have := sz_pos N X
  by_cases h1 : sz N X = 1
  · exact Or.inl (mem_filter.2 ⟨hX, h, h1⟩)
  · exact Or.inr (Or.inl ((mem_ord N).2 ⟨hX, h, by omega⟩))

/-- Every block is paid: without the special part. -/
lemma block_plain {B : Finset N.P} (hs : N.π s ∉ B) (h3 : 3 ≤ B.card) :
    0 ≤ (6 * m * wt B.card : ℚ) + ∑ Y ∈ B, don N m l bl s Y B := by
  have hc := card_block (s := s) N B
  have hsum := sum_block (s := s) N B fun Y => don N m l bl s Y B
  have hcut := cutA H N hs
  have hmq : (18 : ℚ) ≤ m := by exact_mod_cast H.hm
  rw [ite_eq_right hs] at hc hsum
  rw [hsum, sum_sing H N B, hc, add_zero, add_zero]
  have hC : (0 : ℚ) ≤ cC N B (sing N s B) := by positivity
  have hmem : ∀ X ∈ B, X ∈ sing N s B ∨ X ∈ ord N s B := fun X hX =>
    (mem_block H N hX).imp id fun h => h.resolve_right fun h => hs (h ▸ hX)
  have hord := card_nsmul_le_sum (ord N s B) (fun Y => don N m l bl s Y B) (-8)
    (fun Y hY => don_ord H N hY)
  rw [nsmul_eq_mul] at hord
  have key : ∀ e : ℚ, e ≤ wt ((sing N s B).card + (ord N s B).card) →
      6 * (m : ℚ) * e ≤ 6 * m * wt ((sing N s B).card + (ord N s B).card) := fun e he =>
    mul_le_mul_of_nonneg_left he (by positivity)
  rw [hc] at h3
  rcases (by omega : (ord N s B).card = 0 ∨ (ord N s B).card = 1 ∨ (ord N s B).card = 2 ∨
    3 ≤ (ord N s B).card) with hj | hj | hj | hj
  · rw [card_eq_zero] at hj
    rw [hj] at hcut h3 ⊢
    simp only [card_empty, sum_empty, Nat.cast_zero, add_zero] at hcut h3 ⊢
    have h4 := arith0 hmq (by exact_mod_cast h3) hcut
    have h5 : ((sing N s B).card - 2 : ℚ) ≤ wt (sing N s B).card := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by unfold wt; omega : (sing N s B).card ≤ wt (sing N s B).card + 2)
    have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℚ) ≤ 6 * m by positivity)
    linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 hj
    have hYo : Y ∈ ord N s B := by rw [hY]; simp
    rw [hY, sum_singleton] at hcut
    rw [hY, sum_singleton, card_singleton]
    rw [hY, card_singleton] at key h3
    have hB1 : ∀ X ∈ B, X ∈ sing N s B ∨ X = Y := fun X hX => (hmem X hX).imp id fun h => by
      rw [hY] at h; exact mem_singleton.1 h
    have hsz := ((mem_ord N).1 hYo).2.2
    have hd := don_ord H N hYo
    by_cases hb : 3 ≤ (sing N s B).card
    · have h6 := key ((sing N s B).card - 1) (by
        rw [sub_le_iff_le_add]
        exact_mod_cast (by unfold wt; omega : (sing N s B).card ≤ wt ((sing N s B).card + 1) + 1))
      have hbq : (3 : ℚ) ≤ (sing N s B).card := by exact_mod_cast hb
      by_cases h2 : sz N Y = 2
      · obtain ⟨k1, k2⟩ := T_pair H N hYo h2 Y fun X hX => (hB1 X hX).imp id Or.inl
        have := arith1 hmq hbq hcut k1 k2
        linarith
      · rw [don_big H N hYo (by omega)]
        have h7 := (Nat.add_le_add_right (T_le' H.card3 N hB1) _).trans
          (pairs_le H.codeg (s_notMem (s := s) N (B := B)))
        rw [card_sing] at h7
        have h8 : (cT N B Y + 3 * (sing N s B).card : ℚ) ≤ 3 * (sing N s B).card ^ 2 := by
          rw [sq]; exact_mod_cast h7
        have := arith2 hmq hbq hcut (by positivity) hC h8
        linarith
    · have hb2 : (sing N s B).card = 2 := by omega
      have h6 := key 2 (by rw [hb2]; norm_num [wt])
      rw [hb2] at hcut h6 ⊢
      push_cast at hcut ⊢
      by_cases h2 : sz N Y = 2
      · obtain ⟨k1, k2⟩ := T_pair H N hYo h2 Y fun X hX => (hB1 X hX).imp id Or.inl
        rw [hb2] at k1
        have := arith1' hmq le_rfl hcut (by exact_mod_cast k1) k2
        push_cast at h6
        linarith
      · rw [don_big H N hYo (by omega)]
        have : (0 : ℚ) ≤ cT N B Y := by positivity
        push_cast at h6
        linarith
  · obtain ⟨Y₁, Y₂, hne, hY⟩ := card_eq_two.1 hj
    have hY1 : Y₁ ∈ ord N s B := by rw [hY]; simp
    have hY2 : Y₂ ∈ ord N s B := by rw [hY]; simp
    rw [hY, sum_pair hne] at hord hcut
    rw [hY, sum_pair hne, card_pair hne]
    rw [hY, card_pair hne] at key h3
    rw [card_pair hne] at hord
    push_cast at hord hcut
    have hB1 : ∀ X ∈ B, X ∈ sing N s B ∨ X = Y₁ ∨ X = Y₂ := fun X hX => (hmem X hX).imp id fun h => by
      rw [hY] at h; simpa using h
    have hB2 : ∀ X ∈ B, X ∈ sing N s B ∨ X = Y₂ ∨ X = Y₁ := fun X hX => (hB1 X hX).imp id Or.symm
    have s1 := ((mem_ord N).1 hY1).2.2
    have s2 := ((mem_ord N).1 hY2).2.2
    by_cases hb : 2 ≤ (sing N s B).card
    · have hbq : (2 : ℚ) ≤ (sing N s B).card := by exact_mod_cast hb
      have h6 := key (sing N s B).card (by
        exact_mod_cast (by unfold wt; omega : (sing N s B).card ≤ wt ((sing N s B).card + 2)))
      have T1 : (0 : ℚ) ≤ cT N B Y₁ := by positivity
      have T2 : (0 : ℚ) ≤ cT N B Y₂ := by positivity
      have d1 := don_ord H N hY1
      have d2 := don_ord H N hY2
      by_cases e1 : sz N Y₁ = 2 <;> by_cases e2 : sz N Y₂ = 2
      · obtain ⟨k1, k2⟩ := T_pair H N hY1 e1 Y₂ hB1
        obtain ⟨k3, k4⟩ := T_pair H N hY2 e2 Y₁ hB2
        have := arith4 hmq hbq hcut k1 k2 k3 k4
        linarith
      · obtain ⟨k1, k2⟩ := T_pair H N hY1 e1 Y₂ hB1
        rw [don_big H N hY2 (by omega)]
        have := arith3 hmq hbq hcut T2 hC k1 k2
        linarith
      · obtain ⟨k1, k2⟩ := T_pair H N hY2 e2 Y₁ hB2
        rw [don_big H N hY1 (by omega)]
        rw [add_comm (cT N B Y₁ : ℚ)] at hcut
        have := arith3 hmq hbq hcut T1 hC k1 k2
        linarith
      · rw [don_big H N hY1 (by omega), don_big H N hY2 (by omega)]
        linarith
    · have hb1 : (sing N s B).card = 1 := by omega
      have h6 := key 2 (by rw [hb1]; norm_num [wt])
      rw [hb1] at h6 ⊢
      push_cast at h6 ⊢
      linarith
  · have h6 := key ((sing N s B).card + (ord N s B).card - 2) (by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by unfold wt; omega : (sing N s B).card + (ord N s B).card ≤
        wt ((sing N s B).card + (ord N s B).card) + 2))
    have hjq : (3 : ℚ) ≤ (ord N s B).card := by exact_mod_cast hj
    nlinarith

/-- Every block is paid: with the special part. -/
lemma block_star {B : Finset N.P} (hs : N.π s ∈ B) (h3 : 3 ≤ B.card) :
    0 ≤ (6 * m * wt B.card : ℚ) + ∑ Y ∈ B, don N m l bl s Y B := by
  have hc := card_block (s := s) N B
  have hsum := sum_block (s := s) N B fun Y => don N m l bl s Y B
  have hmq : (18 : ℚ) ≤ m := by exact_mod_cast H.hm
  rw [ite_eq_left hs] at hc hsum
  rw [hsum, sum_sing H N B, hc]
  have hC : (0 : ℚ) ≤ cC N B (sing N s B) := by positivity
  have ht : (0 : ℚ) ≤ cS N s B := by positivity
  have hd0 : don N m l bl s (N.π s) B = 2 / 3 * cS N s B +
      if Heavy N m l bl s B then (6 * m : ℚ) else 0 := by rw [don, ite_eq_left rfl]
  have hd0' : 0 ≤ don N m l bl s (N.π s) B := by
    rw [hd0]; split_ifs <;> positivity
  have hord := card_nsmul_le_sum (ord N s B) (fun Y => don N m l bl s Y B) (-8)
    (fun Y hY => don_ord H N hY)
  rw [nsmul_eq_mul] at hord
  have key : ∀ e : ℚ, e ≤ wt ((sing N s B).card + (ord N s B).card + 1) →
      6 * (m : ℚ) * e ≤ 6 * m * wt ((sing N s B).card + (ord N s B).card + 1) := fun e he =>
    mul_le_mul_of_nonneg_left he (by positivity)
  rw [hc] at h3
  rcases (by omega : (ord N s B).card = 0 ∨ (ord N s B).card = 1 ∨
    2 ≤ (ord N s B).card) with hj | hj | hj
  · rw [card_eq_zero] at hj
    rw [hj] at h3 key ⊢
    simp only [card_empty, sum_empty, add_zero] at h3 key ⊢
    by_cases hb : 3 ≤ (sing N s B).card
    · have h6 := key ((sing N s B).card - 1) (by
        rw [sub_le_iff_le_add]
        exact_mod_cast (by unfold wt; omega : (sing N s B).card ≤ wt ((sing N s B).card + 1) + 1))
      have hbq : (3 : ℚ) ≤ (sing N s B).card := by exact_mod_cast hb
      by_cases hh : Heavy N m l bl s B
      · rw [hd0, ite_eq_left hh]; linarith
      · have hcut := cutB H N hh
        rw [hj, sum_empty, Nat.cast_zero] at hcut
        have := arith5 hmq hbq hcut hC
        rw [hd0, ite_eq_right hh]; linarith
    · have hb2 : (sing N s B).card = 2 := by omega
      have h6 := key 2 (by rw [hb2]; norm_num [wt])
      rw [hb2] at h6 ⊢
      push_cast at h6 ⊢
      linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 hj
    have hYo : Y ∈ ord N s B := by rw [hY]; simp
    rw [hY, sum_singleton, card_singleton]
    rw [hY, card_singleton] at key h3
    have hB1 : ∀ X ∈ B, X ∈ sing N s B ∨ X = Y ∨ X = N.π s := fun X hX =>
      (mem_block H N hX).imp id fun h => h.imp (fun h => by rw [hY] at h; exact mem_singleton.1 h) id
    have hsz := ((mem_ord N).1 hYo).2.2
    have hd := don_ord H N hYo
    by_cases hb : 2 ≤ (sing N s B).card
    · have hbq : (2 : ℚ) ≤ (sing N s B).card := by exact_mod_cast hb
      have h6 := key (sing N s B).card (by
        exact_mod_cast (by unfold wt; omega : (sing N s B).card ≤ wt ((sing N s B).card + 1 + 1)))
      by_cases h2 : sz N Y = 2
      · by_cases hh : Heavy N m l bl s B
        · rw [hd0, ite_eq_left hh]; linarith
        · have hcut := cutB H N hh
          rw [hY, sum_singleton] at hcut
          obtain ⟨k1, k2⟩ := T_pair H N hYo h2 _ hB1
          have := arith6 hmq hbq hcut hC k1 k2
          rw [hd0, ite_eq_right hh]; linarith
      · rw [don_big H N hYo (by omega)]
        have : (0 : ℚ) ≤ cT N B Y := by positivity
        linarith
    · have hb1 : (sing N s B).card = 1 := by omega
      have h6 := key 2 (by rw [hb1]; norm_num [wt])
      rw [hb1] at h6 ⊢
      push_cast at h6 ⊢
      linarith
  · have h6 := key ((sing N s B).card + (ord N s B).card - 1) (by
      rw [sub_le_iff_le_add]
      exact_mod_cast (by unfold wt; omega : (sing N s B).card + (ord N s B).card ≤
        wt ((sing N s B).card + (ord N s B).card + 1) + 1))
    have hjq : (2 : ℚ) ≤ (ord N s B).card := by exact_mod_cast hj
    nlinarith

end PathTheorem
