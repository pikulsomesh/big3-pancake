import BagTree.Count

/-! The account behind `MANY_NEIGHBOURS.md`, for an abstract system of triples: if there is
no tree, then the huge parts satisfy an inequality. There is no condition on the neighbours of a point in small bags. -/

namespace Dense

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

/-- A system of triples (lines) whose vertices (bags) stand for one to four points. A point is on
`m` lines; a vertex loses at most `n` lines for each of its points; two vertices have at most 16
common triples. -/
structure SysN {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (m n : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 1000000 ≤ m
  hn : 20000 * n ≤ m
  w14 : ∀ x, 1 ≤ w x ∧ w x ≤ 4
  deg_le : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ m * w x
  deg_ge : ∀ x, m * w x ≤ (univ.filter fun t => x ∈ τ t).card + n * w x
  cod : ∀ x y, x ≠ y → (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 16
  tot : m ≤ 25 * Fintype.card V
  cut : ∀ A : Finset V, m ≤ 100 * A.card → m ≤ 100 * Aᶜ.card →
    1000 * m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n : ℕ}

section
variable (H : SysN τ w m n) (N : Normal τ)

/-- Huge parts: many triples have two vertices in the part. -/
def Hg (m : ℕ) (Y : N.P) : Prop := 3 ≤ sz N Y ∧ m * (sz N Y - 2) < 5 * cQ N Y

/-- The parts with one point and in no block of three or more parts. -/
def Z0 (w : V → ℕ) (Y : N.P) : Prop :=
  sz N Y = 1 ∧ (∀ x, N.π x = Y → w x = 1) ∧ ∀ B ∈ big N, Y ∉ B

/-- What is left at a part after the payments. -/
noncomputable def keep (w : V → ℕ) (m n : ℕ) (Y : N.P) : ℚ :=
  if Hg N m Y then (sz N Y : ℚ) - 2 + (1 + 2 * n / m) * ((cL N Y : ℚ) / m - (cQ N Y : ℚ) / m) -
    (tt N Y : ℚ) / m / 100
  else (if Z0 N w Y then 0 else 2 / 5 * ((cL N Y : ℚ) / m)) + (cQ N Y : ℚ) / m

/-- the term of a part, without its blocks -/
noncomputable def gN (m n : ℕ) (Y : N.P) : ℚ :=
  (sz N Y : ℚ) - 2 + (1 + 2 * n / m) * ((cL N Y : ℚ) / m - (cQ N Y : ℚ) / m)

/-- What a part gives to a block. -/
structure ShN (m : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (((∑ t, ct N Y t : ℕ) : ℚ) / m - (cT N B Y : ℚ) / m) ≤ 8 * x ∧
    ((cT N B Y : ℚ) / m ≤ 1 / 20 → 1 / 2 ≤ x)
  two : sz N Y = 2 → 199 / 200 ≤ x
  three : 3 ≤ sz N Y → 1 + ((cT N B Y : ℚ) / m) / 100 ≤ x

include H

lemma degP_le (Y : N.P) : ∑ t, ct N Y t ≤ 4 * m * sz N Y := by
  rw [← sum_deg N Y, sz, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => (H.deg_le x).trans ?_
  have := Nat.mul_le_mul_left m (H.w14 x).2
  omega

lemma q_cod (Y : N.P) : 2 * cQ N Y ≤ sz N Y * ((sz N Y - 1) * 16) := by
  refine (two_q_le H.card3 N Y).trans ?_
  rw [sz, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← card_erase_of_mem hx, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm

/-- The numbers of a part. -/
lemma part_N (Y : N.P) :
    (((∑ t, ct N Y t : ℕ) : ℚ) / m = 2 * ((cQ N Y : ℚ) / m) + 3 * ((cE N Y : ℚ) / m) +
      (cL N Y : ℚ) / m + (tt N Y : ℚ) / m) ∧
    ((∑ t, ct N Y t : ℕ) : ℚ) / m ≤ 4 * sz N Y := by
  have hM : (0 : ℚ) < m := by have := H.hm; exact_mod_cast (by omega : 0 < m)
  refine ⟨?_, ?_⟩
  · rw [split_deg H.card3 N Y]
    simp only [tt]; push_cast; ring
  · rw [div_le_iff₀ hM]
    have := degP_le H N Y
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 4 * m * sz N Y := by exact_mod_cast this
    linarith

/-- Every part pays the blocks that contain it. -/
lemma exists_shareN (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gN N m n Y + ((big N).filter fun B => Y ∈ B).card - keep N w m n Y ∧
    ∀ B, ShN N m B Y (x B) := by
  obtain ⟨h1, h2⟩ := part_N H N Y
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  have hT : ((tt N Y : ℚ) / m) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((cT N B Y : ℚ) / m) := by
    rw [tt_eq', ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
  have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / m := by positivity
  have hE : (0 : ℚ) ≤ (cE N Y : ℚ) / m := by positivity
  have hθ : (0 : ℚ) ≤ 2 * n / m := by positivity
  have hθ' : (2 * n / m : ℚ) ≤ 1 / 10000 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    have : (20000 * n : ℚ) ≤ m := by exact_mod_cast H.hn
    linarith
  have hθL := mul_nonneg hθ hL
  rw [gN, keep]
  have hZB : ∀ {Y}, Z0 N w Y → ((big N).filter fun B => Y ∈ B) = ∅ := fun {Y} h =>
    filter_eq_empty_iff.2 fun B hB => h.2.2 B hB
  have hSn : ((big N).filter fun B => Y ∈ B) = ∅ → ∀ B ∈ big N, Y ∉ B := fun h B hB hY => by
    have : B ∈ (big N).filter fun B => Y ∈ B := mem_filter.2 ⟨hB, hY⟩
    rw [h] at this; simp at this
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hh : ¬ Hg N m Y := fun h' => by have := h'.1; omega
    rw [ite_eq_right hh]
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    obtain ⟨y, rfl⟩ := N.surj Y
    have hY : univ.filter (fun x => N.π x = N.π y) = {y} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h' => one_inj N h h', fun h' => h' ▸ rfl⟩
    have hdeg := sum_deg N (N.π y)
    rw [hY, sum_singleton] at hdeg
    have k1 := H.deg_le y
    have k2 := H.deg_ge y
    rw [hdeg] at k1 k2
    have hZ : w y = 1 → 𝓢 = ∅ → Z0 N w (N.π y) := fun h3 h4 =>
      ⟨h, fun x hx => by rw [one_inj N h hx, h3], hSn h4⟩
    set Δ := ∑ t, ct N (N.π y) t
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, add_zero,
      sub_zero] at h1 ⊢
    have w1 : (1 : ℚ) ≤ w y := by exact_mod_cast (H.w14 y).1
    have w4 : (w y : ℚ) ≤ 4 := by exact_mod_cast (H.w14 y).2
    have w0 : (0 : ℚ) < w y := by linarith
    have k1' : (Δ : ℚ) / m ≤ w y := by
      rw [div_le_iff₀ hM]
      have : (Δ : ℚ) ≤ m * w y := by exact_mod_cast k1
      linarith
    have hΔ : (0 : ℚ) ≤ (Δ : ℚ) / m := by positivity
    have k2' : (1 - 2 * n / m / 2) * (w y : ℚ) ≤ (Δ : ℚ) / m := by
      rw [le_div_iff₀ hM]
      have : (m * w y : ℚ) ≤ Δ + n * w y := by exact_mod_cast k2
      have e : (1 - 2 * n / m / 2) * (w y : ℚ) * m = m * w y - n * w y := by field_simp
      rw [e]; linarith
    have hcT : ∀ B, (0 : ℚ) ≤ (cT N B (N.π y) : ℚ) / m ∧
        (cT N B (N.π y) : ℚ) / m ≤ (Δ : ℚ) / m := fun B => ⟨by positivity, by
      gcongr; exact_mod_cast cT_le_deg N B _⟩
    have k3 : (99 / 100 : ℚ) * w y ≤ (Δ : ℚ) / m := by
      refine le_trans ?_ k2'
      gcongr; linarith
    rcases (by omega : 𝓢.card = 0 ∨ 𝓢.card = 1 ∨ 2 ≤ 𝓢.card) with h6 | h6 | h6
    · rw [card_eq_zero] at h6
      refine ⟨fun B => (Δ : ℚ) / m, ?_, fun B => ⟨fun _ => ⟨hΔ, by linarith [(hcT B).1],
        fun _ => by linarith⟩, by omega, by omega⟩⟩
      rw [h6, sum_empty] at hT ⊢
      rw [card_empty]; push_cast
      rw [hT, add_zero] at h1
      rcases (by have := (H.w14 y).1; omega : w y = 1 ∨ 2 ≤ w y) with h7 | h7
      · rw [ite_eq_left (hZ h7 h6), ← h1]
        rw [h7, Nat.cast_one, mul_one] at k2'
        nlinarith
      · have h7 : (2 : ℚ) ≤ w y := by exact_mod_cast h7
        have : (if Z0 N w (N.π y) then (0 : ℚ) else 2 / 5 * ((cL N (N.π y) : ℚ) / m)) ≤
            2 / 5 * ((cL N (N.π y) : ℚ) / m) := by split_ifs <;> linarith
        linarith
    · have hne : ¬ Z0 N w (N.π y) := fun h' => by
        have := hZB h'
        change 𝓢 = ∅ at this
        rw [this, card_empty] at h6; omega
      rw [ite_eq_right hne]
      obtain ⟨B₀, hB₀⟩ := card_eq_one.1 h6
      refine ⟨fun B => 3 / 5 * ((Δ : ℚ) / m - (cT N B (N.π y) : ℚ) / m), ?_, fun B => ⟨fun _ =>
        ⟨by linarith [(hcT B).2], by linarith [(hcT B).2], fun _ => by linarith⟩, by omega,
          by omega⟩⟩
      rw [hB₀, sum_singleton] at hT ⊢
      rw [card_singleton]; push_cast
      linarith
    · have hne : ¬ Z0 N w (N.π y) := fun h' => by
        have := hZB h'
        change 𝓢 = ∅ at this
        rw [this, card_empty] at h6; omega
      rw [ite_eq_right hne]
      refine ⟨fun B => 1 / 2, ?_, fun B => ⟨fun _ => ⟨by norm_num, by linarith [(hcT B).1],
        fun _ => le_rfl⟩, by omega, by omega⟩⟩
      rw [sum_const, nsmul_eq_mul]
      have h6 : (2 : ℚ) ≤ 𝓢.card := by exact_mod_cast h6
      linarith
  · have hh : ¬ Hg N m Y := fun h' => by have := h'.1; omega
    have hne : ¬ Z0 N w Y := fun h' => by have := h'.1; omega
    rw [ite_eq_right hh, ite_eq_right hne]
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have h3 := q_cod H N Y
    rw [h] at h3
    have h4 : (cQ N Y : ℚ) / m ≤ 16 / 1000000 := by
      rw [div_le_iff₀ hM]
      have : (cQ N Y : ℚ) ≤ 16 := by exact_mod_cast (by omega : cQ N Y ≤ 16)
      linarith
    refine ⟨fun B => 199 / 200, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 ⊢
    rw [sum_const, nsmul_eq_mul]
    have hθQ : (2 * n / m : ℚ) * ((cQ N Y : ℚ) / m) ≤ 1 * ((cQ N Y : ℚ) / m) := by
      gcongr; linarith
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      obtain ⟨y, rfl⟩ := N.surj Y
      have k1 := H.deg_ge y
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
        rw [← sum_deg N (N.π y)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      have k3 : m ≤ 2 * ∑ t, ct N (N.π y) t := by
        have : m * 1 ≤ m * w y := Nat.mul_le_mul_left _ (H.w14 y).1
        have := H.hm
        have := Nat.mul_le_mul_left n (H.w14 y).2
        have := H.hn
        omega
      have k4 : (1 / 2 : ℚ) ≤ ((∑ t, ct N (N.π y) t : ℕ) : ℚ) / m := by
        rw [le_div_iff₀ hM]
        have : (m : ℚ) ≤ 2 * (∑ t, ct N (N.π y) t : ℕ) := by exact_mod_cast k3
        linarith
      linarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      linarith
  · have hne : ¬ Z0 N w Y := fun h' => by have := h'.1; omega
    refine ⟨fun B => 1 + ((cT N B Y : ℚ) / m) / 100, ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul]
    split_ifs with hh
    · linarith
    have h5 : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h
    have h6 : 5 * ((cQ N Y : ℚ) / m) ≤ sz N Y - 2 := by
      have h7 : 5 * cQ N Y ≤ m * (sz N Y - 2) := not_lt.1 fun h' => hh ⟨h, h'⟩
      have h8 : ((sz N Y - 2 : ℕ) : ℚ) = sz N Y - 2 := by rw [Nat.cast_sub (by omega)]; simp
      have : (5 * cQ N Y : ℚ) ≤ m * (sz N Y - 2) := by rw [← h8]; exact_mod_cast h7
      rw [← mul_div_assoc, div_le_iff₀ hM]; linarith
    have hθQ : (2 * n / m : ℚ) * ((cQ N Y : ℚ) / m) ≤ 1 / 10000 * ((cQ N Y : ℚ) / m) := by
      gcongr
    linarith

/-- The block triples at a single vertex. -/
lemma cT_small {B : Finset N.P} (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    {y : V} (hy : sz N (N.π y) = 1) : cT N B (N.π y) ≤
      (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card * 16 := by
  set A := univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2 with hA
  have h1 : cT N B (N.π y) ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card := by
    simp only [cT, card_filter]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    by_cases h : In3 N B t
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h]
    by_cases hyt : N.π y ∈ im N t
    swap
    · rw [ct_zero N hyt]; exact Nat.zero_le _
    rw [ct_one H.card3 N hyt h.1]
    obtain ⟨y', hy', hyy⟩ := (mem_im N).1 hyt
    obtain rfl := one_inj N hy hyy
    have h4 : ((im N t).erase (N.π y')).card = 2 := by rw [card_erase_of_mem hyt, h.1]
    obtain ⟨Y₁, Y₂, hne, he⟩ := card_eq_two.1 h4
    obtain ⟨W, hW, hW2⟩ : ∃ W ∈ (im N t).erase (N.π y'), sz N W ≤ 2 := by
      by_contra hcon
      push Not at hcon
      have m1 : Y₁ ∈ (im N t).erase (N.π y') := by rw [he]; simp
      have m2 : Y₂ ∈ (im N t).erase (N.π y') := by rw [he]; simp
      exact hne (hone _ (h.2 (mem_of_mem_erase m1)) _ (h.2 (mem_of_mem_erase m2)) (hcon _ m1)
        (hcon _ m2))
    obtain ⟨hWy, hWt⟩ := mem_erase.1 hW
    obtain ⟨x, hx, rfl⟩ := (mem_im N).1 hWt
    refine le_trans ?_ (single_le_sum (f := fun x => if y' ∈ τ t ∧ x ∈ τ t then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨fun h' => hWy (by rw [h']),
        mem_filter.2 ⟨mem_univ _, h.2 hWt, hW2⟩⟩))
    exact le_of_eq (ite_eq_left ⟨hy', hx⟩).symm
  refine h1.trans ?_
  refine (sum_le_card_nsmul _ _ 16 fun x hx => H.cod y x (ne_of_mem_erase hx).symm).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

/-- **The blocks are paid**, up to exceptional blocks. -/
lemma pay_N {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShN N m B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if ExcO N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨
        wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hδ2 : (B.card : ℚ) - wt B.card ≤ 2 := by
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hcT0 : ∀ Y, (0 : ℚ) ≤ (cT N B Y : ℚ) / m := fun Y => by positivity
  have hO1 : ∀ Y ∈ O, (199 / 200 : ℚ) ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      linarith [hcT0 Y]
  have hOs : (199 / 200 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO1
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : ExcO N m B
  · rw [ite_eq_left hexc, hsum]; nlinarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    linarith
  by_cases hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y'
  swap
  · -- two large parts
    push Not at hone
    obtain ⟨Y, hY, Y', hY', h1, h2, hne⟩ := hone
    have mO : ∀ Y ∈ B, 3 ≤ sz N Y → Y ∈ O := fun Y hY h => by
      rw [← hSO, mem_union] at hY
      exact hY.resolve_left fun h' => by have := hS Y h'; omega
    have h3 : ∑ Y ∈ ({Y, Y'} : Finset N.P), x Y ≤ ∑ Y ∈ O, x Y :=
      sum_le_sum_of_subset_of_nonneg (fun W hW => by
        rw [mem_insert, mem_singleton] at hW
        rcases hW with rfl | rfl
        exacts [mO _ hY h1, mO _ hY' h2]) fun W hW _ => by linarith [hO1 W hW]
    rw [sum_pair hne] at h3
    have := (hx Y hY).three h1
    have := (hx Y' hY').three h2
    linarith [hcT0 Y, hcT0 Y']
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sng N B := by
    ext x
    simp only [hA, sng, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : m ≤ 100 * A.card
  · -- a large cut
    have h1 := (H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)).trans (cutZ N hSO)
    have h2 : (cC N B S : ℚ) / m ≤ 8 * ∑ Y ∈ S, x Y := by
      have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
        simp only [cC, cT]
        rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
        refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [zero_add]
        · rw [sum_const_zero, add_zero]
      have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
        rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
      rw [h2', sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      have := ((hx Y (hSB hY)).one (hS Y hY)).2.1
      rw [sub_div]; linarith
    have h3 : (∑ Y ∈ O, (cT N B Y : ℚ)) / m ≤ 100 * ∑ Y ∈ O, x Y := by
      rw [sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
      · have h4 := (hx Y (hOB hY)).two h
        obtain ⟨-, h5⟩ := part_N H N Y
        have h7 : (cT N B Y : ℚ) / m ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / m := by
          gcongr; exact_mod_cast cT_le_deg N B Y
        rw [h] at h5
        push_cast at h5 h7
        linarith
      · have h4 := (hx Y (hOB hY)).three h
        linarith
    have h1' : (1000 * m : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (1000 : ℚ) ≤ (cC N B S : ℚ) / m + (∑ Y ∈ O, (cT N B Y : ℚ)) / m := by
      rw [← add_div, le_div_iff₀ hM]; linarith
    have : 0 ≤ ∑ Y ∈ O, x Y := le_trans (by nlinarith) hOs
    linarith
  -- fewer than `m / 100` single vertices
  push Not at hbig
  by_cases hbig2 : m ≤ 400 * A.card
  · -- still at least `m / 400` single vertices, each of them pays a little
    have h1 : ∀ Y ∈ S, (1 / 100 : ℚ) ≤ x Y := by
      intro Y hY
      have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2.1
      obtain ⟨y, rfl⟩ := N.surj Y
      have h2 := cT_small H N hone (hS _ hY)
      have h3 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card ≤ A.card + 2 * 2 := by
        have h4 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2) ⊆
            A ∪ (O.filter fun Y => sz N Y ≤ 2).biUnion fun Y =>
              univ.filter fun x => N.π x = Y := by
          intro z hz
          obtain ⟨-, h4, h5⟩ := mem_filter.1 hz
          rw [← hSO, mem_union] at h4
          rw [mem_union, mem_biUnion]
          rcases h4 with h4 | h4
          · exact Or.inl (mem_filter.2 ⟨mem_univ _, h4⟩)
          · exact Or.inr ⟨_, mem_filter.2 ⟨h4, h5⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
        refine (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
        refine card_biUnion_le.trans
          ((sum_le_card_nsmul _ _ 2 fun Y hY => (mem_filter.1 hY).2).trans ?_)
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hj)
      have h5 : (cT N B (N.π y) : ℚ) / m ≤ 17 / 100 := by
        rw [div_le_iff₀ hM]
        have h6 : (cT N B (N.π y) : ℚ) ≤ (A.card + 4) * 16 := by
          exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
        have hb : (100 * A.card : ℚ) < m := by exact_mod_cast hbig
        linarith
      have k1 := H.deg_ge y
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
        rw [← sum_deg N (N.π y)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      have k3 : m ≤ 2 * ∑ t, ct N (N.π y) t := by
        have : m * 1 ≤ m * w y := Nat.mul_le_mul_left _ (H.w14 y).1
        have := H.hm
        have := Nat.mul_le_mul_left n (H.w14 y).2
        have := H.hn
        omega
      have k4 : (1 / 2 : ℚ) ≤ ((∑ t, ct N (N.π y) t : ℕ) : ℚ) / m := by
        rw [le_div_iff₀ hM]
        have : (m : ℚ) ≤ 2 * (∑ t, ct N (N.π y) t : ℕ) := by exact_mod_cast k3
        linarith
      linarith
    have h2 : (1 / 100 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h1
    have h3 : A.card ≤ S.card := by
      refine card_le_card_of_injOn N.π (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2) ?_
      intro y hy z hz h
      exact one_inj N (hS _ (mem_filter.1 (mem_coe.1 hz)).2) h
    have h4 : (m : ℚ) ≤ 400 * S.card := by
      exact_mod_cast hbig2.trans (Nat.mul_le_mul_left _ h3)
    linarith [mul_nonneg (by norm_num : (0 : ℚ) ≤ 199 / 200) hO0]
  push Not at hbig2
  have hsmall : ∀ Y ∈ S, (1 / 2 : ℚ) ≤ x Y := by
    intro Y hY
    refine ((hx Y (hSB hY)).one (hS Y hY)).2.2 ?_
    obtain ⟨y, rfl⟩ := N.surj Y
    have h2 := cT_small H N hone (hS _ hY)
    have h3 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card ≤ A.card + 2 * 2 := by
      have h4 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2) ⊆
          A ∪ (O.filter fun Y => sz N Y ≤ 2).biUnion fun Y => univ.filter fun x => N.π x = Y := by
        intro z hz
        obtain ⟨-, h4, h5⟩ := mem_filter.1 hz
        rw [← hSO, mem_union] at h4
        rw [mem_union, mem_biUnion]
        rcases h4 with h4 | h4
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, h4⟩)
        · exact Or.inr ⟨_, mem_filter.2 ⟨h4, h5⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      refine (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun Y hY => (mem_filter.1 hY).2).trans ?_)
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hj)
    rw [div_le_iff₀ hM]
    have h6 : (cT N B (N.π y) : ℚ) ≤ (A.card + 4) * 16 := by
      exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
    have hb : (400 * A.card : ℚ) < m := by exact_mod_cast hbig2
    linarith
  have hSs' : (1 / 2 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hsmall
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
      linarith
    · have : (4 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 4 ≤ S.card)
      linarith
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have : (2 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
      linarith
    · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
      linarith
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have : (2 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 2 ≤ S.card)
      linarith

/-- **The account.** -/
theorem account : 1 + ∑ Y : N.P, keep N w m n Y ≤ 0 := by
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  choose x hx using fun Y => exists_shareN H N Y
  have h1 : ∑ Y : N.P, gN N m n Y ≤ Fintype.card V - 2 * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gN N m n Y = ∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P +
        (1 + 2 * n / m) * ((∑ Y : N.P, (cL N Y : ℚ)) / m - (∑ Y : N.P, (cQ N Y : ℚ)) / m) := by
      simp only [gN, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hM.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    have e4 : (0 : ℚ) ≤ 1 + 2 * n / m := by positivity
    rw [e1, e3]; nlinarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gN N m n Y + ∑ B ∈ big N, (B.card : ℚ) - ∑ Y, keep N w m n Y := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => ExcO N m B
  have h4 : ∑ B ∈ big N, (B.card : ℚ) - ∑ B ∈ big N, (wt B.card : ℚ) - E.card * 2 ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_N H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
  -- at most one exceptional block
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h5 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
    have h7 : (sng N B ∩ sng N C).card ≤ 1 := by
      refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
      · obtain ⟨h7, h8⟩ := mem_inter.1 hy
        exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
      · exact one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
    have h8 := card_add_card_compl (sng N B ∩ sng N C)
    rw [compl_inter] at h8
    have h9 := card_union_le (sng N B)ᶜ (sng N C)ᶜ
    have h10 := H.tot
    have h11 := H.hm
    unfold ExcO at hB hC
    omega
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  linarith

end

end Dense
