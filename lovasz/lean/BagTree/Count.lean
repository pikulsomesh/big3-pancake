import OddOrders.Count

/-! The tree on bags (`SHORT_CHAINS.md`, Proposition 3 and section 4), for an abstract system of
triples. A vertex `x` (a bag) stands for `w x ∈ {1, 2, 3, 4}` points. -/

namespace BagTree

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt gO sng ExcO cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

/-- A system of triples whose vertices stand for one to four points. A point has weight `M`; a
vertex loses at most `M / 1000` for each of its points, and at most this weight lies on triples
with another vertex of two or more points; two vertices have at most `16 M / m` common triples. -/
structure SysB {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (M m : ℕ) :
    Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 10000 ≤ m
  hM : 0 < M
  w14 : ∀ x, 1 ≤ w x ∧ w x ≤ 4
  deg_le : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ M * w x
  deg_ge : ∀ x, 999 * (M * w x) ≤ 1000 * (univ.filter fun t => x ∈ τ t).card
  cod : ∀ x y, x ≠ y → m * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 16 * M
  few : ∀ x, 1000 * (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y).card ≤ M * w x
  tot : m ≤ 25 * Fintype.card V
  cut : ∀ A : Finset V, m ≤ 100 * A.card → m ≤ 100 * Aᶜ.card →
    100 * M ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {M m : ℕ}

section
variable (H : SysB τ w M m) (N : Normal τ)

/-- What a part gives to a block. -/
structure ShB (M : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (((∑ t, ct N Y t : ℕ) : ℚ) / M - (cT N B Y : ℚ) / M) ≤ 4 * x ∧
    999 / 1000 - (cT N B Y : ℚ) / M ≤ x
  two : sz N Y = 2 → 199 / 200 ≤ x
  three : 3 ≤ sz N Y → 1 + ((cT N B Y : ℚ) / M) / 50 ≤ x

include H

lemma degP_le (Y : N.P) : ∑ t, ct N Y t ≤ 4 * M * sz N Y := by
  rw [← sum_deg N Y, sz, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => (H.deg_le x).trans ?_
  have := Nat.mul_le_mul_left M (H.w14 x).2
  omega

lemma q_cod (Y : N.P) : m * (2 * cQ N Y) ≤ sz N Y * ((sz N Y - 1) * (16 * M)) := by
  refine (Nat.mul_le_mul_left m (two_q_le H.card3 N Y)).trans ?_
  rw [mul_sum, sz, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [mul_sum, ← card_erase_of_mem hx, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm

lemma q_few (Y : N.P) : 1000 * (2 * cQ N Y) ≤ 1008 * (M * sz N Y) := by
  set P := univ.filter fun x => N.π x = Y with hP
  have h1 : 2 * cQ N Y ≤ ∑ x ∈ P, (if w x = 1 then (univ.filter fun t => x ∈ τ t).card else 0) +
      2 * ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y).card := by
    have e1 : ∑ x ∈ P, (if w x = 1 then (univ.filter fun t => x ∈ τ t).card else 0) =
        ∑ t, ∑ x ∈ P, if w x = 1 ∧ x ∈ τ t then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · simp [h]
      · simp [h]
    have e2 : ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y).card =
        ∑ t, ∑ x ∈ P, if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y then 1 else 0 := by
      simp only [card_filter]; rw [sum_comm]
    rw [e1, e2, cQ, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : ct N Y t = 2
    swap
    · rw [ite_eq_right h]; exact Nat.zero_le _
    rw [ite_eq_left h, mul_one]
    obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 (show ((τ t).filter fun x => N.π x = Y).card = 2 from h)
    have hx : x ∈ (τ t).filter fun x => N.π x = Y := by rw [he]; simp
    have hy : y ∈ (τ t).filter fun x => N.π x = Y := by rw [he]; simp
    obtain ⟨hx, hx'⟩ := mem_filter.1 hx
    obtain ⟨hy, hy'⟩ := mem_filter.1 hy
    have hxP : x ∈ P := mem_filter.2 ⟨mem_univ _, hx'⟩
    have hyP : y ∈ P := mem_filter.2 ⟨mem_univ _, hy'⟩
    have key : ∀ x ∈ P, ∀ y ∈ τ t, x ∈ τ t → y ≠ x → 2 ≤ w y →
        1 ≤ ∑ x ∈ P, if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y then 1 else 0 := by
      intro x hxP y hy hx hyx hw
      refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y
        then 1 else 0) (fun _ _ => Nat.zero_le _) hxP)
      exact le_of_eq (ite_eq_left ⟨hx, y, hy, hyx, hw⟩).symm
    by_cases h2 : 2 ≤ w y
    · have := key x hxP y hy hx hxy.symm h2; omega
    by_cases h3 : 2 ≤ w x
    · have := key y hyP x hx hy hxy h3; omega
    have h2' : w y = 1 := by have := H.w14 y; omega
    have h3' : w x = 1 := by have := H.w14 x; omega
    have : ∑ x ∈ ({x, y} : Finset V), (if w x = 1 ∧ x ∈ τ t then 1 else 0) ≤
        ∑ x ∈ P, if w x = 1 ∧ x ∈ τ t then 1 else 0 :=
      sum_le_sum_of_subset fun z hz => by
        rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    rw [sum_pair hxy, ite_eq_left ⟨h3', hx⟩, ite_eq_left ⟨h2', hy⟩] at this
    omega
  have h2 : ∑ x ∈ P, (if w x = 1 then (univ.filter fun t => x ∈ τ t).card else 0) ≤ sz N Y * M := by
    rw [sz, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    split_ifs with h
    · have := H.deg_le x; rwa [h, mul_one] at this
    · exact Nat.zero_le _
  have h3 : 1000 * ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ 2 ≤ w y).card ≤
      sz N Y * (4 * M) := by
    rw [mul_sum, sz, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => (H.few x).trans ?_
    have := Nat.mul_le_mul_left M (H.w14 x).2
    omega
  rw [mul_comm M]
  have h4 : sz N Y * (4 * M) = 4 * (sz N Y * M) := by ring
  omega

/-- The numbers of a part. -/
lemma part_B (Y : N.P) :
    (((∑ t, ct N Y t : ℕ) : ℚ) / M = 2 * ((cQ N Y : ℚ) / M) + 3 * ((cE N Y : ℚ) / M) +
      (cL N Y : ℚ) / M + (tt N Y : ℚ) / M) ∧
    ((∑ t, ct N Y t : ℕ) : ℚ) / M ≤ 4 * sz N Y ∧
    (2 * ((cQ N Y : ℚ) / M)) ≤ 1008 / 1000 * sz N Y ∧
    10000 * (2 * ((cQ N Y : ℚ) / M)) ≤ 16 * (sz N Y * (sz N Y - 1)) := by
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hm : (10000 : ℚ) ≤ m := by exact_mod_cast H.hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [split_deg H.card3 N Y]
    simp only [tt]; push_cast; ring
  · rw [div_le_iff₀ hM]
    have := degP_le H N Y
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 4 * M * sz N Y := by exact_mod_cast this
    linarith
  · have : (1000 * (2 * cQ N Y) : ℚ) ≤ 1008 * (M * sz N Y) := by exact_mod_cast q_few H N Y
    rw [← mul_div_assoc, div_le_iff₀ hM]; linarith
  · have h1 : ((sz N Y - 1 : ℕ) : ℚ) = sz N Y - 1 := by
      rw [Nat.cast_sub (sz_pos N Y)]; simp
    have h2 : (m * (2 * cQ N Y) : ℚ) ≤ sz N Y * ((sz N Y - 1) * (16 * M)) := by
      rw [← h1]; exact_mod_cast q_cod H N Y
    have h3 : (10000 * (2 * cQ N Y) : ℚ) ≤ m * (2 * cQ N Y) := by gcongr
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hM]; linarith

/-- Every part pays the blocks that contain it. A single vertex of `w` points gives a block
`(Δ - t_B) / w`, where `Δ` is its weight. -/
lemma exists_shareB (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gO N M Y + ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShB N M B Y (x B) := by
  obtain ⟨h1, h2, h3, h4⟩ := part_B H N Y
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hT : ((tt N Y : ℚ) / M) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((cT N B Y : ℚ) / M) := by
    rw [tt_eq', ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / M := by positivity
  have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / M := by positivity
  have hE : (0 : ℚ) ≤ (cE N Y : ℚ) / M := by positivity
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  have hS : 𝓢 = ∅ ∨ (1 : ℚ) ≤ 𝓢.card := by
    rcases 𝓢.eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (by exact_mod_cast card_pos.2 h)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hq : cQ N Y = 0 :=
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
    set Δ := ∑ t, ct N (N.π y) t
    rw [gO]
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add,
      sub_zero] at h1 ⊢
    have w1 : (1 : ℚ) ≤ w y := by exact_mod_cast (H.w14 y).1
    have w4 : (w y : ℚ) ≤ 4 := by exact_mod_cast (H.w14 y).2
    have w0 : (0 : ℚ) < w y := by linarith
    have k1' : (Δ : ℚ) / M ≤ w y := by
      rw [div_le_iff₀ hM]
      have : (Δ : ℚ) ≤ M * w y := by exact_mod_cast k1
      linarith
    have hΔ : (0 : ℚ) ≤ (Δ : ℚ) / M := by positivity
    have k2' : 999 / 1000 * (w y : ℚ) ≤ (Δ : ℚ) / M := by
      rw [le_div_iff₀ hM]
      have : (999 * (M * w y) : ℚ) ≤ 1000 * Δ := by exact_mod_cast k2
      linarith
    have hcT : ∀ B, (0 : ℚ) ≤ (cT N B (N.π y) : ℚ) / M ∧
        (cT N B (N.π y) : ℚ) / M ≤ (Δ : ℚ) / M := fun B => ⟨by positivity, by
      gcongr; exact_mod_cast cT_le_deg N B _⟩
    refine ⟨fun B => ((Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M) / w y, ?_, fun B => ⟨fun _ =>
      ⟨div_nonneg (by linarith [(hcT B).2]) w0.le, ?_, ?_⟩, by omega, by omega⟩⟩
    · rw [← sum_div, sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]
      rcases hS with h6 | h6
      · rw [h6, sum_empty] at hT
        rw [h6, card_empty]; push_cast; rw [div_le_iff₀ w0]; nlinarith
      · rw [div_le_iff₀ w0]
        have e1 : 0 ≤ ((𝓢.card : ℚ) - 1) * (w y - (Δ : ℚ) / M) :=
          mul_nonneg (by linarith) (by linarith)
        have e2 : 0 ≤ (cL N (N.π y) : ℚ) / M * (w y - 1) := mul_nonneg hL (by linarith)
        have e3 : 0 ≤ (cL N (N.π y) : ℚ) / M * w y := mul_nonneg hL w0.le
        nlinarith
    · have h7 : 0 ≤ ((Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M) / w y :=
        div_nonneg (by linarith [(hcT B).2]) w0.le
      have h8 : ((Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M) / w y * w y =
        (Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M := div_mul_cancel₀ _ w0.ne'
      nlinarith
    · rw [le_div_iff₀ w0]
      nlinarith [(hcT B).1, mul_nonneg (hcT B).1 (sub_nonneg.2 w1)]
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => 199 / 200, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    rw [gO]
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h4 ⊢
    rw [sum_const, nsmul_eq_mul]
    rcases hS with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      obtain ⟨y, rfl⟩ := N.surj Y
      have k1 := H.deg_ge y
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
        rw [← sum_deg N (N.π y)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      have k3 : 999 * M ≤ 1000 * ∑ t, ct N (N.π y) t := by
        have : M * 1 ≤ M * w y := Nat.mul_le_mul_left _ (H.w14 y).1
        omega
      have k4 : (999 / 1000 : ℚ) ≤ ((∑ t, ct N (N.π y) t : ℕ) : ℚ) / M := by
        rw [le_div_iff₀ hM]
        have : (999 * M : ℚ) ≤ 1000 * (∑ t, ct N (N.π y) t : ℕ) := by exact_mod_cast k3
        linarith
      linarith
    · linarith
  · refine ⟨fun B => 1 + ((cT N B Y : ℚ) / M) / 50, ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul, gO]
    have h5 : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h
    rcases (by omega : sz N Y ≤ 5 ∨ 6 ≤ sz N Y) with h6 | h6
    · have h6 : (sz N Y : ℚ) ≤ 5 := by exact_mod_cast h6
      nlinarith
    · have h6 : (6 : ℚ) ≤ sz N Y := by exact_mod_cast h6
      linarith

/-- The block triples at a single vertex. -/
lemma cT_small {B : Finset N.P} (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    {y : V} (hy : sz N (N.π y) = 1) : m * cT N B (N.π y) ≤
      (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card * (16 * M) := by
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
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_card_nsmul _ _ (16 * M) fun x hx => H.cod y x (ne_of_mem_erase hx).symm).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

/-- **The blocks are paid**, up to exceptional blocks. -/
lemma pay_B {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShB N M B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if ExcO N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hm : (10000 : ℚ) ≤ m := by exact_mod_cast H.hm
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
  have hcT0 : ∀ Y, (0 : ℚ) ≤ (cT N B Y : ℚ) / M := fun Y => by positivity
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
    have h2 : (cC N B S : ℚ) / M ≤ 4 * ∑ Y ∈ S, x Y := by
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
    have h3 : (∑ Y ∈ O, (cT N B Y : ℚ)) / M ≤ 50 * ∑ Y ∈ O, x Y := by
      rw [sum_div, mul_sum]
      refine sum_le_sum fun Y hY => ?_
      rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
      · have h4 := (hx Y (hOB hY)).two h
        obtain ⟨-, h5, -, -⟩ := part_B H N Y
        have h7 : (cT N B Y : ℚ) / M ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / M := by
          gcongr; exact_mod_cast cT_le_deg N B Y
        rw [h] at h5
        push_cast at h5 h7
        linarith
      · have h4 := (hx Y (hOB hY)).three h
        linarith
    have h1' : (100 * M : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (100 : ℚ) ≤ (cC N B S : ℚ) / M + (∑ Y ∈ O, (cT N B Y : ℚ)) / M := by
      rw [← add_div, le_div_iff₀ hM]; linarith
    have : 0 ≤ ∑ Y ∈ O, x Y := le_trans (by nlinarith) hOs
    linarith
  -- few single vertices
  push Not at hbig
  have hsmall : ∀ Y ∈ S, (4 / 5 : ℚ) ≤ x Y := by
    intro Y hY
    have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2.2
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
    have h5 : m * cT N B (N.π y) ≤ (A.card + 4) * (16 * M) := h2.trans (Nat.mul_le_mul_right _ h3)
    have h5' : (m * cT N B (N.π y) : ℚ) ≤ (A.card + 4) * (16 * M) := by exact_mod_cast h5
    have hb : (100 * A.card : ℚ) < m := by exact_mod_cast hbig
    have h6 : (cT N B (N.π y) : ℚ) / M ≤ 9 / 50 := by
      rw [div_le_iff₀ hM]
      have h7 : ((A.card : ℚ) + 4) * (16 * M) ≤ m * (9 / 50 * M) := by nlinarith
      exact le_of_mul_le_mul_left (h5'.trans h7) (by linarith)
    linarith
  have hSs' : (4 / 5 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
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

include N in
lemma no_normalB : False := by
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  choose x hx using fun Y => exists_shareB H N Y
  have h1 : ∑ Y : N.P, gO N M Y ≤ Fintype.card V - 2 * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gO N M Y = ∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P +
        11 / 10 * ((∑ Y : N.P, (cL N Y : ℚ)) / M - (∑ Y : N.P, (cQ N Y : ℚ)) / M) := by
      simp only [gO, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hM.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gO N M Y + ∑ B ∈ big N, (B.card : ℚ) := by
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
    rw [e1, e2, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => ExcO N m B
  have h4 : ∑ B ∈ big N, (B.card : ℚ) - ∑ B ∈ big N, (wt B.card : ℚ) - E.card * 2 ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_B H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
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

omit H in
/-- **The tree on bags** (`SHORT_CHAINS.md`, Proposition 3), for an abstract system. -/
theorem SysB.exists_forest (H : SysB τ w M m) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normalB H N

end

end BagTree
