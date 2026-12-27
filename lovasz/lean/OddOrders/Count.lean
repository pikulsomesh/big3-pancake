import HardCase.EvenCriterion

/-! The tree after a cycle of points is exploded (`ODD_ORDERS.md`), for an abstract system of
triples. A vertex `x` stands for `w x ∈ {1, 2}` points; at most one vertex is light. -/

namespace OddOrders

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

/-- A system of triples whose vertices stand for one or two points. A point has weight `M`, and two
points have at most `M / m` common triples. The vertex in `Z`, if there is one, may be on very few
triples; all others lose at most `M / 20` for each point. -/
structure SysO {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (w : V → ℕ) (Z : Finset V)
    (M m : ℕ) : Prop where
  card3 : ∀ t, (τ t).card = 3
  hm : 1000 ≤ m
  hM : 0 < M
  w12 : ∀ x, w x = 1 ∨ w x = 2
  deg_le : ∀ x, (univ.filter fun t => x ∈ τ t).card ≤ M * w x
  deg_ge : ∀ x, x ∉ Z → 19 * (M * w x) ≤ 20 * (univ.filter fun t => x ∈ τ t).card
  Z1 : Z.card ≤ 1
  Zpos : ∀ x ∈ Z, 0 < (univ.filter fun t => x ∈ τ t).card
  cod : ∀ x y, x ≠ y → m * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 4 * M
  few : ∀ x, 1000 * (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2).card ≤ M
  tot : m ≤ 25 * Fintype.card V
  cut : ∀ A : Finset V, m ≤ 50 * A.card → m ≤ 100 * Aᶜ.card →
    100 * M ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {M m : ℕ}

section
variable (H : SysO τ w Z M m) (N : Normal τ)

/-- the triples at a part in blocks -/
noncomputable def tt (Y : N.P) : ℕ := ∑ B ∈ big N, cT N B Y

/-- `k - 2 + 11/10 (l - q)` -/
noncomputable def gO (M : ℕ) (Y : N.P) : ℚ :=
  (sz N Y : ℚ) - 2 + 11 / 10 * ((cL N Y : ℚ) / M - (cQ N Y : ℚ) / M)

/-- what the light vertex may lack -/
noncomputable def dO (Z : Finset V) (M : ℕ) (Y : N.P) : ℚ :=
  if ∃ z ∈ Z, N.π z = Y then 1 - 1 / M else 0

/-- What a part gives to a block. -/
structure ShO (Z : Finset V) (M : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (((∑ t, ct N Y t : ℕ) : ℚ) / M - (cT N B Y : ℚ) / M) ≤ 2 * x ∧
    ((¬ ∃ z ∈ Z, N.π z = Y) → 19 / 20 - (cT N B Y : ℚ) / M ≤ x)
  two : sz N Y = 2 → 199 / 200 ≤ x
  three : 3 ≤ sz N Y → 1 + ((cT N B Y : ℚ) / M) / 50 ≤ x

lemma cT_zero' {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : cT N B Y = 0 := sum_eq_zero fun t _ => by
  split_ifs with h'
  · exact ct_zero N fun hY => h (h'.2 hY)
  · rfl

lemma tt_eq' (Y : N.P) : tt N Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), cT N B Y := by
  rw [tt, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases h : Y ∈ B
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, cT_zero' N h]

lemma cT_le_deg (B : Finset N.P) (Y : N.P) : cT N B Y ≤ ∑ t, ct N Y t :=
  sum_le_sum fun t _ => by split_ifs <;> simp

lemma one_inj {x y : V} (h : sz N (N.π x) = 1) (hxy : N.π y = N.π x) : y = x := by
  obtain ⟨z, hz⟩ := card_eq_one.1 h
  have h1 : x ∈ univ.filter fun y => N.π y = N.π x := by simp
  have h2 : y ∈ univ.filter fun y => N.π y = N.π x := by simp [hxy]
  rw [hz, mem_singleton] at h1 h2
  rw [h1, h2]

include H

lemma degP_le (Y : N.P) : ∑ t, ct N Y t ≤ 2 * M * sz N Y := by
  rw [← sum_deg N Y, sz, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x _ => (H.deg_le x).trans ?_
  rcases H.w12 x with h | h <;> rw [h] <;> omega

lemma q_cod (Y : N.P) : m * (2 * cQ N Y) ≤ sz N Y * ((sz N Y - 1) * (4 * M)) := by
  refine (Nat.mul_le_mul_left m (two_q_le H.card3 N Y)).trans ?_
  rw [mul_sum, sz, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [mul_sum, ← card_erase_of_mem hx, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun y hy => H.cod x y (ne_of_mem_erase hy).symm

lemma q_few (Y : N.P) : 1000 * (2 * cQ N Y) ≤ 1002 * (M * sz N Y) := by
  set P := univ.filter fun x => N.π x = Y with hP
  have h1 : 2 * cQ N Y ≤ ∑ x ∈ P, (if w x = 1 then (univ.filter fun t => x ∈ τ t).card else 0) +
      2 * ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2).card := by
    have e1 : ∑ x ∈ P, (if w x = 1 then (univ.filter fun t => x ∈ τ t).card else 0) =
        ∑ t, ∑ x ∈ P, if w x = 1 ∧ x ∈ τ t then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      split_ifs with h
      · simp [h]
      · simp [h]
    have e2 : ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2).card =
        ∑ t, ∑ x ∈ P, if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2 then 1 else 0 := by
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
    have key : ∀ x ∈ P, ∀ y ∈ τ t, x ∈ τ t → y ≠ x → w y = 2 →
        1 ≤ ∑ x ∈ P, if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2 then 1 else 0 := by
      intro x hxP y hy hx hyx hw
      refine le_trans ?_ (single_le_sum (f := fun x => if x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2
        then 1 else 0) (fun _ _ => Nat.zero_le _) hxP)
      exact le_of_eq (ite_eq_left ⟨hx, y, hy, hyx, hw⟩).symm
    by_cases h2 : w y = 2
    · have := key x hxP y hy hx hxy.symm h2; omega
    by_cases h3 : w x = 2
    · have := key y hyP x hx hy hxy h3; omega
    have h2' := (H.w12 y).resolve_right h2
    have h3' := (H.w12 x).resolve_right h3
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
  have h3 : 1000 * ∑ x ∈ P, (univ.filter fun t => x ∈ τ t ∧ ∃ y ∈ τ t, y ≠ x ∧ w y = 2).card ≤
      sz N Y * M := by
    rw [mul_sum, sz, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => H.few x
  rw [mul_comm M]
  omega

/-- The numbers of a part. -/
lemma part_O (Y : N.P) :
    (((∑ t, ct N Y t : ℕ) : ℚ) / M = 2 * ((cQ N Y : ℚ) / M) + 3 * ((cE N Y : ℚ) / M) +
      (cL N Y : ℚ) / M + (tt N Y : ℚ) / M) ∧
    ((∑ t, ct N Y t : ℕ) : ℚ) / M ≤ 2 * sz N Y ∧
    (2 * ((cQ N Y : ℚ) / M)) ≤ 1002 / 1000 * sz N Y ∧
    1000 * (2 * ((cQ N Y : ℚ) / M)) ≤ 4 * (sz N Y * (sz N Y - 1)) := by
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hm : (1000 : ℚ) ≤ m := by exact_mod_cast H.hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [split_deg H.card3 N Y]
    simp only [tt]; push_cast; ring
  · rw [div_le_iff₀ hM]
    have := degP_le H N Y
    have : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ 2 * M * sz N Y := by exact_mod_cast this
    linarith
  · have : (1000 * (2 * cQ N Y) : ℚ) ≤ 1002 * (M * sz N Y) := by exact_mod_cast q_few H N Y
    rw [← mul_div_assoc, div_le_iff₀ hM]; linarith
  · have h1 : ((sz N Y - 1 : ℕ) : ℚ) = sz N Y - 1 := by
      rw [Nat.cast_sub (sz_pos N Y)]; simp
    have h2 : (m * (2 * cQ N Y) : ℚ) ≤ sz N Y * ((sz N Y - 1) * (4 * M)) := by
      rw [← h1]; exact_mod_cast q_cod H N Y
    have h3 : (1000 * (2 * cQ N Y) : ℚ) ≤ m * (2 * cQ N Y) := by gcongr
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hM]; linarith

lemma dO_nonneg (Y : N.P) : 0 ≤ dO N Z M Y := by
  have : (1 : ℚ) ≤ M := by exact_mod_cast H.hM
  unfold dO
  split_ifs
  · rw [sub_nonneg, div_le_one (by linarith)]; exact this
  · exact le_rfl

/-- Every part pays the blocks that contain it; the light vertex may lack a little less than 1. -/
lemma exists_shareO (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gO N M Y + ((big N).filter fun B => Y ∈ B).card + dO N Z M Y ∧
    ∀ B, ShO N Z M B Y (x B) := by
  obtain ⟨h1, h2, h3, h4⟩ := part_O H N Y
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hT : ((tt N Y : ℚ) / M) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), ((cT N B Y : ℚ) / M) := by
    rw [tt_eq', ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / M := by positivity
  have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / M := by positivity
  have hE : (0 : ℚ) ≤ (cE N Y : ℚ) / M := by positivity
  have hd := dO_nonneg H N Y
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
    have k3 := H.Zpos y
    rw [hdeg] at k1 k2 k3
    set Δ := ∑ t, ct N (N.π y) t
    have hzy : (∃ z ∈ Z, N.π z = N.π y) ↔ y ∈ Z :=
      ⟨fun ⟨z, hz, h'⟩ => one_inj N h h' ▸ hz, fun h' => ⟨y, h', rfl⟩⟩
    rw [gO]
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, add_zero,
      sub_zero] at h1 ⊢
    have w1 : (1 : ℚ) ≤ w y ∧ (w y : ℚ) ≤ 2 := by
      rcases H.w12 y with h | h <;> rw [h] <;> norm_num
    have k1' : (Δ : ℚ) / M ≤ w y := by
      rw [div_le_iff₀ hM]
      have : (Δ : ℚ) ≤ M * w y := by exact_mod_cast k1
      linarith
    have hΔ : (0 : ℚ) ≤ (Δ : ℚ) / M := by positivity
    have k2' : y ∉ Z → 19 / 20 * (w y : ℚ) ≤ (Δ : ℚ) / M := fun hy => by
      rw [le_div_iff₀ hM]
      have : (19 * (M * w y) : ℚ) ≤ 20 * Δ := by exact_mod_cast k2 hy
      linarith
    have hcT : ∀ B, (0 : ℚ) ≤ (cT N B (N.π y) : ℚ) / M ∧
        (cT N B (N.π y) : ℚ) / M ≤ (Δ : ℚ) / M := fun B => ⟨by positivity, by
      gcongr; exact_mod_cast cT_le_deg N B _⟩
    -- the budget
    have hb : (1 - 1 : ℚ) ≤ -1 + 11 / 10 * ((Δ : ℚ) / M) + dO N Z M (N.π y) := by
      unfold dO
      by_cases hy : y ∈ Z
      · rw [ite_eq_left (hzy.2 hy)]
        have : (1 : ℚ) / M ≤ (Δ : ℚ) / M := by gcongr; exact_mod_cast k3 hy
        linarith
      · rw [ite_eq_right fun h => hy (hzy.1 h)]
        have := k2' hy
        nlinarith
    rcases (by have := H.w12 y; exact this : w y = 1 ∨ w y = 2) with hw | hw
    · refine ⟨fun B => (Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M, ?_, fun B => ⟨fun _ => ⟨?_, ?_, ?_⟩,
        by omega, by omega⟩⟩
      · rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]
        rw [hw, Nat.cast_one] at k1'
        rcases hS with h6 | h6
        · rw [h6, sum_empty] at hT
          rw [h6, card_empty]; push_cast; linarith
        · nlinarith
      · linarith [(hcT B).2]
      · linarith [(hcT B).2]
      · intro hy
        have := k2' fun h' => hy (hzy.2 h')
        rw [hw, Nat.cast_one] at this
        linarith
    · refine ⟨fun B => ((Δ : ℚ) / M - (cT N B (N.π y) : ℚ) / M) / 2, ?_, fun B => ⟨fun _ =>
        ⟨?_, ?_, ?_⟩, by omega, by omega⟩⟩
      · rw [← sum_div, sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]
        rw [hw, Nat.cast_ofNat] at k1'
        rcases hS with h6 | h6
        · rw [h6, sum_empty] at hT
          rw [h6, card_empty]; push_cast; linarith
        · nlinarith
      · linarith [(hcT B).2]
      · linarith
      · intro hy
        have := k2' fun h' => hy (hzy.2 h')
        rw [hw, Nat.cast_ofNat] at this
        linarith [(hcT B).1]
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => 199 / 200, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    rw [gO]
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h4 ⊢
    rw [sum_const, nsmul_eq_mul]
    rcases hS with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      -- one of the two vertices is not light
      obtain ⟨y, hy, hyZ⟩ : ∃ y ∈ univ.filter fun x => N.π x = Y, y ∉ Z := by
        by_contra hcon
        push Not at hcon
        have := card_le_card (show (univ.filter fun x => N.π x = Y) ⊆ Z from hcon)
        have h7 := H.Z1
        change sz N Y ≤ _ at this
        omega
      have k1 := H.deg_ge y hyZ
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N Y t := by
        rw [← sum_deg N Y]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) hy
      have k3 : 19 * M ≤ 20 * ∑ t, ct N Y t := by
        have : M * 1 ≤ M * w y := Nat.mul_le_mul_left _ (by rcases H.w12 y with h | h <;> omega)
        omega
      have k4 : (19 / 20 : ℚ) ≤ ((∑ t, ct N Y t : ℕ) : ℚ) / M := by
        rw [le_div_iff₀ hM]
        have : (19 * M : ℚ) ≤ 20 * (∑ t, ct N Y t : ℕ) := by exact_mod_cast k3
        linarith
      linarith
    · linarith
  · refine ⟨fun B => 1 + ((cT N B Y : ℚ) / M) / 50, ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← sum_div, ← hT, sum_const, nsmul_eq_mul, gO]
    have h5 : (3 : ℚ) ≤ sz N Y := by exact_mod_cast h
    rcases (by omega : sz N Y ≤ 4 ∨ 5 ≤ sz N Y) with h6 | h6
    · have h6 : (sz N Y : ℚ) ≤ 4 := by exact_mod_cast h6
      nlinarith
    · have h6 : (5 : ℚ) ≤ sz N Y := by exact_mod_cast h6
      linarith

/-- the single vertices of a block -/
noncomputable def sng (B : Finset N.P) : Finset V :=
  univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) = 1

/-- Few vertices lie outside the single vertices of `B`. -/
def ExcO (m : ℕ) (B : Finset N.P) : Prop := 100 * (sng N B)ᶜ.card < m

/-- The block triples at a single vertex. -/
lemma cT_small {B : Finset N.P} (hone : ∀ Y ∈ B, ∀ Y' ∈ B, 3 ≤ sz N Y → 3 ≤ sz N Y' → Y = Y')
    {y : V} (hy : sz N (N.π y) = 1) : m * cT N B (N.π y) ≤
      (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card * (4 * M) := by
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
  refine (sum_le_card_nsmul _ _ (4 * M) fun x hx => H.cod y x (ne_of_mem_erase hx).symm).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

/-- **The blocks are paid**, up to exceptional blocks. -/
lemma pay_O {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShO N Z M B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if ExcO N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  have hm : (1000 : ℚ) ≤ m := by exact_mod_cast H.hm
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
  by_cases hbig : m ≤ 50 * A.card
  · -- a large cut
    have h1 := (H.cut A hbig (by rw [hAs]; exact not_lt.1 hexc)).trans (cutZ N hSO)
    have h2 : (cC N B S : ℚ) / M ≤ 2 * ∑ Y ∈ S, x Y := by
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
        obtain ⟨-, h5, -, -⟩ := part_O H N Y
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
  have hsmall : ∀ Y ∈ S, (¬ ∃ z ∈ Z, N.π z = Y) → (17 / 20 : ℚ) ≤ x Y := by
    intro Y hY hYZ
    have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2.2 hYZ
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
    have h5 : m * cT N B (N.π y) ≤ (A.card + 4) * (4 * M) := h2.trans (Nat.mul_le_mul_right _ h3)
    have h5' : (m * cT N B (N.π y) : ℚ) ≤ (A.card + 4) * (4 * M) := by exact_mod_cast h5
    have hb : (50 * A.card : ℚ) < m := by exact_mod_cast hbig
    have h6 : (cT N B (N.π y) : ℚ) / M ≤ 1 / 10 := by
      rw [div_le_iff₀ hM]
      have h7 : ((A.card : ℚ) + 4) * (4 * M) ≤ m * (1 / 10 * M) := by nlinarith
      exact le_of_mul_le_mul_left (h5'.trans h7) (by linarith)
    linarith
  have hSs' : (17 / 20 : ℚ) * (S.card - 1) ≤ ∑ Y ∈ S, x Y := by
    have h1 : S.card ≤ (S.filter fun Y => ¬ ∃ z ∈ Z, N.π z = Y).card + 1 := by
      have h2 := card_filter_add_card_filter_not (s := S) fun Y => ∃ z ∈ Z, N.π z = Y
      have h3 : (S.filter fun Y => ∃ z ∈ Z, N.π z = Y).card ≤ Z.card :=
        (card_le_card (t := Z.image N.π) fun Y hY => by
          obtain ⟨z, hz, h⟩ := (mem_filter.1 hY).2
          exact mem_image.2 ⟨z, hz, h⟩).trans card_image_le
      have := H.Z1
      omega
    have h1' : (S.card : ℚ) ≤ (S.filter fun Y => ¬ ∃ z ∈ Z, N.π z = Y).card + 1 := by exact_mod_cast h1
    calc (17 / 20 : ℚ) * (S.card - 1) ≤
          ∑ Y ∈ S.filter (fun Y => ¬ ∃ z ∈ Z, N.π z = Y), (17 / 20 : ℚ) := by
          rw [sum_const, nsmul_eq_mul]; linarith
      _ ≤ ∑ Y ∈ S.filter (fun Y => ¬ ∃ z ∈ Z, N.π z = Y), x Y :=
          sum_le_sum fun Y hY => hsmall Y (mem_filter.1 hY).1 (mem_filter.1 hY).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun Y hY _ => hS0 Y hY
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
lemma no_normalO : False := by
  have hM : (0 : ℚ) < M := by exact_mod_cast H.hM
  choose x hx using fun Y => exists_shareO H N Y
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
      ∑ Y, gO N M Y + ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, dO N Z M Y := by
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
    rw [e1, e2, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => ExcO N m B
  have h4 : ∑ B ∈ big N, (B.card : ℚ) - ∑ B ∈ big N, (wt B.card : ℚ) - E.card * 2 ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_O H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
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
  -- the light vertex
  have h5 : ∑ Y, dO N Z M Y < 1 := by
    have h6 : ∑ Y, dO N Z M Y = (univ.filter fun Y : N.P => ∃ z ∈ Z, N.π z = Y).card * (1 - 1 / M : ℚ) := by
      simp only [dO]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    have h7 : (univ.filter fun Y : N.P => ∃ z ∈ Z, N.π z = Y).card ≤ 1 :=
      ((card_le_card (t := Z.image N.π) fun Y hY => by
          obtain ⟨z, hz, h⟩ := (mem_filter.1 hY).2
          exact mem_image.2 ⟨z, hz, h⟩).trans card_image_le).trans H.Z1
    have h8 : (0 : ℚ) < 1 / M := by positivity
    rw [h6]
    rcases (by omega : (univ.filter fun Y : N.P => ∃ z ∈ Z, N.π z = Y).card = 0 ∨
      (univ.filter fun Y : N.P => ∃ z ∈ Z, N.π z = Y).card = 1) with h | h <;> rw [h] <;>
      push_cast <;> linarith
  linarith

omit H in
/-- **The tree** (`ODD_ORDERS.md`), for an abstract system. -/
theorem SysO.exists_forest (H : SysO τ w Z M m) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normalO H N

end

end OddOrders
