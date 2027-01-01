import ReflShift.FShare

/-! The payments to a block, and the account for the system of triples. -/

namespace ReflShift.F

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflBlow.Odd (Hg Z0 keep gN wP)
open OddOrders (tt sng cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w j : V → ℕ} {m n : ℕ}

section
variable (H : SysJ τ w j m n) (N : Normal τ)

/-- An exceptional block: only few vertices are not single vertices of the block. -/
def Exc (m : ℕ) (B : Finset N.P) : Prop := 8 * (2 * (sng N B)ᶜ.card) < m

include H

/-- the points at the single vertices and the small parts of a block -/
lemma wt_small {B S O : Finset N.P} (hSO : S ∪ O = B) (hj : O.card ≤ 2) :
    ∑ x ∈ univ.filter (fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2), wj w j x ≤
      ((univ.filter fun x => N.π x ∈ S).card + 4) * 3 := by
  have h4 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2) ⊆
      (univ.filter fun x => N.π x ∈ S) ∪ (O.filter fun Y => sz N Y ≤ 2).biUnion fun Y =>
        univ.filter fun x => N.π x = Y := by
    intro z hz
    obtain ⟨-, h4, h5⟩ := mem_filter.1 hz
    rw [← hSO, mem_union] at h4
    rw [mem_union, mem_biUnion]
    rcases h4 with h4 | h4
    · exact Or.inl (mem_filter.2 ⟨mem_univ _, h4⟩)
    · exact Or.inr ⟨_, mem_filter.2 ⟨h4, h5⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  have h5 : (univ.filter fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2).card ≤
      (univ.filter fun x => N.π x ∈ S).card + 4 := by
    refine (card_le_card h4).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine card_biUnion_le.trans
      ((sum_le_card_nsmul _ _ 2 fun Y hY => (mem_filter.1 hY).2).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right 2 ((card_filter_le _ _).trans hj)
  exact (sum_le_card_nsmul _ _ 3 fun x _ => wj3 H x).trans (Nat.mul_le_mul_right 3 h5)

/-- **The blocks are paid**, up to exceptional blocks. -/
lemma pay_N {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShN N m B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if Exc N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hcard : S.card + O.card = B.card := by rw [← hSO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hm : (11532 : ℚ) ≤ m := by exact_mod_cast H.hm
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
  have hO1 : ∀ Y ∈ O, (99 / 100 : ℚ) ≤ x Y := fun Y hY => by
    rcases (by have := hO Y hY; omega : sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h
    · exact (hx Y (hOB hY)).two h
    · have := (hx Y (hOB hY)).three h
      linarith [hcT0 Y]
  have hOs : (99 / 100 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO1
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y := fun Y hY => ((hx Y (hSB hY)).one (hS Y hY)).1
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg hS0
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : Exc N m B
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
  by_cases hbig : m ≤ 8 * (2 * A.card)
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
    have h1' : (560 * m : ℚ) ≤ cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ) := by exact_mod_cast h1
    have h4 : (560 : ℚ) ≤ (cC N B S : ℚ) / m + (∑ Y ∈ O, (cT N B Y : ℚ)) / m := by
      rw [← add_div, le_div_iff₀ hM]; linarith
    have : 0 ≤ ∑ Y ∈ O, x Y := le_trans (by nlinarith) hOs
    linarith
  -- few single vertices
  push Not at hbig
  have hcT1 : ∀ y, N.π y ∈ S → (cT N B (N.π y) : ℚ) ≤ 19 / 50 * m * (w y + j y) := by
    intro y hy
    have h2 := cT_small H N hone (hS _ hy)
    have h3 := wt_small H N hSO hj
    change _ ≤ (A.card + 4) * 3 at h3
    have hm' := H.hm
    have h6 : 50 * cT N B (N.π y) ≤ 19 * m * (w y + j y) := by
      calc _ ≤ 50 * (2 * wj w j y * ((A.card + 4) * 3)) := Nat.mul_le_mul_left _ (h2.trans (Nat.mul_le_mul_left _ h3))
        _ = (300 * (A.card + 4)) * (w y + j y) := by rw [wj_eq]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    have h6 : (50 * cT N B (N.π y) : ℚ) ≤ 19 * m * (w y + j y) := by exact_mod_cast h6
    linarith
  have hdeg : ∀ y, (5 / 6 : ℚ) * w y ≤ ((∑ t, ct N (N.π y) t : ℕ) : ℚ) / m := by
    intro y
    have k1 := H.deg_ge y
    have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
      rw [← sum_deg N (N.π y)]
      exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
    have k3 : (m * w y : ℚ) ≤ (∑ t, ct N (N.π y) t : ℕ) + n * w y := by
      exact_mod_cast k1.trans (Nat.add_le_add_right k2 _)
    have k4 : (6 * n : ℚ) * w y ≤ m * w y := by
      gcongr; exact_mod_cast (by have := H.hn; omega : 6 * n ≤ m)
    rw [le_div_iff₀ hM]; linarith
  have w1 : ∀ y, (1 : ℚ) ≤ w y ∧ (w y : ℚ) ≤ 2 := fun y =>
    ⟨by exact_mod_cast (H.w12 y).1, by exact_mod_cast (H.w12 y).2⟩
  by_cases hbig2 : 56 ≤ A.card
  · -- still at least 56 single vertices, each of them pays a little
    have h1 : ∀ Y ∈ S, (1 / 28 : ℚ) ≤ x Y := by
      intro Y hY
      have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2.1
      obtain ⟨y, rfl⟩ := N.surj Y
      have h2 := hcT1 y hY
      have h5 : (cT N B (N.π y) : ℚ) / m ≤ 19 / 50 * (w y + j y) := by
        rw [div_le_iff₀ hM]; linarith
      have h6 : (2 * j y : ℚ) ≤ w y := by exact_mod_cast H.j2 y
      rcases (by have := H.j1 y; omega : j y = 0 ∨ j y = 1) with h7 | h7 <;> rw [h7] at h5 h6 <;> push_cast at h5 h6 <;>
        linarith [hdeg y, (w1 y).1]
    have h2 : (1 / 28 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h1
    have h3 : A.card ≤ S.card := by
      refine card_le_card_of_injOn N.π (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2) ?_
      intro y hy z hz h
      exact one_inj N (hS _ (mem_filter.1 (mem_coe.1 hz)).2) h
    have h4 : (56 : ℚ) ≤ S.card := by exact_mod_cast hbig2.trans h3
    linarith [mul_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100) hO0]
  push Not at hbig2
  by_cases hbig3 : 22 ≤ A.card
  · -- at least 22 single vertices
    have h1 : ∀ Y ∈ S, (1 / 11 : ℚ) ≤ x Y := by
      intro Y hY
      have h1 := ((hx Y (hSB hY)).one (hS Y hY)).2.1
      obtain ⟨y, rfl⟩ := N.surj Y
      have h2 := (cT_small H N hone (hS _ hY)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (wj3 H y))
        ((wt_small H N hSO hj).trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right hbig2.le 4))))
      have h3 : (cT N B (N.π y) : ℚ) ≤ 1080 := by exact_mod_cast h2
      have h5 : (cT N B (N.π y) : ℚ) / m ≤ 47 / 500 := by
        rw [div_le_iff₀ hM]; linarith
      linarith [hdeg y, (w1 y).1]
    have h2 : (1 / 11 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h1
    have h3 : A.card ≤ S.card := by
      refine card_le_card_of_injOn N.π (fun y hy => (mem_filter.1 (mem_coe.1 hy)).2) ?_
      intro y hy z hz h
      exact one_inj N (hS _ (mem_filter.1 (mem_coe.1 hz)).2) h
    have h4 : (22 : ℚ) ≤ S.card := by exact_mod_cast hbig3.trans h3
    linarith [mul_nonneg (by norm_num : (0 : ℚ) ≤ 99 / 100) hO0]
  push Not at hbig3
  have hsmall : ∀ Y ∈ S, (12 / 25 : ℚ) ≤ x Y := by
    intro Y hY
    refine ((hx Y (hSB hY)).one (hS Y hY)).2.2.1 ?_
    obtain ⟨y, rfl⟩ := N.surj Y
    have h2 := (cT_small H N hone (hS _ hY)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (wj3 H y))
      ((wt_small H N hSO hj).trans (Nat.mul_le_mul_right 3 (Nat.add_le_add_right (by omega : A.card ≤ 21) 4))))
    rw [div_le_iff₀ hM]
    have h3 : (cT N B (N.π y) : ℚ) ≤ 450 := by exact_mod_cast h2
    linarith
  have hSs' : (12 / 25 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hsmall
  -- four single vertices
  have hfour : O.card = 0 → S.card = 4 → 2 ≤ ∑ Y ∈ S, x Y := by
    intro h0 h4
    have hO' : O = ∅ := card_eq_zero.1 h0
    have h5 : ∀ Y ∈ S, (1 / 2 : ℚ) ≤ x Y := by
      intro Y hY
      refine ((hx Y (hSB hY)).one (hS Y hY)).2.2.2 ?_
      obtain ⟨y, rfl⟩ := N.surj Y
      have h6 : ∑ x ∈ univ.filter (fun x => N.π x ∈ B ∧ sz N (N.π x) ≤ 2), wj w j x ≤ 4 * 3 := by
        refine (sum_le_card_nsmul _ _ 3 fun x _ => wj3 H x).trans (Nat.mul_le_mul_right 3 ?_)
        rw [← h4]
        refine card_le_card_of_injOn N.π (fun z hz => ?_) fun z hz z' hz' h => ?_
        · have := (mem_filter.1 (mem_coe.1 hz)).2.1
          rw [← hSO, hO', union_empty] at this; exact this
        · have := (mem_filter.1 (mem_coe.1 hz')).2.1
          rw [← hSO, hO', union_empty] at this
          exact one_inj N (hS _ this) h
      have h2 := (cT_small H N hone (hS _ hY)).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (wj3 H y)) h6)
      rw [div_le_iff₀ hM]
      have h3 : (cT N B (N.π y) : ℚ) ≤ 72 := by exact_mod_cast h2
      linarith
    have h6 : (1 / 2 : ℚ) * S.card ≤ ∑ Y ∈ S, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h5
    rw [h4] at h6; push_cast at h6; linarith
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [h0] at hOs; push_cast at hOs
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have : (3 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 3 ≤ S.card)
      linarith
    · by_cases h4 : S.card = 4
      · have := hfour h0 h4; linarith
      · have : (5 : ℚ) ≤ S.card := by exact_mod_cast (by omega : 5 ≤ S.card)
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
theorem account : 1 + ∑ Y : N.P, keep N w m 0 Y ≤ 0 := by
  have hm : (11532 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  choose x hx using fun Y => exists_shareN H N Y
  have h1 : ∑ Y : N.P, gN N m 0 Y ≤ Fintype.card V - 2 * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gN N m 0 Y = ∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P +
        (1 + 0) * ((∑ Y : N.P, (cL N Y : ℚ)) / m - (∑ Y : N.P, (cQ N Y : ℚ)) / m) := by
      simp only [gN, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hM.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; nlinarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gN N m 0 Y + ∑ B ∈ big N, (B.card : ℚ) - ∑ Y, keep N w m 0 Y := by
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
  let E := (big N).filter fun B => Exc N m B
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
    unfold Exc at hB hC
    omega
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  linarith

end

end ReflShift.F
