import MixedTop.Share

/-! The blocks are paid, and the account. -/

namespace MixedTop

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Dense hiding gN
open DenseSharp (gN)
open OddOrders (tt sng cT_zero' tt_eq' cT_le_deg one_inj)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w lo : V → ℕ} {m n : ℕ}

section
variable (H : SysT τ w lo m n) (N : Normal τ)
include H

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
lemma pay_N {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShT N m B Y (x Y)) :
    (B.card : ℚ) - wt B.card - (if ExcT N m B then 2 else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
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
  by_cases hexc : ExcT N m B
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
  -- fewer than `m / 50` single vertices
  push Not at hbig
  by_cases hbig2 : m ≤ 700 * A.card
  · -- still at least `m / 700` single vertices, each of them pays a little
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
      have h5 : (cT N B (N.π y) : ℚ) / m ≤ 33 / 100 := by
        rw [div_le_iff₀ hM]
        have h6 : (cT N B (N.π y) : ℚ) ≤ (A.card + 4) * 16 := by
          exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
        have hb : (50 * A.card : ℚ) < m := by exact_mod_cast hbig
        linarith
      have k1 := H.deg_ge y
      have k2 : (univ.filter fun t => y ∈ τ t).card ≤ ∑ t, ct N (N.π y) t := by
        rw [← sum_deg N (N.π y)]
        exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
      have k3 : m ≤ 2 * ∑ t, ct N (N.π y) t := by
        have h7 : m * 1 ≤ m * w y := Nat.mul_le_mul_left _ (H.w14 y).1
        have h8 : 1000 * n * w y ≤ 213 * m * w y := Nat.mul_le_mul_right _ H.hn
        rw [mul_assoc, mul_assoc] at h8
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
    have h4 : (m : ℚ) ≤ 700 * S.card := by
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
    have hb : (700 * A.card : ℚ) < m := by exact_mod_cast hbig2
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
theorem account : 1 + ∑ Y : N.P, keep N w m Y ≤ 0 := by
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  choose x hx using fun Y => exists_shareN H N Y
  have h1 : ∑ Y : N.P, gN N m Y ≤ Fintype.card V - 2 * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gN N m Y = ∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / m - (∑ Y : N.P, (cQ N Y : ℚ)) / m) := by
      simp only [gN, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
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
      ∑ Y, gN N m Y + ∑ B ∈ big N, (B.card : ℚ) - ∑ Y, keep N w m Y := by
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
  let E := (big N).filter fun B => ExcT N m B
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
    unfold ExcT at hB hC
    omega
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  linarith

end

end MixedTop
