import ReflCells.GCnt

/-! Tetrahedral cells, for points in `g` cells and every `g ≥ 5`. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

lemma arith_e {g w v K τ D D1 D2 N1 N2 F : ℕ} (g5 : 5 ≤ g) (h2 : 6 ≤ w + 2 * v) (t1 : τ ≤ g * v)
    (t2 : w + v + 0 ≤ 4 → τ ≤ 1) (t3 : w + v + 0 ≤ 5 → τ ≤ 2) (k : K ≤ τ) (hD : D ≤ 2 * K + D1 + D2)
    (d1 : D1 ≤ 2 * g * N1) (d2 : D2 ≤ 2 * g * N2)
    (hF : 3 * K + 3 * (g * N1) + 3 * D1 + 4 * (g * N2) + D2 ≤ F + 12 * N1 + 8 * N2) (F1 : F + w ≤ g * w + g * v) :
    D + 4 * g ≤ g * (w + 2 * v) := by
  rw [mul_assoc] at d1 d2
  rw [show g * (w + 2 * v) = g * w + 2 * (g * v) by ring]
  have a1 : 5 * N1 ≤ g * N1 := Nat.mul_le_mul_right _ g5
  have a2 : 5 * N2 ≤ g * N2 := Nat.mul_le_mul_right _ g5
  by_cases h : 44 ≤ 6 * w + 10 * v
  · have a3 : g * 44 ≤ g * (6 * w + 10 * v) := Nat.mul_le_mul_left _ h
    rw [show g * (6 * w + 10 * v) = 6 * (g * w) + 10 * (g * v) by ring] at a3
    omega
  have hN1 : N1 = 0 ∨ N1 = 1 ∨ g * 2 ≤ g * N1 := by
    rcases (by omega : N1 = 0 ∨ N1 = 1 ∨ 2 ≤ N1) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Nat.mul_le_mul_left _ h))]
  have hN2 : N2 = 0 ∨ N2 = 1 ∨ g * 2 ≤ g * N2 := by
    rcases (by omega : N2 = 0 ∨ N2 = 1 ∨ 2 ≤ N2) with h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Nat.mul_le_mul_left _ h))]
  have hw : w ≤ 7 := by omega
  have hv : v ≤ 4 := by omega
  rcases hN1 with rfl | rfl | hN1 <;> rcases hN2 with rfl | rfl | hN2 <;> interval_cases w <;> interval_cases v <;> omega

section
variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}
variable (H : Cy g 𝓚 bag C M π 𝓒)
include H

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

/-- **No loss at a part with two bags.** -/
lemma Cy.zero_e (h2 : cc π Y = 2) {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h3 : 3 ≤ (Wp bag C π B).card)
    (hE : g * (Wp bag C π B).card + 1 ≤ 2 * g + Ph 𝓚 bag C π B) : False := by
  have nC := H.noC hY hB
  have hY4 : (pts bag π Y).card ≤ 4 := by
    obtain ⟨s1, s2⟩ := H.sizes Y
    rw [ite_eq_right hY] at s1 s2
    omega
  -- a point with many cells in the block
  have cnt : Ph 𝓚 bag C π B = ∑ p ∈ Wp bag C π B, ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
    have h1 : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = ∑ p ∈ Wp bag C π B, if p ∈ κ then 1 else 0 := fun κ _ => by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    rw [Ph, sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun p _ => by rw [card_filter]
  obtain ⟨p, hp, hmax⟩ := exists_max_image (Wp bag C π B) (fun p => ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card)
    (card_pos.1 (by omega))
  have h4 : Ph 𝓚 bag C π B ≤ (Wp bag C π B).card * ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
    rw [cnt, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax
  have h5 := H.tet.star_ge p (KB_sub (bag := bag) (π := π) B)
  set S := ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).biUnion fun κ => κ.erase p with hS
  have mS : ∀ {q}, q ∈ S ↔ q ≠ p ∧ ∃ κ ∈ KB 𝓚 bag π B, p ∈ κ ∧ q ∈ κ := fun {q} => by
    rw [hS]; simp only [mem_biUnion, mem_filter, mem_erase]
    exact ⟨fun ⟨κ, h, h'⟩ => ⟨h'.1, κ, h.1, h.2, h'.2⟩, fun ⟨h, κ, h1, h2, h3⟩ => ⟨κ, ⟨h1, h2⟩, h, h3⟩⟩
  have h6 : (S ∩ pts bag π Y).card ≤ 2 := by
    rw [← h2, ← card_image_of_injOn (s := S ∩ pts bag π Y) (f := bag)]
    · refine card_le_card fun v hv => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hv
      exact mem_filter.2 ⟨mem_univ _, mem_pts.1 (mem_inter.1 hq).2⟩
    · intro q hq q' hq' e
      by_contra hne
      obtain ⟨q1, q2⟩ := mem_inter.1 (mem_coe.1 hq)
      obtain ⟨q3, q4⟩ := mem_inter.1 (mem_coe.1 hq')
      obtain ⟨q5, κ₁, a1, a2, a3⟩ := mS.1 q1
      obtain ⟨q6, κ₂, b1, b2, b3⟩ := mS.1 q3
      obtain ⟨-, κ, c1, c2, c3, c, hc, hc'⟩ := H.bg.pr q q' hne e fun h => hY ⟨q, h, mem_pts.1 q2⟩
      have h8 := H.tet.tri q q' p hne q5 q6 κ c1 κ₁ (KB_sub B a1) κ₂ (KB_sub B b1) c2 c3 a3 a2 b3 b2
      have h9 := H.tet.one κ c1 κ₁ (KB_sub B a1) p q q5.symm h8 c2 a2 a3
      rw [h9] at hc'
      exact nC c hc ((mem_KB.1 a1).2.2 c hc')
  have h7 : S ⊆ (Wp bag C π B).erase p ∪ (S ∩ pts bag π Y) := by
    intro q hq
    obtain ⟨q1, κ, k1, k2, k3⟩ := mS.1 hq
    have h8 := (mem_KB.1 k1).2.2 q k3
    by_cases h : π (bag q) ∈ Sm bag C π B
    · exact mem_union_left _ (mem_erase.2 ⟨q1, mem_filter.2 ⟨mem_univ _, h⟩⟩)
    · exact mem_union_right _ (mem_inter.2 ⟨hq, mem_pts.2 ((H.DDB hB).2.2.2 _ h8 h)⟩)
  have h8 := (card_le_card h7).trans (card_union_le _ _)
  rw [card_erase_of_mem hp, h5] at h8
  have h9 : ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card ≤ g := by
    rw [← H.tet.dg p]; exact card_le_card (filter_subset_filter _ (KB_sub B))
  have s6 : 6 ≤ (Wp bag C π B).card := by
    by_contra h
    generalize ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card = k at *
    generalize (Wp bag C π B).card = s at *
    have : s ≤ 5 := by omega
    have := H.g5
    interval_cases s <;> omega
  obtain ⟨T, t1, t2⟩ := H.stars nC
  have t3 := H.esc (C := C) t2
  set Z := (Wp bag C π B ∪ pts bag π Y)ᶜ with hZ
  have mZ : ∀ {z}, z ∈ Z ↔ z ∉ Wp bag C π B ∧ z ∉ pts bag π Y := fun {z} => by rw [hZ, mem_compl, mem_union, not_or]
  have z6 : 6 ≤ Z.card := by
    have h10 : T ⊆ (T ∩ Wp bag C π B) ∪ pts bag π Y ∪ Z := by
      intro t ht
      by_cases c1 : t ∈ Wp bag C π B
      · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨ht, c1⟩))
      by_cases c2 : t ∈ pts bag π Y
      · exact mem_union_left _ (mem_union_right _ c2)
      · exact mem_union_right _ (mZ.2 ⟨c1, c2⟩)
    have h11 := (card_le_card h10).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have := H.g5
    omega
  have c1 := H.tet.cut6 (Wp bag C π B) s6 (z6.trans (card_le_card fun z hz => mem_compl.2 (mZ.1 hz).1))
  have c2 := H.tet.cut6 Z z6 (s6.trans (card_le_card fun z hz => mem_compl.2 fun h => (mZ.1 h).1 hz))
  have c3 : cut 𝓚 (Wp bag C π B) + cut 𝓚 Z ≤ 3 * ∑ κ ∈ 𝓚, (κ ∩ pts bag π Y).card +
      6 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
    have e1 : ∀ κ ∈ 𝓚, (κ ∩ Wp bag C π B).card + (κ ∩ pts bag π Y).card + (κ ∩ Z).card = 4 := by
      intro κ hκ
      have hd : Disjoint (Wp bag C π B) (pts bag π Y) := by
        rw [disjoint_left]; intro x h h'
        have h5 := (mem_Wp.1 h).2
        rw [mem_pts.1 h'] at h5
        exact h5 (H.DDB hB).2.2.1
      rw [← H.tet.c4 κ hκ, ← card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right), ← inter_union_distrib_left,
        ← card_union_of_disjoint, ← inter_union_distrib_left, hZ, union_compl, inter_univ]
      rw [disjoint_left]; intro z h6 h7
      exact mem_compl.1 (mem_inter.1 h7).2 (mem_inter.1 h6).2
    rw [cut, cut, ← sum_add_distrib, ← sum_sdiff (KB_sub (bag := bag) (π := π) B),
      ← sum_sdiff (f := fun κ : Finset P => (κ ∩ pts bag π Y).card) (KB_sub (bag := bag) (π := π) B), mul_add]
    have i1 : ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, ((κ ∩ Wp bag C π B).card * (4 - (κ ∩ Wp bag C π B).card) +
        (κ ∩ Z).card * (4 - (κ ∩ Z).card)) ≤ 3 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card +
        6 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun κ hκ => ?_
      have := e1 κ (mem_sdiff.1 hκ).1
      generalize (κ ∩ Wp bag C π B).card = x at *
      generalize (κ ∩ Z).card = z at *
      have hx : x ≤ 4 := by omega
      have hz : z ≤ 4 := by omega
      interval_cases x <;> interval_cases z <;> omega
    have i2 : ∑ κ ∈ KB 𝓚 bag π B, ((κ ∩ Wp bag C π B).card * (4 - (κ ∩ Wp bag C π B).card) +
        (κ ∩ Z).card * (4 - (κ ∩ Z).card)) ≤ 3 * ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card := by
      rw [mul_sum]
      refine sum_le_sum fun κ hκ => ?_
      have h1 := e1 κ (KB_sub B hκ)
      have h2 := H.sumY hB hκ
      have h3 : (κ ∩ Z).card = 0 := by omega
      rw [h3]
      generalize (κ ∩ Wp bag C π B).card = x at *
      have hx : x ≤ 4 := by omega
      interval_cases x <;> omega
    omega
  rw [H.tet.sum_card] at c3
  have c4 := H.out (C := C) B
  have := H.g5
  have c5 : g * (pts bag π Y).card ≤ g * 4 := Nat.mul_le_mul_left _ hY4
  omega

/-- The types of losses. -/
lemma Cy.ptA_e {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h0 : 0 < ls g 𝓚 bag C π B) :
    ls g 𝓚 bag C π B ≤ 2 * g ∧
    ((KB 𝓚 bag π B ⊆ TT 𝓚 bag C π Y ∧ ls g 𝓚 bag C π B ≤ 2 * (KB 𝓚 bag π B).card ∧
      3 * (KB 𝓚 bag π B).card ≤ Flg 𝓚 bag π Y B) ∨
    3 ≤ cc π Y ∧ (3 * g + 3 * ls g 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B + 12 ∨
      4 * g + ls g 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B + 8)) := by
  have nC := H.noC hY hB
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := ls g 𝓚 bag C π B) rfl h0
  refine ⟨l1, ?_⟩
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · right
    have hcc : 2 ≤ cc π Y := ((H.DDB hB).2.2.1).resolve_right hY
    refine ⟨?_, ?_⟩
    · by_contra h
      exact H.zero_e hY (by omega) hB h3 (by omega)
    · rcases H.pays hB l3 h0 h3 with h | h | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr h
      · have h1 := H.small_out nC h
        have := H.g5
        omega
  · left
    obtain ⟨r1, r2⟩ := l4.resolve_right h3
    obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB r1
    have key : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = 1 := by
      intro κ hκ
      refine le_antisymm ?_ (H.cross_one hB x4 hκ)
      rw [x4, ← (H.small x3).1]
      exact H.inj_card (KB_sub B hκ) (fun c hc h => nC c hc ((mem_KB.1 hκ).2.2 c h)) X
    have hP : Ph 𝓚 bag C π B = (KB 𝓚 bag π B).card := by
      rw [Ph, sum_congr rfl key, sum_const, smul_eq_mul, mul_one]
    have h4 := (H.FlY hB).2
    refine ⟨fun κ hκ => ?_, by omega, by omega⟩
    obtain ⟨k1, k2, k3⟩ := mem_KB.1 hκ
    have h5 := H.sumY hB hκ
    have h6 := key κ hκ
    exact mem_TT.2 ⟨k1, k2, fun c hc h => nC c hc (k3 c h), by omega⟩

/-- **A big part without `C`** pays for its blocks. -/
lemma Cy.payA_e (hb : Big bag C π Y) :
    ∑ B ∈ DD bag C π 𝓒 Y, ls g 𝓚 bag C π B + 4 * g ≤ 2 * g * cc π Y := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  obtain ⟨t1, t2, t3, t4⟩ := H.card_TT hY
  set 𝓓 := DD bag C π 𝓒 Y with h𝓓
  let δ : Finset Q → ℕ := fun B => ls g 𝓚 bag C π B
  let T : Finset Q → Prop := fun B => KB 𝓚 bag π B ⊆ TT 𝓚 bag C π Y ∧ δ B ≤ 2 * (KB 𝓚 bag π B).card ∧
    3 * (KB 𝓚 bag π B).card ≤ Flg 𝓚 bag π Y B
  let N : Finset Q → Prop := fun B => 3 * g + 3 * δ B ≤ Flg 𝓚 bag π Y B + 12
  let kT : Finset Q → ℕ := fun B => if T B then (KB 𝓚 bag π B).card else 0
  let d1 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ N B then δ B else 0
  let d2 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ ¬ N B then δ B else 0
  let n1 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ N B then 1 else 0
  let n2 : Finset Q → ℕ := fun B => if 0 < δ B ∧ ¬ T B ∧ ¬ N B then 1 else 0
  have pt : ∀ B ∈ 𝓓, δ B ≤ 2 * kT B + d1 B + d2 B ∧ d1 B ≤ 2 * g * n1 B ∧ d2 B ≤ 2 * g * n2 B ∧
      3 * kT B + 3 * g * n1 B + 3 * d1 B + 4 * g * n2 B + d2 B ≤ Flg 𝓚 bag π Y B + 12 * n1 B + 8 * n2 B ∧
      (cc π Y = 2 → n1 B = 0 ∧ n2 B = 0) := by
    intro B hB
    by_cases h0 : 0 < δ B
    · obtain ⟨a1, a2⟩ := H.ptA_e hY hB h0
      by_cases hT : T B
      · simp only [kT, d1, d2, n1, n2, hT, not_true, false_and, and_false, ite_true, ite_false, mul_zero, add_zero]
        exact ⟨hT.2.1, by omega, by omega, hT.2.2, by simp⟩
      obtain ⟨a3, a4⟩ := a2.resolve_left hT
      by_cases hN : N B
      · simp only [kT, d1, d2, n1, n2, hT, hN, h0, not_true, not_false_eq_true, and_self, and_false, ite_true, ite_false, mul_zero, add_zero,
          mul_one, zero_add]
        change 3 * g + 3 * δ B ≤ _ at hN
        exact ⟨le_rfl, a1, by omega, by omega, by omega⟩
      · have h5 := a4.resolve_left hN
        simp only [kT, d1, d2, n1, n2, hT, hN, h0, not_false_eq_true, and_self, and_false, ite_true, ite_false, mul_zero, add_zero,
          mul_one, zero_add]
        exact ⟨le_rfl, by omega, a1, h5, by omega⟩
    · have h1 : δ B = 0 := by omega
      have h2 : 3 * kT B ≤ Flg 𝓚 bag π Y B := by
        by_cases hT : T B
        · simp only [kT, hT, ite_true]; exact hT.2.2
        · simp only [kT, hT, ite_false]; omega
      have e1 : d1 B = 0 := by simp [d1, h1]
      have e2 : d2 B = 0 := by simp [d2, h1]
      have e3 : n1 B = 0 := by simp [n1, h1]
      have e4 : n2 B = 0 := by simp [n2, h1]
      rw [h1, e1, e2, e3, e4]
      exact ⟨by omega, by omega, by omega, by omega, fun _ => ⟨rfl, rfl⟩⟩
  have s1 := sum_le_sum fun B hB => (pt B hB).1
  have s2 := sum_le_sum fun B hB => (pt B hB).2.1
  have s3 := sum_le_sum fun B hB => (pt B hB).2.2.1
  have s4 := sum_le_sum fun B hB => (pt B hB).2.2.2.1
  simp only [sum_add_distrib, ← mul_sum] at s1 s2 s3 s4
  have s5 : cc π Y = 2 → ∑ B ∈ 𝓓, n1 B = 0 ∧ ∑ B ∈ 𝓓, n2 B = 0 := fun h =>
    ⟨sum_eq_zero fun B hB => ((pt B hB).2.2.2.2 h).1, sum_eq_zero fun B hB => ((pt B hB).2.2.2.2 h).2⟩
  have s6 : ∑ B ∈ 𝓓, kT B ≤ (TT 𝓚 bag C π Y).card := by
    rw [← sum_filter, ← card_biUnion]
    · refine card_le_card fun κ hκ => ?_
      obtain ⟨B, hB, h⟩ := mem_biUnion.1 hκ
      exact (mem_filter.1 hB).2.1 h
    · intro B hB B' hB' hne
      rw [Function.onFun, disjoint_left]
      intro κ h h'
      exact hne (H.uniq (mem_KB.1 h).2.1 (mem_DD.1 (mem_filter.1 (mem_coe.1 hB)).1).1
        (mem_DD.1 (mem_filter.1 (mem_coe.1 hB')).1).1 (mem_KB.1 h).2.2 (mem_KB.1 h').2.2)
  have s7 := H.sum_FlA hY
  have t4' : 3 ≤ cc π Y ∨ (TT 𝓚 bag C π Y).card = 0 := by
    rcases (TT 𝓚 bag C π Y).eq_empty_or_nonempty with h | h
    · exact Or.inr (by rw [h, card_empty])
    · exact Or.inl (t4 h)
  obtain ⟨z1, z2⟩ := H.sizes Y
  rw [ite_eq_right hY] at z1 z2
  have s8 : ww bag M π Y + 4 ≤ 4 * g := (Nat.add_le_add_right (card_le_card inter_subset_right) 4).trans H.bg.few
  change ∑ B ∈ 𝓓, δ B + 4 * g ≤ _
  generalize ∑ B ∈ 𝓓, δ B = D at *
  generalize ∑ B ∈ 𝓓, kT B = K at *
  generalize ∑ B ∈ 𝓓, d1 B = D1 at *
  generalize ∑ B ∈ 𝓓, d2 B = D2 at *
  generalize ∑ B ∈ 𝓓, n1 B = N1 at *
  generalize ∑ B ∈ 𝓓, n2 B = N2 at *
  rw [z2] at t2 t3
  generalize ∑ B ∈ 𝓓, Flg 𝓚 bag π Y B = F at *
  generalize (TT 𝓚 bag C π Y).card = τ at *
  rw [show 2 * g * cc π Y = g * (ww bag M π Y + 2 * uu bag C M π Y) by rw [add_zero] at z1; rw [← z1]; ring]
  generalize ww bag M π Y = w at *
  generalize uu bag C M π Y = v at *
  generalize cc π Y = x at *
  rcases h : x with _ | _ | _ | x
  · omega
  · omega
  · obtain ⟨n1, n2⟩ := s5 h
    subst n1 n2
    have : g * (w + 2 * v) = g * 4 := by congr 1; omega
    omega
  · exact arith_e H.g5 (by omega) t1 t2 t3 s6 s1 (by omega) (by omega) (by
      rw [mul_assoc 3, mul_assoc 4] at s4; exact s4) s7

end

set_option maxHeartbeats 1000000 in
theorem Cy.contra_e 
    (hc : Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card ≤ 2 * Fintype.card Q) : False := by
  obtain ⟨c₀, hc₀⟩ := card_pos.1 (by have := H.bg.C2; omega : 0 < C.card)
  set Bg := univ.filter fun Y => Big bag C π Y with hBg
  set S := univ.filter fun Y => ¬ Big bag C π Y with hS
  have e0 : Bg.card + S.card = Fintype.card Q := by
    rw [hBg, hS, card_filter_add_card_filter_not, card_univ]
  have e1 : Fintype.card V = ∑ Y ∈ Bg, cc π Y + S.card := by
    have h1 : Fintype.card V = ∑ Y, cc π Y := by
      rw [← card_univ, card_eq_sum_card_fiberwise (f := π) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
      rfl
    rw [h1, ← sum_filter_add_sum_filter_not univ fun Y => Big bag C π Y]
    congr 1
    rw [card_eq_sum_ones]
    exact sum_congr rfl fun Y hY => (H.small (mem_filter.1 hY).2).1
  have e2 : ∑ B ∈ 𝓒, lag 𝓚 bag C π B = 2 * g * S.card := by
    have h1 : ∀ B ∈ 𝓒, lag 𝓚 bag C π B = ∑ X ∈ S, (3 - (pts bag π X).card) * Flg 𝓚 bag π X B := by
      intro B hB
      refine sum_subset (fun X hX => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hX).2⟩) fun X hX hX' => ?_
      have hX := (mem_filter.1 hX).2
      have h2 : Flg 𝓚 bag π X B = 0 := by
        refine sum_eq_zero fun κ hκ => card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p hp => hX' ?_)
        obtain ⟨h3, h4⟩ := mem_inter.1 hp
        rw [← mem_pts.1 h4]
        rw [← mem_pts.1 h4] at hX
        exact mem_filter.2 ⟨(mem_filter.1 hκ).2.2 p h3, hX⟩
      rw [h2, mul_zero]
    rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun X hX => ?_
    have hX := (mem_filter.1 hX).2
    have h3 : ∑ B ∈ 𝓒, Flg 𝓚 bag π X B = g * (pts bag π X).card := by
      rw [← H.tet.sum_card]
      unfold Flg
      rw [← sum_biUnion]
      · refine sum_subset (fun κ hκ => ?_) fun κ hκ hκ' => ?_
        · obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ; exact (mem_filter.1 h).1
        · refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun p hp => hκ' ?_)
          obtain ⟨h3, h4⟩ := mem_inter.1 hp
          have h5 := H.cross hX hκ h3 (mem_pts.1 h4)
          obtain ⟨B, hB, h6⟩ := H.block hκ h5
          exact mem_biUnion.2 ⟨B, hB, mem_filter.2 ⟨hκ, h5, h6⟩⟩
      · intro B hB B' hB' hne
        rw [Function.onFun, disjoint_left]
        intro κ h h'
        obtain ⟨-, h2, h3⟩ := mem_filter.1 h
        obtain ⟨-, -, h4⟩ := mem_filter.1 h'
        exact hne (H.uniq h2 (mem_coe.1 hB) (mem_coe.1 hB') h3 h4)
    rw [← mul_sum, h3]
    have h4 := (H.small_pts hX).1
    have h5 := H.pts_pos X
    rcases (by omega : (pts bag π X).card = 1 ∨ (pts bag π X).card = 2) with h | h <;> rw [h] <;> omega
  have e3 : ∀ B ∈ 𝓒, lag 𝓚 bag C π B ≤ 2 * g * wt B.card + ∑ Y ∈ Bg,
      if B.filter (fun X => Big bag C π X) = {Y} then ls g 𝓚 bag C π B else 0 := by
    intro B hB
    rcases Nat.lt_trichotomy (B.filter fun X => Big bag C π X).card 1 with h | h | h
    · exact (H.none hB (card_eq_zero.1 (by omega))).trans (Nat.le_add_right _ _)
    · obtain ⟨Y, hY⟩ := card_eq_one.1 h
      have h1 : Y ∈ Bg := mem_filter.2 ⟨mem_univ _, (H.DDB (mem_DD.2 ⟨hB, hY⟩)).2.2.1⟩
      have h2 := single_le_sum (f := fun Y => if B.filter (fun X => Big bag C π X) = {Y} then
        ls g 𝓚 bag C π B else 0) (fun _ _ => Nat.zero_le _) h1
      simp only [ite_eq_left hY] at h2
      unfold ls at h2 ⊢
      omega
    · exact (H.many h).trans (Nat.le_add_right _ _)
  have e4 := sum_le_sum e3
  rw [e2, sum_add_distrib, ← mul_sum, sum_comm] at e4
  have e5 : ∀ Y ∈ Bg, (∑ B ∈ 𝓒, if B.filter (fun X => Big bag C π X) = {Y} then ls g 𝓚 bag C π B else 0) + 4 * g ≤
      2 * g * cc π Y + if Y = π (bag c₀) then 6 * g - 1 else 0 := by
    intro Y hY
    rw [← sum_filter]
    by_cases h : ∃ c ∈ C, π (bag c) = Y
    · have h1 : Y = π (bag c₀) := by
        obtain ⟨c, hc, rfl⟩ := h
        rw [(H.bg.Cb c hc c₀).2 hc₀]
      rw [ite_eq_left h1]
      have h2 := H.payC h
      change ∑ B ∈ DD bag C π 𝓒 Y, ls g 𝓚 bag C π B + 4 * g ≤ _
      omega
    · exact (H.payA_e h (mem_filter.1 hY).2).trans (Nat.le_add_right _ _)
  have e6 := sum_le_sum e5
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at e6
  have e7 : ∑ Y ∈ Bg, (if Y = π (bag c₀) then 6 * g - 1 else 0) ≤ 6 * g - 1 := by
    rw [sum_ite_eq']; split_ifs <;> omega
  have g5 := H.g5
  have e8 : 2 * g * (Fintype.card V + 3 + ∑ B ∈ 𝓒, wt B.card) ≤ 2 * g * (2 * Fintype.card Q) := Nat.mul_le_mul_left _ hc
  rw [e1, ← e0, show 2 * g * (∑ Y ∈ Bg, cc π Y + S.card + 3 + ∑ B ∈ 𝓒, wt B.card) =
    2 * g * ∑ Y ∈ Bg, cc π Y + 2 * g * S.card + 6 * g + 2 * g * ∑ B ∈ 𝓒, wt B.card by ring,
    show 2 * g * (2 * (Bg.card + S.card)) = 2 * (2 * g * Bg.card) + 2 * (2 * g * S.card) by ring] at e8
  rw [show Bg.card * (4 * g) = 2 * (2 * g * Bg.card) by ring] at e6
  omega

end

/-! ### Lines -/

section
variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {g : ℕ} {tr : T → Finset P} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P}

/-- **The tree**, for an odd number of bags: the lines are the triples of points in the cells. -/
theorem exists_forest_e (g5 : 5 ≤ g) (h3 : ∀ t, (tr t).card = 3) (H : Tg g 𝓚)
    (htr : ∀ κ ∈ 𝓚, ∀ p ∈ κ, ∀ q ∈ κ, ∀ r ∈ κ, p ≠ q → p ≠ r → q ≠ r → ∃ t, p ∈ tr t ∧ q ∈ tr t ∧ r ∈ tr t)
    (K : Bh g 𝓚 bag C M) (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (ReflMap.TU tr bag), IsForest (ReflMap.ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  refine (forest_or_normal Graphic.graphicParity (ReflMap.ta tr bag) (ReflMap.ta_card h3) hV).resolve_right fun ⟨N⟩ => ?_
  obtain ⟨𝓒, L, hc⟩ := ReflCubic.exists_lin h3 N
  refine Cy.contra_e (g := g) (𝓚 := 𝓚) (bag := bag) (C := C) (M := M) (π := N.π) (𝓒 := 𝓒)
    ⟨by omega, H, K, N.surj, L.two_le, L.pair, L.inter, ?_⟩ hc
  intro κ hκ p hp q hq r hr hne B hB h1 h2
  by_cases e1 : N.π (bag p) = N.π (bag r)
  · rw [← e1]; exact h1
  by_cases e2 : N.π (bag q) = N.π (bag r)
  · rw [← e2]; exact h2
  obtain ⟨t, t1, t2, t3⟩ := htr κ hκ p hp q hq r hr (fun h => hne (by rw [h])) (fun h => e1 (by rw [h]))
    fun h => e2 (by rw [h])
  exact L.line t p t1 q t2 r t3 hne e1 B hB h1 h2

end

end ReflCells
