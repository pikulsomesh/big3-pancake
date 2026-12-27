import FaceOverlap.Account

/-! What the three kinds of parts give, and the counts inside one block. -/

namespace FaceOverlap

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open FaceAny (np μ K μ_add μ_mul μ_sum μ_le μ_nonneg μ_congr μ_card μ_pos np_pos np_add np_mono np_sum
  np_biUnion inc pairs PY mem_PY ct_eq card_PY PY_disj ct_le_sz UP mem_UP UP_eq card_UP np_UP)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w n m : ℚ} {P : Finset V}

/-- shares of a part with `k ≥ 3` points -/
def shr (k : ℕ) : ℚ := if k = 3 then 1 / 4 else if k = 4 then 2 / 5 else 1 / 2

/-- What the part `Y` gives to the block `B`. A part with a point in `P` gives the share `l` of its
three-part triples. -/
noncomputable def xx (N : Normal τ) (w n l : ℚ) (P : Finset V) (B : Finset N.P) (Y : N.P) : ℚ :=
  if Y ∈ Sp N P then l * uu N w P B Y else if sz N Y = 1 then -bb N w n Y - tt N w B Y
  else if sz N Y = 2 then -2 else shr (sz N Y) * tt N w B Y

/-- the value of a block -/
noncomputable def val (N : Normal τ) (w n l : ℚ) (P : Finset V) (B : Finset N.P) : ℚ :=
  n * wt B.card + ∑ Y ∈ B, xx N w n l P B Y

section Num
variable {n m r : ℚ}

lemma r_bd (hn : 20 ≤ n) (h0 : 0 ≤ m) (hm : m ≤ n - 4) :
    0 ≤ m / (2 * n - m) ∧ m / (2 * n - m) * (n + 4) ≤ n - 4 ∧ n - m ≤ (1 - m / (2 * n - m)) * n := by
  have h : 0 < 2 * n - m := by linarith
  have e : m / (2 * n - m) * (2 * n - m) = m := div_mul_cancel₀ _ h.ne'
  have h1 : 0 ≤ m / (2 * n - m) := div_nonneg h0 h.le
  generalize m / (2 * n - m) = r at *
  refine ⟨h1, ?_, ?_⟩ <;> nlinarith

/-- the inequality for a part with at least five points -/
lemma big_num {k q t : ℚ} (hn : 20 ≤ n) (_r0 : 0 ≤ r) (hr : r * (n + 4) ≤ n - 4) (h0 : 0 ≤ q) (ht0 : 0 ≤ t)
    (hq : 2 * q ≤ k * (k - 1)) (ht : 2 * q + t ≤ n * k) (hk : 5 ≤ k) :
    1 / 2 * t + r * q + q ≤ n * (k - 2) := by
  have key : r * q ≤ n * (k / 2 - 2) := by
    have h2 : (n + 4) * (r * q) ≤ (n - 4) * q := by nlinarith
    have h3 : (n - 4) * (2 * q) ≤ (n + 4) * (n * (k - 4)) := by
      rcases le_total k (n + 1) with h | h
      · have h5 : (n - 4) * (2 * q) ≤ (n - 4) * (k * (k - 1)) := mul_le_mul_of_nonneg_left hq (by linarith)
        have h6 : (n - 4) * (k * (k - 1)) ≤ (n + 4) * (n * (k - 4)) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 h), mul_nonneg
            (mul_nonneg (sub_nonneg.2 hk) (sub_nonneg.2 h)) (by linarith : 0 ≤ n - 4)]
        linarith
      · have h5 : (n - 4) * (2 * q) ≤ (n - 4) * (n * k) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith [mul_nonneg (by linarith : 0 ≤ n) (sub_nonneg.2 h)]
    have h4 : (n + 4) * (r * q) ≤ (n + 4) * (n * (k / 2 - 2)) := by linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  linarith

lemma shr_ge (k : ℕ) : 1 / 4 ≤ shr k := by unfold shr; split_ifs <;> norm_num
lemma shr_cases {k : ℕ} (hk : 3 ≤ k) : (k = 3 ∧ shr k = 1 / 4) ∨ (k = 4 ∧ shr k = 2 / 5) ∨
    (5 ≤ k ∧ shr k = 1 / 2) := by
  rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | h
  · simp [shr]
  · simp [shr]
  · right; right
    exact ⟨h, by rw [shr, ite_eq_right (by omega), ite_eq_right (by omega)]⟩
end Num

section
variable (H : Sys τ w n m P) (N : Normal τ) {l : ℚ}
include H

lemma XX_q2 (Y : N.P) : XX N w n P Y ≤ m / (2 * n - m) * q2 N w P Y ∧ q2 N w P Y ≤ qq N w Y :=
  ⟨XX_le H N Y, μ_le H.wpos fun t => by split_ifs <;> omega⟩

/-- the ordinary parts -/
lemma ordinary {Y : N.P} (hY : Y ∉ Sp N P) (hF : Y ∉ Fr N P) :
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n l P B Y + XX N w n P Y ≤ LL N w n Y := by
  have hn := H.hn
  obtain ⟨x1, x2⟩ := XX_q2 H N Y
  obtain ⟨r0, r1, -⟩ := r_bd hn H.m0 H.hm
  have q0 := qq_nonneg H N Y
  have g0 := gg_nonneg H N Y
  have p1 := part_le H N hY
  have p2 := qq_le H N hY
  have x3 : XX N w n P Y ≤ m / (2 * n - m) * qq N w Y := x1.trans (mul_le_mul_of_nonneg_left x2 r0)
  rw [sum_at N (fun B => tt_zero N)] at p1
  have t0 : 0 ≤ ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y := sum_nonneg fun B _ => tt_nonneg H N B Y
  generalize m / (2 * n - m) = r at *
  rw [LL]
  have hp := sz_pos N Y
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · obtain ⟨o1, o2⟩ := part_one H N (n := n) h
    rw [sum_at N (fun B => tt_zero N)] at o1
    rw [sum_congr rfl fun B _ => show xx N w n l P B Y = -bb N w n Y - tt N w B Y by simp [xx, hY, h],
      sum_sub_distrib, sum_const, nsmul_eq_mul, h, o2]
    rw [o2, mul_zero] at x3
    have b0 := bb_nonneg H N hY
    have : (1 : ℚ) ≤ ((big N).filter fun B => Y ∈ B).card := by
      have : ∃ B ∈ big N, Y ∈ B := by
        by_contra h'; push Not at h'; exact hF ((mem_Fr N).2 ⟨hY, h, h'⟩)
      obtain ⟨B, hB, hYB⟩ := this
      exact_mod_cast card_pos.2 ⟨B, mem_filter.2 ⟨hB, hYB⟩⟩
    push_cast
    nlinarith
  · rw [sum_congr rfl fun B _ => show xx N w n l P B Y = -2 by simp [xx, hY, h], sum_const, nsmul_eq_mul]
    rw [h] at p1 p2 ⊢
    push_cast at *
    have hr1 : r ≤ 1 := by nlinarith
    rcases ((big N).filter fun B => Y ∈ B).eq_empty_or_nonempty with h0 | h0
    · -- in no block: the triples outside the part pay
      rw [h0, card_empty]
      rw [h0, sum_empty] at p1
      have : 2 * n - qq N w Y * 2 - 4 ≤ gg N w Y + n := by
        have h3 : ∑ x ∈ PY N Y, dg τ w x ≤ 2 * qq N w Y + gg N w Y := by
          rw [Sys.sum_dg, qq, gg, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
          refine μ_le H.wpos fun t => ?_
          change np τ (PY N Y) t ≤ _
          rw [← ct_eq]
          have a1 := shape H N Y t
          have a2 := ct_le_sz N Y t
          have a3 : (im N t).card = 3 → ct N Y t = 0 := fun h => by
            obtain ⟨B, hB, hb⟩ := exists_big H N h
            refine ct_zero N fun h' => ?_
            have : B ∈ (big N).filter fun B => Y ∈ B := mem_filter.2 ⟨hB, hb.2 h'⟩
            rw [h0] at this; exact absurd this (notMem_empty _)
          split_ifs <;> omega
        have h4 : (PY N Y).card • ((n + 4) / 2) ≤ ∑ x ∈ PY N Y, dg τ w x :=
          card_nsmul_le_sum _ _ _ fun x hx => by
            have := H.dg_ge (disjoint_left.1 (PY_P hY) hx); linarith
        rw [card_PY, h, nsmul_eq_mul] at h4
        push_cast at h4
        linarith
      push_cast
      nlinarith
    · have : (1 : ℚ) ≤ ((big N).filter fun B => Y ∈ B).card := by exact_mod_cast card_pos.2 h0
      nlinarith
  · rw [sum_congr rfl fun B _ => show xx N w n l P B Y = shr (sz N Y) * tt N w B Y by
      rw [xx, ite_eq_right hY, ite_eq_right (by omega), ite_eq_right (by omega)], ← mul_sum]
    generalize ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y = t at *
    have hr1 : r ≤ 1 := by nlinarith
    rcases shr_cases h with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h4]
    · rw [h3] at p1 p2 ⊢; push_cast at *; nlinarith
    · rw [h3] at p1 p2 ⊢; push_cast at *; nlinarith
    · have := big_num hn r0 r1 q0 t0 p2 p1 (by exact_mod_cast h3)
      linarith

/-- incidences of the points of a part that are not in `P` -/
lemma part_sp (Y : N.P) : qq N w Y + q2 N w P Y + ∑ B ∈ big N, uu N w P B Y ≤ n * (PY N Y \ P).card := by
  have h1 : ∑ x ∈ PY N Y \ P, dg τ w x ≤ n * (PY N Y \ P).card := by
    rw [mul_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => H.deg_le x (mem_sdiff.1 hx).2
  refine le_trans ?_ h1
  rw [Sys.sum_dg]
  simp only [uu]
  rw [← μ_sum, qq, q2, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  rw [sum_In3 H N (fun t => np τ (PY N Y \ P) t)]
  have a1 := shape H N Y t
  have a2 : ct N Y t ≤ np τ (PY N Y \ P) t + np τ P t := by
    rw [ct_eq, ← np_add sdiff_disjoint, sdiff_union_self_eq_union]
    exact np_mono subset_union_left t
  have a3 := H.one t
  split_ifs <;> omega

lemma card_sp {Y : N.P} : (PY N Y \ P).card + (PY N Y ∩ P).card = sz N Y := by
  rw [← card_PY]; exact card_sdiff_add_card_inter _ _

/-- the parts with points in `P` lack at most `n` -/
lemma special_one {Y : N.P} (hY : Y ∈ Sp N P) :
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n 1 P B Y + XX N w n P Y ≤ LL N w n Y + n ∧
    (2 ≤ (PY N Y ∩ P).card → ∑ B ∈ (big N).filter (fun B => Y ∈ B), xx N w n 1 P B Y + XX N w n P Y ≤
      LL N w n Y) := by
  have hn := H.hn
  obtain ⟨x1, x2⟩ := XX_q2 H N Y
  obtain ⟨r0, r1, -⟩ := r_bd hn H.m0 H.hm
  have p1 := part_sp H N Y
  have g0 := gg_nonneg H N Y
  have q0 := q2_nonneg H N (P := P) Y
  rw [sum_at N (fun B => uu_zero H N)] at p1
  rw [sum_congr rfl fun B _ => show xx N w n 1 P B Y = uu N w P B Y by rw [xx, ite_eq_left hY, one_mul], LL]
  generalize m / (2 * n - m) = r at *
  have hr1 : r ≤ 1 := by nlinarith
  have h3 : XX N w n P Y ≤ q2 N w P Y := x1.trans (mul_le_of_le_one_left q0 hr1)
  obtain ⟨x, hxP, hx⟩ := mem_Sp.1 hY
  have h4 : 1 ≤ (PY N Y ∩ P).card := card_pos.2 ⟨x, mem_inter.2 ⟨(mem_PY N).2 hx, hxP⟩⟩
  have h5 : ((PY N Y \ P).card : ℚ) + (PY N Y ∩ P).card = sz N Y := by exact_mod_cast card_sp H N
  have h4' : (1 : ℚ) ≤ (PY N Y ∩ P).card := by exact_mod_cast h4
  constructor
  · nlinarith
  · intro h
    have h' : (2 : ℚ) ≤ (PY N Y ∩ P).card := by exact_mod_cast h
    nlinarith

end

/-! ### One block -/

section
variable (N : Normal τ) (w : ℚ) (P : Finset V)

/-- the singles of a block -/
noncomputable def sg (B : Finset N.P) : Finset N.P := B.filter fun Y => Y ∉ Sp N P ∧ sz N Y = 1
/-- the other parts of a block -/
noncomputable def od (B : Finset N.P) : Finset N.P := B.filter fun Y => ¬ (Y ∉ Sp N P ∧ sz N Y = 1)
/-- the points of the singles -/
noncomputable def AA (B : Finset N.P) : Finset V := UP N (sg N P B)
/-- incidences of the singles outside the block -/
noncomputable def CC (B : Finset N.P) : ℚ := μ w fun t => if In3 N B t then 0 else np τ (AA N P B) t
/-- incidences of the singles inside the block -/
noncomputable def I3 (B : Finset N.P) : ℚ := μ w fun t => if In3 N B t then np τ (AA N P B) t else 0
/-- the other points -/
noncomputable def RR (B : Finset N.P) : Finset V := (AA N P B ∪ P)ᶜ
end

section
variable {N : Normal τ} {B : Finset N.P}

lemma sg_od_disj : Disjoint (sg N P B) (od N P B) := disjoint_filter_filter_not _ _ _
lemma sg_od : sg N P B ∪ od N P B = B := filter_union_filter_not_eq _ _
lemma card_B : B.card = (sg N P B).card + (od N P B).card := by
  rw [← card_union_of_disjoint sg_od_disj, sg_od]

lemma card_AA : (AA N P B).card = (sg N P B).card := by
  rw [AA, card_UP, card_eq_sum_ones]
  exact sum_congr rfl fun Y hY => (mem_filter.1 hY).2.2

lemma UP_P {S : Finset N.P} (h : ∀ Y ∈ S, Y ∉ Sp N P) : Disjoint (UP N S) P :=
  disjoint_left.2 fun _ hx hxP => h _ ((mem_UP N).1 hx) (mem_Sp.2 ⟨_, hxP, rfl⟩)

lemma AA_P : Disjoint (AA N P B) P := UP_P fun _ hY => (mem_filter.1 hY).2.1

lemma np_AA (t : T) : np τ (AA N P B) t = ∑ Y ∈ sg N P B, ct N Y t := np_UP N _ t

lemma tt_sum (S : Finset N.P) :
    ∑ Y ∈ S, tt N w B Y = μ w fun t => if In3 N B t then ∑ Y ∈ S, ct N Y t else 0 := by
  simp only [tt]; rw [← μ_sum]; refine μ_congr fun t => ?_
  by_cases h : In3 N B t <;> simp [h]

lemma In3_sum (h3 : ∀ t, (τ t).card = 3) {t : T} (h : In3 N B t) :
    np τ (AA N P B) t + ∑ Y ∈ od N P B, ct N Y t = 3 := by
  rw [np_AA, ← sum_union sg_od_disj, sg_od]
  refine Eq.trans ?_ (sum_ct h3 N t)
  exact (sum_subset h.2 fun Y _ hY => ct_zero N hY).symm

lemma In3_le (h3 : ∀ t, (τ t).card = 3) {t : T} (h : In3 N B t) (Y : N.P) : ct N Y t ≤ 1 := by
  by_cases h' : Y ∈ im N t
  · exact (ct_one h3 N h' h.1).le
  · rw [ct_zero N h']; omega

variable (H : Sys τ w n m P) {l : ℚ}
include H

lemma CC_nonneg : 0 ≤ CC N w P B := μ_nonneg H.wpos

lemma CC_I3 : CC N w P B + I3 N w P B = ∑ x ∈ AA N P B, dg τ w x := by
  rw [Sys.sum_dg, CC, I3, ← μ_add]
  exact μ_congr fun t => by split_ifs <;> simp

lemma CC_half : (sg N P B).card * (n + 4) ≤ 2 * (CC N w P B + I3 N w P B) := by
  rw [CC_I3 H]
  have : (AA N P B).card • ((n + 4) / 2) ≤ ∑ x ∈ AA N P B, dg τ w x :=
    card_nsmul_le_sum _ _ _ fun x hx => by
      have := H.dg_ge (disjoint_left.1 AA_P hx); linarith
  rw [nsmul_eq_mul, card_AA] at this
  linarith

/-- the value of a block, by its shape -/
lemma val_eq : val N w n l P B = n * (wt B.card - (sg N P B).card) + CC N w P B +
    ∑ Y ∈ od N P B, xx N w n l P B Y := by
  have h1 : ∑ Y ∈ sg N P B, xx N w n l P B Y = CC N w P B - (sg N P B).card * n := by
    rw [sum_congr rfl fun Y hY => show xx N w n l P B Y = -bb N w n Y - tt N w B Y by
      obtain ⟨-, a, b⟩ := mem_filter.1 hY; simp [xx, a, b], sum_sub_distrib, sum_neg_distrib, tt_sum]
    have h2 : ∑ Y ∈ sg N P B, bb N w n Y = (sg N P B).card * n - ∑ x ∈ AA N P B, dg τ w x := by
      rw [AA, UP_eq, sum_biUnion fun i _ j _ h => PY_disj N h, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      exact sum_congr rfl fun Y hY => by
        rw [bb, sum_sub_distrib, sum_const, card_PY, (mem_filter.1 hY).2.2, one_smul]
    have h3 : I3 N w P B = μ w fun t => if In3 N B t then ∑ Y ∈ sg N P B, ct N Y t else 0 := by
      simp only [I3, np_AA]
    rw [h2, ← CC_I3 H, ← h3]; ring
  have h2 : ∑ Y ∈ B, xx N w n l P B Y = ∑ Y ∈ sg N P B, xx N w n l P B Y +
      ∑ Y ∈ od N P B, xx N w n l P B Y := by
    rw [← sum_union sg_od_disj, sg_od]
  rw [val, h2, h1]; ring

lemma xx_od {Y : N.P} (hY : Y ∈ od N P B) : (Y ∈ Sp N P ∧ xx N w n l P B Y = l * uu N w P B Y) ∨
    Y ∉ Sp N P ∧ ((sz N Y = 2 ∧ xx N w n l P B Y = -2) ∨
      3 ≤ sz N Y ∧ xx N w n l P B Y = shr (sz N Y) * tt N w B Y) := by
  by_cases h : Y ∈ Sp N P
  · exact Or.inl ⟨h, by rw [xx, ite_eq_left h]⟩
  · have h1 := (mem_filter.1 hY).2
    have h2 := sz_pos N Y
    have h3 : sz N Y ≠ 1 := fun h' => h1 ⟨h, h'⟩
    refine Or.inr ⟨h, ?_⟩
    by_cases h4 : sz N Y = 2
    · exact Or.inl ⟨h4, by simp [xx, h, h4]⟩
    · exact Or.inr ⟨by omega, by rw [xx, ite_eq_right h, ite_eq_right h3, ite_eq_right h4]⟩

lemma xx_ge (hl : 0 ≤ l) {Y : N.P} (hY : Y ∈ od N P B) : -2 ≤ xx N w n l P B Y := by
  rcases xx_od H (l := l) hY with ⟨-, h⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h]
  · have := mul_nonneg hl (uu_nonneg H N (P := P) B Y); linarith
  · have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (shr_ge (sz N Y))) (tt_nonneg H N B Y)
    linarith

lemma val_ge (hl : 0 ≤ l) : n * (wt B.card - (sg N P B).card) + CC N w P B - 2 * (od N P B).card ≤
    val N w n l P B := by
  rw [val_eq H]
  have := card_nsmul_le_sum (od N P B) (xx N w n l P B) (-2) fun Y hY => xx_ge H hl hY
  rw [nsmul_eq_mul] at this
  linarith

lemma pp_AA : μ w (fun t => np τ (AA N P B) t * (np τ (AA N P B) t - 1)) ≤
    (sg N P B).card * ((sg N P B).card - 1) := by
  have := H.pairs_self (AA_P (N := N) (B := B)); rwa [card_AA] at this

lemma pp_AY {S : Finset N.P} (hS : S ⊆ od N P B) (hS' : ∀ Y ∈ S, Y ∉ Sp N P) :
    μ w (fun t => np τ (AA N P B) t * ∑ Y ∈ S, ct N Y t) ≤ (sg N P B).card * (∑ Y ∈ S, sz N Y : ℕ) := by
  have h : Disjoint (AA N P B) (UP N S) := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS ((mem_UP N).1 hx'))
  have := H.pairs_le h AA_P (UP_P hS')
  rw [card_AA, card_UP] at this
  simpa only [np_UP] using this

lemma F1 : 2 * I3 N w P B ≤ 2 * ∑ Y ∈ od N P B, tt N w B Y + (sg N P B).card * ((sg N P B).card - 1) := by
  refine le_trans ?_ (add_le_add_right (pp_AA H (B := B)) _)
  rw [I3, tt_sum, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : In3 N B t
  · have h1 := In3_sum (P := P) H.card3 h
    simp only [h, ite_true]
    generalize np τ (AA N P B) t = i at *
    have : i ≤ 3 := by omega
    interval_cases i <;> omega
  · simp [h]

lemma F2 (h' : ∀ Y ∈ od N P B, Y ∉ Sp N P) : 2 * I3 N w P B ≤ (sg N P B).card * ((sg N P B).card - 1) +
    (sg N P B).card * (∑ Y ∈ od N P B, sz N Y : ℕ) := by
  refine le_trans ?_ (add_le_add (pp_AA H (B := B)) (pp_AY H subset_rfl h'))
  rw [I3, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : In3 N B t
  · have h1 := In3_sum (P := P) H.card3 h
    simp only [h, ite_true]
    generalize np τ (AA N P B) t = i at *
    generalize ∑ Y ∈ od N P B, ct N Y t = j at *
    have : i ≤ 3 := by omega
    interval_cases i <;> omega
  · simp [h]

lemma F3 {Y : N.P} (hY : od N P B = {Y}) : 2 * tt N w B Y ≤ (sg N P B).card * ((sg N P B).card - 1) ∧
    (Y ∉ Sp N P → 2 * tt N w B Y ≤ (sg N P B).card * sz N Y) := by
  have key : ∀ t, In3 N B t → np τ (AA N P B) t + ct N Y t = 3 ∧ ct N Y t ≤ 1 := fun t h => by
    have h1 := In3_sum (P := P) H.card3 h
    rw [hY, sum_singleton] at h1
    exact ⟨h1, In3_le H.card3 h Y⟩
  constructor
  · refine le_trans ?_ (pp_AA H (B := B))
    rw [tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    by_cases h : In3 N B t
    · obtain ⟨h1, h3⟩ := key t h
      simp only [h, ite_true]
      generalize np τ (AA N P B) t = i at *
      have : i ≤ 3 := by omega
      interval_cases i <;> omega
    · simp [h]
  · intro hs
    have h2 := pp_AY H (B := B) (S := {Y}) hY.symm.subset (by simpa using hs)
    rw [sum_singleton] at h2
    refine le_trans ?_ h2
    rw [tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    rw [sum_singleton]
    by_cases h : In3 N B t
    · obtain ⟨h1, h3⟩ := key t h
      simp only [h, ite_true]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp [h]

lemma F4 {Y Y' : N.P} (hne : Y ≠ Y') (hY : od N P B = {Y, Y'}) (hs : Y ∉ Sp N P) :
    2 * I3 N w P B ≤ 4 * tt N w B Y' + (sg N P B).card * ((sg N P B).card - 1) + (sg N P B).card * sz N Y := by
  have h2 := pp_AY H (B := B) (S := {Y}) (by rw [hY]; simp) (by simpa using hs)
  rw [sum_singleton] at h2
  have h3 := pp_AA H (B := B)
  rw [add_assoc]
  refine le_trans ?_ (add_le_add_right (add_le_add h3 h2) _)
  rw [I3, tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num,
    ← μ_mul, ← μ_mul, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  rw [sum_singleton]
  by_cases h : In3 N B t
  · have h1 := In3_sum (P := P) H.card3 h
    rw [hY, sum_pair hne] at h1
    have h4 := In3_le H.card3 h Y
    have h5 := In3_le H.card3 h Y'
    simp only [h, ite_true]
    generalize np τ (AA N P B) t = i at *
    have : i ≤ 3 := by omega
    interval_cases i <;> omega
  · simp [h]

omit H in
lemma RR_P : Disjoint (RR N P B) P :=
  disjoint_left.2 fun _ hx h => (mem_compl.1 hx) (mem_union_right _ h)

omit H in
lemma RR_card {S : Finset N.P} (hS : S ⊆ od N P B) (hS' : ∀ Y ∈ S, Y ∉ Sp N P) :
    UP N S ⊆ RR N P B ∧ ((RR N P B \ UP N S).card : ℚ) = (RR N P B).card - (∑ Y ∈ S, sz N Y : ℕ) := by
  have h1 : UP N S ⊆ RR N P B := fun x hx => by
    refine mem_compl.2 fun h => ?_
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 sg_od_disj ((mem_UP N).1 h) (hS ((mem_UP N).1 hx))
    · exact disjoint_left.1 (UP_P hS') hx h
  refine ⟨h1, ?_⟩
  rw [card_sdiff_of_subset h1, Nat.cast_sub (card_le_card h1), card_UP]

omit H in
/-- a triple of the block with a point that is not in a single or in `S` -/
lemma leaves {S : Finset N.P} {t : T} (h : In3 N B t) {x : V} (hx : x ∈ τ t) (h1 : x ∉ AA N P B)
    (h2 : x ∉ UP N S) : 0 < ∑ Y ∈ od N P B \ S, ct N Y t := by
  have hxB := h.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
  rw [← sg_od (N := N) (P := P) (B := B)] at hxB
  have hx2 : N.π x ∈ od N P B := (mem_union.1 hxB).resolve_left fun h => h1 ((mem_UP N).2 h)
  have := one_le_sum N hx (mem_sdiff.2 ⟨hx2, fun h => h2 ((mem_UP N).2 h)⟩)
  omega

/-- the degree bound from the points outside the block -/
lemma Fc {S : Finset N.P} (hS : S ⊆ od N P B) (hS' : ∀ Y ∈ S, Y ∉ Sp N P) :
    ((RR N P B).card - (∑ Y ∈ S, sz N Y : ℕ)) * (n + 5 - (RR N P B).card) ≤
      2 * (CC N w P B + ∑ Y ∈ od N P B \ S, tt N w B Y) := by
  obtain ⟨h1, h2⟩ := RR_card hS hS'
  have h3 := H.K_ge (A := RR N P B \ UP N S) sdiff_subset RR_P
  rw [h2] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hA : (RR N P B ∪ P)ᶜ ⊆ AA N P B := fun x hx => by
    by_contra h
    refine (mem_compl.1 hx) ?_
    by_cases h' : x ∈ P
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_compl.2 fun h'' => (mem_union.1 h'').elim h h')
  refine (K_mono H.wpos (subset_refl _) hA).trans ?_
  rw [CC, tt_sum, K, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  split_ifs with h h4 <;> try omega
  obtain ⟨x, hx, hx'⟩ := np_pos.1 h.1
  obtain ⟨hxR, hxS⟩ := mem_sdiff.1 hx'
  have := leaves h4 hx (fun h => (mem_compl.1 hxR) (mem_union_left _ h)) hxS
  omega

/-- the cut bound around the singles and some parts -/
lemma Fw {S : Finset N.P} (hS : S ⊆ od N P B) (hS' : ∀ Y ∈ S, Y ∉ Sp N P) (h1 : 2 * n ≤ 3 * (sg N P B).card)
    (h2 : 2 * n ≤ 3 * ((RR N P B).card - (∑ Y ∈ S, sz N Y : ℕ) : ℚ)) :
    11 / 5 * n ≤ CC N w P B + ∑ Y ∈ S, (n * sz N Y - tt N w B Y) + ∑ Y ∈ od N P B \ S, tt N w B Y := by
  obtain ⟨a1, a2⟩ := RR_card hS hS'
  have hd : Disjoint (AA N P B) (UP N S) := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS ((mem_UP N).1 hx'))
  have hW : Disjoint (AA N P B ∪ UP N S) P := disjoint_union_left.2 ⟨AA_P, UP_P hS'⟩
  have e1 : (AA N P B ∪ UP N S ∪ P)ᶜ = RR N P B \ UP N S := by
    ext x; simp only [RR, mem_compl, mem_union, mem_sdiff]; tauto
  refine (H.cut _ hW (by
    rw [card_union_of_disjoint hd, card_AA]; push_cast
    have : (0 : ℚ) ≤ (UP N S).card := Nat.cast_nonneg _
    linarith) (by rw [e1, a2]; exact h2)).trans ?_
  have e2 : ∀ Y ∈ S, μ w (fun t => if In3 N B t then 0 else ct N Y t) ≤ n * sz N Y - tt N w B Y := by
    intro Y hY
    have e3 : ∑ x ∈ PY N Y, dg τ w x ≤ n * sz N Y := by
      rw [← card_PY, mul_comm, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => H.deg_le x (disjoint_left.1 (PY_P (hS' Y hY)) hx)
    rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) e3
    rw [Sys.sum_dg, tt, ← μ_add]
    exact μ_congr fun t => by
      change _ = np τ (PY N Y) t
      rw [← ct_eq]; split_ifs <;> simp
  refine le_trans ?_ (add_le_add_left (add_le_add_right (sum_le_sum e2) _) _)
  rw [← μ_sum, CC, tt_sum, K, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : 0 < np τ (AA N P B ∪ UP N S) t ∧ 0 < np τ (AA N P B ∪ UP N S)ᶜ t
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  by_cases h5 : In3 N B t
  · obtain ⟨x, hx, hx'⟩ := np_pos.1 h.2
    simp only [mem_compl, mem_union, not_or] at hx'
    have := leaves h5 hx hx'.1 hx'.2
    simp only [h5, ite_true]
    omega
  · have := h.1
    rw [np_add hd, np_UP] at this
    simp only [h5, ite_false]
    omega

end

end FaceOverlap
