import FaceAny.Account

/-! Counts inside one block (`lovasz/FACE_SMALL.md`, section 4). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

section
variable (N : Normal τ e o)

/-- the singles of a block -/
noncomputable def sg (s : V) (B : Finset N.P) : Finset N.P := B.filter fun Y => sz N Y = 1 ∧ Y ≠ N.π s
/-- the other parts of a block, without the special part -/
noncomputable def od (s : V) (B : Finset N.P) : Finset N.P := B.filter fun Y => 2 ≤ sz N Y ∧ Y ≠ N.π s
/-- the points of the singles -/
noncomputable def AA (s : V) (B : Finset N.P) : Finset V := UP N (sg N s B)
/-- `C`: unblocked incidences of the singles outside the block -/
noncomputable def CC (w : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ := ∑ Y ∈ sg N s B, cc N w Z B Y
/-- incidences of the singles inside the block -/
noncomputable def I3 (w : ℚ) (s : V) (B : Finset N.P) : ℚ := ∑ Y ∈ sg N s B, tt N w B Y

variable {N}

lemma sg_od_disj {B : Finset N.P} : Disjoint (sg N s B) (od N s B) :=
  disjoint_left.2 fun Y h h' => by
    have := (mem_filter.1 h).2.1; have := (mem_filter.1 h').2.1; omega

lemma sg_od {B : Finset N.P} : sg N s B ∪ od N s B = B.erase (N.π s) := by
  ext Y
  have := sz_pos N Y
  simp only [sg, od, mem_union, mem_filter, mem_erase]
  constructor
  · tauto
  · rintro ⟨h1, h2⟩
    rcases (by omega : sz N Y = 1 ∨ 2 ≤ sz N Y) with h | h <;> tauto

lemma sg_sp {B : Finset N.P} : N.π s ∉ sg N s B := fun h => (mem_filter.1 h).2.2 rfl
lemma od_sp {B : Finset N.P} : N.π s ∉ od N s B := fun h => (mem_filter.1 h).2.2 rfl

lemma card_AA {B : Finset N.P} : (AA N s B).card = (sg N s B).card := by
  rw [AA, card_UP, card_eq_sum_ones]
  exact sum_congr rfl fun Y hY => (mem_filter.1 hY).2.1

lemma np_AA {B : Finset N.P} (t : T) : np τ (AA N s B) t = ∑ Y ∈ sg N s B, ct N Y t := np_UP N _ t

lemma sum_mu (S : Finset N.P) (P : T → Prop) [DecidablePred P] :
    ∑ Y ∈ S, μ w (fun t => if P t then ct N Y t else 0) = μ w fun t => if P t then ∑ Y ∈ S, ct N Y t else 0 := by
  rw [← μ_sum]; refine μ_congr fun t => ?_
  by_cases h : P t <;> simp [h]

lemma CC_eq {B : Finset N.P} : CC N w Z s B = μ w fun t => if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then np τ (AA N s B) t else 0 := by
  simp only [np_AA]; exact sum_mu _ _
lemma I3_eq {B : Finset N.P} : I3 N w s B = μ w fun t => if In3 N B t then np τ (AA N s B) t else 0 := by
  simp only [np_AA]; exact sum_mu _ _
lemma tt_sum {B : Finset N.P} (S : Finset N.P) :
    ∑ Y ∈ S, tt N w B Y = μ w fun t => if In3 N B t then ∑ Y ∈ S, ct N Y t else 0 := sum_mu _ _

/-- the parts of a three-part triple of a block -/
lemma In3_sum (h3 : ∀ t, (τ t).card = 3) {B : Finset N.P} {t : T} (h : In3 N B t) :
    np τ (AA N s B) t + ∑ Y ∈ od N s B, ct N Y t + (if N.π s ∈ B then ct N (N.π s) t else 0) = 3 := by
  rw [np_AA, ← sum_union sg_od_disj, sg_od, ← sum_ct h3 N t]
  have h1 : ∑ Y ∈ B, ct N Y t = ∑ Y ∈ im N t, ct N Y t :=
    (sum_subset h.2 fun Y _ hY => ct_zero N hY).symm
  rw [← h1]
  split_ifs with h2
  · exact sum_erase_add _ _ h2
  · rw [erase_eq_of_notMem h2, add_zero]

lemma In3_le (h3 : ∀ t, (τ t).card = 3) {B : Finset N.P} {t : T} (h : In3 N B t) (Y : N.P) : ct N Y t ≤ 1 := by
  by_cases h' : Y ∈ im N t
  · exact (ct_one h3 N h' h.1).le
  · rw [ct_zero N h']; omega
end

section
variable (H : Sys τ s w n Z) {N : Normal τ e o} (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P}
include H

lemma CC_nonneg : 0 ≤ CC N w Z s B := sum_nonneg fun Y _ => cc_nonneg H N B Y
lemma I3_nonneg : 0 ≤ I3 N w s B := sum_nonneg fun Y _ => tt_nonneg H N B Y

omit H in
include hZ in
lemma AA_Z : Disjoint (AA N s B) Z := UP_Z N hZ sg_sp

include hZ in
/-- `C = Σ (n - bl) - (incidences in the block)` -/
lemma CC_I3 : CC N w Z s B + I3 N w s B = (sg N s B).card * n - ∑ x ∈ AA N s B, bl τ w Z x := by
  rw [AA, ← sum_bP_UP N H, CC, I3, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun Y hY => ?_
  rw [cc_eq H N hZ, (mem_filter.1 hY).2.1]; push_cast; ring

include hZ in
lemma CC_half : (sg N s B).card * n ≤ 2 * (CC N w Z s B + I3 N w s B) := by
  rw [CC_I3 H hZ]
  have : ∑ x ∈ AA N s B, bl τ w Z x ≤ (AA N s B).card • (n / 2) :=
    sum_le_card_nsmul _ _ _ fun x hx => by
      have := bl_half H (disjoint_left.1 (AA_Z hZ) hx); linarith
  rw [nsmul_eq_mul, card_AA] at this
  linarith

lemma pp_AA : μ w (fun t => np τ (AA N s B) t * (np τ (AA N s B) t - 1)) ≤
    (sg N s B).card * ((sg N s B).card - 1) := by
  have := pairs_self H (AA N s B); rwa [card_AA] at this

lemma pp_AY {S : Finset N.P} (hS : S ⊆ od N s B) : μ w (fun t => np τ (AA N s B) t * ∑ Y ∈ S, ct N Y t) ≤
    (sg N s B).card * (∑ Y ∈ S, sz N Y : ℕ) := by
  have h : Disjoint (AA N s B) (UP N S) := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS ((mem_UP N).1 hx'))
  have := pairs_le H h
  rw [card_AA, card_UP] at this
  simpa only [np_UP] using this

variable (hB : N.π s ∉ B)
include hB

lemma F1 : 2 * I3 N w s B ≤ 2 * ∑ Y ∈ od N s B, tt N w B Y + (sg N s B).card * ((sg N s B).card - 1) := by
  refine le_trans ?_ (add_le_add_right (pp_AA H (B := B)) _)
  rw [I3_eq, tt_sum, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : In3 N B t
  · have h1 := In3_sum (s := s) H.card3 h
    rw [ite_eq_right hB] at h1
    simp only [h, ite_true]
    generalize np τ (AA N s B) t = i at *
    have : i ≤ 3 := by omega
    interval_cases i <;> omega
  · simp [h]

lemma F2 : 2 * I3 N w s B ≤ (sg N s B).card * ((sg N s B).card - 1) +
    (sg N s B).card * (∑ Y ∈ od N s B, sz N Y : ℕ) := by
  refine le_trans ?_ (add_le_add (pp_AA H (B := B)) (pp_AY H subset_rfl))
  rw [I3_eq, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : In3 N B t
  · have h1 := In3_sum (s := s) H.card3 h
    rw [ite_eq_right hB] at h1
    simp only [h, ite_true]
    generalize np τ (AA N s B) t = i at *
    generalize ∑ Y ∈ od N s B, ct N Y t = j at *
    have : i ≤ 3 := by omega
    interval_cases i <;> omega
  · simp [h]

lemma F3 {Y : N.P} (hY : od N s B = {Y}) :
    2 * tt N w B Y ≤ (sg N s B).card * ((sg N s B).card - 1) ∧ 2 * tt N w B Y ≤ (sg N s B).card * sz N Y := by
  have h2 := pp_AY H (B := B) (s := s) (S := {Y}) hY.symm.subset
  rw [sum_singleton] at h2
  have key : ∀ t, In3 N B t → np τ (AA N s B) t + ct N Y t = 3 ∧ ct N Y t ≤ 1 := fun t h => by
    have h1 := In3_sum (s := s) H.card3 h
    rw [ite_eq_right hB, hY, sum_singleton] at h1
    exact ⟨h1, In3_le H.card3 h Y⟩
  constructor
  · refine le_trans ?_ (pp_AA H (B := B))
    rw [tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    by_cases h : In3 N B t
    · obtain ⟨h1, h3⟩ := key t h
      simp only [h, ite_true]
      generalize np τ (AA N s B) t = i at *
      have : i ≤ 3 := by omega
      interval_cases i <;> omega
    · simp [h]
  · refine le_trans ?_ h2
    rw [tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
    refine μ_le H.wpos fun t => ?_
    rw [sum_singleton]
    by_cases h : In3 N B t
    · obtain ⟨h1, h3⟩ := key t h
      simp only [h, ite_true]
      exact Nat.mul_le_mul_right _ (by omega)
    · simp [h]

lemma F4 {Y Y' : N.P} (hne : Y ≠ Y') (hY : od N s B = {Y, Y'}) :
    I3 N w s B ≤ (sg N s B).card * ((sg N s B).card - 1) + (sg N s B).card * sz N Y ∧
    2 * I3 N w s B ≤ 4 * tt N w B Y' + (sg N s B).card * ((sg N s B).card - 1) + (sg N s B).card * sz N Y := by
  have h2 := pp_AY H (B := B) (s := s) (S := {Y}) (by rw [hY]; simp)
  rw [sum_singleton] at h2
  have h3 := pp_AA H (B := B) (s := s)
  have key : ∀ t, In3 N B t → np τ (AA N s B) t + (ct N Y t + ct N Y' t) = 3 ∧ ct N Y t ≤ 1 ∧ ct N Y' t ≤ 1 :=
    fun t h => by
      have h1 := In3_sum (s := s) H.card3 h
      rw [ite_eq_right hB, hY, sum_pair hne] at h1
      exact ⟨h1, In3_le H.card3 h Y, In3_le H.card3 h Y'⟩
  constructor
  · refine le_trans ?_ (add_le_add h3 h2)
    rw [I3_eq, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [sum_singleton]
    by_cases h : In3 N B t
    · obtain ⟨h1, h4, h5⟩ := key t h
      simp only [h, ite_true]
      generalize np τ (AA N s B) t = i at *
      have : i ≤ 3 := by omega
      interval_cases i <;> omega
    · simp [h]
  · rw [add_assoc]
    refine le_trans ?_ (add_le_add_right (add_le_add h3 h2) _)
    rw [I3_eq, tt, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num,
      ← μ_mul, ← μ_mul, ← μ_add, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [sum_singleton]
    by_cases h : In3 N B t
    · obtain ⟨h1, h4, h5⟩ := key t h
      simp only [h, ite_true]
      generalize np τ (AA N s B) t = i at *
      have : i ≤ 3 := by omega
      interval_cases i <;> omega
    · simp [h]

omit H hB in
/-- the points outside the block's singles and `Z` -/
noncomputable def RR (N : Normal τ e o) (Z : Finset V) (s : V) (B : Finset N.P) : Finset V := (AA N s B ∪ Z)ᶜ

omit hB in
include hZ in
lemma RR_card {S : Finset N.P} (hS : S ⊆ od N s B) :
    UP N S ⊆ RR N Z s B ∧ ((RR N Z s B \ UP N S).card : ℚ) = (RR N Z s B).card - (∑ Y ∈ S, sz N Y : ℕ) := by
  have h1 : UP N S ⊆ RR N Z s B := fun x hx => by
    have hx := (mem_UP N).1 hx
    refine mem_compl.2 fun h => ?_
    rcases mem_union.1 h with h | h
    · exact disjoint_left.1 sg_od_disj ((mem_UP N).1 h) (hS hx)
    · exact od_sp (hZ x h ▸ hS hx)
  refine ⟨h1, ?_⟩
  rw [card_sdiff_of_subset h1, Nat.cast_sub (card_le_card h1), card_UP]

include hZ in
/-- the degree bound from the points outside the block -/
lemma Fc {S : Finset N.P} (hS : S ⊆ od N s B) :
    ((RR N Z s B).card - (∑ Y ∈ S, sz N Y : ℕ)) * (n + 1 - (RR N Z s B).card) ≤
      2 * (CC N w Z s B + ∑ Y ∈ od N s B \ S, tt N w B Y) := by
  obtain ⟨h1, h2⟩ := RR_card H hZ hS
  have hRZ : Disjoint (RR N Z s B) Z := disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)
  have h3 := K_ge H (A := RR N Z s B \ UP N S) sdiff_subset hRZ
  rw [h2] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have hA : (RR N Z s B ∪ Z)ᶜ ⊆ AA N s B := fun x hx => by
    by_contra h
    refine (mem_compl.1 hx) ?_
    by_cases h' : x ∈ Z
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_compl.2 fun h'' => (mem_union.1 h'').elim h h')
  refine (K_mono H (subset_refl _) hA).trans ?_
  rw [CC_eq, tt_sum, K, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  split_ifs with h h4 h5 h5 <;> try omega
  · -- in the block: the point outside is in an ordinary part
    obtain ⟨⟨x, hx, hx'⟩, -⟩ := And.intro (np_pos.1 h.1) h.2
    obtain ⟨hxR, hxS⟩ := mem_sdiff.1 hx'
    have hxB := h5.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    have hx1 : N.π x ∈ sg N s B ∪ od N s B := by rw [sg_od, erase_eq_of_notMem hB]; exact hxB
    have hx2 : N.π x ∈ od N s B := (mem_union.1 hx1).resolve_left fun h =>
      (mem_compl.1 hxR) (mem_union_left _ ((mem_UP N).2 h))
    have := one_le_sum N hx (mem_sdiff.2 ⟨hx2, fun h => hxS ((mem_UP N).2 h)⟩)
    omega
  · -- not in the block and blocked: impossible, two points outside `Z`
    obtain ⟨x, hx, hx'⟩ := np_pos.1 h.1
    have hd : Disjoint (RR N Z s B \ UP N S) (AA N s B) := disjoint_left.2 fun x hx h =>
      (mem_compl.1 (mem_sdiff.1 hx).1) (mem_union_left _ h)
    have hd' : Disjoint ((RR N Z s B \ UP N S) ∪ AA N s B) Z := disjoint_union_left.2
      ⟨disjoint_of_subset_left sdiff_subset hRZ, AA_Z hZ⟩
    have e1 := np_le H (((RR N Z s B \ UP N S) ∪ AA N s B) ∪ Z) t
    rw [np_add hd', np_add hd, np_Z (Z := Z)] at e1
    have : ¬ nZ τ Z t ≤ 1 := fun h' => h4 ⟨h', h5⟩
    omega

include hZ in
/-- the cut bounds around the singles and some parts, with the weight `θ` for blocked triples -/
lemma Fw {S : Finset N.P} (hS : S ⊆ od N s B) (hB' : B ∈ big N) (h1 : 2 * n ≤ 3 * (sg N s B).card)
    {h : ℚ} (h0 : 0 ≤ h) (h4 : h ≤ 4) (h2 : 2 * n ≤ 3 * ((RR N Z s B).card - (∑ Y ∈ S, sz N Y : ℕ) : ℚ) + 3 + 3 * h) :
    Low n Z.card h (CC N w Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y + ∑ Y ∈ S, (sz N Y * n - tt N w B Y) +
      ∑ Y ∈ od N s B \ S, tt N w B Y) := by
  obtain ⟨a1, a2⟩ := RR_card H hZ hS
  have hd : Disjoint (AA N s B) (UP N S) := disjoint_left.2 fun x hx hx' =>
    disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hS ((mem_UP N).1 hx'))
  have hW : Disjoint (AA N s B ∪ UP N S) Z := disjoint_union_left.2 ⟨AA_Z hZ, UP_Z N hZ fun h => od_sp (hS h)⟩
  have e1 : (AA N s B ∪ UP N S ∪ Z)ᶜ = RR N Z s B \ UP N S := by
    ext x; simp only [RR, mem_compl, mem_union, mem_sdiff]; tauto
  have h3 := low H hW (by
    rw [Lg, card_union_of_disjoint hd, card_AA]; push_cast
    have : (0 : ℚ) ≤ (UP N S).card := Nat.cast_nonneg _
    linarith) h0 h4 (by rw [e1, a2]; exact h2)
  refine h3.mono ?_
  have e2 : xW τ w Z (AA N s B ∪ UP N S) ≤ CC N w Z s B + ∑ Y ∈ S, cc N w Z B Y +
      ∑ Y ∈ od N s B \ S, tt N w B Y := by
    have e3 : ∑ Y ∈ S, cc N w Z B Y = μ w fun t => if nZ τ Z t ≤ 1 ∧ ¬ In3 N B t then ∑ Y ∈ S, ct N Y t else 0 :=
      sum_mu _ _
    rw [e3, CC_eq, tt_sum, xW, ← μ_add, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    split_ifs with h h4 h5 h5 <;> try omega
    · exact absurd h5 h4.2
    · rw [np_add hd, np_UP] at h; omega
    · -- a triple of the block that leaves the set
      obtain ⟨x, hx, hx'⟩ := np_pos.1 h.2.2
      have hxB := h5.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
      have hx1 : N.π x ∈ sg N s B ∪ od N s B := by rw [sg_od, erase_eq_of_notMem hB]; exact hxB
      have hx3 := mem_compl.1 hx'
      rw [mem_union, not_or] at hx3
      have hx2 : N.π x ∈ od N s B := (mem_union.1 hx1).resolve_left fun h => hx3.1 ((mem_UP N).2 h)
      have := one_le_sum N hx (mem_sdiff.2 ⟨hx2, fun h => hx3.2 ((mem_UP N).2 h)⟩)
      omega
    · exact absurd ⟨h.1, h5⟩ h4
  have e4 : ∑ x ∈ AA N s B ∪ UP N S, bl τ w Z x = ∑ Y ∈ sg N s B, bP N w Z Y + ∑ Y ∈ S, bP N w Z Y := by
    rw [sum_union hd, AA, ← sum_bP_UP N H, ← sum_bP_UP N H]
  have e5 : ∑ Y ∈ S, cc N w Z B Y + ∑ Y ∈ S, bP N w Z Y = ∑ Y ∈ S, (sz N Y * n - tt N w B Y) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun Y _ => by rw [cc_eq H N hZ]; ring
  have e6 : 0 ≤ ∑ Y ∈ S, bP N w Z Y := sum_nonneg fun Y _ => bP_nonneg H N Y
  have := eta_le H
  rw [e4]
  nlinarith

include hZ in
/-- a block that contains all points outside `Z` -/
lemma Fz (h : RR N Z s B = ∅) : 2 * n ≤ CC N w Z s B := by
  have hc : Zᶜ = AA N s B := by
    ext x
    constructor
    · intro hx
      by_contra h'
      have : x ∈ RR N Z s B := mem_compl.2 fun h'' => (mem_union.1 h'').elim h' (mem_compl.1 hx)
      rw [h] at this; exact absurd this (notMem_empty _)
    · exact fun hx => mem_compl.2 (disjoint_left.1 (AA_Z hZ) hx)
  have h1 := pairs_self H Z
  have h2 := inc_all H Z
  have h3 : 2 * μ w (np τ Z) ≤ CC N w Z s B + 2 * μ w (fun t => np τ Z t * (np τ Z t - 1)) := by
    rw [CC_eq, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    have a1 := Zc H t
    rw [hc] at a1
    have a2 : In3 N B t → nZ τ Z t = 0 := fun h => by
      have := nZ_le N hZ t
      rw [ct_zero N fun h' => hB (h.2 h')] at this
      omega
    rw [np_Z]
    generalize nZ τ Z t = b at *
    generalize np τ (AA N s B) t = a at *
    have : b ≤ 3 := by omega
    interval_cases b
    · simp
    · have : ¬ In3 N B t := fun h => by have := a2 h; omega
      simp [this]; omega
    · simp
    · simp
  have h4 : (2 : ℚ) ≤ Z.card := by exact_mod_cast H.two
  have h5 := H.hl
  rw [h2] at h3
  nlinarith

end

end FaceAny
