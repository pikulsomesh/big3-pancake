import FaceAny.Rows

/-! Blocks with the special part, and the blocks of four singles together
(`lovasz/FACE_SMALL.md`, section 4). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V} {e o : ℕ}

/-- `F(B)`: triples from the singles of a block to other points outside `Z` -/
noncomputable def FF (N : Normal τ e o) (w : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ :=
  K τ w (AA N s B) (AA N s B ∪ Z)ᶜ

section
variable (H : Sys τ s w n Z) {N : Normal τ e o} (hZ : ∀ z ∈ Z, N.π z = N.π s) {B : Finset N.P}
include H

include hZ in
/-- triples from the singles of a block to the points outside the set `S` of ordinary parts -/
lemma FF_le (hB : N.π s ∈ B) {S : Finset N.P} (hS : S ⊆ od N s B) :
    K τ w (AA N s B) (AA N s B ∪ UP N S ∪ Z)ᶜ ≤
      CC N w Z s B + ta N w Z s B + ∑ Y ∈ od N s B \ S, tt N w B Y := by
  rw [CC_eq, tt_sum, ta, K, ← μ_add, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  by_cases h : 0 < np τ (AA N s B) t ∧ 0 < np τ (AA N s B ∪ UP N S ∪ Z)ᶜ t
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  by_cases h5 : In3 N B t
  · simp only [h5, ite_true]
    obtain ⟨x, hx, hx'⟩ := np_pos.1 h.2
    simp only [mem_compl, mem_union, not_or] at hx'
    have hxB := h5.2 ((mem_im N).2 ⟨x, hx, rfl⟩)
    by_cases hs : N.π x = N.π s
    · -- a point of the special part outside `Z`
      have h1 : nZ τ Z t < ct N (N.π s) t := by
        refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun z hz => ?_, fun h => ?_⟩)
        · obtain ⟨h1, h2⟩ := mem_filter.1 hz
          exact mem_filter.2 ⟨h1, hZ z h2⟩
        · have : x ∈ (τ t).filter fun x => x ∈ Z := h ▸ mem_filter.2 ⟨hx, hs⟩
          exact hx'.2 (mem_filter.1 this).2
      omega
    · have hx1 : N.π x ∈ sg N s B ∪ od N s B := by rw [sg_od]; exact mem_erase.2 ⟨hs, hxB⟩
      have hx2 : N.π x ∈ od N s B := (mem_union.1 hx1).resolve_left fun h => hx'.1.1 ((mem_UP N).2 h)
      have := one_le_sum N hx (mem_sdiff.2 ⟨hx2, fun h => hx'.1.2 ((mem_UP N).2 h)⟩)
      omega
  · have h6 : nZ τ Z t ≤ 1 := by
      have hd : Disjoint (AA N s B) (AA N s B ∪ UP N S ∪ Z)ᶜ := disjoint_left.2 fun x hx h =>
        (mem_compl.1 h) (mem_union_left _ (mem_union_left _ hx))
      have hd' : Disjoint (AA N s B ∪ (AA N s B ∪ UP N S ∪ Z)ᶜ) Z := disjoint_union_left.2
        ⟨AA_Z hZ, disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)⟩
      have e1 := np_le H ((AA N s B ∪ (AA N s B ∪ UP N S ∪ Z)ᶜ) ∪ Z) t
      rw [np_add hd', np_add hd, np_Z (Z := Z)] at e1
      omega
    simp only [h5, h6, ite_false, not_false_eq_true, and_self, ite_true]
    omega

include hZ in
/-- **Blocks with the special part.** If the value is negative, the block has many singles, and
either it lacks at most `2`, or it lacks at most `n - F`. -/
lemma rowS (hB : N.π s ∈ B) (hB' : B ∈ big N) (hv : val N w n Z s B < 0) :
    Lg n (AA N s B) ∧ FF N w Z s B ≤ 2 * n + 2 ∧
      (-2 ≤ val N w n Z s B ∨ FF N w Z s B - n ≤ val N w n Z s B) := by
  have hn := H.hn
  have h3B : 3 ≤ B.card := (mem_filter.1 hB').2
  have hNB : B.card = (sg N s B).card + (od N s B).card + 1 := by
    rw [← card_union_of_disjoint sg_od_disj, sg_od, card_erase_add_one hB]
  have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card + 1 := by exact_mod_cast hNB
  have v1 := val_ge H (B := B) (s := s)
  have hta := ta_nonneg H N (s := s) (Z := Z) B
  have hC := CC_nonneg H (N := N) (s := s) (B := B)
  have w1 := wt_ge B.card
  have hp : B.card % 2 = 0 := by
    by_contra hp
    have hp : B.card % 2 = 1 := by omega
    have : (0 : ℚ) ≤ (od N s B).card := Nat.cast_nonneg _
    rw [wt_odd hp] at v1
    nlinarith
  have f0 := FF_le H hZ hB (S := ∅) (empty_subset _)
  have hU : UP N (∅ : Finset N.P) = ∅ := by ext x; simp [mem_UP]
  rw [hU, union_empty, sdiff_empty] at f0
  change FF N w Z s B ≤ _ at f0
  rcases (by omega : (od N s B).card = 0 ∨ (od N s B).card = 1 ∨ 2 ≤ (od N s B).card) with h | h | h
  · -- only singles
    rw [card_eq_zero.1 h, sum_empty, add_zero] at f0
    rw [h] at v1 hNq hNB
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at v1 hNq
    have hF : FF N w Z s B - n ≤ val N w n Z s B := by nlinarith
    have hFn : FF N w Z s B < n := by linarith
    refine ⟨?_, by linarith, Or.inr hF⟩
    have h1 := K_ge H (subset_refl (AA N s B)) (AA_Z hZ)
    change _ ≤ 2 * FF N w Z s B at h1
    rw [card_AA] at h1
    rw [Lg, card_AA]
    by_contra hL
    push Not at hL
    have := conc (n := n) (b := (sg N s B).card) (p := 3) (α := -1)
      (by exact_mod_cast (by omega : 3 ≤ (sg N s B).card)) (by linarith)
    linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYB : Y ∈ od N s B := by rw [hY]; exact mem_singleton_self Y
    have v := val_eq (N := N) (B := B) (s := s) (w := w) (n := n) (Z := Z)
    have ht := tt_nonneg H N B Y
    rw [h] at hNq hNB
    push_cast at hNq
    rw [hY, sum_singleton] at v
    have hk : sz N Y = 2 := by
      by_contra h2
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 4).trans (sh_ge (sz N Y))) ht
      rw [show xo N w B Y = sh (sz N Y) * tt N w B Y by simp [xo, h2]] at v
      nlinarith
    rw [show xo N w B Y = -2 by simp [xo, hk]] at v
    have hv2 : CC N w Z s B + ta N w Z s B - 2 ≤ val N w n Z s B := by nlinarith
    have hT : tt N w B Y ≤ 2 * n := by
      have := inc_all H (PY N Y)
      rw [card_PY, hk] at this
      push_cast at this
      rw [← this, tt]
      exact μ_le H.wpos fun t => by rw [← ct_eq]; split_ifs <;> omega
    rw [hY, sum_singleton] at f0
    refine ⟨?_, by linarith, Or.inl (by linarith)⟩
    have f1 := FF_le H hZ hB (S := {Y}) hY.symm.subset
    rw [hY, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1
    have hsp : N.π s ∉ ({Y} : Finset N.P) := fun h => od_sp (s := s) (B := B) (hY ▸ h)
    have hd : Disjoint (AA N s B) (UP N {Y}) := disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hY ▸ (mem_UP N).1 hx')
    have h1 := K_ge H (A := AA N s B) (R := AA N s B ∪ UP N {Y}) subset_union_left
      (disjoint_union_left.2 ⟨AA_Z hZ, UP_Z N hZ hsp⟩)
    rw [card_union_of_disjoint hd, card_UP, sum_singleton, hk, card_AA] at h1
    push_cast at h1
    rw [Lg, card_AA]
    by_contra hL
    push Not at hL
    have := conc (n := n) (b := (sg N s B).card) (p := 2) (α := 1)
      (by exact_mod_cast (by omega : 2 ≤ (sg N s B).card)) (by linarith)
    linarith
  · have h' : (2 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    nlinarith

/-! ### All blocks of a family of small lacks -/

/-- If each block of a family lacks at most the sum of `f` over its singles, all of them together
lack at most the sum of `f` over all singles that occur, after the singles in several blocks have
given what they have left. -/
lemma family (𝓠 : Finset (Finset N.P)) (h𝓠 : 𝓠 ⊆ big N) (f : N.P → ℚ)
    (h1 : ∀ B ∈ 𝓠, -∑ Y ∈ sg N s B, f Y ≤ val N w n Z s B)
    (h2 : ∀ B ∈ 𝓠, ∀ Y ∈ sg N s B, f Y ≤ bP N w Z Y) :
    -∑ Y ∈ 𝓠.biUnion (sg N s), f Y ≤ ∑ B ∈ 𝓠, val N w n Z s B + ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y := by
  have a1 := sum_le_sum h1
  rw [sum_neg_distrib] at a1
  let mu : N.P → ℕ := fun Y => (𝓠.filter fun B => Y ∈ sg N s B).card
  have a2 : ∑ B ∈ 𝓠, ∑ Y ∈ sg N s B, f Y = ∑ Y ∈ 𝓠.biUnion (sg N s), mu Y * f Y := by
    rw [sum_comm' (t' := 𝓠.biUnion (sg N s)) (s' := fun Y => 𝓠.filter fun B => Y ∈ sg N s B)]
    · exact sum_congr rfl fun Y _ => by rw [sum_const, nsmul_eq_mul]
    · intro B Y; simp only [mem_filter, mem_biUnion]
      exact ⟨fun h => ⟨h, B, h⟩, fun h => h.1⟩
  have hsub : 𝓠.biUnion (sg N s) ⊆ Sg N s := fun Y hY => by
    obtain ⟨B, hB, hY⟩ := mem_biUnion.1 hY
    obtain ⟨b1, b2, b3⟩ := mem_filter.1 hY
    exact (mem_Sg N).2 ⟨b2, b3, B, h𝓠 hB, b1⟩
  have a3 : ∑ Y ∈ 𝓠.biUnion (sg N s), (be N Y - 1) * bP N w Z Y ≤ ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y :=
    sum_le_sum_of_subset_of_nonneg hsub fun Y hY _ => by
      obtain ⟨-, -, B, hB, hYB⟩ := (mem_Sg N).1 hY
      have : (1 : ℚ) ≤ be N Y := by exact_mod_cast card_pos.2 ⟨B, mem_filter.2 ⟨hB, hYB⟩⟩
      exact mul_nonneg (by linarith) (bP_nonneg H N Y)
  have a4 : ∑ Y ∈ 𝓠.biUnion (sg N s), (mu Y * f Y - (be N Y - 1) * bP N w Z Y) ≤ ∑ Y ∈ 𝓠.biUnion (sg N s), f Y := by
    refine sum_le_sum fun Y hY => ?_
    obtain ⟨B, hB, hY⟩ := mem_biUnion.1 hY
    have b1 : (1 : ℚ) ≤ mu Y := by exact_mod_cast card_pos.2 ⟨B, mem_filter.2 ⟨hB, hY⟩⟩
    have b2 : (mu Y : ℚ) ≤ be N Y := by
      exact_mod_cast card_le_card fun B hB => by
        obtain ⟨c1, c2⟩ := mem_filter.1 hB
        exact mem_filter.2 ⟨h𝓠 c1, (mem_filter.1 c2).1⟩
    have b3 := h2 B hB Y hY
    have b4 := bP_nonneg H N (Z := Z) Y
    nlinarith
  rw [sum_sub_distrib] at a4
  linarith

end

section
variable (H : Sys τ s w n Z) {N : Normal τ 4 Z.card} (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H hZ

/-- `D`, first bound -/
lemma D_pp (𝓠 : Finset (Finset N.P)) (h𝓠 : 𝓠 ⊆ big N)
    (h1 : ∀ B ∈ 𝓠, N.π s ∉ B ∧ (sg N s B).card = 4 ∧ od N s B = ∅) :
    eta n * ∑ S ∈ Fr N s, bP N w Z S - (∑ B ∈ 𝓠, val N w n Z s B +
      ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y) ≤ eta n * pp τ w Z := by
  have hn := H.hn
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have h := family H 𝓠 h𝓠 (fun Y => eta n * bP N w Z Y) (fun B hB => by
    obtain ⟨b1, b2, b3⟩ := h1 B hB
    have h4 := row4 H hZ b1 b2 b3
    have h5 : ∑ Y ∈ sg N s B, (bP N w Z Y + 3 / 2 - n / 2) ≤ ∑ Y ∈ sg N s B, eta n * bP N w Z Y := by
      refine sum_le_sum fun Y hY => ?_
      obtain ⟨-, c1, c2⟩ := mem_filter.1 hY
      have c3 := (bP_single H N hZ c1 c2).1
      have c4 : eta n * n = 3 + eta n := by linarith
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - eta n) (by linarith : 0 ≤ n - 2 * bP N w Z Y)]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, b2, sum_bP_UP N H] at h5
    change ∑ x ∈ AA N s B, _ + _ - _ ≤ _ at h5
    simp only [nsmul_eq_mul] at h5
    push_cast at h5
    linarith) (fun B _ Y _ => by nlinarith [bP_nonneg H N (Z := Z) Y])
  simp only [← mul_sum] at h
  have hd : Disjoint (Fr N s) (𝓠.biUnion (sg N s)) := disjoint_left.2 fun Y h h' => by
    obtain ⟨B, hB, hY⟩ := mem_biUnion.1 h'
    exact ((mem_Fr N).1 h).2.2 B (h𝓠 hB) (mem_filter.1 hY).1
  have h2 : ∑ S ∈ Fr N s, bP N w Z S + ∑ Y ∈ 𝓠.biUnion (sg N s), bP N w Z Y ≤ pp τ w Z := by
    rw [← sum_union hd, sum_bP_UP N H]
    refine sum_bl_le H (UP_Z N hZ fun h => ?_)
    rcases mem_union.1 h with h | h
    · exact ((mem_Fr N).1 h).2.1 rfl
    · obtain ⟨B, _, h⟩ := mem_biUnion.1 h
      exact sg_sp h
  nlinarith [mul_le_mul_of_nonneg_left h2 e2.le]

/-- `D`, second bound: if each of the blocks has at least `h` singles outside a set `P`. -/
lemma D_few (𝓠 : Finset (Finset N.P)) (h𝓠 : 𝓠 ⊆ big N)
    (h1 : ∀ B ∈ 𝓠, N.π s ∉ B ∧ (sg N s B).card = 4 ∧ od N s B = ∅ ∧ val N w n Z s B < 0)
    (P : Finset N.P) (hP : Disjoint (Fr N s) P) (k : ℕ) (cf : ℚ) (hk : 6 ≤ k * cf) (h2 : 2 ≤ cf) (h4 : cf ≤ 4)
    (hk' : ∀ B ∈ 𝓠, k ≤ (sg N s B \ P).card) :
    eta n * ∑ S ∈ Fr N s, bP N w Z S - (∑ B ∈ 𝓠, val N w n Z s B +
      ∑ Y ∈ Sg N s, (be N Y - 1) * bP N w Z Y) ≤ cf * ((UP N P ∪ Z)ᶜ).card := by
  have hn := H.hn
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have hhalf : ∀ B, ∀ Y ∈ sg N s B, 2 * bP N w Z Y ≤ n := fun B Y hY => by
    obtain ⟨-, c1, c2⟩ := mem_filter.1 hY
    exact (bP_single H N hZ c1 c2).1
  have h := family H 𝓠 h𝓠 (fun Y => if Y ∈ P then 0 else cf) (fun B hB => by
    obtain ⟨b1, b2, b3, -⟩ := h1 B hB
    have h4 := row4 H hZ b1 b2 b3
    rw [AA, ← sum_bP_UP N H] at h4
    have h5 := sum_le_card_nsmul (sg N s B) (bP N w Z) (n / 2) fun Y hY => by linarith [hhalf B Y hY]
    rw [b2, nsmul_eq_mul] at h5
    have h6 : ∑ Y ∈ sg N s B, (if Y ∈ P then 0 else cf) = (sg N s B \ P).card * cf := by
      rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, sdiff_eq_filter]
    have h7 : (k : ℚ) ≤ (sg N s B \ P).card := by exact_mod_cast hk' B hB
    rw [h6]
    push_cast at h5
    nlinarith) (fun B hB Y hY => by
    obtain ⟨b1, b2, b3, b4⟩ := h1 B hB
    have h4' := row4 H hZ b1 b2 b3
    rw [AA, ← sum_bP_UP N H, ← add_sum_erase _ _ hY] at h4'
    have h5 := sum_le_card_nsmul ((sg N s B).erase Y) (bP N w Z) (n / 2) fun Y hY => by
      linarith [hhalf B Y (mem_of_mem_erase hY)]
    rw [card_erase_of_mem hY, b2, nsmul_eq_mul] at h5
    push_cast at h5
    split_ifs <;> linarith)
  have hd : Disjoint (Fr N s) (𝓠.biUnion (sg N s)) := disjoint_left.2 fun Y h h' => by
    obtain ⟨B, hB, hY⟩ := mem_biUnion.1 h'
    exact ((mem_Fr N).1 h).2.2 B (h𝓠 hB) (mem_filter.1 hY).1
  have h5 : ∑ Y ∈ 𝓠.biUnion (sg N s), (if Y ∈ P then 0 else cf) = (𝓠.biUnion (sg N s) \ P).card * cf := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, sdiff_eq_filter]
  have h6 : eta n * ∑ S ∈ Fr N s, bP N w Z S ≤ (Fr N s).card * cf := by
    rw [mul_sum, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun S hS => ?_
    obtain ⟨c1, c2, -⟩ := (mem_Fr N).1 hS
    have c3 := (bP_single H N hZ c1 c2).1
    nlinarith
  have h7 : ((Fr N s).card : ℚ) + (𝓠.biUnion (sg N s) \ P).card ≤ ((UP N P ∪ Z)ᶜ).card := by
    have hd' : Disjoint (Fr N s) (𝓠.biUnion (sg N s) \ P) := disjoint_of_subset_right sdiff_subset hd
    rw [← Nat.cast_add, ← card_union_of_disjoint hd']
    have hs1 : ∀ Y ∈ Fr N s ∪ 𝓠.biUnion (sg N s) \ P, sz N Y = 1 ∧ Y ≠ N.π s ∧ Y ∉ P := by
      intro Y hY
      rcases mem_union.1 hY with h | h
      · obtain ⟨c1, c2, -⟩ := (mem_Fr N).1 h
        exact ⟨c1, c2, disjoint_left.1 hP h⟩
      · obtain ⟨h, h'⟩ := mem_sdiff.1 h
        obtain ⟨B, _, h⟩ := mem_biUnion.1 h
        exact ⟨(mem_filter.1 h).2.1, (mem_filter.1 h).2.2, h'⟩
    have : (Fr N s ∪ 𝓠.biUnion (sg N s) \ P).card = (UP N (Fr N s ∪ 𝓠.biUnion (sg N s) \ P)).card := by
      rw [card_UP, card_eq_sum_ones]; exact sum_congr rfl fun Y hY => (hs1 Y hY).1.symm
    rw [this]
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨-, c2, c3⟩ := hs1 _ ((mem_UP N).1 hx)
      refine mem_compl.2 fun h => ?_
      rcases mem_union.1 h with h | h
      · exact c3 ((mem_UP N).1 h)
      · exact c2 (hZ x h)
  rw [h5] at h
  nlinarith

end

end FaceAny
