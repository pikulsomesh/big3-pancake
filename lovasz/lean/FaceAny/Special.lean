import FaceAny.Rows

/-! Blocks with the special part. -/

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

omit H in
/-- the points of a block outside the special part -/
noncomputable def Bp (N : Normal τ e o) (s : V) (B : Finset N.P) : Finset V := UP N (B.erase (N.π s))

omit H in
lemma Bp_eq : Bp N s B = AA N s B ∪ UP N (od N s B) := by
  rw [Bp, ← sg_od]; ext x; simp only [AA, mem_UP, mem_union]

include hZ in
omit H in
lemma Bp_Z : Disjoint (Bp N s B) Z := UP_Z N hZ (notMem_erase _ _)

include hZ in
/-- **Blocks with the special part.** If the value is negative, the block has many singles, and
either it lacks at most `n - F`, or it lacks at most `2 - θ`. In both cases there is a cut bound. The other parts
have at most two points together. -/
lemma rowS_od (hB : N.π s ∈ B) (hB' : B ∈ big N)
    (hv : val N w n Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y < 0) :
    (UP N (od N s B)).card ≤ 2 ∧ Lg n (AA N s B) ∧ ∃ E : ℚ, ((od N s B = ∅ ∧ E = FF N w Z s B ∧ E < n ∧ E - n ≤ val N w n Z s B) ∨
        (E = n + (2 - eta n) ∧ eta n - 2 ≤ val N w n Z s B)) ∧
      (Lg n (Bp N s B)ᶜ → 8 * n ^ 2 + 6 * n ≤ 9 * (ζ τ w Z (Bp N s B) + 2 * E)) := by
  have hn := H.hn
  have e2 := eta_pos H
  have e3 := eta_le H
  have hbe := mul_nonneg e2.le (be_nonneg H (N := N) (s := s) (B := B) (Z := Z))
  rw [be'] at hbe
  replace hv : val N w n Z s B < 0 := by linarith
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
  have cutA : Lg n (AA N s B) → Lg n (AA N s B)ᶜ → 8 * n ^ 2 + 6 * n ≤ 9 * (2 * FF N w Z s B + ζ τ w Z (AA N s B)) :=
    fun a b => cut_zeta H (AA_Z hZ) a b
  rcases (by omega : (od N s B).card = 0 ∨ (od N s B).card = 1 ∨ 2 ≤ (od N s B).card) with h | h | h
  · -- only singles
    have h' := card_eq_zero.1 h
    rw [h', sum_empty, add_zero] at f0
    rw [h] at v1 hNq hNB
    simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at v1 hNq
    have hF : FF N w Z s B - n ≤ val N w n Z s B := by nlinarith
    have hFn : FF N w Z s B < n := by linarith
    have hL : Lg n (AA N s B) := by
      have h1 := K_ge H (subset_refl (AA N s B)) (AA_Z hZ)
      change _ ≤ 2 * FF N w Z s B at h1
      rw [card_AA] at h1
      rw [Lg, card_AA]
      by_contra hL
      push Not at hL
      have := conc (n := n) (b := (sg N s B).card) (p := 3) (α := -1)
        (by exact_mod_cast (by omega : 3 ≤ (sg N s B).card)) (by linarith)
      linarith
    refine ⟨by rw [h', hU]; simp, hL, _, Or.inl ⟨h', rfl, hFn, hF⟩, fun hc => ?_⟩
    rw [Bp_eq, h', hU, union_empty] at hc ⊢
    linarith [cutA hL hc]
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYB : Y ∈ od N s B := by rw [hY]; exact mem_singleton_self Y
    have v := val_eq (N := N) (B := B) (s := s) (w := w) (n := n) (Z := Z)
    have ht := tt_nonneg H N B Y
    rw [h] at hNq hNB
    push_cast at hNq
    rw [hY, sum_singleton] at v
    have hk : sz N Y = 2 := by
      by_contra h2
      have := mul_nonneg ((by norm_num : (0 : ℚ) ≤ 1 / 6).trans (sh_ge (sz N Y))) ht
      rw [show xo N w n B Y = sh (sz N Y) * tt N w B Y by simp [xo, h2]] at v
      nlinarith
    rw [show xo N w n B Y = eta n - 2 by simp [xo, hk]] at v
    have hv2 : CC N w Z s B + ta N w Z s B + (eta n - 2) ≤ val N w n Z s B := by nlinarith
    have hT : tt N w B Y + μ w (fun t => if In3 N B t then 0 else ct N Y t) = 2 * n := by
      have := inc_all H (PY N Y)
      rw [card_PY, hk] at this
      push_cast at this
      rw [← this, tt, ← μ_add]
      exact μ_congr fun t => by rw [← ct_eq]; split_ifs <;> omega
    rw [hY, sum_singleton] at f0
    have f1 := FF_le H hZ hB (S := {Y}) hY.symm.subset
    rw [hY, sdiff_self, bot_eq_empty, sum_empty, add_zero] at f1
    have hsp : N.π s ∉ ({Y} : Finset N.P) := fun h => od_sp (s := s) (B := B) (hY ▸ h)
    have hd : Disjoint (AA N s B) (UP N {Y}) := disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) (hY ▸ (mem_UP N).1 hx')
    have hL : Lg n (AA N s B) := by
      have h1 := K_ge H (A := AA N s B) (R := AA N s B ∪ UP N {Y}) subset_union_left
        (disjoint_union_left.2 ⟨AA_Z hZ, UP_Z N hZ hsp⟩)
      rw [card_union_of_disjoint hd, card_UP, sum_singleton, hk, card_AA] at h1
      push_cast at h1
      rw [Lg, card_AA]
      by_contra hL
      push Not at hL
      have hb : (2 : ℚ) ≤ (sg N s B).card := by exact_mod_cast (by omega : 2 ≤ (sg N s B).card)
      nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hL.le)]
    refine ⟨by rw [hY, card_UP, sum_singleton, hk], hL, _, Or.inr ⟨rfl, by linarith⟩, fun hc => ?_⟩
    have hBp : Bp N s B = AA N s B ∪ UP N {Y} := by rw [Bp_eq, hY]
    have hLg : ∀ A A' : Finset V, A ⊆ A' → Lg n A → Lg n A' := fun A A' h h' => by
      have : (A.card : ℚ) ≤ A'.card := by exact_mod_cast card_le_card h
      unfold Lg at *; linarith
    rw [hBp] at hc ⊢
    have c1 := cutA hL (hLg _ _ (compl_subset_compl.2 subset_union_left) hc)
    have c2 := cut_zeta H (hBp ▸ Bp_Z hZ (B := B)) (hLg _ _ subset_union_left hL) hc
    have c3 := zeta_mono H (Z := Z) (subset_union_left : AA N s B ⊆ AA N s B ∪ UP N {Y})
    have c4 : K τ w (AA N s B ∪ UP N {Y}) (AA N s B ∪ UP N {Y} ∪ Z)ᶜ ≤ K τ w (AA N s B) (AA N s B ∪ UP N {Y} ∪ Z)ᶜ +
        μ w (fun t => if In3 N B t then 0 else ct N Y t) := by
      rw [K, K, ← μ_add]
      refine μ_le H.wpos fun t => ?_
      rw [np_add hd, np_UP, sum_singleton]
      by_cases h5 : In3 N B t
      · have a1 := In3_sum (s := s) H.card3 h5
        rw [ite_eq_left hB, hY, sum_singleton] at a1
        have a2 := In3_le H.card3 h5 Y
        have a3 := In3_le H.card3 h5 (N.π s)
        split_ifs <;> omega
      · rw [ite_eq_right h5]; split_ifs <;> omega
    linarith
  · have h' : (2 : ℚ) ≤ (od N s B).card := by exact_mod_cast h
    nlinarith

include hZ in
/-- the same without the bound for the other parts -/
lemma rowS (hB : N.π s ∈ B) (hB' : B ∈ big N)
    (hv : val N w n Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y < 0) :
    Lg n (AA N s B) ∧ ∃ E : ℚ, ((od N s B = ∅ ∧ E = FF N w Z s B ∧ E < n ∧ E - n ≤ val N w n Z s B) ∨
        (E = n + (2 - eta n) ∧ eta n - 2 ≤ val N w n Z s B)) ∧
      (Lg n (Bp N s B)ᶜ → 8 * n ^ 2 + 6 * n ≤ 9 * (ζ τ w Z (Bp N s B) + 2 * E)) := (rowS_od H hZ hB hB' hv).2

end

end FaceAny
