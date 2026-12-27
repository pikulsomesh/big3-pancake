import FaceAny.Special

/-! The end of the count (`lovasz/FACE_ALL.md`, for `d ≥ 12`). -/

namespace FaceAny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ}
  {Z : Finset V}

/-- two blocks share at most one part -/
lemma share {e o : ℕ} {N : Normal τ e o} {B B' : Finset N.P} (hB : B ∈ big N) (hB' : B' ∈ big N) (h : B ≠ B') :
    (B ∩ B').card ≤ 1 := N.inter B (mem_filter.1 hB).1 B' (mem_filter.1 hB').1 h

/-! ### Numerical facts for the end -/

section Num
variable {F p P θ : ℚ} (hn : 6 ≤ n) (e1 : θ * (n - 1) = 15 / 4) (e2 : 0 < θ) (e3 : θ ≤ 3 / 4)
include hn e1 e2 e3

/-- one large set and the rest -/
lemma num_one (h0 : 0 ≤ F) (hF : F + n ≤ θ * p) (hp : 2 * p ≤ n * (n - 1))
    (h : 2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (4 * F + 2 * n ^ 2 - 2 * p)) : False := by
  have h1 : 4 * n * (n - 1) ≤ 15 * p := by
    have : n * (n - 1) ≤ θ * p * (n - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : θ * p * (n - 1) = 15 / 4 * p := by linear_combination p * e1
    linarith
  -- linear in `p`, so look at the ends
  have h2 : 2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (4 * (θ * p) - 4 * n + 2 * n ^ 2 - 2 * p) := by linarith
  have h3 : (n - 1) * (θ * p) = 15 / 4 * p := by linear_combination p * e1
  have h4 : (n - 1) * (2 * (8 * n ^ 2 + 6 * n)) ≤ 9 * (15 * p + (n - 1) * (2 * n ^ 2 - 4 * n - 2 * p)) := by
    have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ n - 1)
    linarith
  rcases le_total n (17 / 2) with h5 | h5
  · have : (17 - 2 * n) * p ≤ (17 - 2 * n) * (n * (n - 1) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  · have : (2 * n - 17) * (4 * n * (n - 1) / 15) ≤ (2 * n - 17) * p :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith

lemma num_pair (h1 : n - (2 - θ) ≤ θ * P)
    (h2 : 2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (2 * n ^ 2 - 4 * P + 2 * (θ * P) + 4 * (2 - θ))) : False := by
  have h3 : 4 * (n - 2) * (n - 1) ≤ 15 * P := by
    have : (n - 2) * (n - 1) ≤ θ * P * (n - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : θ * P * (n - 1) = 15 / 4 * P := by linear_combination P * e1
    linarith
  have : 0 ≤ P := by nlinarith
  have : θ * P ≤ 3 / 4 * P := mul_le_mul_of_nonneg_right e3 this
  nlinarith

lemma num_pair2 (h1 : 2 * n - 2 * (2 - θ) ≤ θ * P)
    (h2 : 2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (2 * n ^ 2 - 4 * P + 2 * (θ * P) + 8 * (2 - θ))) : False := by
  have h3 : 4 * (2 * n - 4) * (n - 1) ≤ 15 * P := by
    have : (2 * n - 4) * (n - 1) ≤ θ * P * (n - 1) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have e : θ * P * (n - 1) = 15 / 4 * P := by linear_combination P * e1
    linarith
  have : 0 ≤ P := by nlinarith
  have : θ * P ≤ 3 / 4 * P := mul_le_mul_of_nonneg_right e3 this
  nlinarith

/-- two large sets and few points outside them -/
lemma num_two {c k : ℚ} (h0 : 1 ≤ c) (h3 : 3 * c < 2 * n) (h1 : c * (n + 1 - c) ≤ 2 * k) (hk : k ≤ F)
    (hF : F ≤ θ * P) (hP : 0 ≤ P) (h4 : 2 * P ≤ c * n)
    (h2 : 2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (2 * n ^ 2 - 4 * P + 2 * (θ * P))) : False := by
  rcases le_total n 12 with h12 | h12
  · have h5 := mul_le_mul_of_nonneg_right e3 hP
    have h6 : 45 * P ≤ 4 * (n ^ 2 - 6 * n) := by linarith
    have h7 : n ≤ c * (n + 1 - c) := by nlinarith [mul_nonneg (sub_nonneg.2 h0) (by linarith : 0 ≤ n - c)]
    nlinarith
  · have h5 : θ * 11 ≤ 15 / 4 := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left (by linarith) e2.le
    have h6 : 2 * (θ * P) ≤ c * (15 / 4 + θ) := by
      have := mul_le_mul_of_nonneg_left h4 e2.le
      have e : θ * (c * n) = c * (15 / 4 + θ) := by linear_combination c * e1
      linarith
    nlinarith
end Num

lemma compl_twice {A : Finset V} (h : Disjoint A Z) : ((A ∪ Z)ᶜ ∪ Z)ᶜ = A := by
  ext x
  have : x ∈ A → x ∉ Z := fun h' => disjoint_left.1 h h'
  simp only [mem_compl, mem_union]; tauto

/-- the points of the singles outside a family of blocks -/
noncomputable def Wo {e o : ℕ} (N : Normal τ e o) (s : V) (𝓡 : Finset (Finset N.P)) : Finset V := UP N (out N s 𝓡)

section
variable (H : Sys τ s w n Z)
include H

/-- blocked triples have two points in `Z` -/
lemma two_bl {e o : ℕ} (N : Normal τ e o) (S : Finset N.P) : 2 * ∑ Y ∈ S, bP N w Z Y ≤ ζ τ w Z (UP N S) := by
  rw [sum_bP_UP N H, sum_bl H, ζ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  split_ifs with h
  · exact Nat.mul_le_mul_right _ h
  · simp

lemma out_card {e o : ℕ} (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s) (𝓡 : Finset (Finset N.P)) :
    2 * ∑ Y ∈ out N s 𝓡, bP N w Z Y ≤ (Wo N s 𝓡).card * n := by
  rw [Wo, card_UP, mul_sum]; push_cast; rw [sum_mul]
  refine sum_le_sum fun Y hY => ?_
  obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hY
  rw [h1]; push_cast; linarith [(bP_single H N hZ h1 h2).1]
end

section
variable (H : Sys τ s w n Z) {e o : ℕ} {N : Normal τ e o} (hZ : ∀ z ∈ Z, N.π z = N.π s) (hS : Slack N w n Z s 0)
include H hZ hS

/-- **No block without the special part contains nearly all points.** -/
lemma no_large {Q : Finset N.P} (hQ : Q ∈ big N) (hs : N.π s ∉ Q) : 2 * n ≤ 3 * ((RR N Z s Q).card : ℚ) + 3 := by
  by_contra hc
  push Not at hc
  have hn := H.hn
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  -- another block has few singles
  have hsm : ∀ B ∈ big N, B ≠ Q → (sg N s B).card ≤ (RR N Z s Q).card + 1 := by
    intro B hB hne
    have h2 : (sg N s B ∩ sg N s Q).card ≤ 1 := (card_le_card (inter_subset_inter (filter_subset _ _)
      (filter_subset _ _))).trans (share hB hQ hne)
    have h3 := card_sdiff_add_card_inter (sg N s B) (sg N s Q)
    have h4 : (sg N s B \ sg N s Q).card ≤ (RR N Z s Q).card := by
      have : (sg N s B \ sg N s Q).card = (UP N (sg N s B \ sg N s Q)).card := by
        rw [card_UP, card_eq_sum_ones]
        exact sum_congr rfl fun Y hY => ((mem_filter.1 (mem_sdiff.1 hY).1).2.1).symm
      rw [this]
      refine card_le_card fun x hx => mem_compl.2 fun h => ?_
      have hx := mem_sdiff.1 ((mem_UP N).1 hx)
      rcases mem_union.1 h with h | h
      · exact hx.2 ((mem_UP N).1 h)
      · exact sg_sp (hZ x h ▸ hx.1)
    omega
  have M := main_out H N hZ hS {Q} (singleton_subset_iff.2 hQ) fun B hB hne => by
    rw [mem_singleton] at hne
    have h1 : ((sg N s B).card : ℚ) ≤ (RR N Z s Q).card + 1 := by exact_mod_cast hsm B hB hne
    by_contra hv
    push Not at hv
    by_cases hsB : N.π s ∈ B
    · have := (rowS H hZ hsB hB hv).1
      rw [Lg, card_AA] at this
      linarith
    · exact absurd (row H hZ hsB hB (Or.inl (by linarith))) (not_le.2 hv)
  rw [sum_singleton, add_zero] at M
  have P := out_card H N hZ {Q}
  -- the singles outside the block
  have hW : ((Wo N s {Q}).card : ℚ) ≤ (RR N Z s Q).card - (∑ Y ∈ od N s Q, sz N Y : ℕ) := by
    obtain ⟨a1, a2⟩ := RR_card H hZ (B := Q) (S := od N s Q) subset_rfl
    rw [← a2]
    have : Wo N s {Q} ⊆ RR N Z s Q \ UP N (od N s Q) := fun x hx => by
      obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 ((mem_UP N).1 hx)
      have h3 := h3 Q (mem_singleton_self _)
      refine mem_sdiff.2 ⟨mem_compl.2 fun h => ?_, fun h => h3 (mem_filter.1 ((mem_UP N).1 h)).1⟩
      rcases mem_union.1 h with h | h
      · exact h3 (mem_filter.1 ((mem_UP N).1 h)).1
      · exact h2 (hZ x h)
    exact_mod_cast card_le_card this
  have hWn : (0 : ℚ) ≤ (Wo N s {Q}).card := Nat.cast_nonneg _
  -- the number of points outside the block
  have hu : eta n * n < n + 1 - (RR N Z s Q).card := by
    obtain ⟨d, hd⟩ := H.int
    have h1 : 3 * (RR N Z s Q).card + 3 < d := by
      have : (3 * (RR N Z s Q).card + 3 : ℚ) < d := by rw [hd]; linarith
      exact_mod_cast this
    have h12 : 12 ≤ d := by have : (12 : ℚ) ≤ d := by linarith
                            exact_mod_cast this
    rcases h12.eq_or_lt with h | h
    · have h2 : ((RR N Z s Q).card : ℚ) ≤ 2 := by exact_mod_cast (by omega : (RR N Z s Q).card ≤ 2)
      have : n = 6 := by rw [← h] at hd; push_cast at hd; linarith
      subst this; linarith
    · have h2 : (3 * (RR N Z s Q).card + 4 : ℚ) ≤ d := by exact_mod_cast h1
      have h3 : (13 : ℚ) ≤ d := by exact_mod_cast h
      nlinarith
  have hP : eta n * ∑ Y ∈ out N s {Q}, bP N w Z Y ≤ eta n * ((Wo N s {Q}).card * n / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) e2.le
  rcases row_all H hZ (B := Q) (s := s) hs with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · have : (Wo N s {Q}).card = 0 := by
      rw [h1, card_empty] at hW
      have h4 : (0 : ℚ) ≤ (∑ Y ∈ od N s Q, sz N Y : ℕ) := Nat.cast_nonneg _
      have : ((Wo N s {Q}).card : ℚ) ≤ 0 := by push_cast at *; linarith
      exact_mod_cast le_antisymm this hWn
    rw [this] at hP
    push_cast at hP
    linarith
  · set y : ℚ := (RR N Z s Q).card - (∑ Y ∈ od N s Q, sz N Y : ℕ) with hy
    have h4 : eta n * ((Wo N s {Q}).card * n / 2) ≤ y * (eta n * n) / 2 := by
      have := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ eta n * n)
      linarith
    have y0 : 0 ≤ y := hWn.trans hW
    rcases y0.eq_or_lt with h5 | h5
    · rcases Nat.eq_zero_or_pos (od N s Q).card with h6 | h6
      · rw [card_eq_zero.1 h6, sum_empty, Nat.cast_zero, sub_zero] at hy
        exact h3 h6 (card_eq_zero.1 (by exact_mod_cast (h5.trans hy).symm))
      · have := h2 h6
        rw [← h5] at this h4
        linarith
    · nlinarith [mul_lt_mul_of_pos_left hu h5]

/-- **There is no normal form**, if `n (val + 3)` is at most the weight of the unblocked triples at the special
part that the count can spare. -/
theorem no_normal_slack : False := by
  have hn := H.hn
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have e4 : 3 / 2 - 3 / 20 * (n - 1) ≤ eta n := by have := eta_tan hn (1 / 5); linarith
  have e5 : eta n * n = 15 / 4 + eta n := by linarith
  have hpp := pp_le H
  let 𝓡 := (big N).filter fun B => N.π s ∈ B ∧ val N w n Z s B + eta n * ∑ Y ∈ sg N s B, bP N w Z Y < 0
  have M := main_out H N hZ hS 𝓡 (filter_subset _ _) fun B hB hne => by
    by_contra hv
    push Not at hv
    by_cases hsB : N.π s ∈ B
    · exact hne (mem_filter.2 ⟨hB, hsB, hv⟩)
    · exact absurd (row H hZ hsB hB (Or.inr (no_large H hZ hS hB hsB))) (not_le.2 hv)
  rw [add_zero] at M
  have hsO : N.π s ∉ out N s 𝓡 := fun h => (mem_filter.1 h).2.2.1 rfl
  have hWZ : Disjoint (Wo N s 𝓡) Z := UP_Z N hZ hsO
  have P1 : ∑ Y ∈ out N s 𝓡, bP N w Z Y ≤ pp τ w Z := by
    rw [sum_bP_UP N H]; exact sum_bl_le H hWZ
  have P2 : 2 * ∑ Y ∈ out N s 𝓡, bP N w Z Y ≤ ζ τ w Z (Wo N s 𝓡) := two_bl H N _
  have P3 := out_card H N hZ 𝓡
  have P0 : 0 ≤ ∑ Y ∈ out N s 𝓡, bP N w Z Y := sum_nonneg fun Y _ => bP_nonneg H N Y
  have hR : ∀ B ∈ 𝓡, _ := fun B hB => rowS H hZ (mem_filter.1 hB).2.1 (mem_filter.1 hB).1 (mem_filter.1 hB).2.2
  have hF0 : ∀ B : Finset N.P, 0 ≤ FF N w Z s B := fun B => K_nonneg H _ _
  -- the blocks have only the special part in common
  have hdis : ∀ B ∈ 𝓡, ∀ B' ∈ 𝓡, B ≠ B' → Disjoint (Bp N s B) (Bp N s B') := by
    intro B hB B' hB' hne
    obtain ⟨h1, h2, -⟩ := mem_filter.1 hB
    obtain ⟨h1', h2', -⟩ := mem_filter.1 hB'
    refine disjoint_left.2 fun x hx hx' => ?_
    have h := mem_erase.1 ((mem_UP N).1 hx)
    have h' := mem_erase.1 ((mem_UP N).1 hx')
    have h3 := share h1 h1' hne
    have h4 : 1 < (B ∩ B').card := one_lt_card.2 ⟨N.π s, mem_inter.2 ⟨h2, h2'⟩, N.π x,
      mem_inter.2 ⟨h.2, h'.2⟩, fun e => h.1 e.symm⟩
    omega
  have hWB : ∀ B ∈ 𝓡, Disjoint (Wo N s 𝓡) (Bp N s B) := fun B hB => disjoint_left.2 fun x hx hx' =>
    (mem_filter.1 ((mem_UP N).1 hx)).2.2.2 B hB (mem_erase.1 ((mem_UP N).1 hx')).2
  have hAB : ∀ B : Finset N.P, AA N s B ⊆ Bp N s B := fun B => by rw [Bp_eq]; exact subset_union_left
  have Lg_mono : ∀ A A' : Finset V, A ⊆ A' → Lg n A → Lg n A' := fun A A' h h' => by
    have : (A.card : ℚ) ≤ A'.card := by exact_mod_cast card_le_card h
    unfold Lg at *; linarith
  have hcomp : ∀ B ∈ 𝓡, ∀ B' ∈ 𝓡, B ≠ B' → Lg n (Bp N s B)ᶜ := fun B hB B' hB' hne =>
    Lg_mono _ _ (fun x hx => mem_compl.2 (disjoint_right.1 (hdis B hB B' hB' hne) (hAB B' hx))) (hR B' hB').1
  -- the neighbours in `Z`
  have hζ : ζ τ w Z (Wo N s 𝓡) + ∑ B ∈ 𝓡, ζ τ w Z (Bp N s B) + 2 * pp τ w Z ≤ 2 * n ^ 2 := by
    rw [← zeta_biUnion 𝓡 (Bp N s) hdis, ← zeta_union ((disjoint_biUnion_right _ _ _).2 hWB)]
    refine le_trans (add_le_add_left (zeta_mono H fun x hx => mem_compl.2 ?_) _) (zeta_all' H)
    rcases mem_union.1 hx with h | h
    · exact disjoint_left.1 hWZ h
    · obtain ⟨B, _, h⟩ := mem_biUnion.1 h
      exact disjoint_left.1 (Bp_Z hZ) h
  -- the points outside the singles of some of the blocks, and outside `Z`
  have hout : ∀ A : Finset V, Disjoint A Z → Disjoint (Wo N s 𝓡) A → Wo N s 𝓡 ⊆ (A ∪ Z)ᶜ := fun A _ h x hx =>
    mem_compl.2 fun h' => (mem_union.1 h').elim (disjoint_left.1 h hx) (disjoint_left.1 hWZ hx)
  have hWc : ∀ A : Finset V, Wo N s 𝓡 ⊆ A → 2 * ∑ Y ∈ out N s 𝓡, bP N w Z Y ≤ A.card * n := fun A h =>
    P3.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card h) (by linarith))
  generalize hPd : ∑ Y ∈ out N s 𝓡, bP N w Z Y = P at *
  rcases (by omega : 𝓡.card = 0 ∨ 𝓡.card = 1 ∨ 𝓡.card = 2 ∨ 3 ≤ 𝓡.card) with h | h | h | h
  · rw [card_eq_zero.1 h, sum_empty] at M
    nlinarith
  · -- one block
    obtain ⟨B, hBe⟩ := card_eq_one.1 h
    have hB : B ∈ 𝓡 := by rw [hBe]; exact mem_singleton_self B
    rw [hBe, sum_singleton] at M hζ
    rw [← hBe] at hζ
    obtain ⟨hL, E, hE, hc⟩ := hR B hB
    rcases hE with ⟨hod, rfl, hE, hval⟩ | ⟨rfl, hval⟩
    · -- only singles
      have hU : UP N (∅ : Finset N.P) = ∅ := by ext x; simp [mem_UP]
      have hBpe : Bp N s B = AA N s B := by rw [Bp_eq, hod, hU, union_empty]
      have hRZ : Disjoint (RR N Z s B) Z := disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)
      have hAR : Disjoint (AA N s B) (RR N Z s B) := disjoint_left.2 fun x h hx => (mem_compl.1 hx) (mem_union_left _ h)
      have hA : (RR N Z s B ∪ Z)ᶜ = AA N s B := compl_twice (AA_Z hZ)
      have hK : K τ w (RR N Z s B) (RR N Z s B ∪ Z)ᶜ = FF N w Z s B := by rw [hA, K_comm]; rfl
      have h1 := K_ge H (subset_refl (RR N Z s B)) hRZ
      rw [hK] at h1
      have h0 := hF0 B
      have P4 := hWc (RR N Z s B) (hout _ (AA_Z hZ) (hBpe ▸ hWB B hB))
      have hFP : FF N w Z s B + n ≤ eta n * P := by linarith
      rcases lt_or_ge (3 * ((RR N Z s B).card : ℚ)) (2 * n) with h3 | h3
      · have c0 : (0 : ℚ) ≤ (RR N Z s B).card := Nat.cast_nonneg _
        generalize ((RR N Z s B).card : ℚ) = c at *
        have : 2 * (eta n * P) ≤ c * (15 / 4 + eta n) := by
          have := mul_le_mul_of_nonneg_left P4 e2.le
          rw [← e5]; linarith
        nlinarith [mul_nonneg c0 (sub_nonneg.2 h3.le)]
      · have h5 : Lg n (AA N s B)ᶜ := Lg_mono (RR N Z s B) _
          (fun x hx => mem_compl.2 (disjoint_right.1 hAR hx)) h3
        have c1 := hc (by rw [hBpe]; exact h5)
        have c2 := cut_zeta H hRZ h3 (Lg_mono (AA N s B) _
          (fun x hx => mem_compl.2 (disjoint_left.1 hAR hx)) hL)
        rw [hK] at c2
        rw [hBpe] at c1
        have c3 : ζ τ w Z (AA N s B) + ζ τ w Z (RR N Z s B) ≤ ζ τ w Z Zᶜ := by
          rw [← zeta_union hAR]
          exact zeta_mono H fun x hx => mem_compl.2 fun h =>
            (mem_union.1 hx).elim (fun h' => disjoint_left.1 (AA_Z hZ) h' h) fun h' => disjoint_left.1 hRZ h' h
        have c4 := zeta_all' H
        have c5 := mul_le_mul_of_nonneg_left P1 e2.le
        exact num_one hn e1 e2 e3 h0 (by linarith : FF N w Z s B + n ≤ eta n * pp τ w Z) hpp
          (by linarith)
    · have hs : Wo N s 𝓡 ⊆ (Bp N s B)ᶜ := fun x hx => mem_compl.2 (disjoint_left.1 (hWB B hB) hx)
      have P4 := hWc _ hs
      have h1 : 2 * n - (2 - eta n) ≤ eta n * P := by linarith
      rcases lt_or_ge (3 * (((Bp N s B)ᶜ).card : ℚ)) (2 * n) with h3 | h3
      · have h2 : 3 * P ≤ n ^ 2 := by nlinarith
        have h4 : eta n * n ^ 2 = 15 / 4 * (n + 1) + eta n := by linear_combination (n + 1) * e1
        nlinarith [mul_le_mul_of_nonneg_left h2 e2.le]
      · have c1 := hc h3
        have h4 : eta n * n ^ 2 = 15 / 4 * (n + 1) + eta n := by linear_combination (n + 1) * e1
        have h2 : 36 * P ≤ 10 * n ^ 2 + 12 * n + 18 * (2 - eta n) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h2 e2.le]
  · -- two blocks
    obtain ⟨B, B', hne, hBe⟩ := card_eq_two.1 h
    have hB : B ∈ 𝓡 := by rw [hBe]; simp
    have hB' : B' ∈ 𝓡 := by rw [hBe]; simp
    have M' := M
    have hζ' := hζ
    rw [hBe, sum_pair hne] at M' hζ'
    rw [← hBe] at hζ'
    obtain ⟨hL, E, hE, hc⟩ := hR B hB
    obtain ⟨hL', E', hE', hc'⟩ := hR B' hB'
    have c1 := hc (hcomp B hB B' hB' hne)
    have c2 := hc' (hcomp B' hB' B hB hne.symm)
    -- if one of them has a pair
    have pair : n - (2 - eta n) ≤ eta n * P →
        2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (2 * n ^ 2 - 4 * P + 2 * (eta n * P) + 4 * (2 - eta n)) → False :=
      num_pair hn e1 e2 e3
    have pair2 : 2 * n - 2 * (2 - eta n) ≤ eta n * P →
        2 * (8 * n ^ 2 + 6 * n) ≤ 9 * (2 * n ^ 2 - 4 * P + 2 * (eta n * P) + 8 * (2 - eta n)) → False :=
      num_pair2 hn e1 e2 e3
    have hF := hF0 B
    have hF' := hF0 B'
    rcases hE with ⟨hod, rfl, hE, hval⟩ | ⟨rfl, hval⟩ <;> rcases hE' with ⟨hod', rfl, hE', hval'⟩ | ⟨rfl, hval'⟩
    · -- two blocks of singles
      have hU : UP N (∅ : Finset N.P) = ∅ := by ext x; simp [mem_UP]
      have hBpe : Bp N s B = AA N s B := by rw [Bp_eq, hod, hU, union_empty]
      have hBpe' : Bp N s B' = AA N s B' := by rw [Bp_eq, hod', hU, union_empty]
      have hAA := hdis B hB B' hB' hne
      have hW1 := hWB B hB
      have hW2 := hWB B' hB'
      rw [hBpe] at hAA c1 hW1
      rw [hBpe'] at hAA c2 hW2
      rw [hBpe, hBpe'] at hζ'
      have hFP : FF N w Z s B + FF N w Z s B' ≤ eta n * P := by linarith
      have contra : P ≤ 0 → False := fun hP => by
        have h1 : eta n * P ≤ 0 := mul_nonpos_of_nonneg_of_nonpos e2.le hP
        have ne : ∀ C : Finset N.P, Lg n (AA N s C) → (AA N s C).Nonempty := fun C this => by
          rw [← card_pos]
          unfold Lg at this
          have : (0 : ℚ) < (AA N s C).card := by linarith
          exact_mod_cast this
        obtain ⟨x, hx⟩ := ne B' hL'
        have := H.conn (AA N s B) (AA_Z hZ) (ne B hL)
          ⟨x, disjoint_right.1 hAA hx, disjoint_left.1 (AA_Z hZ) hx⟩
        change 0 < FF N w Z s B at this
        linarith
      have hA12 : Disjoint (AA N s B ∪ AA N s B') Z := disjoint_union_left.2 ⟨AA_Z hZ, AA_Z hZ⟩
      set R := (AA N s B ∪ AA N s B' ∪ Z)ᶜ with hRdef
      have hRZ : Disjoint R Z := disjoint_left.2 fun x hx h => (mem_compl.1 hx) (mem_union_right _ h)
      have hPR : Disjoint (AA N s B ∪ AA N s B') R := disjoint_left.2 fun x h hx =>
        (mem_compl.1 hx) (mem_union_left _ h)
      have P4 := hWc R (hout _ hA12 (disjoint_union_right.2 ⟨hW1, hW2⟩))
      have hA : (R ∪ Z)ᶜ = AA N s B ∪ AA N s B' := compl_twice hA12
      have hRc : ∀ C : Finset N.P, Disjoint (AA N s C) R → K τ w (AA N s C) R ≤ FF N w Z s C := fun C hd =>
        K_mono H (subset_refl _) fun x hx => mem_compl.2 fun h =>
          (mem_union.1 h).elim (fun h' => disjoint_left.1 hd h' hx) fun h' => disjoint_left.1 hRZ hx h'
      have hKR : K τ w R (R ∪ Z)ᶜ ≤ FF N w Z s B + FF N w Z s B' := by
        rw [hA, K_comm]
        exact (K_union H _ _ _).trans (add_le_add
          (hRc B (disjoint_of_subset_left subset_union_left hPR))
          (hRc B' (disjoint_of_subset_left subset_union_right hPR)))
      have h1 := K_ge H (subset_refl R) hRZ
      rcases lt_or_ge (3 * (R.card : ℚ)) (2 * n) with h3 | h3
      · rcases Nat.eq_zero_or_pos R.card with hc0 | hc0
        · rw [hc0] at P4
          exact contra (by push_cast at P4; linarith)
        · exact num_two hn e1 e2 e3 (c := R.card) (F := FF N w Z s B + FF N w Z s B') (P := P)
            (by exact_mod_cast hc0) h3 h1 hKR hFP P0 P4 (by linarith)
      · have c3 := cut_zeta H hRZ h3 (Lg_mono (AA N s B) _ (fun x hx => mem_compl.2
          (disjoint_left.1 hPR (mem_union_left _ hx))) hL)
        have c4 : ζ τ w Z (AA N s B) + ζ τ w Z (AA N s B') + ζ τ w Z R ≤ ζ τ w Z Zᶜ := by
          rw [← zeta_union hAA, ← zeta_union hPR]
          refine zeta_mono H fun x hx => mem_compl.2 fun h => ?_
          rcases mem_union.1 hx with h' | h'
          · exact disjoint_left.1 hA12 h' h
          · exact disjoint_left.1 hRZ h' h
        have c5 := zeta_all' H
        have c6 : 6 * n ^ 2 + 18 * n ≤ 9 * (4 * (eta n * P) - 2 * P) := by linarith
        have c7 := mul_le_mul_of_nonneg_right e3 P0
        nlinarith
    · exact pair (by linarith) (by linarith)
    · exact pair (by linarith) (by linarith)
    · exact pair2 (by linarith) (by linarith)
  · -- three blocks
    have h1 : ∀ B ∈ 𝓡, 8 * n ^ 2 + 6 * n - 18 * (n + 2 * (2 - eta n)) ≤
        9 * ζ τ w Z (Bp N s B) + 18 * val N w n Z s B := fun B hB => by
      obtain ⟨B', hB', hne⟩ := exists_mem_ne (by omega : 1 < 𝓡.card) B
      obtain ⟨-, E, hE, hc⟩ := hR B hB
      have := hc (hcomp B hB B' hB' hne.symm)
      rcases hE with ⟨-, -, -, h⟩ | ⟨h1, h2⟩ <;> linarith
    have h2 := card_nsmul_le_sum _ _ _ h1
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, nsmul_eq_mul] at h2
    have h3 : (3 : ℚ) ≤ 𝓡.card := by exact_mod_cast h
    generalize (𝓡.card : ℚ) = r at *
    have h4 : 0 ≤ (r - 3) * (8 * n ^ 2 + 6 * n - 18 * (n + 2 * (2 - eta n))) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h5 : 0 ≤ (1 - eta n) * P := mul_nonneg (by linarith) P0
    nlinarith

end

/-- **There is no normal form.** -/
theorem no_normal (H : Sys τ s w n Z) {N : Normal τ 4 Z.card} (hZ : ∀ z ∈ Z, N.π z = N.π s) : False :=
  no_normal_slack H hZ (slack_zero H N)

end FaceAny
