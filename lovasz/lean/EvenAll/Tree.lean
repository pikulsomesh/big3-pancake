import EvenAll.Count
import Explode.TreeEven

/-! The tree for `D ∩ aDa` of even order without a condition on the number of points: the cut bound
with a larger constant, and the left multiplication by elements of `D` on the cycles. -/

namespace EvenAll

universe u

open Finset HardCase TheoremD Explode
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

include hd in
/-- The cut bound, with the constant 401. -/
lemma cr_large₄ (hn : 84000 ≤ n) (B : Finset (G ⧸ D)) (h1 : n ≤ 100 * B.card)
    (h2 : n ≤ 100 * Bᶜ.card) : un * (401 * n) ≤ cr a b D B := by
  have hcc := card_add_card_compl B
  have hco : cr a b D Bᶜ = cr a b D B := by
    rw [← HardCase.Pts.cr_compl B]; congr!
  have key : ∀ B : Finset (G ⧸ D), n ≤ 100 * B.card → B.card ≤ n → un * (401 * n) ≤ cr a b D B := by
    intro B h1 h2
    have h3 := H.cr_ge B
    rw [hd, deg_un H hd] at h3
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (show 0 < B.card by omega)
    rw [zero_add] at hk
    rw [hk, Nat.add_sub_cancel] at h3
    have h4 : (k + 1) * k * (n * un) ≤ (k + 1) * n * (n * un) := by
      gcongr; omega
    have h5 : (k + 1) * (n * un) * (2 * n) = 2 * ((k + 1) * n * (n * un)) := by ring
    have h6 : (k + 1) * n * (n * un) ≤ 2 * n * cr a b D B := by
      have : cr a b D B * (2 * n) = 2 * n * cr a b D B := by ring
      omega
    have h7 : n * ((k + 1) * (n * un)) ≤ n * (2 * cr a b D B) := by
      calc _ = (k + 1) * n * (n * un) := by ring
        _ ≤ _ := h6
        _ = _ := by ring
    have h8 := Nat.le_of_mul_le_mul_left h7 (by omega)
    have h9 : 840 * (n * un) ≤ (k + 1) * (n * un) := Nat.mul_le_mul_right _ (by omega)
    have h10 : un * (401 * n) = 401 * (n * un) := by ring
    omega
  by_cases h3 : B.card ≤ n
  · exact key B h1 h3
  by_cases h4 : Bᶜ.card ≤ n
  · have := key Bᶜ h2 h4
    rwa [hco] at this
  have h5 := H.cut_ninth (by omega) B (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  rw [hd, deg_un H hd] at h5
  have h6 : 3609 * (n * un) ≤ 2 * (2 * n) * (n * un) := Nat.mul_le_mul_right _ (by omega)
  have h10 : un * (401 * n) = 401 * (n * un) := by ring
  omega

include hd in
lemma cut₄ (hn : 84000 ≤ n) (A : Finset (VV a b D)) (h1 : n ≤ 100 * ∑ x ∈ A, ww x)
    (h2 : n ≤ 100 * ∑ x ∈ Aᶜ, ww x) : un * (400 * n) ≤
      (univ.filter fun t : TT a b D => (∃ x ∈ tv t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A).card := by
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  rw [← card_union_V H hK] at h1 h2
  have h3 := cr_large₄ H hK hd hn _ h1 (h2.trans (Nat.mul_le_mul_left _ (card_le_card fun p hp => by
    obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    rw [mem_compl, mem_biUnion]
    rintro ⟨y, hy, hpy⟩
    exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy))))
  simp only [hmem]
  rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
  set F := univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
    ((∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A)
  have h4 : cr a b D (A.biUnion VV.pts) ≤
      (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card + F.card := by
    rw [cr_def]
    refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
    obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hg
    by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
      have hq1 : q ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hq)
      exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
        vt hq1, ⟨q, hq, mem_vt _⟩, fun h' => hqA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)
  have h5 : (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
    rw [← deg_un H hd, ← H.deg_eq ((1 : G) : G ⧸ D)]; congr!
  rw [h5] at h4
  have h6 : un * (401 * n) = un * (400 * n) + n * un := by ring
  omega

end

/-! ### Left multiplication by elements of `D` -/

section
variable (H : Pts a b c D)
include H

omit [Fintype G] in
lemma one_smul_mk {x : G} (hx : x ∈ D) : x • ((1 : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by
  rw [smul_mk, mul_one]; exact mk_one H hx

omit [Fintype G] in
lemma one_mem_tri_mul {x : G} (hx : x ∈ D) (g : G) :
    ((1 : G) : G ⧸ D) ∈ tri a b D (x * g) ↔ ((1 : G) : G ⧸ D) ∈ tri a b D g := by
  conv_lhs => rw [← one_smul_mk H hx]
  exact Pts.mem_tri_smul x g _

omit [Fintype G] in
lemma ex_mul {x : G} (hx : x ∈ D) (g : G) : ex a b c D (x * g) = ex a b c D g := by
  unfold ex; simp only [one_mem_tri_mul H hx, D.mul_mem_cancel_left hx]

omit [Fintype G] in
include H in
lemma D_reach (I : Invs a b c) {x : G} (hx : x ∈ D) {g g' : G} (h : Re a b c D g g') :
    Re a b c D (x * g) (x * g') := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons u v w h _ ih =>
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [← mul_assoc]
    exact (I.adj (ex_valid H) hs _ (by rw [ex_mul H hx]; exact h1)).reachable

omit [Fintype G] in
lemma rep_mul {x : G} (hx : x ∈ D) (g : G) : rep a D (x * g) = x • rep a D g := by
  unfold rep
  by_cases h : g ∈ D
  · rw [if_pos (D.mul_mem hx h), if_pos h, smul_mk, mul_assoc]
  · rw [if_neg fun h' => h ((D.mul_mem_cancel_left hx).1 h'), if_neg h, smul_mk]

omit [Fintype G] in
lemma Pr_smul {x : G} (hx : x ∈ D) {p q : G ⧸ D} (h : Pr a b D p q) : Pr a b D (x • p) (x • q) := by
  obtain ⟨y, hy, rfl, rfl⟩ := h
  exact ⟨x * y, D.mul_mem hx hy, by rw [smul_mk, mul_assoc], by rw [smul_mk]; simp only [mul_assoc]⟩

omit [Fintype G] in
lemma Pr_smul_iff {x : G} (hx : x ∈ D) {p q : G ⧸ D} : Pr a b D (x • p) (x • q) ↔ Pr a b D p q := by
  refine ⟨fun h => ?_, Pr_smul H hx⟩
  have := Pr_smul H (D.inv_mem hx) h
  rwa [inv_smul_smul, inv_smul_smul] at this

lemma vv_mul (hK : BNorm a b D) {x : G} (hx : x ∈ D) (g g' : G) :
    vv H (x * g) = vv H (x * g') ↔ vv H g = vv H g' := by
  rw [vv_eq H hK, vv_eq H hK, rep_mul H hx, rep_mul H hx, smul_left_cancel_iff, Pr_smul_iff H hx]

end

end EvenAll
