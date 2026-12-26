import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# From long disjoint cycles to one long cycle in vertex-transitive graphs

Two published statements are explicit hypotheses (`Published…`). Everything else is proved.
-/

namespace NearSpanning
open Finset

section Defs
variable {V : Type} [Fintype V] [DecidableEq V]

/-- `C` is the vertex set of a cycle of `X`. Its size is the length of that cycle. -/
def IsCyc (X : SimpleGraph V) (C : Finset V) : Prop :=
  ∃ a, ∃ w : X.Walk a a, w.IsCycle ∧ w.support.toFinset = C

/-- A family of pairwise disjoint cycles. -/
def Fam (X : SimpleGraph V) (F : Finset (Finset V)) : Prop :=
  (∀ C ∈ F, IsCyc X C) ∧ ∀ C ∈ F, ∀ D ∈ F, C ≠ D → Disjoint C D

/-- Total length of a family. -/
def total (F : Finset (Finset V)) : ℕ := ∑ C ∈ F, C.card

/-- Any vertex can be moved to any other by an automorphism. -/
def VTrans (X : SimpleGraph V) : Prop := ∀ u v : V, ∃ g : X ≃g X, g u = v

open Classical in
/-- Condition (1) of the paper: for every vertex set `S`, the components of `X - S`, with one
(a largest one) left out, satisfy `∑ |component|^(1/8) ≤ K |S|`. -/
def Cond (K : ℝ) (X : SimpleGraph V) : Prop :=
  ∀ S : Finset V, ∃ o : Option (X.induce {v | v ∉ S}).ConnectedComponent,
    ∑ c : (X.induce {v | v ∉ S}).ConnectedComponent,
      (if some c = o then 0 else (c.supp.ncard : ℝ) ^ ((1 : ℝ) / 8)) ≤ K * S.card
end Defs

/-- **Published** (Linear circumference in vertex-transitive graphs, arXiv 2610.02053, Lemma 2.3):
disjoint cycles of length at least `x` can be merged into cycles of length at least `3x/2`,
with a small loss. -/
def PublishedMerging : Prop :=
  ∀ K : ℝ, 0 ≤ K → ∃ x₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V),
    Cond K X → ∀ x : ℕ, x₀ ≤ x → ∀ F : Finset (Finset V), Fam X F → 2 ≤ F.card →
      (∀ C ∈ F, x ≤ C.card) → ∃ F' : Finset (Finset V), Fam X F' ∧ (∀ C ∈ F', 3 * x ≤ 2 * C.card) ∧
        (1 - 13 * (x : ℝ) ^ (-((1 : ℝ) / 80))) * total F ≤ total F'

/-- **Published** (same paper, Theorem 3.2 and Lemma 3.1, combined as in the proof of Theorem 1.1): a large connected vertex-transitive graph
satisfies condition (1) with an absolute constant, or has a cycle missing at most `n^(19/20)`
vertices. -/
def PublishedDichotomy : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V),
    X.Connected → VTrans X → n₀ ≤ Fintype.card V →
      Cond K X ∨ ∃ C, IsCyc X C ∧
        (Fintype.card V : ℝ) - (Fintype.card V : ℝ) ^ ((19 : ℝ) / 20) ≤ C.card

variable {V : Type} [Fintype V] [DecidableEq V] {X : SimpleGraph V}

lemma total_le {F : Finset (Finset V)} (hF : Fam X F) : total F ≤ Fintype.card V := by
  unfold total
  rw [← card_biUnion (fun C hC D hD h => hF.2 C hC D hD h)]
  exact card_le_univ _

/-- Repeated merging. -/
lemma merge_all {x₀ : ℕ}
    (hm : ∀ x : ℕ, x₀ ≤ x → ∀ F : Finset (Finset V), Fam X F → 2 ≤ F.card →
      (∀ C ∈ F, x ≤ C.card) → ∃ F' : Finset (Finset V), Fam X F' ∧ (∀ C ∈ F', 3 * x ≤ 2 * C.card) ∧
        (1 - 13 * (x : ℝ) ^ (-((1 : ℝ) / 80))) * total F ≤ total F')
    {ρ A : ℝ} (hρ : ρ = ((3 : ℝ) / 2) ^ (-((1 : ℝ) / 80))) (hA : A * (1 - ρ) = 13) (hA0 : 13 ≤ A) :
    ∀ m x : ℕ, Fintype.card V + 1 - x ≤ m → x₀ ≤ x → 1 ≤ x → ∀ F : Finset (Finset V), Fam X F →
      F.Nonempty → (∀ C ∈ F, x ≤ C.card) →
      ∃ D, IsCyc X D ∧ (1 - A * (x : ℝ) ^ (-((1 : ℝ) / 80))) * total F ≤ D.card := by
  intro m
  induction m with
  | zero =>
    intro x hx _ _ F _ hne hmin
    obtain ⟨C, hC⟩ := hne
    have := hmin C hC; have := card_le_univ C
    omega
  | succ m ih =>
    intro x hx hx0 hx1 F hF hne hmin
    set u := (x : ℝ) ^ (-((1 : ℝ) / 80)) with hu
    have hxr : (0 : ℝ) < x := by exact_mod_cast hx1
    have hu0 : 0 < u := Real.rpow_pos_of_pos hxr _
    have hT : (0 : ℝ) ≤ total F := Nat.cast_nonneg _
    by_cases htriv : 1 ≤ A * u
    · obtain ⟨C, hC⟩ := hne
      refine ⟨C, hF.1 C hC, le_trans ?_ (Nat.cast_nonneg _)⟩
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hT
    push Not at htriv
    by_cases h1 : 2 ≤ F.card
    · obtain ⟨F', hF', hmin', htot⟩ := hm x hx0 F hF h1 hmin
      have h13 : 13 * u < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hA0 hu0.le) htriv
      have hTpos : (0 : ℝ) < total F := by
        obtain ⟨C, hC⟩ := hne
        have h2 : C.card ≤ total F := single_le_sum (f := fun C : Finset V => C.card)
          (fun _ _ => Nat.zero_le _) hC
        have := hmin C hC
        exact_mod_cast (show 0 < total F by omega)
      have hne' : F'.Nonempty := by
        rw [nonempty_iff_ne_empty]
        rintro rfl
        have : (0 : ℝ) < (1 - 13 * u) * total F := mul_pos (by linarith) hTpos
        simp [total] at htot
        simp [total] at this
        linarith
      -- the new minimum length
      obtain ⟨C, hC⟩ := hne
      have hxn : x ≤ Fintype.card V := (hmin C hC).trans (card_le_univ C)
      set y := (3 * x + 1) / 2 with hy
      have hyx : x < y := by omega
      obtain ⟨D, hD, hDc⟩ := ih y (by omega) (by omega) (by omega) F' hF' hne' (fun C hC => by
        have := hmin' C hC; omega)
      refine ⟨D, hD, le_trans ?_ hDc⟩
      have hyr : (3 : ℝ) / 2 * x ≤ y := by
        have : 3 * x ≤ 2 * y := by omega
        have : (3 * x : ℝ) ≤ 2 * y := by exact_mod_cast this
        linarith
      have hyu : (y : ℝ) ^ (-((1 : ℝ) / 80)) ≤ ρ * u := by
        rw [hρ, hu, ← Real.mul_rpow (by norm_num) hxr.le]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hyr (by norm_num)
      have hρ1 : ρ < 1 := by
        rw [hρ]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      have hρ0 : 0 < ρ := by rw [hρ]; positivity
      have h2 : 0 ≤ 1 - A * (ρ * u) := by
        have : A * (ρ * u) ≤ A * u := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          nlinarith
        linarith
      calc (1 - A * u) * (total F : ℝ) ≤ (1 - A * (ρ * u)) * ((1 - 13 * u) * total F) := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hT
            have e : A * ρ = A - 13 := by linarith
            have : A * (ρ * u) = (A - 13) * u := by rw [← mul_assoc, e]
            rw [this]
            nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ A - 13 by linarith) hu0.le) hu0.le]
        _ ≤ (1 - A * (ρ * u)) * total F' := mul_le_mul_of_nonneg_left htot h2
        _ ≤ (1 - A * (y : ℝ) ^ (-((1 : ℝ) / 80))) * total F' := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have := mul_le_mul_of_nonneg_left hyu (show 0 ≤ A by linarith)
            linarith
    · have h3 : F.card = 1 := by have := card_pos.2 hne; omega
      obtain ⟨C, rfl⟩ := card_eq_one.1 h3
      refine ⟨C, hF.1 C (by simp), ?_⟩
      have : total ({C} : Finset (Finset V)) = C.card := by simp [total]
      rw [this]
      have h4 : (0 : ℝ) ≤ C.card := Nat.cast_nonneg _
      have : 0 ≤ A * u := by positivity
      nlinarith

/-- **Theorem N.** There is an absolute constant `C` such that in every connected vertex-transitive
graph with `n` vertices, disjoint cycles of length at least `ℓ` and total length `M` give one cycle
of length at least `M - C ℓ^(-1/80) n`. -/
theorem long_cycle (hM : PublishedMerging) (hD : PublishedDichotomy) :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V),
      X.Connected → VTrans X → ∀ (ℓ : ℕ) (F : Finset (Finset V)), 1 ≤ ℓ → Fam X F → F.Nonempty →
        (∀ D ∈ F, ℓ ≤ D.card) → ∃ D, IsCyc X D ∧
          (total F : ℝ) - C * (ℓ : ℝ) ^ (-((1 : ℝ) / 80)) * Fintype.card V ≤ D.card := by
  obtain ⟨K, hK, n₀, hdich⟩ := hD
  obtain ⟨x₀, hx₀⟩ := hM K hK
  set ρ := ((3 : ℝ) / 2) ^ (-((1 : ℝ) / 80)) with hρ
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ0 : 0 < ρ := by positivity
  set A := 13 / (1 - ρ) with hA
  have hA1 : A * (1 - ρ) = 13 := div_mul_cancel₀ _ (by linarith)
  have hA2 : 13 ≤ A := by rw [hA, le_div_iff₀ (by linarith)]; linarith
  set N : ℝ := (max x₀ n₀ : ℕ) + 1 with hN
  have hN1 : 1 ≤ N := by have : (0:ℝ) ≤ (max x₀ n₀ : ℕ) := Nat.cast_nonneg _
                         linarith
  refine ⟨A + N, by linarith, ?_⟩
  intro V _ _ X hc ht ℓ F hℓ hF hne hmin
  have hℓr : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  set u := (ℓ : ℝ) ^ (-((1 : ℝ) / 80)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by linarith) _
  have hTn : (total F : ℝ) ≤ Fintype.card V := by exact_mod_cast total_le hF
  have hn0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  obtain ⟨C, hC⟩ := hne
  have hℓn : ℓ ≤ Fintype.card V := (hmin C hC).trans (card_le_univ C)
  by_cases hsmall : ℓ < max x₀ n₀
  · refine ⟨C, hF.1 C hC, le_trans ?_ (Nat.cast_nonneg _)⟩
    have h1 : (ℓ : ℝ) ≤ N := by
      have : (ℓ : ℝ) ≤ (max x₀ n₀ : ℕ) := by exact_mod_cast hsmall.le
      linarith
    have h2 : 1 ≤ N * u := by
      have h3 : (ℓ : ℝ) ^ (-(1 : ℝ)) ≤ u :=
        Real.rpow_le_rpow_of_exponent_le hℓr (by norm_num)
      rw [Real.rpow_neg_one] at h3
      calc (1 : ℝ) = ℓ * (ℓ : ℝ)⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
        _ ≤ N * u := mul_le_mul h1 h3 (by positivity) (by linarith)
    have h4 : 1 ≤ (A + N) * u := by nlinarith
    nlinarith
  push Not at hsmall
  rcases hdich V X hc ht (((le_max_right _ _).trans hsmall).trans hℓn) with hcond | ⟨D, hD, hDc⟩
  · obtain ⟨D, hD, hDc⟩ := merge_all (hx₀ V X hcond) hρ hA1 hA2 _ ℓ le_rfl
      ((le_max_left _ _).trans hsmall) hℓ F hF ⟨C, hC⟩ hmin
    refine ⟨D, hD, le_trans ?_ hDc⟩
    have h1 : A * u * total F ≤ A * u * Fintype.card V :=
      mul_le_mul_of_nonneg_left hTn (by positivity)
    have h2 : 0 ≤ N * u * Fintype.card V := by positivity
    nlinarith
  · refine ⟨D, hD, le_trans ?_ hDc⟩
    have hnpos : (0 : ℝ) < Fintype.card V := by
      have : (ℓ : ℝ) ≤ Fintype.card V := by exact_mod_cast hℓn
      linarith
    have h1 : (Fintype.card V : ℝ) ^ ((19 : ℝ) / 20) =
        (Fintype.card V : ℝ) ^ (-((1 : ℝ) / 20)) * Fintype.card V := by
      nth_rewrite 3 [← Real.rpow_one (Fintype.card V : ℝ)]
      rw [← Real.rpow_add hnpos]; norm_num
    have h2 : (Fintype.card V : ℝ) ^ (-((1 : ℝ) / 20)) ≤ u := by
      calc _ ≤ (ℓ : ℝ) ^ (-((1 : ℝ) / 20)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by exact_mod_cast hℓn) (by norm_num)
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hℓr (by norm_num)
    have h3 := mul_le_mul_of_nonneg_right h2 hn0
    have h4 : 0 ≤ (A + N - 1) * u * Fintype.card V := by
      have : 0 ≤ A + N - 1 := by linarith
      positivity
    rw [h1]; nlinarith

end NearSpanning
