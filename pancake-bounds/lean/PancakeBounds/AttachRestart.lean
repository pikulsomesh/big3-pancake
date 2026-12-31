import PancakeBounds.AttachJoin
import PancakeBounds.LayoutRestart

/-!
# The attachment game and a constant below 4/3

`LocalGain` is an **open statement**; it is not proved here. It says that for every two stacks there is a start plan and a policy for the target side
such that pairs and contacts together are more than `2/3` of the pancakes, by a fixed share. `attach_restart`: `LocalGain` gives a constant below
`4/3` for all stacks. No other assumption is used.
-/

namespace Pancake.FT.Att
open Pancake.Rows Pancake.FT.Game Pancake.FT.Restart Finset

variable {α : Type}

/-- Pairs `E`, a start plan and a policy that together save at least `v` flips, with losses at most `b`. The agents have at most `B` cuts and belong to `H` phases. -/
def Side [Fintype α] [DecidableEq α] (P Q : Stack α) (B D H : ℕ) (v b : ℚ) : Prop :=
  ∃ (GP GQ E A : Links α) (L : ℕ) (UV : Finset (End α × End α)) (ops : Links α → List (List (Row α))) (N : ℕ) (h : Fin N → Fin H)
    (R : Equiv.Perm (Fin N) → Fin N → List (Row α)),
    GP ⊆ links P ∧ GQ ⊆ links Q ∧ (links P \ GP).ncard ≤ L ∧ (links Q \ GQ).ncard ≤ L ∧ Disjoint E A ∧
    Start GP E A B D UV ops ∧ Policy GQ E A B h R ∧ (L : ℚ) ≤ b ∧ defect h R UV ≤ b ∧ v ≤ E.ncard + mean R

/-- **Local gain** (open; a definition, not a theorem). There is `η > 0` such that for every `θ > 0` there are bounds `B`, `D`, `H`, `D'` with: for all stacks `P` and `Q` with `n` pancakes
and `c` common links there are a start plan and a policy that save `(2/3 + η) n - D' (c + 1)` flips, with losses at most `θ n + D' (c + 1)`.
The signs of the pancakes of `Q` are free (`Q₀`). A few links of `P` and `Q` may be changed first (`P₁`, `Q₁`), and `P₁` and `Q₁` may change roles. -/
def LocalGain : Prop := ∃ η : ℚ, 0 < η ∧ ∀ θ : ℚ, 0 < θ → ∃ (B D H : ℕ) (D' : ℚ), ∀ (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α),
  Full P → Full Q → ∃ P₁ Q₀ Q₁ : Stack α, Full P₁ ∧ Full Q₁ ∧ Turned ∅ Q Q₀ ∧
    ((links P₁ \ links P).ncard : ℚ) ≤ θ * Fintype.card α + D' * ((common P Q).ncard + 1) ∧
    ((links Q₀ \ links Q₁).ncard : ℚ) ≤ θ * Fintype.card α + D' * ((common P Q).ncard + 1) ∧
    (Side P₁ Q₁ B D H ((2 / 3 + η) * Fintype.card α - D' * ((common P Q).ncard + 1)) (θ * Fintype.card α + D' * ((common P Q).ncard + 1)) ∨
     Side Q₁ P₁ B D H ((2 / 3 + η) * Fintype.card α - D' * ((common P Q).ncard + 1)) (θ * Fintype.card α + D' * ((common P Q).ncard + 1)))

/-- the flips for one side -/
theorem side_bound : ∃ c : ℚ, 0 ≤ c ∧ ∀ (B D H : ℕ) (ε : ℚ), 0 < ε → ∃ C : ℚ, 0 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (P Q : Stack α) (v b : ℚ),
    Full P → Full Q → Side P Q B D H v b → ∃ k : ℕ, SReach k P Q ∧ (k : ℚ) ≤ 2 * Fintype.card α - v + 2 * c * b + ε * Fintype.card α + C := by
  obtain ⟨c, hc, hj⟩ := attach_joining
  refine ⟨c, hc, fun B D H ε hε => ?_⟩
  obtain ⟨C, hC, hj⟩ := hj B D H ε hε
  refine ⟨C + c, by linarith, ?_⟩
  rintro α _ _ P Q v b hP hQ ⟨GP, GQ, E, A, L, UV, ops, N, h, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  obtain ⟨k, a1, a2⟩ := hj α P Q GP GQ E A L UV ops N h R hP hQ h1 h2 h3 h4 h5 h6 h7
  refine ⟨k, a1, a2.trans ?_⟩
  have t1 := mul_le_mul_of_nonneg_left h8 hc
  have t2 := mul_le_mul_of_nonneg_left h9 hc
  linarith

/-- **A constant below `4/3`, if `LocalGain` holds.** -/
theorem attach_restart (hE : LocalGain) : ∃ δ : ℚ, 0 < δ ∧ ∃ C : ℚ, ∀ n : ℕ, (Pancake.P n : ℚ) ≤ (4 / 3 - δ) * n + C := by
  classical
  obtain ⟨η, hη, hE⟩ := hE
  obtain ⟨c, hc, near⟩ := side_bound
  set θ := η / (4 * (2 * c + 6)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : (2 * c + 6) * θ = η / 4 := by rw [hθ]; field_simp
  obtain ⟨B, D₀, H, D, hE⟩ := hE θ hθ0
  set D' := max D 0 with hD'
  have hD0 : 0 ≤ D' := le_max_right _ _
  have hD1 : D ≤ D' := le_max_left _ _
  set κ := η / (4 * (D' + 1) * (2 * c + 7)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : (2 * c + 7) * (D' * κ) ≤ η / 4 := by
    have : (2 * c + 7) * ((D' + 1) * κ) = η / 4 := by rw [hκ]; field_simp
    nlinarith
  obtain ⟨C₁, hC₁, near⟩ := near B D₀ H (η / 4) (by linarith)
  obtain ⟨C₃, mix⟩ := Lay.mixed_two (κ / 3) (by linarith)
  have glue := glue_common (a := 4 / 3 + κ / 3) (w := 2 / 3) (C := C₃) (fun α _ _ S P Q hP hQ => by
    obtain ⟨k, Q', a1, a2, a3⟩ := mix α S P Q hP hQ
    refine ⟨k, Q', a1, a2, a3.trans (le_of_eq ?_)⟩
    rw [card_split]; ring) (by norm_num)
  refine ⟨min (κ / 3) (η / 4), lt_min (by linarith) (by linarith), max C₃ 0 + C₁ + (2 * c + 7) * D' + 6, fun n => P_of_reach fun P Q hP hQ => ?_⟩
  have hC₃ : C₃ ≤ max C₃ 0 := le_max_left _ _
  have hC₃' : 0 ≤ max C₃ 0 := le_max_right _ _
  have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  have hcD : 0 ≤ (2 * c + 7) * D' := by positivity
  set E₀ := common P Q with hE₀
  by_cases hc' : κ * n ≤ E₀.ncard
  · -- many common links: they are glued at once
    obtain ⟨Q₁, q1, q2⟩ := read_signs (S := ∅) (E := E₀) hP hQ (fun l h => h.1) fun l h => h.2
    obtain ⟨k, Q', a1, a2, a3⟩ := glue _ (Fin n) ∅ P Q₁ E₀ rfl hP (q1.full hQ) (fun l h => h.1) q2
    refine ⟨k, Q', q1.trans a1, a2, a3.trans ?_⟩
    rw [Set.empty_union, Fintype.card_fin]
    have t1 : ((Restart.touched E₀).ncard : ℚ) ≤ 2 * E₀.ncard := by exact_mod_cast Restart.touched_card E₀
    have t2 : min (κ / 3) (η / 4) * n ≤ κ / 3 * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn
    have t3 : 0 ≤ κ / 3 * E₀.ncard := by positivity
    linarith
  · push Not at hc'
    obtain ⟨P₁, Q₀, Q₁, h1, h2, h3, h4, h5, h6⟩ := hE (Fin n) P Q hP hQ
    rw [Fintype.card_fin] at h4 h5 h6
    set v : ℚ := (2 / 3 + η) * n - D * ((E₀.ncard : ℚ) + 1) with hv
    set b : ℚ := θ * n + D * ((E₀.ncard : ℚ) + 1) with hb
    obtain ⟨k, a1, a2⟩ : ∃ k : ℕ, SReach k P₁ Q₁ ∧ (k : ℚ) ≤ 2 * n - v + 2 * c * b + η / 4 * n + C₁ := by
      rcases h6 with h6 | h6
      · obtain ⟨k, a1, a2⟩ := near (Fin n) P₁ Q₁ v b h1 h2 h6
        rw [Fintype.card_fin] at a2; exact ⟨k, a1, a2⟩
      · obtain ⟨k, a1, a2⟩ := near (Fin n) Q₁ P₁ v b h2 h1 h6
        rw [Fintype.card_fin] at a2; exact ⟨k, a1.symm', a2⟩
    obtain ⟨m₁, b1, b2⟩ := near_sort hP h1
    obtain ⟨m₂, b3, b4⟩ := near_sort h2 (h3.full hQ)
    refine ⟨m₁ + k + m₂, Q₀, h3, (b1.trans' a1).trans' b3, ?_⟩
    have b2' : (m₁ : ℚ) ≤ 3 * b + 3 := by
      have : (m₁ : ℚ) ≤ 3 * ((links P₁ \ links P).ncard : ℚ) + 3 := by exact_mod_cast b2
      linarith
    have b4' : (m₂ : ℚ) ≤ 3 * b + 3 := by
      have : (m₂ : ℚ) ≤ 3 * ((links Q₀ \ links Q₁).ncard : ℚ) + 3 := by exact_mod_cast b4
      linarith
    have t1 : D * ((E₀.ncard : ℚ) + 1) ≤ D' * κ * n + D' := by
      have x1 : D * ((E₀.ncard : ℚ) + 1) ≤ D' * (E₀.ncard + 1) := mul_le_mul_of_nonneg_right hD1 (by positivity)
      have x2 : D' * (E₀.ncard : ℚ) ≤ D' * (κ * n) := mul_le_mul_of_nonneg_left hc'.le hD0
      linarith
    have t2 := mul_le_mul_of_nonneg_left t1 (show 0 ≤ 2 * c + 7 by linarith)
    have t3 := mul_le_mul_of_nonneg_right hκ1 hn
    have t4 : (2 * c + 6) * θ * n = η / 4 * n := by rw [hθ1]
    have t5 : min (κ / 3) (η / 4) * n ≤ η / 4 * n := mul_le_mul_of_nonneg_right (min_le_right _ _) hn
    push_cast
    rw [hv] at a2
    have t6 : (2 * c + 6) * b = (2 * c + 6) * θ * n + (2 * c + 6) * (D * ((E₀.ncard : ℚ) + 1)) := by rw [hb]; ring
    linarith

end Pancake.FT.Att
