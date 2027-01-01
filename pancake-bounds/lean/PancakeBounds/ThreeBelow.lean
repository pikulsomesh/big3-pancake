import PancakeBounds.ThreeGlob
import PancakeBounds.ThreeStack
import PancakeBounds.ThreePick
import PancakeBounds.ThreeMany
import PancakeBounds.ShapeLists

/-!
# A bound below `4n/3`

`below`: if the group rules hold (`RulesHold`, proved in `ThreeHold.lean`), then there are `δ > 0` and `C` with `P n ≤ (4/3 - δ) n + C` for all `n`.
-/

namespace Pancake.Three
open Pancake.FT Pancake.FT.Long

/-- finitely many positive numbers have a positive lower bound -/
theorem exists_low (f : ℤ → ℚ) (hf : ∀ R, 0 < f R) (R₁ : ℤ) : ∃ ε : ℚ, 0 < ε ∧ ∀ R, 0 < R → R ≤ R₁ → ε ≤ f R := by
  by_cases h : (Finset.Icc 1 R₁).Nonempty
  · obtain ⟨R₀, -, h2⟩ := Finset.exists_min_image _ f h
    exact ⟨f R₀, hf _, fun R h3 h4 => h2 R (Finset.mem_Icc.2 ⟨h3, h4⟩)⟩
  · exact ⟨1, one_pos, fun R h3 h4 => absurd ⟨R, Finset.mem_Icc.2 ⟨h3, h4⟩⟩ h⟩

/-- **Few neighbours.** -/
theorem of_few (h : RulesHold) : ∃ θ : ℚ, 0 < θ ∧ ∃ (ε C : ℚ) (n₀ : ℕ), 0 < ε ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (σ : Fin N ≃ Fin N), n₀ ≤ N → Stk N (N + 1) (lin σ) (abv σ) →
    ({x : ℤ | 0 ≤ x ∧ x < N ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)}.ncard : ℚ) ≤ θ * N →
    ∃ m : ℕ, Reach m (List.ofFn σ) (List.finRange N) ∧ (m : ℚ) ≤ (4 / 3 - ε) * N + C := by
  classical
  obtain ⟨θ, q, hθ, hq, many⟩ := many_places
  obtain ⟨C, hC, plan⟩ := Dat.plan SC.pair_good SC.cpair_good
  have hD : ∀ R : ℤ, ∃ D : ℕ, 0 < D ∧ (0 < R → ∀ (p : Equiv.Perm ℤ) (A : Finset ℤ), ∃ B ⊆ A, A.card ≤ D * B.card ∧
      ∀ a ∈ B, ∀ a' ∈ B, a ≠ a' → ∀ u u', |u - a| ≤ R + 20 → |u' - a'| ≤ R + 20 → ¬ Ball p 50 u u') := fun R => by
    by_cases hR : 0 < R
    · obtain ⟨D, h1, h2⟩ := pick_far R hR; exact ⟨D, h1, fun _ => h2⟩
    · exact ⟨1, one_pos, fun h => absurd h hR⟩
  choose D hD0 hD using hD
  have hη : ∀ R, 0 < q R / D R := fun R => div_pos (hq R) (Nat.cast_pos.2 (hD0 R))
  obtain ⟨R₁, H₁, n₀, main⟩ := many fun R => ⌈4 * (C + 2) / (q R / D R)⌉ + 1
  obtain ⟨ε, hε, hε'⟩ := exists_low (fun R => q R / D R / 4) (fun R => div_pos (hη R) (by norm_num)) R₁
  obtain ⟨n₁, plan⟩ := plan ε hε
  refine ⟨θ, hθ, ε, 10 / 3 + 2 * C, max n₀.toNat (max n₁ 101), hε, by linarith, fun N _ σ hN hst hfew => ?_⟩
  have hN0 : n₀ ≤ N := by have := le_trans (le_max_left _ _) hN; omega
  have hN1 : n₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 101 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨R, H, hR, hR', hF, -, pl⟩ := main N hN0 (abv σ) ((σ 0 : Fin N) : ℕ) (abv_mem σ) (by omega) (by exact_mod_cast (σ 0).2)
    (fun x h0 h1 k hk hk' => abv_cyc σ h0 h1 hk (by omega)) (by exact_mod_cast hfew)
  have hH1 : 4 * (C + 2) / (q R / D R) < H := by
    have h1 := Int.le_ceil (4 * (C + 2) / (q R / D R))
    have h2 : ((⌈4 * (C + 2) / (q R / D R)⌉ : ℤ) : ℚ) + 1 ≤ H := by exact_mod_cast hF
    linarith
  have hHq : (0 : ℚ) < H := lt_of_le_of_lt (div_nonneg (by linarith) (hη R).le) hH1
  have hH : 0 < H := by exact_mod_cast hHq
  obtain ⟨φ, hφ⟩ := pl _ _ _ (h N H (abv σ) ((σ 0 : Fin N) : ℕ) hH fun x h0 h1 => by
    have := abv_cyc σ h0 h1 one_pos (by omega); rwa [pow_one] at this)
  have hfin : {a : ℤ | 0 ≤ a ∧ a < N ∧ Place H (abv σ) (Gd N H (abv σ) ((σ 0 : Fin N) : ℕ)) (Gd₂ N H (abv σ) ((σ 0 : Fin N) : ℕ)) (Dp N H (abv σ) ((σ 0 : Fin N) : ℕ)) φ R a}.Finite :=
    (Set.finite_Ico 0 (N : ℤ)).subset fun x hx => ⟨hx.1, hx.2.1⟩
  obtain ⟨B, hB, hAB, sep⟩ := hD R hR (abv σ) hfin.toFinset
  rw [Set.ncard_eq_toFinset_card _ hfin] at hφ
  have hB' : ∀ a ∈ B, 0 ≤ a ∧ a < N ∧ _ := fun a ha => hfin.mem_toFinset.1 (hB ha)
  let L : ∀ i : {a // a ∈ B}, PP N H (abv σ) ((σ 0 : Fin N) : ℕ) φ R i.1 := fun i => (pp_of hH (hB' i.1 i.2).2.2).some
  have sep' : ∀ i j : {a // a ∈ B}, i ≠ j → ∀ u u', |u - i.1| ≤ R + 20 → |u' - j.1| ≤ R + 20 → ¬ Ball (abv σ) 50 u u' :=
    fun i j hij => sep i.1 i.2 j.1 j.2 fun e => hij (Subtype.ext e)
  have f1 := dat_fine L hH sep'
  have f2 := dat_rg L hH sep'
  have f3 := dat_count L hH sep' fun i => (hB' i.1 i.2).1
  obtain ⟨C₂, f4, f5⟩ := dat_two L hH sep'
  obtain ⟨m, m1, m2⟩ := plan N (N + 1) (lin σ) (abv σ) (dat L) C₂ hN1 hst f1 f5
  refine ⟨m, m1, m2.trans ?_⟩
  rw [Fintype.card_coe] at f4
  change (_ : ℤ) ≤ _ at f3
  have hNH : (((N : ℤ) / H : ℤ) : ℚ) ≤ N / H := by
    rw [le_div_iff₀ hHq]
    exact_mod_cast Int.ediv_mul_le (N : ℤ) hH.ne'
  have f2' : (({x : ℤ | 0 ≤ x ∧ x < N ∧ ¬ (dat L).Rg x}.ncard : ℕ) : ℚ) ≤ (((N : ℤ) / H : ℤ) : ℚ) + 1 := by exact_mod_cast f2
  have f3' : 3 * (({x : ℤ | 0 ≤ x ∧ x < N ∧ rr (dat L).ψ x = 1}.ncard : ℕ) : ℚ) ≤ N - 3 * ((∑ i, (L i).k : ℤ) : ℚ) + 4 + 6 * ((((N : ℤ) / H : ℤ) : ℚ) + 1) := by exact_mod_cast f3
  have f4' : (C₂.card : ℚ) + ((∑ i, (L i).k : ℤ) : ℚ) = B.card := by exact_mod_cast f4
  have hD1 : (0 : ℚ) < D R := Nat.cast_pos.2 (hD0 R)
  have g1 : q R / D R * N ≤ B.card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD1, mul_comm (B.card : ℚ)]
    exact hφ.trans (by exact_mod_cast hAB)
  have hN' : (0 : ℚ) ≤ N := Nat.cast_nonneg _
  have g2 : (C + 2) * ((N : ℚ) / H) ≤ q R / D R / 4 * N := by
    rw [div_lt_iff₀ (hη R)] at hH1
    rw [mul_div_assoc', div_le_iff₀ hHq]
    have := mul_le_mul_of_nonneg_right hH1.le hN'
    linarith
  have g3 : ε * N ≤ q R / D R / 4 * N := mul_le_mul_of_nonneg_right (hε' R hR hR') hN'
  have g4 := mul_le_mul_of_nonneg_left (f2'.trans (add_le_add_left hNH 1)) hC
  have g5 : (0 : ℚ) ≤ q R / D R * N := mul_nonneg (hη R).le hN'
  linarith

/-- **A bound below `4n/3`, from the group rules.** -/
theorem below (h : RulesHold) : Below := by
  obtain ⟨θ, hθ, ε, C, n₀, hε, hC, few⟩ := of_few h
  obtain ⟨C', hC', com⟩ := of_common (κ := θ / 2) (by linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (2 / θ)
  let δ := min 1 (min (θ / 6) ε)
  have d0 : 0 < δ := lt_min one_pos (lt_min (by linarith) hε)
  have d1 : δ ≤ 1 := min_le_left _ _
  have d2 : δ ≤ θ / 6 := (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, d0, 2 * (n₀ + n₁) + C + C' + 2, fun n => P_of_last fun t ht hl => ?_⟩
  have hn : (0 : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have e : ((n + 1 : ℕ) : ℚ) = n + 1 := by push_cast; ring
  have k1 : δ * ((n + 1 : ℕ) : ℚ) ≤ θ / 6 * ((n + 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_right d2 hn
  have k2 : δ * ((n + 1 : ℕ) : ℚ) ≤ ε * ((n + 1 : ℕ) : ℚ) := mul_le_mul_of_nonneg_right d3 hn
  have k3 : δ * (n : ℚ) ≤ 1 * n := mul_le_mul_of_nonneg_right d1 (Nat.cast_nonneg _)
  have c0 : (0 : ℚ) ≤ n₀ := Nat.cast_nonneg _
  have c1 : (0 : ℚ) ≤ n₁ := Nat.cast_nonneg _
  have c2 : (0 : ℚ) ≤ n := Nat.cast_nonneg _
  by_cases hs : n + 1 ≤ n₀ + n₁
  · refine ⟨2 * (n + 1), sortsIn_two_mul _ _ ht, ?_⟩
    have : ((n + 1 : ℕ) : ℚ) ≤ n₀ + n₁ := by exact_mod_cast hs
    push_cast at this ⊢
    linarith
  obtain ⟨σ, hσ, hst⟩ := to_line ht hl
  by_cases hc : ({x : ℤ | 0 ≤ x ∧ x < (n + 1 : ℕ) ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)}.ncard : ℚ) ≤ θ * (n + 1 : ℕ)
  · obtain ⟨m, ⟨ks, h1, h2⟩, h3⟩ := few (n + 1) σ (by omega) hst hc
    refine ⟨m, ⟨ks, h1, ?_⟩, ?_⟩
    · rw [← hσ, flips_map, h2]; simp
    · rw [sub_mul] at h3 ⊢; rw [e] at *; linarith
  · push Not at hc
    have h1 : ({x : ℤ | 0 ≤ x ∧ x < (n + 1 : ℕ) ∧ (abv σ x = x + 1 ∨ abv σ x = x - 1)}.ncard : ℚ) ≤ (Restart.common (stk σ) (sorted (n + 1))).ncard + 1 := by
      exact_mod_cast common_card σ
    have h2 : 1 ≤ θ / 2 * ((n + 1 : ℕ) : ℚ) := by
      have : (n₁ : ℚ) ≤ (n + 1 : ℕ) := by exact_mod_cast (by omega : n₁ ≤ n + 1)
      have h3 := hn₁.trans this
      rw [div_le_iff₀ hθ] at h3; linarith
    obtain ⟨k, Q', a1, a2, a3⟩ := com (n + 1) (stk σ) (stk_full σ) (by linarith)
    refine ⟨k, sortsIn_of (by rw [stk_fst]; exact hσ) a1 a2, a3.trans ?_⟩
    rw [sub_mul] at a3 ⊢; rw [sub_mul]; rw [e] at *; linarith
end Pancake.Three
