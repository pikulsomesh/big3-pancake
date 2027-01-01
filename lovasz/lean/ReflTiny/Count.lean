import ReflTiny.Pay

/-! A tree of usable lines. -/

namespace ReflTiny

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open ReflFine hiding Sy hh ff al Sh
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L W : ℕ}

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L W) (N : Normal (ta tr bag))
include H

/-- At most one part has more than `m / 2` pairs. -/
lemma big_sum : ∑ Y : N.P, (if m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) then
    cB m L else 0) ≤ cB m L := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (univ.filter fun Y : N.P => m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3)).card ≤ 1 := by
    rw [card_le_one]
    intro Y hY Z hZ
    by_contra hne
    have h1 := (mem_filter.1 hY).2
    have h2 := (mem_filter.1 hZ).2
    have h3 := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 2)
      (subset_univ {Y, Z})).trans (sum_cn N 2).le
    have h4 := (sum_le_sum_of_subset (f := fun Y => cn N L M₀ M₁ P₀ Y 3)
      (subset_univ {Y, Z})).trans (sum_cn N 3).le
    rw [sum_pair hne] at h3 h4
    have := gc_pairs H
    have := H.cM
    omega
  have h' : ((univ.filter fun Y : N.P => m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3)).card : ℚ) ≤ 1 := by
    exact_mod_cast h
  have := mul_le_mul_of_nonneg_right h' (prices H).2.2.2.2.2
  linarith

/-- The loss of all parts. -/
lemma los_sum : ∑ Y, (oY C N Y + al L m M₀ M₁ P₀ N Y) < 3 * m := by
  have h1 : ∑ Y, oY C N Y = ∑ p ∈ Cᶜ, (ovr tr bag p : ℚ) := by
    simp only [oY]
    have e : ∀ Y : N.P, ∑ p ∈ pts N Y, (if p ∈ C then 0 else (ovr tr bag p : ℚ)) =
        ∑ p ∈ univ.filter (fun p => pa N p = Y), if p ∈ C then 0 else (ovr tr bag p : ℚ) := fun Y => rfl
    rw [sum_congr rfl fun Y _ => e Y, sum_fiberwise univ (pa N)]
    have : ∀ p, (if p ∈ C then 0 else (ovr tr bag p : ℚ)) = if p ∈ Cᶜ then (ovr tr bag p : ℚ) else 0 := by
      intro p; by_cases h : p ∈ C <;> simp [h]
    rw [sum_congr rfl fun p _ => this p, ← sum_filter]
    congr 1; ext; simp
  have h2 : (2 * ∑ p ∈ Cᶜ, (ovr tr bag p : ℚ)) ≤ M₀.card + M₁.card + 4 * L + 16 := by exact_mod_cast H.tot
  have h3 : (M₀.card + M₁.card + 6 : ℚ) ≤ 2 * m := by exact_mod_cast H.cM
  have h5 : (∑ Y, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) ≤ 1 := by exact_mod_cast (sum_cn N 0).le.trans gc0
  have h6 : (∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) ≤ L - 2 := by
    have := gc1 H
    have h : ∑ Y, cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L := by rw [sum_cn]; exact this
    have : (∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) + 2 ≤ L := by exact_mod_cast h
    linarith
  have h7 : 2 * (∑ Y, (cn N L M₀ M₁ P₀ Y 2 : ℚ)) + 2 * (∑ Y, (cn N L M₀ M₁ P₀ Y 3 : ℚ)) +
      4 * ∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ) ≤ M₀.card + M₁.card := by
    have := gc_pairs H
    rw [← sum_cn N 1, ← sum_cn N 2, ← sum_cn N 3] at this
    exact_mod_cast this
  have n0 : 0 ≤ (∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) := by positivity
  have n2 : 0 ≤ (∑ Y, (cn N L M₀ M₁ P₀ Y 2 : ℚ)) := by positivity
  have n3 : 0 ≤ (∑ Y, (cn N L M₀ M₁ P₀ Y 3 : ℚ)) := by positivity
  have c0 : 0 ≤ (∑ Y, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) := by positivity
  simp only [al]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    sum_add_distrib, h1]
  refine lt_of_le_of_lt (b := (∑ p ∈ Cᶜ, (ovr tr bag p : ℚ)) + ((∑ Y, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) * cC m L +
      (∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) * cT' m L + ((∑ Y, (cn N L M₀ M₁ P₀ Y 2 : ℚ)) +
      (∑ Y, (cn N L M₀ M₁ P₀ Y 3 : ℚ))) * cP m L + cB m L)) ?_ ?_
  · gcongr
    convert big_sum H N
  generalize (∑ Y, (cn N L M₀ M₁ P₀ Y 0 : ℚ)) = x0 at *
  generalize (∑ Y, (cn N L M₀ M₁ P₀ Y 1 : ℚ)) = x1 at *
  generalize (∑ Y, (cn N L M₀ M₁ P₀ Y 2 : ℚ)) = x2 at *
  generalize (∑ Y, (cn N L M₀ M₁ P₀ Y 3 : ℚ)) = x3 at *
  generalize (∑ p ∈ Cᶜ, (ovr tr bag p : ℚ)) = o at *
  clear h1
  rcases H.ok with ⟨rfl, rfl, m1, -⟩ | ⟨rfl, rfl, m1, -⟩ | ⟨rfl, rfl, m1, -⟩ | ⟨rfl, rfl, m1, m2⟩
  · have m1' : (41 : ℚ) ≤ m := by exact_mod_cast m1
    clear H m1
    norm_num [cC, cT', cP, cB] at h2 h6 ⊢
    linarith
  · have m1' : (59 : ℚ) ≤ m := by exact_mod_cast m1
    have h58 : ¬ m ≤ 58 := by omega
    clear H m1
    norm_num [h58, cC, cT', cP, cB] at h2 h6 ⊢
    have := mul_le_mul_of_nonneg_right h5 (show (0 : ℚ) ≤ m / 4 + 20 by linarith)
    linarith
  · have m1' : (105 : ℚ) ≤ m := by exact_mod_cast m1
    clear H m1
    norm_num [cC, cT', cP, cB] at h2 h6 ⊢
    have := mul_le_mul_of_nonneg_right h6 (show (0 : ℚ) ≤ m / 12 + 10 by linarith)
    linarith
  · have m1' : (51 : ℚ) ≤ m := by exact_mod_cast m1
    clear H m1
    norm_num [m2, cC, cT', cP, cB] at h2 h6 ⊢
    linarith

include N in
/-- **No normal form.** -/
lemma no_normal : False := by
  choose x hx using fun Y => exists_share H N (cn1 H N) Y
  have hm : (41 : ℚ) ≤ m := (nine H).1
  have h1 : ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) ≤
      m * Fintype.card V - 2 * m * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) =
        m * ∑ Y : N.P, (sz N Y : ℚ) - 2 * m * Fintype.card N.P +
        (∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ)) := by
      simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le (ta_card H.card3) N
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤ ∑ Y : N.P, (m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y) +
      m * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, (oY C N Y + al L m M₀ M₁ P₀ N Y) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have h4 : m * ∑ B ∈ big N, (B.card : ℚ) - m * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib, mul_sub]
  have h5 := los_sum H N
  have h7 := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ m by linarith)
  linarith

/-- **The tree**, for an odd number of bags. -/
theorem exists_forest (hV : Odd (Fintype.card V)) :
    ∃ S : Finset (TU tr bag), IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity (ta tr bag) (ta_card H.card3) hV).resolve_right fun ⟨N⟩ =>
    no_normal H N

end

end ReflTiny
