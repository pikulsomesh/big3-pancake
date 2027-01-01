import ReflOddAll.Lift

/-! The levels for all primes, if the many cycles are only needed for the prime 3. -/

namespace ReflJoin

set_option linter.unusedSectionVars false

open ReflOddAll HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T : Finset Q}

section
variable [Finite G] [Fintype Q] (X : Cxt a b c D π χ χq g i neg ζ g₀ t S)
include X

/-- **The lift for all primes.** -/
theorem exists_one_cycle (hu : ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → ¬ (p : ℤ) ∣ t)
    (hv : 2 ∣ Nat.card (Q ⧸ D.map π)) (h3 : 3 ∣ orderOf ζ → 3 ∣ Nat.card (Q ⧸ D.map π))
    (hw : ∀ z, z ≠ cyq π a b c g i neg (g 0) → 1 ≤ wtq π a b c D g i neg z ∧ wtq π a b c D g i neg z ≤ 3)
    {L : ℕ} (hL : Nat.card {z // z ≠ cyq π a b c g i neg (g 0) ∧ wtq π a b c D g i neg z = 3} ≤ L)
    (hbig : 5 * L + 2 < Nat.card (Q ⧸ D.map π))
    (hn : neg 0 → 3 ∣ orderOf ζ → 2 * Nat.card (Q ⧸ D.map π) < 3 * Nat.card (Cyl (π a) (π b) (π c) g i neg) + 5) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  by_cases h30 : 3 ∣ orderOf ζ
  · exact ReflOddAll.exists_one_cycle X hu hv h3 hw hL hbig fun h => hn h h30
  by_cases hneg : neg 0
  swap
  · exact ReflOddAll.exists_one_cycle X hu hv h3 hw hL hbig fun h => absurd h hneg
  have q0 : orderOf ζ ≠ 0 := (orderOf_pos ζ).ne'
  obtain ⟨m, n, hq, h1, h2⟩ := split_primes (fun p => 5 ≤ p) q0
  have m0 : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq ▸ q0))
  have l1 : ∃ col, Lv π a b c g i neg ζ ∅ m col := by
    refine X.next (empty_subset _) one_pos (one_dvd m) (Dvd.intro _ hq.symm) (fun p pp hp x₀ h h4 => ?_)
      (fun p pp hp => Or.inr (Or.inl ⟨hneg, rfl, hu p pp ?_⟩)) X.start
    · rw [Nat.div_one] at hp
      rw [npt_off X cn_empty h] at h4
      have h5 := hw (cyq π a b c g i neg x₀) fun h6 => h (rl_v h6)
      have := Nat.le_of_dvd (by omega) h4
      have := h1 p pp hp
      omega
    · rw [Nat.div_one] at hp; exact hq ▸ hp.mul_right _
  refine X.finish (X.next subset_rfl m0 (Dvd.intro _ hq.symm) dvd_rfl
    (fun _ _ _ x₀ h => absurd (rl_all X.s2 _ _) h) (fun p pp hp => ?_) (X.more (empty_subset _) subset_rfl l1))
  rw [hq, Nat.mul_div_cancel_left _ m0] at hp
  have h4 := h2 p pp hp
  have h5 : p ≠ 4 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
  have h6 : p ≠ 3 := fun h => h30 (by rw [hq, ← h]; exact hp.mul_left _)
  have := pp.two_le
  obtain rfl : p = 2 := by omega
  exact Or.inr (Or.inr ⟨rfl, hu 2 pp (hq ▸ hp.mul_left _), by rw [npt_all X]; exact hv⟩)

end

end ReflJoin
