import ThreeSmall.Lift
import ReflEvenCubic.Inst
import ReflEvenCubic.Col
import ReflEvenCubic.One
import ReflTiny.Even

/-! The trees for `|bc|` even and an overlap `{1, r}`, `r = (cb)ⁿ b`, if there is no proper period, and for the turn 1
(`THIRD_EVEN.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

set_option synthInstance.maxHeartbeats 200000 in
set_option synthInstance.maxSize 1000 in
/-- The even numbers up to 50. -/
private lemma even_list : ∀ m < 51, m % 2 = 0 → 3 ≤ m → ReflEv.kinds m ≤ 1 ∨ m = 12 ∨ m = 20 ∨ m = 28 ∨ m = 44 ∨
    m ∈ ({24, 30, 36, 40, 42, 48} : Finset ℕ) ∧ ReflEv.kinds m ≤ 2 := by
  unfold ReflEv.kinds
  decide +kernel

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflEv (kinds)
open ReflShift (Per Prog)
open Reflection (Fl Cyl Ring t2)
open ThreeRefl (Room)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

lemma room_two {m n : ℕ} (n0 : 0 < n) (h : 2 * n < m) : Room m n 2 := by
  rcases Nat.lt_or_ge m 6 with h6 | h6
  · have : n = 1 ∨ m = 5 ∧ n = 2 := by omega
    rcases this with h1 | ⟨h1, h2⟩
    exacts [Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩))]
  · exact Or.inl (by omega)

/-- A turn that is `±k` modulo `m` is prime to `m` if `k` is. -/
lemma coprime_of_turn {m n : ℕ} {k : ℤ} (h : (m : ℤ) ∣ n - k ∨ (m : ℤ) ∣ n + k) (hk : IsCoprime k (m : ℤ)) :
    Nat.Coprime n m := by
  rw [← Nat.isCoprime_iff_coprime]
  rcases h with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [show (n : ℤ) = k + m * j by omega]; exact hk.add_mul_left_left j
  · rw [show (n : ℤ) = -k + m * j by omega]; exact hk.neg_left.add_mul_left_left j

lemma room_nice {m n L : ℕ} (h : ReflTiny.Nice m L) : Room m n L := by
  refine Or.inl ?_
  rcases h with h | h | h | h <;> omega

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The tree for the turn 1**, with no condition on common neighbours. -/
theorem tree_turn_one (h1 : n = 1) (hm : 3 ≤ orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E (by omega)
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have h2 := hi 0
  obtain ⟨S, hS, hc⟩ := ReflCubic.exists_forest (ReflEvenCubic.toBagOne H I xa xb xc E R (by omega) hD
    (by rw [h1]; exact Nat.coprime_one_left _)) hodd
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for at most four common neighbours**, the turn prime to `|bc|`, and half of `|bc|` not a period. -/
theorem tree_four (h2n : 2 * n + 2 ≤ orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 4)
    (hn : Nat.Coprime n (orderOf (c * b)))
    (hper : Even (orderOf (c * b)) → ¬ Per (c * b) (a * r) ((orderOf (c * b) / 2 : ℕ) : ℤ))
    (h15 : 15 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E (by omega)
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := ReflEvenCubic.Four.exists_forest (ReflEvenCubic.toBag6 H I xa xb xc E R hL hD hn hper h15
    (by rw [hi 0]; exact h2n)) (by convert hodd)
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for at most two common neighbours**: the turn is prime to `|bc|`, or `|bc| ≥ 25`. -/
theorem tree_two (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    (h : Nat.Coprime n (orderOf (c * b)) ∨ 25 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  by_cases h41 : 41 ≤ orderOf (c * b)
  · exact tree_tiny H I xa xb xc E h2n hD hL (Or.inl ⟨le_rfl, h41⟩) hv
  rcases h with h | h
  · exact tree_coprime H I xa xb xc E h2n hD (Or.inl hL) h hv
  · exact tree_mini H I xa xb xc E h2n hD hL ⟨le_rfl, Or.inr h, by omega⟩ hv

/-- **No proper period**, `|bc|` even. The turn is prime to `|bc|`, or `|bc| ≥ 26` and not `30, 36, 40, 42, 48`. -/
theorem tree_no_period (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) (he : Even (orderOf (c * b)))
    (hg : ∀ d : ℤ, Per (c * b) (a * r) d ↔ (orderOf (c * b) : ℤ) ∣ d)
    (h : Nat.Coprime n (orderOf (c * b)) ∨ 26 ≤ orderOf (c * b) ∧ orderOf (c * b) ∉ ({30, 36, 40, 42, 48} : Finset ℕ)) :
    ∃ L, ColCommon a D L ∧ Room (orderOf (c * b)) n L ∧ HasTree a b c D χ n := by
  have n0 := E.n0
  have E' : EvenRefl.Fl a b c D χ r n := ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩
  have hcol : ColCommon a D (2 ^ kinds (orderOf (c * b))) := by
    obtain ⟨g, g0, gm, hg', hL⟩ := ReflShift.exists_least H xa xb xc E'
    have h1 : (orderOf (c * b) : ℤ) ∣ g := (hg _).1 ((hg' _).2 dvd_rfl)
    have h2 : g = orderOf (c * b) := Nat.dvd_antisymm gm (Int.natCast_dvd_natCast.1 h1)
    rw [h2, Nat.div_self (by omega), mul_one] at hL
    exact hL
  have hq : ∀ q, orderOf (c * b) = 4 * q → Odd q → Squarefree q → ColCommon a D (2 ^ q.primeFactors.card) :=
    fun q h1 h2 h3 => ReflEvenCubic.col_four H xa xb xc E' h2 h3 h1 (by rw [← h1]; exact hg)
  have two : ColCommon a D 2 → ∃ L, ColCommon a D L ∧ Room (orderOf (c * b)) n L ∧ HasTree a b c D χ n := fun hL =>
    ⟨2, hL, room_two n0 h2n, tree_two H I xa xb xc E h2n hD hL (h.imp_right fun h => by omega) hv⟩
  have tiny : ∀ L, ColCommon a D L → ReflTiny.Nice (orderOf (c * b)) L →
      ∃ L, ColCommon a D L ∧ Room (orderOf (c * b)) n L ∧ HasTree a b c D χ n := fun L hL hN =>
    ⟨L, hL, room_nice hN, tree_tiny H I xa xb xc E h2n hD hL hN hv⟩
  by_cases h60 : orderOf (c * b) = 60
  · exact tiny 4 (ReflLift.col_mono (hq 15 (by omega) (by decide) (by decide +kernel)) (by decide +kernel))
      (Or.inr (Or.inl ⟨le_rfl, by omega⟩))
  by_cases h84 : orderOf (c * b) = 84
  · exact tiny 4 (ReflLift.col_mono (hq 21 (by omega) (by decide) (by decide +kernel)) (by decide +kernel))
      (Or.inr (Or.inl ⟨le_rfl, by omega⟩))
  by_cases h51 : 51 ≤ orderOf (c * b)
  · exact tiny _ hcol (ReflTiny.nice_kinds (by omega) (Or.inr h51) h60 h84)
  have p3 : (3 : ℕ).Prime := by norm_num
  have p5 : (5 : ℕ).Prime := by norm_num
  have p7 : (7 : ℕ).Prime := by norm_num
  have p11 : (11 : ℕ).Prime := by norm_num
  rcases even_list _ (by omega) (Nat.even_iff.1 he) (by omega) with h1 | h1 | h1 | h1 | h1 | ⟨h1, h2⟩
  · exact two (ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos h1).trans (by norm_num)))
  · exact two (ReflLift.col_mono (hq 3 (by omega) (by decide) p3.squarefree) (by decide +kernel))
  · exact two (ReflLift.col_mono (hq 5 (by omega) (by decide) p5.squarefree) (by decide +kernel))
  · exact two (ReflLift.col_mono (hq 7 (by omega) (by decide) p7.squarefree) (by decide +kernel))
  · exact two (ReflLift.col_mono (hq 11 (by omega) (by decide) p11.squarefree) (by decide +kernel))
  · have hL4 : ColCommon a D 4 := ReflLift.col_mono hcol ((Nat.pow_le_pow_right two_pos h2).trans (by norm_num))
    have hn : Nat.Coprime n (orderOf (c * b)) := h.resolve_right fun h3 => by
      have h4 := h3.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h4
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    obtain ⟨j, hj⟩ := he
    refine ⟨4, hL4, Or.inl (by omega), tree_four H I xa xb xc E (by omega) hD hL4 hn (fun _ hp => ?_) (by omega) hv⟩
    have h5 := Int.le_of_dvd (by omega) ((hg _).1 hp)
    omega

end

end ThreeSmall
