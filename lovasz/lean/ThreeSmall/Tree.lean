import ThreeLift.Main
import ReflCubic.Inst
import ReflCubic.Inst4
import ReflMini.Nice

/-! The trees of hexagons for small odd `|bc|` and an overlap `{1, r}`, `r = (cb)ⁿ b`, put in the form that
`ThreeRefl.cycle_up_of_tree` needs (`THIRD_ODD.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open Reflection (Fl Cyl Ring t2)
open ReflMap (bagC TU ta)
open ManyNeighbours (trh)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- A closed curve with the turn `n` and a tree of hexagons that joins all its bags. -/
def HasTree [Fintype G] (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (n : ℕ) : Prop :=
  ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop), Ring a b c D χ g i neg ∧
    (∀ k, ¬ neg k) ∧ (∀ k, i k + 1 = n) ∧ ∃ (_ : Fintype (Cyl a b c g i neg))
      (F : Finset (TU (trh a b D) (bagC a b c D g i neg))),
      IsForest (ta (trh a b D) (bagC a b c D g i neg)) F ∧ 2 * F.card + 1 = Fintype.card (Cyl a b c g i neg)

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- The closed curve with the smaller turn. -/
lemma curve (h2n : 2 * n < orderOf (c * b)) : ∃ (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop),
    Ring a b c D χ g i neg ∧ (∀ k, ¬ neg k) ∧ ∀ k, i k + 1 = n := by
  obtain ⟨g, i, neg, R, hi⟩ := ReflMap.exists_ring' H xa xb xc E
  have w := R.wide 0
  have hi0 : i 0 + 1 = n := by omega
  refine ⟨g, i, neg, R, fun k hk => ?_, fun k => ?_⟩
  · have w := R.wide k
    have t := R.turn k
    have h1 := (Reflection.next_n H R hk).trans (Reflection.prev_n H R hk).1.symm
    have := E.flip H xb xc (by omega) (by omega) h1
    omega
  · rcases t2 0 k with rfl | rfl
    exacts [hi0, by rw [R.si]; exact hi0]

/-- **The tree if the turn is prime to `|bc|`.** -/
theorem tree_coprime (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b))
    (hL : ColCommon a D 2 ∨ ColCommon a D 4 ∧ Odd (orderOf (c * b)) ∧ 15 ≤ orderOf (c * b))
    (hn : Nat.Coprime n (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  rcases hL with hL | ⟨hL, ho, h15⟩
  · obtain ⟨S, hS, hc⟩ := ReflCubic.exists_forest (ReflCubic.toBag H I xa xb xc E R hL hD hn) hodd
    exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩
  · have h3κ : 3 * (i 0 + 1) ≠ orderOf (c * b) := fun h3 => by
      rw [hi 0] at h3
      rw [← h3] at hn
      have h7 : n = 1 := (Nat.Coprime.coprime_mul_left_right hn).eq_one_of_dvd dvd_rfl
      omega
    obtain ⟨S, hS, hc⟩ := ReflCubic.Four.exists_forest (ReflCubic.toBag4 H I xa xb xc E R hL hD hn ho h15 h3κ)
      (by convert hodd)
    exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for `23 ≤ |bc| ≤ 40`**, `|bc| ≠ 24`, and any turn. -/
theorem tree_mini (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hL : ColCommon a D 2)
    (hm : ReflMini.Nice (orderOf (c * b)) 2) (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := ReflMini.exists_tree' H I xa xb xc E R hL hD hm hv
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

/-- **The tree for the pairs of numbers in `ReflTiny.Nice`**, among them `|bc| ≥ 41` if `L ≤ 2`. -/
theorem tree_tiny (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) {L : ℕ}
    (hL : ColCommon a D L) (hm : ReflTiny.Nice (orderOf (c * b)) L) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n :=
  ThreeRefl.tree_of_fl H I xa xb xc E h2n hL hD hm hv

end

end ThreeSmall
