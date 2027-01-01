import ReflCore.Count
import ReflCore.Inst
import ReflMap.Tree
import OverlapDense.Strong

/-! The tree of hexagons and the Hamilton cycle, if `D ∩ aDa = {1, r}`. -/

namespace ReflCore

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset ReflMap
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open ReflFine hiding Sy
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H I xa xb xc E R

/-- **The tree.** -/
theorem exists_tree [Fintype (Cyl a b c g i neg)] {L : ℕ} (hL : ColCommon a D L)
    (hD : Nat.card D = 2 * orderOf (c * b)) (h85 : 1000 ≤ orderOf (c * b)) (hL28 : 28 ≤ L)
    (h18 : 20 * L + 21 ≤ orderOf (c * b))
    (hw : 2 * i 0 + 3 * L + 35 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TU (trh a b D) (bagC a b c D g i neg)),
      IsForest (ta (trh a b D) (bagC a b c D g i neg)) S ∧ 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  exact exists_forest (toSy H I xa xb xc E R hL hD h85 hL28 h18 hw) hodd

/-- **One cycle.** -/
theorem one_cycle {L : ℕ} (hL : ColCommon a D L) (hD : Nat.card D = 2 * orderOf (c * b))
    (h85 : 1000 ≤ orderOf (c * b)) (hL28 : 28 ≤ L)
    (h18 : 20 * L + 21 ≤ orderOf (c * b))
    (hw : 2 * i 0 + 3 * L + 35 ≤ orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  obtain ⟨S, hS, hc⟩ := exists_tree H I xa xb xc E R hL hD h85 hL28 h18 hw hv
  have hrep : ∀ t : TU (trh a b D) (bagC a b c D g i neg), hx a b t.1.out = t.1 :=
    fun t => QuotientGroup.out_eq' t.1
  have hus : ∀ t : TU (trh a b D) (bagC a b c D g i neg), ∀ x, hx a b x = t.1 →
      cyl a b c g i neg x = bagC a b c D g i neg (x : G ⧸ D) := fun t x hx' =>
    cyl_bag H I xa xb xc E R fun k j h0 hj h =>
      us_ne H I xa xb xc E R t.2 k (by omega) (hx'.symm.trans h)
  suffices hs : (∀ e ∈ S.image fun t => t.1.out, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) (S.image fun t => t.1.out) ∧
      2 * (S.image fun t => t.1.out).card + 1 ≤ Fintype.card (Cyl a b c g i neg) by
    obtain ⟨col, hdone⟩ := OverlapDense.done_of_tree (v := cyl a b c g i neg) (S := S.image fun t => t.1.out)
      H.toHex I (ShortChains.col0_valid H (cv H xb xc E R)) (fun z => z.exists_rep)
      (fun x y => cyl_eq) hs.1 hs.2.1 hs.2.2
    exact ⟨col, hdone.valid, hdone.one⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact us_free H I xa xb xc E R (by rw [hrep]; exact t.2)
  · -- the tree joins all cycles
    intro Q hQ
    have h1 : classes (joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
    have h3 : joinS (ta (trh a b D) (bagC a b c D g i neg)) (S : Set _) ≤ Q := by
      refine Setoid.eqvGen_le ?_
      rintro x y ⟨t, he, hxe, hye⟩
      obtain ⟨q1, q2⟩ := hQ t.1.out (mem_image_of_mem _ he)
      have key : ∀ x ∈ ta (trh a b D) (bagC a b c D g i neg) t, Q (cyl a b c g i neg t.1.out) x := by
        intro x hx'
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx'
        rw [← hrep t, trh_hx H] at hp
        simp only [tri, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · rw [hus t _ (hrep t)]
        · rw [← hus t _ ((hx_a H _).trans (hrep t))]; exact q1
        · rw [← hus t _ ((hx_a H _).trans ((hx_b H _).trans (hrep t)))]; exact q2
      exact Q.trans (Q.symm (key x hxe)) (key y hye)
    exact fun x y => h3 (Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y)))
  · have := card_image_le (s := S) (f := fun t => t.1.out)
    have h5 : 2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) := by convert hc
    omega

end

end ReflCore
