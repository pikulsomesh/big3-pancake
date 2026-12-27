import DenseSharp.TreeLines
import OverlapDense.Del

/-! The deletion of two bags in the systems of `DenseSharp.TreeLines`. -/

namespace OddSharp

open Finset Dense DenseSharp
open ManyNeighbours (bp mem_bp Usable)
open Classical

universe u

variable {P V V' T : Type u} [Fintype P] [Fintype V] [Fintype V'] [Fintype T] {tr : T → Finset P}
  {X X' : Finset P} {bag : P → V} {bag' : P → V'} {m n n' e r r' S d u : ℕ}

/-- The lines off the larger set that are not usable. -/
lemma bad_del {φ : V' → V} (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X')
    (hu : (univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧ ¬ Usable tr X bag t).card ≤ u) :
    (univ.filter fun t => (∀ p ∈ tr t, p ∉ X') ∧ ¬ Usable tr X' bag' t).card ≤ u := by
  refine (card_le_card fun t ht => ?_).trans hu
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
  refine mem_filter.2 ⟨mem_univ _, fun p hp h => h1 p hp (hXX h), fun h => h2 ⟨h1, ?_⟩⟩
  exact fun q hq r hr hqr => h.2 q hq r hr (by rw [← hv q (h1 q hq), ← hv r (h1 r hr), hqr])

/-- **Deletion of two bags** in a system `BagS`. The numbers `n` and `r` grow by 8. -/
theorem bagS_del (Γ : GeoL tr m)
    (hdeg : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (hP : 2 * m ≤ Fintype.card P)
    (hcut : ∀ C : Finset P, m ≤ 100 * C.card → m ≤ 100 * Cᶜ.card →
      m * m ≤ 200 * (univ.filter fun t => (∃ p ∈ tr t, p ∈ C) ∧ ∃ p ∈ tr t, p ∉ C).card)
    (B : BagS (fun t : {t // Usable tr X bag t} => tr t.1) X bag (lo tr X bag) m n e r S)
    (hX : X.card ≤ d) (hu : (univ.filter fun t => (∀ p ∈ tr t, p ∉ X) ∧
      ¬ Usable tr X bag t).card ≤ u) (hum : 2 * u ≤ m)
    {φ : V' → V} (hφ : Function.Injective φ) (hv : ∀ p, p ∉ X' → φ (bag' p) = bag p) (hXX : X ⊆ X')
    (hXc : X'.card ≤ X.card + 8) (surj : ∀ x, ∃ p, p ∉ X' ∧ bag' p = x)
    (hn : 100 * (n + 8) ≤ m) (hd : 1000 * (d + 8) ≤ m)
    (hrS : 300 * (4 * (d + 9) + 2 * S + 2000) ≤ m) :
    BagS (fun t : {t // Usable tr X' bag' t} => tr t.1) X' bag' (lo tr X' bag') m (n + 8) e (d + 9) S ∧
    (univ.filter fun t => ¬ Usable tr X' bag' t).card ≤ (d + 9) * m := by
  obtain ⟨l1, l2⟩ := sum_lo Γ (bad_del hv hXX hu)
  have hdm : X'.card * m ≤ (d + 8) * m := Nat.mul_le_mul_right _ (by omega)
  have er : (d + 9) * m = (d + 8) * m + m := by ring
  have er2 : 2 * (d + 9) * m = 2 * ((d + 8) * m) + 2 * m := by ring
  refine ⟨?_, by rw [er]; omega⟩
  refine toBagS Γ hdeg hP hcut B.H.hm hn hrS B.hS B.he (by omega) surj (fun x => ?_)
    (fun p hp => ?_) (by rw [er2]; omega)
    ((OverlapDense.sum_del hφ hv hXX 1).trans B.c2) ((OverlapDense.sum_del hφ hv hXX 2).trans B.c3)
  · exact (card_le_card (OverlapDense.bp_del hv hXX x)).trans (B.H.w14 _).2
  · exact OverlapDense.near_del Γ hv hXX hXc B.lo_le p hp

end OddSharp
