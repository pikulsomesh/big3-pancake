import ReflLift.Pairs
import ReflDense.Main

/-! `|G : D| ≥ 3|bc| + 2`, if points on a common hexagon have few common neighbours. -/

namespace ReflLift

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection (Fl)
open ReflMap (mem_hx nb_symm nb_shift At)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- **The number of points**, for `|bc|` even or odd. -/
theorem many_points [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (E : Fl a b c D χ r n) {L : ℕ} (hL : ColCommon a D L) (hm : 28 * L + 4 ≤ orderOf (c * b)) :
    3 * orderOf (c * b) + 2 ≤ Nat.card (G ⧸ D) := by
  by_contra hcon
  rw [Nat.card_eq_fintype_card] at hcon
  let N : G ⧸ D → Finset (G ⧸ D) := fun p => univ.filter fun q => Nb a D p q
  have hN : ∀ p q, q ∈ N p ↔ Nb a D p q := fun p q => by simp [N]
  have rot : ∀ z : ℤ, a * (c * b) ^ z * a ∈ D → (c * b) ^ z = 1 := fun z h => E.rot H xa xb xc z h
  have hc : ∀ p, (N p).card = orderOf (c * b) := by
    intro p
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    refine le_antisymm (ReflDense.nbs_card H E u) ?_
    rw [← card_range (orderOf (c * b)), ← card_image_of_injOn (s := range (orderOf (c * b)))
      (f := fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D))]
    · refine card_le_card fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := mem_image.1 hq
      exact (hN _ _).2 ⟨u * (c * b) ^ j, p_pow H _ _, rfl⟩
    · intro j hj l hl h
      have h1 := QuotientGroup.eq.1 h
      have h2 : a * (c * b) ^ (-(j : ℤ) + l) * a ∈ D := by
        convert h1 using 1
        rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, mul_assoc, inv_mul_cancel_left]
      have h3 := rot _ h2
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h3
      exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hl) h3
  refine absurd (many (A := Nb a D) (tr := trh a b D) hN (fun p q h => nb_symm H h) hc (L := L) (fun p q h => ?_)
    (ReflDense.geoL H xb xc E).card3 (fun p q h h' => ReflMap.line_two H xb xc E h h')
    (fun p => by rw [← deg_hx H xb xc p]) (fun t p hp q hq h => nb_of_on H h (mem_trh.1 hp) (mem_trh.1 hq))
    (fun p h => ?_) hm) hcon
  swap
  · obtain ⟨z, h1, h2⟩ := h
    have := QuotientGroup.eq.1 (h1.trans h2.symm)
    rw [inv_mul_cancel_left] at this
    exact H.a_notMem this
  have h1 := hL p q h
  rw [Set.ncard_eq_toFinset_card'] at h1
  refine le_trans (card_le_card fun s hs => ?_) h1
  obtain ⟨h2, h3⟩ := mem_inter.1 hs
  rw [Set.mem_toFinset]; exact ⟨(hN _ _).1 h2, (hN _ _).1 h3⟩

end ReflLift
