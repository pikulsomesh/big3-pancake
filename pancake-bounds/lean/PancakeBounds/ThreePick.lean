import PancakeBounds.ThreeRules
import PancakeBounds.BurntPick

/-!
# Choosing places far from each other

`pick_far`: from a finite set of numbers a fixed share can be chosen such that the windows of radius `R + 20` around two chosen numbers are more than `50` steps apart.
-/

namespace Pancake.Three
namespace Pick
open Finset

theorem step_symm {p : Equiv.Perm ℤ} {x y : ℤ} (h : Step p x y) : Step p y x := by
  rcases h with h | h | h | h
  · exact .inr (.inl (by omega))
  · exact .inl (by omega)
  · exact .inr (.inr (.inr h.symm))
  · exact .inr (.inr (.inl h.symm))
theorem front {p : Equiv.Perm ℤ} {x z y : ℤ} {k : ℕ} (h : z = x ∨ Step p x z) (h' : Ball p k z y) : Ball p (k + 1) x y := by
  induction k generalizing y with
  | zero => obtain rfl : z = y := h'; exact ⟨x, rfl, h.imp Eq.symm id⟩
  | succ k ih => obtain ⟨w, h1, h2⟩ := h'; exact ⟨w, ih h1, h2⟩
theorem symm {p : Equiv.Perm ℤ} {x y : ℤ} {k : ℕ} (h : Ball p k x y) : Ball p k y x := by
  induction k generalizing y with
  | zero => exact Eq.symm h
  | succ k ih => obtain ⟨z, h1, h2⟩ := h; exact front (h2.imp id step_symm) (ih h1)

theorem ball_fin (p : Equiv.Perm ℤ) (x : ℤ) (k : ℕ) : ∃ T : Finset ℤ, T.card ≤ 5 ^ k ∧ ∀ y, Ball p k x y → y ∈ T := by
  induction k with
  | zero => exact ⟨{x}, by simp, fun y h => mem_singleton.2 (Eq.symm h)⟩
  | succ k ih =>
    obtain ⟨T, h1, h2⟩ := ih
    refine ⟨T.biUnion fun z => {z, z + 1, z - 1, p z, p.symm z}, ?_, ?_⟩
    · refine (card_biUnion_le_card_mul _ _ 5 fun z _ => card_le_five).trans ?_
      rw [pow_succ]; exact Nat.mul_le_mul_right _ h1
    · rintro y ⟨z, h3, h4⟩
      refine mem_biUnion.2 ⟨z, h2 z h3, ?_⟩
      simp only [mem_insert, mem_singleton]
      rcases h4 with h4 | h4 | h4 | h4 | h4
      · exact .inl h4.symm
      · exact .inr (.inl h4)
      · exact .inr (.inr (.inl h4))
      · exact .inr (.inr (.inr (.inl h4)))
      · exact .inr (.inr (.inr (.inr (by rw [← h4]; simp))))

/-- the windows of radius `r` around `a` and `a'` are at most `50` steps apart -/
def Close (p : Equiv.Perm ℤ) (r a a' : ℤ) : Prop := ∃ u u', |u - a| ≤ r ∧ |u' - a'| ≤ r ∧ Ball p 50 u u'

theorem Close.symm {p : Equiv.Perm ℤ} {r a a' : ℤ} (h : Close p r a a') : Close p r a' a := by
  obtain ⟨u, u', h1, h2, h3⟩ := h; exact ⟨u', u, h2, h1, Pick.symm h3⟩

theorem close_fin (p : Equiv.Perm ℤ) (r a : ℤ) : ∃ T : Finset ℤ, T.card ≤ (2 * r + 1).toNat * 5 ^ 50 * (2 * r + 1).toNat ∧ ∀ a', Close p r a a' → a' ∈ T := by
  choose T h1 h2 using fun x => ball_fin p x 50
  refine ⟨((Icc (a - r) (a + r)).biUnion T).biUnion fun u' => Icc (u' - r) (u' + r), ?_, ?_⟩
  · have e : ∀ x : ℤ, (Icc (x - r) (x + r)).card = (2 * r + 1).toNat := fun x => by rw [Int.card_Icc]; congr 1; ring
    refine (card_biUnion_le_card_mul _ _ _ fun u' _ => (e u').le).trans (Nat.mul_le_mul_right _ ?_)
    exact (card_biUnion_le_card_mul _ _ _ fun u _ => h1 u).trans (by rw [e])
  · rintro a' ⟨u, u', h3, h4, h5⟩
    rw [abs_le] at h3 h4
    exact mem_biUnion.2 ⟨u', mem_biUnion.2 ⟨u, mem_Icc.2 ⟨by omega, by omega⟩, h2 u u' h5⟩, mem_Icc.2 ⟨by omega, by omega⟩⟩
end Pick
open Finset

/-- **A fixed share of the places is far apart.** -/
theorem pick_far (R : ℤ) (_ : 0 < R) : ∃ D : ℕ, 0 < D ∧ ∀ (p : Equiv.Perm ℤ) (A : Finset ℤ), ∃ B ⊆ A, A.card ≤ D * B.card ∧
    ∀ a ∈ B, ∀ a' ∈ B, a ≠ a' → ∀ u u', |u - a| ≤ R + 20 → |u' - a'| ≤ R + 20 → ¬ Ball p 50 u u' := by
  classical
  refine ⟨(2 * (R + 20) + 1).toNat * 5 ^ 50 * (2 * (R + 20) + 1).toNat + 1, Nat.succ_pos _, fun p A => ?_⟩
  obtain ⟨B, h1, h2, h3⟩ := Pancake.FT.Burnt.exists_greedy A (fun a => Equiv.intEquivNat a) (Pick.Close p (R + 20))
  refine ⟨B, h1, ?_, fun a ha a' ha' hne u u' hu hu' hb => ?_⟩
  · choose T h4 h5 using fun a => Pick.close_fin p (R + 20) a
    have h6 : A ⊆ B ∪ B.biUnion T := fun r hr => by
      rcases h3 r hr with h | ⟨s, hs, -, h⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_biUnion.2 ⟨s, hs, h5 s r h⟩)
    have h7 := (card_le_card h6).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ fun a _ => h4 a) _))
    rw [add_mul, one_mul, mul_comm _ B.card]; omega
  · have h4 : Pick.Close p (R + 20) a a' := ⟨u, u', hu, hu', hb⟩
    rcases lt_trichotomy (Equiv.intEquivNat a) (Equiv.intEquivNat a') with h | h | h
    · exact h2 a ha a' ha' h h4
    · exact hne (Equiv.intEquivNat.injective h)
    · exact h2 a' ha' a ha h h4.symm
end Pancake.Three
