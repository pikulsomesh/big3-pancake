import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! First return of a permutation to finitely many marked points, and what happens to its cycles when
the permutation is changed at the marked points only. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

section Return
variable {α ν : Type*} [Finite α] (f : Perm α) (ι : ν → α)

lemma exists_return (n : ν) : ∃ d, 1 ≤ d ∧ ∃ m, (f ^ d) (ι n) = ι m :=
  ⟨orderOf f, orderOf_pos f, n, by rw [pow_orderOf_eq_one]; rfl⟩

open Classical in
/-- The number of steps of the first return. -/
noncomputable def dist (n : ν) : ℕ := Nat.find (exists_return f ι n)

lemma dist_spec (n : ν) : 1 ≤ dist f ι n ∧ ∃ m, (f ^ dist f ι n) (ι n) = ι m := by
  classical
  have := Nat.find_spec (exists_return f ι n)
  unfold dist; convert this

/-- The marked point where the first return happens. -/
noncomputable def ret (n : ν) : ν := (dist_spec f ι n).2.choose

lemma ret_spec (n : ν) : (f ^ dist f ι n) (ι n) = ι (ret f ι n) := (dist_spec f ι n).2.choose_spec

lemma dist_min {n : ν} {k : ℕ} (h0 : 0 < k) (hk : k < dist f ι n) (m : ν) :
    (f ^ k) (ι n) ≠ ι m := by
  classical
  intro h
  have : ¬ (1 ≤ k ∧ ∃ m, (f ^ k) (ι n) = ι m) := by
    apply Nat.find_min (exists_return f ι n)
    unfold dist at hk; convert hk
  exact this ⟨h0, m, h⟩

lemma dist_le {n : ν} {k : ℕ} (h0 : 0 < k) {m : ν} (h : (f ^ k) (ι n) = ι m) :
    dist f ι n ≤ k := by
  by_contra hk
  exact dist_min f ι h0 (not_le.1 hk) m h

variable {ι} (hι : Function.Injective ι)
include hι

lemma ret_eq {n m : ν} {d : ℕ} (hd : 0 < d) (h : (f ^ d) (ι n) = ι m)
    (hmin : ∀ k, 0 < k → k < d → ∀ m', (f ^ k) (ι n) ≠ ι m') : ret f ι n = m := by
  have h1 : dist f ι n = d := by
    apply le_antisymm (dist_le f ι hd h)
    by_contra hlt
    exact hmin _ (dist_spec f ι n).1 (not_le.1 hlt) _ (ret_spec f ι n)
  apply hι
  rw [← ret_spec f ι n, h1, h]

lemma ret_injective : Function.Injective (ret f ι) := by
  have key : ∀ n n' : ν, dist f ι n ≤ dist f ι n' → ret f ι n = ret f ι n' → n = n' := by
    intro n n' hle h
    have h1 := ret_spec f ι n
    have h2 := ret_spec f ι n'
    rw [← h, ← h1] at h2
    have h3 : (f ^ (dist f ι n' - dist f ι n)) (ι n') = ι n := by
      apply (f ^ dist f ι n).injective
      rw [← h2, ← Perm.mul_apply, ← pow_add]
      congr 2; omega
    rcases Nat.eq_zero_or_pos (dist f ι n' - dist f ι n) with h0 | h0
    · rw [h0] at h3; exact (hι h3).symm
    · exact absurd h3 (dist_min f ι h0 (by have := (dist_spec f ι n).1; omega) n)
  intro n n' h
  rcases le_total (dist f ι n) (dist f ι n') with h1 | h1
  · exact key n n' h1 h
  · exact (key n' n h1 h.symm).symm

lemma ret_trans {n m : ν} (h : f.SameCycle (ι n) (ι m)) : ∃ k, (ret f ι)^[k] n = m := by
  obtain ⟨j, hj⟩ := h.exists_nat_pow_eq
  induction j using Nat.strong_induction_on generalizing n with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact ⟨0, hι (by simpa using hj)⟩
    · have hle := dist_le f ι h0 hj
      have h1 := (dist_spec f ι n).1
      have h2 : (f ^ (j - dist f ι n)) (ι (ret f ι n)) = ι m := by
        rw [← ret_spec f ι n, ← Perm.mul_apply, ← pow_add, ← hj]
        congr 2; omega
      obtain ⟨k, hk⟩ := ih (j - dist f ι n) (by omega)
        ⟨((j - dist f ι n : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

variable (f' : Perm α) (h : ν → ν) (h1 : ∀ n, f' (ι n) = f (ι (h n)))
  (h2 : ∀ y, (∀ n, y ≠ ι n) → f' y = f y)
include h1 h2

omit hι in
lemma switch_path (n : ν) : ∀ k, 0 < k → k ≤ dist f ι (h n) → (f' ^ k) (ι n) = (f ^ k) (ι (h n)) := by
  intro k h0 hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h3
    · simpa using h1 n
    · rw [pow_succ', Perm.mul_apply, ih h3 (by omega), pow_succ', Perm.mul_apply]
      exact h2 _ fun m => dist_min f ι h3 (by omega) m

/-- If the changed first return map runs through all marked points, every cycle of `f` with a marked
point becomes part of one cycle of `f'`. -/
lemma switch_same (hs : Function.Surjective h) {n0 : ν}
    (htr : ∀ n, ∃ k, (fun n => ret f ι (h n))^[k] n0 = n) {y : α}
    (hy : ∃ n, f.SameCycle (ι n) y) : f'.SameCycle (ι n0) y := by
  classical
  have h3 : ∀ n, f'.SameCycle (ι n) (ι (ret f ι (h n))) := fun n => by
    rw [← ret_spec f ι (h n), ← switch_path f f' h h1 h2 n _ (dist_spec f ι (h n)).1 le_rfl]
    exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
  have h4 : ∀ k n, f'.SameCycle (ι n) (ι ((fun n => ret f ι (h n))^[k] n)) := by
    intro k
    induction k with
    | zero => exact fun n => Perm.SameCycle.refl _ _
    | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply]
      exact (h3 n).trans (ih _)
  have h5 : ∀ n, f'.SameCycle (ι n0) (ι n) := fun n => by
    obtain ⟨k, hk⟩ := htr n
    have := h4 k n0; rwa [hk] at this
  have hex : ∃ j, ∃ n, (f ^ j) (ι n) = y := by
    obtain ⟨n, hn⟩ := hy
    obtain ⟨j, hj⟩ := hn.exists_nat_pow_eq
    exact ⟨j, n, hj⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  have hmin := fun k (hk : k < Nat.find hex) => Nat.find_min hex hk
  generalize Nat.find hex = j at *
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · rw [← hn]; exact h5 n
  · obtain ⟨n', rfl⟩ := hs n
    have hle : j ≤ dist f ι (h n') := by
      by_contra hlt
      rw [not_le] at hlt
      apply hmin (j - dist f ι (h n')) (by have := (dist_spec f ι (h n')).1; omega)
      refine ⟨ret f ι (h n'), ?_⟩
      rw [← ret_spec f ι (h n'), ← Perm.mul_apply, ← pow_add, ← hn]
      congr 2; omega
    have := switch_path f f' h h1 h2 n' j h0 hle
    rw [hn] at this
    rw [← this]
    exact (h5 n').trans ((Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _))

end Return

end Parallel
