import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! Windows: finitely many strands on which a permutation `f` runs in parallel for `L` steps. What happens to the
cycles of `f` when the strands are permuted inside the window. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

/-- The moves at the times `0, …, k - 1`, one after the other. -/
def moves {ι : Type*} (w : ℕ → ι → ι) : ℕ → ι → ι
  | 0 => id
  | k + 1 => w k ∘ moves w k

lemma moves_add {ι : Type*} (w : ℕ → ι → ι) (a m : ℕ) :
    moves w (a + m) = moves (fun k => w (a + k)) m ∘ moves w a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← add_assoc]; simp only [moves]; rw [ih]; rfl

lemma moves_surjective {ι : Type*} {w : ℕ → ι → ι} (hw : ∀ k, Function.Surjective (w k)) (k : ℕ) :
    Function.Surjective (moves w k) := by
  induction k with
  | zero => exact Function.surjective_id
  | succ k ih => exact (hw k).comp ih

variable {α ι : Type*} [Finite α] {f : Perm α} {q : ι → ℕ → α} {L : ℕ}

/-- The strands `q i 0, …, q i L` are disjoint, and `f` runs along them. -/
structure Win (f : Perm α) (q : ι → ℕ → α) (L : ℕ) : Prop where
  pos : 0 < L
  inj : ∀ i j k l, k ≤ L → l < L → q i k = q j l → i = j ∧ k = l
  run : ∀ i, ∀ k < L, f (q i k) = q i (k + 1)

namespace Win
variable (H : Win f q L)
include H

lemma path (i : ι) : ∀ k ≤ L, (f ^ k) (q i 0) = q i k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro hk; rw [pow_succ', Perm.mul_apply, ih (by omega), H.run i k (by omega)]

/-- From a point outside the window the first entry into a strand is at its beginning. -/
lemma entry {y : α} (hy : ∀ i, ∀ k < L, y ≠ q i k) (h : ∃ i, f.SameCycle (q i 0) y) :
    ∃ d j, (f ^ d) y = q j 0 ∧ ∀ m < d, ∀ i, ∀ k < L, (f ^ m) y ≠ q i k := by
  classical
  have hex : ∃ d, ∃ j, (f ^ d) y = q j 0 := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨d, hd⟩ := hi.symm.exists_nat_pow_eq
    exact ⟨d, i, hd⟩
  obtain ⟨j, hj⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, j, hj, fun m hm i k hk h1 => ?_⟩
  rcases Nat.lt_or_ge m k with h2 | h2
  · apply hy i (k - m) (by omega)
    apply (f ^ m).injective
    rw [h1, ← H.path i (k - m) (by omega), ← Perm.mul_apply, ← pow_add, show m + (k - m) = k by omega,
      H.path i k hk.le]
  · refine Nat.find_min hex (show m - k < Nat.find hex by omega) ⟨i, ?_⟩
    apply (f ^ k).injective
    rw [← Perm.mul_apply, ← pow_add, show k + (m - k) = m by omega, h1, H.path i k hk.le]

/-- **The window lemma.** Let `τ i` be the strand that `f` enters next after the strand `i`. If the strands are permuted
inside the window by the moves `w`, and `τ` after all moves runs through all strands, every cycle of `f` that meets a
strand becomes part of one cycle. -/
theorem cycle : ∃ τ : ι → ι, (∀ i, f.SameCycle (q i 0) (q (τ i) 0)) ∧
    (∀ i j, f.SameCycle (q i 0) (q j 0) → ∃ m, τ^[m] i = j) ∧
    ∀ (f' : Perm α) (w : ℕ → ι → ι), (∀ k, Function.Surjective (w k)) →
      (∀ i, ∀ k < L, f' (q i k) = q (w k i) (k + 1)) →
      (∀ y, (∀ i, ∀ k < L, y ≠ q i k) → f' y = f y) →
      ∀ i0, (∀ j, ∃ m, (fun i => τ (moves w L i))^[m] i0 = j) →
      ∀ y, (∃ i, f.SameCycle (q i 0) y) → f'.SameCycle (q i0 0) y := by
  have out : ∀ i, ∀ j, ∀ k < L, q i L ≠ q j k := fun i j k hk h => by
    have := (H.inj i j L k le_rfl hk h).2; omega
  have hnext : ∀ i, ∃ j d, (f ^ d) (q i L) = q j 0 ∧
      ∀ m < d, ∀ i', ∀ k < L, (f ^ m) (q i L) ≠ q i' k := fun i => by
    obtain ⟨d, j, h1, h2⟩ := H.entry (out i) ⟨i, by
      rw [← H.path i L le_rfl]; exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)⟩
    exact ⟨j, d, h1, h2⟩
  choose τ d hd hav using hnext
  have whole : ∀ i, (f ^ (L + d i)) (q i 0) = q (τ i) 0 := fun i => by
    rw [add_comm, pow_add, Perm.mul_apply, H.path i L le_rfl, hd]
  refine ⟨τ, fun i => ?_, ?_, ?_⟩
  · rw [← whole i]; exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
  · intro i j h
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    induction n using Nat.strong_induction_on generalizing i with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | h0
      · exact ⟨0, (H.inj i j 0 0 (by omega) H.pos (by simpa using hn)).1⟩
      · have h1 : L + d i ≤ n := by
          by_contra hlt
          push Not at hlt
          rcases Nat.lt_or_ge n L with h2 | h2
          · rw [H.path i n h2.le] at hn
            have := (H.inj i j n 0 h2.le H.pos hn).2; omega
          · refine hav i (n - L) (by omega) j 0 H.pos ?_
            rw [← H.path i L le_rfl, ← Perm.mul_apply, ← pow_add, show n - L + L = n by omega, hn]
        have h2 : (f ^ (n - (L + d i))) (q (τ i) 0) = q j 0 := by
          rw [← whole i, ← Perm.mul_apply, ← pow_add, show n - (L + d i) + (L + d i) = n by omega, hn]
        have h3 := H.pos
        obtain ⟨m, hm⟩ := ih (n - (L + d i)) (by omega) (τ i)
          ⟨((n - (L + d i) : ℕ) : ℤ), by rw [zpow_natCast]; exact h2⟩ h2
        exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
  · intro f' w hw h1 h2 i0 htr y hy
    have path' : ∀ i, ∀ k ≤ L, (f' ^ k) (q i 0) = q (moves w k i) k := by
      intro i k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [pow_succ', Perm.mul_apply, ih (by omega), h1 _ k (by omega)]; rfl
    have same : ∀ (y : α) (d : ℕ), (∀ m < d, ∀ i, ∀ k < L, (f ^ m) y ≠ q i k) →
        (f' ^ d) y = (f ^ d) y := by
      intro y d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro h
        rw [pow_succ', Perm.mul_apply, ih (fun m hm => h m (by omega)), h2 _ (h d (by omega)),
          ← Perm.mul_apply, ← pow_succ']
    have h3 : ∀ i, f'.SameCycle (q i 0) (q (τ (moves w L i)) 0) := fun i => by
      have : (f' ^ (d (moves w L i) + L)) (q i 0) = q (τ (moves w L i)) 0 := by
        rw [pow_add, Perm.mul_apply, path' i L le_rfl, same _ _ (hav _), hd]
      rw [← this]; exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
    have h4 : ∀ m i, f'.SameCycle (q i 0) (q ((fun i => τ (moves w L i))^[m] i) 0) := by
      intro m
      induction m with
      | zero => exact fun i => Perm.SameCycle.refl _ _
      | succ m ih => intro i; rw [Function.iterate_succ_apply]; exact (h3 i).trans (ih _)
    have h5 : ∀ j, f'.SameCycle (q i0 0) (q j 0) := fun j => by
      obtain ⟨m, hm⟩ := htr j
      have := h4 m i0; rwa [hm] at this
    by_cases hin : ∀ i, ∀ k < L, y ≠ q i k
    · obtain ⟨d', j, h6, h7⟩ := H.entry hin hy
      have h8 := same y d' h7
      rw [h6] at h8
      refine (h5 j).trans ?_
      rw [← h8]; exact ((Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)).symm
    · push Not at hin
      obtain ⟨i, k, hk, rfl⟩ := hin
      obtain ⟨j, rfl⟩ := moves_surjective hw k i
      rw [← path' j k hk.le]
      exact (h5 j).trans ((Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _))

end Win

end Parallel
