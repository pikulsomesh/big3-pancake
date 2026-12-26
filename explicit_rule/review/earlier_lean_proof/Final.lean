import D5.S3.Combinatorics.Graph.PrefixReversal.NativeAllSizes
/-- Reverse the first k of the n+1 positions. -/
def flipPos (n k : ℕ) (i : Fin (n+1)) : ℕ := if i.val < k then k - 1 - i.val else i.val

open D5.S3.Combinatorics.Graph.PrefixReversalZeroStarComplement in
/-- The Big-3 conjecture with definitions restated here, derived from the other project's theorem. -/
theorem big3 (m : ℕ) (hm : 3 ≤ m) :
    ∃ A B C : Equiv.Perm (Fin (m+1)),
      (∀ i, (A i).val = flipPos m (m+1) i) ∧ (∀ i, (B i).val = flipPos m m i) ∧
      (∀ i, (C i).val = flipPos m (m-1) i) ∧
      ∃ v, ∃ w : (SimpleGraph.mulCayley ({A, B, C} : Set (Equiv.Perm (Fin (m+1))))).Walk v v,
        w.IsHamiltonianCycle := by
  refine ⟨a m, b m, c m, ?_, ?_, ?_,
    D5.S3.Combinatorics.Graph.PrefixReversal.NativeAllSizes.native_all_sizes_hamiltonian_cycle hm⟩
  · intro i; rw [a_apply]; simp [flipPos, Fin.val_rev, i.isLt]
  · intro i; rw [b_apply]; rfl
  · intro i; rw [c_apply]; simp only [flipPos]; split <;> omega
#print axioms big3
