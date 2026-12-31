import PairLine.Graph

/-! Matchings that miss one vertex, and trees that grow out of a set of vertices. -/

namespace PairLine

open Finset Classical

universe v
variable {V : Type v} [Fintype V] {Γ : SimpleGraph V}

/-- A connected vertex-transitive graph with an odd number of vertices has a matching that misses only
the vertex `t`. -/
theorem exists_near (hc : Γ.Connected) (htr : ∀ u v, ∃ φ : Γ ≃g Γ, φ u = v)
    (hodd : ¬ Even (Fintype.card V)) (t : V) :
    ∃ M : V → V, ∀ v, M (M v) = v ∧ (M v ≠ v → Γ.Adj v (M v)) ∧ (M v = v ↔ v = t) := by
  obtain ⟨f, hf⟩ := exists_max Γ
  have h0 : (fix f).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro h0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let σ : Function.End V := f
    have h1 : σ ^ 2 ^ 1 = 1 := by
      funext v; exact (hf.1 v).1
    have h2 := Equiv.Perm.card_fixedPoints_modEq h1
    have h3 : Fintype.card (Function.fixedPoints σ) = (fix f).card := by
      rw [fix, Fintype.card_subtype]; rfl
    rw [h3, h0, card_empty] at h2
    exact hodd (Nat.even_iff.2 h2)
  obtain ⟨w, hw⟩ := h0
  have hall := max_at htr hf hw
  obtain ⟨M, hM, ht⟩ := hall t
  refine ⟨M, fun v => ⟨(hM.1 v).1, (hM.1 v).2, fun h => ?_, fun h => h ▸ ht⟩⟩
  by_contra hv
  exact gallai hc hall _ t v rfl (fun e => hv e.symm) M hM ht h

/-- Trees that grow out of `W` and contain the matching `M`. -/
theorem exists_forest (hc : Γ.Connected) (W : Finset V) (hW : W.Nonempty) (M : V → V)
    (hM : ∀ v, M (M v) = v) (hadj : ∀ v, M v ≠ v → Γ.Adj v (M v)) (hfix : ∀ v, v ∉ W → M v ≠ v) :
    ∃ (par : V → V) (rk : V → ℕ), ∀ v, v ∉ W →
      Γ.Adj v (par v) ∧ rk (par v) < rk v ∧ (par v = M v ∨ (M v ∉ W ∧ par (M v) = v)) := by
  suffices h : ∀ n, ∀ U : Finset V, (univ \ U).card ≤ n → W ⊆ U → (∀ v ∈ U, M v ∈ U) →
      (∃ (par : V → V) (rk : V → ℕ), ∀ v ∈ U, v ∉ W → par v ∈ U ∧
        Γ.Adj v (par v) ∧ rk (par v) < rk v ∧ (par v = M v ∨ (M v ∉ W ∧ par (M v) = v))) →
      ∃ (par : V → V) (rk : V → ℕ), ∀ v, v ∉ W →
        Γ.Adj v (par v) ∧ rk (par v) < rk v ∧ (par v = M v ∨ (M v ∉ W ∧ par (M v) = v)) by
    refine h _ (W ∪ W.image M) le_rfl subset_union_left ?_
      ⟨M, fun v => if v ∈ W then 0 else 1, ?_⟩
    · intro v hv
      rcases mem_union.1 hv with hv | hv
      · exact mem_union_right _ (mem_image_of_mem M hv)
      · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
        rw [hM]; exact mem_union_left _ hw
    · intro v hv hvW
      obtain ⟨w, hw, rfl⟩ := mem_image.1 ((mem_union.1 hv).resolve_left hvW)
      exact ⟨by rw [hM]; exact mem_union_left _ hw, hadj _ (hfix _ hvW), by simp [hM, hw, hvW],
        Or.inl rfl⟩
  intro n
  induction n with
  | zero =>
    rintro U hU - - ⟨par, rk, h2⟩
    have hall : ∀ v, v ∈ U := fun v => by
      by_contra h
      have : v ∈ univ \ U := by simp [h]
      rw [card_eq_zero.1 (Nat.le_zero.1 hU)] at this
      simp at this
    exact ⟨par, rk, fun v hv => (h2 v (hall v) hv).2⟩
  | succ n ih =>
    rintro U hU hWU hUM ⟨par, rk, h2⟩
    by_cases hfull : ∃ v, v ∉ U
    · obtain ⟨u, huU, v, hvU, hvu⟩ : ∃ u ∈ U, ∃ v, v ∉ U ∧ Γ.Adj v u := by
        by_contra h
        push Not at h
        obtain ⟨v, hv⟩ := hfull
        obtain ⟨w, hw⟩ := hW
        have key : ∀ u w, Γ.Reachable u w → u ∈ U → w ∈ U := by
          rintro u w ⟨p⟩ hu
          induction p with
          | nil => exact hu
          | cons e _ ih => exact ih (by_contra fun h' => h _ hu _ h' e.symm)
        exact hv (key w v (hc.preconnected _ _) (hWU hw))
      have m2 := hM v
      have mU : M v ∉ U := fun h => hvU (by have := hUM _ h; rwa [m2] at this)
      have hvm : M v ≠ v := hfix v fun h => hvU (hWU h)
      set N := ∑ w ∈ U, rk w with hN
      have hle : ∀ w ∈ U, rk w ≤ N := fun w hw => single_le_sum (fun _ _ => Nat.zero_le _) hw
      refine ih (insert v (insert (M v) U)) ?_ (fun w hw => by simp [hWU hw]) ?_
        ⟨fun w => if w = v then u else if w = M v then v else par w,
          fun w => if w = v then N + 1 else if w = M v then N + 2 else rk w, ?_⟩
      · have : univ \ insert v (insert (M v) U) ⊂ univ \ U := by
          refine ⟨fun w hw => ?_, fun h => ?_⟩
          · simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hw ⊢; exact hw.2.2
          · have := h (show v ∈ univ \ U by simp [hvU])
            simp at this
        have := card_lt_card this
        omega
      · intro w hw
        simp only [mem_insert] at hw ⊢
        rcases hw with rfl | rfl | hw
        exacts [Or.inr (Or.inl rfl), Or.inl m2, Or.inr (Or.inr (hUM w hw))]
      · intro w hw hwr
        have uv : u ≠ v := fun e => hvU (e ▸ huU)
        have um : u ≠ M v := fun e => mU (e ▸ huU)
        simp only [mem_insert] at hw
        by_cases hwv : w = v
        · subst hwv
          simp only [ite_true, uv, um, ite_false, hvm]
          exact ⟨by simp [huU], hvu, Nat.lt_succ_of_le (hle u huU),
            Or.inr ⟨fun h => mU (hWU h), trivial⟩⟩
        by_cases hwm : w = M v
        · subst hwm
          simp only [hwv, ite_true, ite_false]
          exact ⟨by simp, (hadj v hvm).symm, by omega, Or.inl m2.symm⟩
        · have hwU : w ∈ U := (hw.resolve_left hwv).resolve_left hwm
          obtain ⟨q1, q2, q3, q4⟩ := h2 w hwU hwr
          have p1 : par w ≠ v := fun e => hvU (e ▸ q1)
          have p2 : par w ≠ M v := fun e => mU (e ▸ q1)
          have p3 : M w ≠ v := fun e => hvU (e ▸ hUM w hwU)
          have p4 : M w ≠ M v := fun e => mU (e ▸ hUM w hwU)
          simp only [hwv, hwm, p1, p2, p3, p4, ite_false]
          exact ⟨by simp [q1], q2, q3, q4⟩
    · push Not at hfull
      exact ⟨par, rk, fun v hv => (h2 v (hfull v) hv).2⟩

end PairLine
