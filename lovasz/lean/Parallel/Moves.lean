import Parallel.Steps

/-! The two steps themselves. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S U : Set C} {e : ℕ}

/-- The order of the old strands is given by an injective map. -/
lemma inj_of {ι : Type*} [Finite ι] {p : ι → C} {τ : ι → ι} (t1 : ∀ i, p i ∉ U → τ i = i)
    (t2 : ∀ i, p i ∈ U → p (τ i) ∈ U) (t3 : ∀ i j, p i ∈ U → p j ∈ U → ∃ m, τ^[m] i = j) :
    Function.Injective τ := by
  rw [Finite.injective_iff_surjective]
  intro j
  by_cases hj : p j ∈ U
  · obtain ⟨m, hm⟩ := t3 _ j (t2 j hj) hj
    exact ⟨τ^[m] j, by rw [← Function.iterate_succ_apply' τ m j, Function.iterate_succ_apply]; exact hm⟩
  · exact ⟨j, t1 j hj⟩

lemma okay_of {n : ℕ} {p : Fin n → C} {τ : Fin n → Fin n} (t1 : ∀ i, p i ∉ U → τ i = i)
    (t3 : ∀ i j, p i ∈ U → p j ∈ U → ∃ m, τ^[m] i = j) {o : Fin n} (ho : p o ∈ U) (i : Fin n) :
    okay τ o i = true := by
  unfold okay
  rw [Bool.or_eq_true, Bool.and_eq_true]
  by_cases hi : p i ∈ U
  · right
    have h1 := short τ (t3 o i ho hi)
    have h2 := short τ (t3 i o hi ho)
    rw [Fintype.card_fin] at h1 h2
    exact ⟨List.contains_iff_mem.2 h1, List.contains_iff_mem.2 h2⟩
  · left; exact decide_eq_true (t1 i hi)

/-- **One coset of `⟨x⟩`.** Of two opposite strands one is old and the other one is new. -/
theorem One.single [Finite C] (H : Hyp x r e) (G : One x r S U) (g : C)
    (free : ∀ s : Fin 4, ∀ k < 2 * e + 1, g * x ^ (s : ℕ) * r ^ k ∉ S) (o : Fin 4)
    (ho : g * x ^ (o : ℕ) ∈ U) (ho' : g * x ^ ((o + 2 : Fin 4) : ℕ) ∉ U) :
    ∃ S' U', One x r S' U' ∧ U ⊆ U' ∧ (∀ s : Fin 4, g * x ^ (s : ℕ) ∈ U') ∧
      ∀ y ∈ S', y ∈ S ∨ ∃ s : Fin 4, ∃ k < 2 * e + 1, y = g * x ^ (s : ℕ) * r ^ k := by
  have he := H.he
  have hm := H.hm
  obtain ⟨τ, t1, t2, t3, t4⟩ := G.step (fun s : Fin 4 => g * x ^ (s : ℕ)) (L := 2 * e + 1)
    (by omega) (by omega) (fun i j k h => H.sep h) free ⟨o, ho⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin 4, through (fun i => τ (i + j)) = true := by
    have := table4 (τ 0) (τ 1) (τ 2) (τ 3) o
    rw [vec4] at this
    refine this ?_ (t1 _ ho') (okay_of (p := fun s : Fin 4 => g * x ^ (s : ℕ)) t1 t3 ho)
    have h1 := short τ (t3 (τ o) o (t2 o ho) ho)
    rw [Fintype.card_fin] at h1
    exact List.contains_iff_mem.2 h1
  refine t4 (wone e j) (fun i k => k % e = 0 ∧ k / e < j) (wone_surj e j) ?_ ?_ ⟨0, ?_⟩
  · rintro i k ⟨h1, h2⟩
    have h3 : x * r ^ k = r ^ k * x := by
      obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero h1
      have := H.cen_pow 1 d; rwa [pow_one] at this
    refine ⟨?_, h1, h2⟩
    simp only [wone, h1, h2, and_self, ite_true]
    rw [H.next, mul_assoc _ (r ^ k), ← h3, ← mul_assoc]
  · intro i k h
    simp only [wone, h]; rfl
  · intro j'
    rw [wone_moves he]
    exact through_spec hj j'

/-- **Two cosets of `⟨x⟩` with a common line.** In the first one two opposite strands are old and the other two
are new; in the second one anything is allowed. -/
theorem One.double [Finite C] (H : Hyp x r e) {E : Subgroup C} (rE : r ∈ E) (xE : x ^ 2 ∈ E)
    (h1 : x ∉ E) (h2 : x * r * x ∉ E) (G : One x r S U) (g : C)
    (free : ∀ s : Fin 7, ∀ k < 3 * e + 2, g * arm x r s * r ^ k ∉ S)
    (h02 : g * arm x r 0 ∈ U ↔ g * arm x r 2 ∈ U) (h13 : g * arm x r 1 ∈ U ↔ g * arm x r 3 ∈ U)
    (h01 : ¬ (g * arm x r 0 ∈ U ↔ g * arm x r 1 ∈ U)) :
    ∃ S' U', One x r S' U' ∧ U ⊆ U' ∧ (∀ s : Fin 7, g * arm x r s ∈ U') ∧
      ∀ y ∈ S', y ∈ S ∨ ∃ s : Fin 7, ∃ k < 3 * e + 2, y = g * arm x r s * r ^ k := by
  have he0 := H.he
  have hm := H.hm
  have he : 1 < e := by
    rcases Nat.lt_or_ge 1 e with h | h
    · exact h
    · exfalso
      have he1 : e = 1 := by omega
      have hc := H.cen
      rw [he1, pow_one] at hc
      apply h2
      rw [hc, mul_assoc, ← pow_two]; exact mul_mem rE xE
  have old : ∃ i, g * arm x r i ∈ U := by
    by_cases h : g * arm x r 0 ∈ U
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩; tauto
  obtain ⟨τ, t1, t2, t3, t4⟩ := G.step (fun s : Fin 7 => g * arm x r s) (L := 3 * e + 2)
    (by omega) (by omega) (fun i j k h => H.sep7 rE xE h1 h2 g i j k h) free old

  have inj := inj_of t1 t2 t3
  have cont : ∀ i j, g * arm x r i ∈ U → g * arm x r j ∈ U → (List.iterate τ i 7).contains j = true := by
    intro i j hi hj
    have := short τ (t3 i j hi hj)
    rw [Fintype.card_fin] at this
    exact List.contains_iff_mem.2 this
  have ne_fix : ∀ i j, i ≠ j → g * arm x r i ∈ U → g * arm x r j ∈ U → τ i ≠ i := by
    intro i j hij hi hj h
    obtain ⟨m, hm⟩ := t3 i j hi hj
    rw [Function.iterate_fixed h] at hm
    exact hij hm
  have nc : ∀ (l : List (Fin 7)) (i : Fin 7), (∀ y ∈ l, i ≠ y) → l.contains i = false := by
    intro l i h
    rw [Bool.eq_false_iff]
    intro h'
    exact h i (List.contains_iff_mem.1 h') rfl
  have hs : solved τ = true := by
    by_cases h0 : g * arm x r 0 ∈ U
    · have i1 : g * arm x r 1 ∉ U := by tauto
      have i2 : g * arm x r 2 ∈ U := by tauto
      have i3 : g * arm x r 3 ∉ U := by tauto
      have f1 := t1 1 i1
      have f3 := t1 3 i3
      have hv : ![τ 0, 1, τ 2, 3, τ 4, τ 5, τ 6] = τ := by
        funext i; fin_cases i <;> first | rfl | exact f1.symm | exact f3.symm
      have n1 : ∀ i, i ≠ 1 → τ i ≠ 1 := fun i hi h => hi (inj (h.trans f1.symm))
      have n3 : ∀ i, i ≠ 3 → τ i ≠ 3 := fun i hi h => hi (inj (h.trans f3.symm))
      have n : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j hij h => hij (inj h)
      have := table7 (τ 0) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 _ (by decide), n3 _ (by decide), ne_fix 0 2 (by decide) h0 i2⟩))
        (τ 2) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 _ (by decide), n3 _ (by decide), ne_fix 2 0 (by decide) i2 h0, n _ _ (by decide)⟩))
        (τ 4) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 _ (by decide), n3 _ (by decide), n _ _ (by decide), n _ _ (by decide)⟩))
        (τ 5) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 _ (by decide), n3 _ (by decide), n _ _ (by decide), n _ _ (by decide),
            n _ _ (by decide)⟩))
        (τ 6) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n1 _ (by decide), n3 _ (by decide), n _ _ (by decide), n _ _ (by decide),
            n _ _ (by decide), n _ _ (by decide)⟩))
      rw [hv] at this
      exact this (cont _ _ h0 i2) (cont _ _ i2 h0) (okay_of t1 t3 h0 4) (okay_of t1 t3 h0 5)
        (okay_of t1 t3 h0 6)
    · have i1 : g * arm x r 1 ∈ U := by tauto
      have i2 : g * arm x r 2 ∉ U := by tauto
      have i3 : g * arm x r 3 ∈ U := by tauto
      have f0 := t1 0 h0
      have f2 := t1 2 i2
      have hv : ![0, τ 1, 2, τ 3, τ 4, τ 5, τ 6] = τ := by
        funext i; fin_cases i <;> first | rfl | exact f0.symm | exact f2.symm
      have n0 : ∀ i, i ≠ 0 → τ i ≠ 0 := fun i hi h => hi (inj (h.trans f0.symm))
      have n2 : ∀ i, i ≠ 2 → τ i ≠ 2 := fun i hi h => hi (inj (h.trans f2.symm))
      have n : ∀ i j, i ≠ j → τ i ≠ τ j := fun i j hij h => hij (inj h)
      have := table7' (τ 1) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n0 _ (by decide), n2 _ (by decide), ne_fix 1 3 (by decide) i1 i3⟩))
        (τ 3) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n0 _ (by decide), n2 _ (by decide), ne_fix 3 1 (by decide) i3 i1, n _ _ (by decide)⟩))
        (τ 4) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n0 _ (by decide), n2 _ (by decide), n _ _ (by decide), n _ _ (by decide)⟩))
        (τ 5) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n0 _ (by decide), n2 _ (by decide), n _ _ (by decide), n _ _ (by decide),
            n _ _ (by decide)⟩))
        (τ 6) (nc _ _ (by
          simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨n0 _ (by decide), n2 _ (by decide), n _ _ (by decide), n _ _ (by decide),
            n _ _ (by decide), n _ _ (by decide)⟩))
      rw [hv] at this
      exact this (cont _ _ i1 i3) (cont _ _ i3 i1) (okay_of t1 t3 i1 4) (okay_of t1 t3 i1 5)
        (okay_of t1 t3 i1 6)
  unfold solved at hs
  rw [List.any_eq_true] at hs
  obtain ⟨⟨m, n⟩, -, hmn⟩ := hs
  have x4 := H.x4
  have a0 : arm x r 0 = 1 := rfl
  have a1 : arm x r 1 = x := rfl
  have a2 : arm x r 2 = x ^ 2 := rfl
  have a3 : arm x r 3 = x ^ 3 := rfl
  have a4 : arm x r 4 = x * r * x * r⁻¹ := rfl
  have a5 : arm x r 5 = x * r * x ^ 2 * r⁻¹ := rfl
  have a6 : arm x r 6 = x * r * x ^ 3 * r⁻¹ := rfl
  have first : ∀ i : Fin 7, i ∈ ([0, 1, 2, 3] : List (Fin 7)) → arm x r i * x = arm x r (turn i) := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · show arm x r 0 * x = arm x r 1; rw [a0, a1, one_mul]
    · show arm x r 1 * x = arm x r 2; rw [a1, a2, pow_two]
    · show arm x r 2 * x = arm x r 3; rw [a2, a3, ← pow_succ]
    · show arm x r 3 * x = arm x r 0; rw [a3, a0, ← pow_succ, x4]
  have second : ∀ i : Fin 7, i ∈ ([1, 4, 5, 6] : List (Fin 7)) →
      arm x r i * r * x = arm x r (turn' i) * r := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · show arm x r 1 * r * x = arm x r 4 * r; rw [a1, a4, inv_mul_cancel_right]
    · show arm x r 4 * r * x = arm x r 5 * r
      rw [a4, a5, inv_mul_cancel_right, inv_mul_cancel_right, pow_two, ← mul_assoc]
    · show arm x r 5 * r * x = arm x r 6 * r
      rw [a5, a6, inv_mul_cancel_right, inv_mul_cancel_right, pow_succ x 2, ← mul_assoc]
    · show arm x r 6 * r * x = arm x r 1 * r
      rw [a6, a1, inv_mul_cancel_right, mul_assoc _ (x ^ 3), ← pow_succ, x4, mul_one]
  have m1 : ∀ i : Fin 7, i ∈ ([0, 1, 2, 3] : List (Fin 7)) → turn i ∈ ([0, 1, 2, 3] : List (Fin 7)) := by
    decide
  have m2 : ∀ i : Fin 7, i ∈ ([1, 4, 5, 6] : List (Fin 7)) → turn' i ∈ ([1, 4, 5, 6] : List (Fin 7)) := by
    decide
  have m3 : ∀ i : Fin 7, i ∉ ([0, 1, 2, 3] : List (Fin 7)) → turn i = i := by decide
  have m4 : ∀ i : Fin 7, i ∉ ([1, 4, 5, 6] : List (Fin 7)) → turn' i = i := by decide
  have comm : ∀ d, x * r ^ (e * d) = r ^ (e * d) * x := fun d => by
    have := H.cen_pow 1 d; rwa [pow_one] at this
  refine t4 (wtwo e m n) (fun i k => (k % e = 0 ∧ m.testBit (k / e) = true ∧ i ∈ ([0, 1, 2, 3] : List (Fin 7))) ∨
    (k % e = 1 ∧ n.testBit (k / e) = true ∧ i ∈ ([1, 4, 5, 6] : List (Fin 7)))) (wtwo_surj e m n) ?_ ?_ ⟨0, ?_⟩
  · rintro i k (⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩)
    · have hw : wtwo e m n k i = turn i := by simp [wtwo, q1, q2]
      rw [hw]
      refine ⟨?_, Or.inl ⟨q1, q2, m1 i q3⟩⟩
      obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero q1
      rw [mul_assoc _ (r ^ _), ← comm, ← mul_assoc, mul_assoc g, first i q3]
    · have hw : wtwo e m n k i = turn' i := by simp [wtwo, q1, q2]
      rw [hw]
      refine ⟨?_, Or.inr ⟨q1, q2, m2 i q3⟩⟩
      obtain ⟨d, hd⟩ : ∃ d, k = 1 + e * d := ⟨k / e, by
        have := Nat.mod_add_div k e; omega⟩
      rw [hd, pow_add, pow_one]
      calc g * arm x r i * (r * r ^ (e * d)) * x = g * (arm x r i * r * (r ^ (e * d) * x)) := by
            simp only [mul_assoc]
        _ = g * (arm x r i * r * x * r ^ (e * d)) := by rw [← comm]; simp only [mul_assoc]
        _ = g * arm x r (turn' i) * (r * r ^ (e * d)) := by rw [second i q3]; simp only [mul_assoc]
  · intro i k h
    unfold wtwo
    split
    · rename_i q
      exact m3 i fun h' => h (Or.inl ⟨q.1, q.2, h'⟩)
    · split
      · rename_i q
        exact m4 i fun h' => h (Or.inr ⟨q.1, q.2, h'⟩)
      · rfl
  · intro j
    rw [wtwo_moves he]
    exact through_spec hmn j

end Parallel
