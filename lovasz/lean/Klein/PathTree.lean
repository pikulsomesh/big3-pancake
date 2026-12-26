import Klein.Core

/-! The trees that are used: a path with at most one edge exchanged. Everything here is about
the numbers `0, …, n - 1`. -/

set_option linter.unusedSectionVars false

namespace Klein

/-- The only solution on a path with `m ≢ 2 (mod 3)` vertices is `0`. -/
lemma path_zero (m : ℕ) (hm : m % 3 ≠ 2) (Y : ℕ → ZMod 2)
    (h0 : 0 < m → Y 0 = if 1 < m then Y 1 else 0)
    (hs : ∀ k, k + 1 < m → Y (k + 1) = Y k + if k + 2 < m then Y (k + 2) else 0) :
    ∀ k < m, Y k = 0 := by
  have h2 := two
  have key : ∀ q, (3 * q < m → Y (3 * q) = Y 0) ∧ (3 * q + 1 < m → Y (3 * q + 1) = Y 0) ∧
      (3 * q + 2 < m → Y (3 * q + 2) = 0) := by
    intro q
    induction q with
    | zero =>
      have a1 : 0 + 1 < m → Y 1 = Y 0 := fun h => by
        have := h0 (by omega); rw [ite_eq_left (by omega)] at this; exact this.symm
      refine ⟨fun _ => rfl, a1, fun h => ?_⟩
      have := hs 0 (by omega)
      rw [ite_eq_left (by omega), zero_add, a1 (by omega)] at this
      simpa using this
    | succ q ih =>
      obtain ⟨i0, i1, i2⟩ := ih
      have a0 : 3 * (q + 1) < m → Y (3 * (q + 1)) = Y 0 := fun h => by
        have := hs (3 * q + 1) (by omega)
        rw [ite_eq_left (by omega), i1 (by omega), i2 (by omega)] at this
        rw [show 3 * (q + 1) = 3 * q + 1 + 2 by ring]
        calc Y (3 * q + 1 + 2) = (Y 0 + Y 0) + Y (3 * q + 1 + 2) := by rw [h2, zero_add]
          _ = Y 0 := by rw [add_assoc, ← this, add_zero]
      have a1 : 3 * (q + 1) + 1 < m → Y (3 * (q + 1) + 1) = Y 0 := fun h => by
        have := hs (3 * q + 2) (by omega)
        rw [ite_eq_left (by omega), i2 (by omega), zero_add] at this
        rw [show 3 * (q + 1) + 1 = 3 * q + 2 + 2 by ring, ← this, ← a0 (by omega)]; rfl
      refine ⟨a0, a1, fun h => ?_⟩
      have := hs (3 * (q + 1)) (by omega)
      rw [ite_eq_left (by omega), a0 (by omega), a1 (by omega)] at this
      simpa using this
  have hz : 0 < m → Y 0 = 0 := by
    intro h
    obtain ⟨q, hq⟩ : ∃ q, m = 3 * q + 3 ∨ m = 3 * q + 1 := ⟨(m - 1) / 3, by omega⟩
    rcases hq with rfl | rfl
    · have := hs (3 * q + 1) (by omega)
      rw [ite_eq_right (by omega), add_zero, (key q).2.2 (by omega), (key q).2.1 (by omega)] at this
      exact this.symm
    · rcases q with _ | q
      · have := h0 h; rwa [ite_eq_right (by omega)] at this
      · have := hs (3 * q + 2) (by omega)
        rw [ite_eq_right (by omega), add_zero, (key q).2.2 (by omega)] at this
        rw [← (key (q + 1)).1 (by omega)]; exact this
  intro k hk
  have := key (k / 3)
  have hd := Nat.div_add_mod k 3
  have h0' := hz (by omega)
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with h | h | h
  · rw [show k = 3 * (k / 3) by omega, this.1 (by omega), h0']
  · rw [show k = 3 * (k / 3) + 1 by omega, this.2.1 (by omega), h0']
  · rw [show k = 3 * (k / 3) + 2 by omega, this.2.2 (by omega)]

/-- An abstract tree on `0, …, n - 1` with edges `{σ i, τ i}`, `i < n - 1`. -/
structure NTree (n : ℕ) (σ τ : ℕ → ℕ) : Prop where
  lts : ∀ i < n - 1, σ i < n
  ltt : ∀ i < n - 1, τ i < n
  simple : ∀ i < n - 1, ∀ j < n - 1, (σ i = σ j ∧ τ i = τ j) ∨ (σ i = τ j ∧ τ i = σ j) → i = j
  acyclic : ∀ δ : ℕ → ZMod 2, (∀ k < n, ∑ i ∈ Finset.range (n - 1), ((if σ i = k then δ i else 0) +
    if τ i = k then δ i else 0) = 0) → ∀ i < n - 1, δ i = 0
  nonsing : ∀ X : ℕ → ZMod 2, (∀ k < n, X k = ∑ i ∈ Finset.range (n - 1),
    ((if σ i = k then X (τ i) else 0) + if τ i = k then X (σ i) else 0)) → ∀ k < n, X k = 0
  conn : ∀ X : ℕ → ZMod 2, (∀ i < n - 1, X (σ i) = X (τ i)) → ∀ k < n, X k = X 0

/-- Sum of the terms of a path at the vertex `k`. -/
lemma path_sum (N k : ℕ) (F F' : ℕ → ZMod 2) :
    ∑ i ∈ Finset.range N, ((if i = k then F i else 0) + if i + 1 = k then F' i else 0) =
    (if k < N then F k else 0) + if 1 ≤ k ∧ k ≤ N then F' (k - 1) else 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  congr 1
  · simp
  · rcases k with _ | k
    · simp
    · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Finset.mem_range]
      simp

/-- The same with the edge number `e` replaced by `{p, q}`. -/
lemma path_sum' (N e p q k : ℕ) (he : e < N) (F F' : ℕ → ZMod 2) :
    ∑ i ∈ Finset.range N, ((if (if i = e then p else i) = k then F i else 0) +
      if (if i = e then q else i + 1) = k then F' i else 0) =
    ((if k < N ∧ k ≠ e then F k else 0) + if 1 ≤ k ∧ k ≤ N ∧ k ≠ e + 1 then F' (k - 1) else 0) +
      ((if p = k then F e else 0) + if q = k then F' e else 0) := by
  have h := path_sum N k (fun i => if i = e then 0 else F i) (fun i => if i = e then 0 else F' i)
  have h1 : ∑ i ∈ Finset.range N, ((if (if i = e then p else i) = k then F i else 0) +
      if (if i = e then q else i + 1) = k then F' i else 0) =
      ∑ i ∈ Finset.range N, (((if i = k then (if i = e then 0 else F i) else 0) +
        if i + 1 = k then (if i = e then 0 else F' i) else 0) +
        if i = e then ((if p = k then F e else 0) + if q = k then F' e else 0) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = e
    · subst hi; simp
    · simp [hi]
  rw [h1, Finset.sum_add_distrib, h, Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 he)]
  congr 1
  congr 1
  · by_cases h1 : k < N <;> by_cases h2 : k = e <;> simp [h1, h2]
  · by_cases h1 : 1 ≤ k ∧ k ≤ N
    · by_cases h2 : k = e + 1
      · subst h2; simp
      · have : k - 1 ≠ e := by omega
        simp [h1, h2, this]
    · rw [ite_eq_right h1, ite_eq_right (by tauto)]

lemma ntree_path (n : ℕ) (hn : n % 3 ≠ 2) : NTree n (fun i => i) (fun i => i + 1) where
  lts i hi := by omega
  ltt i hi := by omega
  simple i _ j _ h := by omega
  acyclic δ h := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := h 0 (by omega)
      rw [path_sum] at this
      simpa [hi] using this
    | succ i ih =>
      intro hi
      have := h (i + 1) (by omega)
      rw [path_sum, ite_eq_left hi, ite_eq_left (by omega), Nat.add_sub_cancel, ih (by omega), add_zero] at this
      exact this
  nonsing X h := by
    refine path_zero n hn X (fun h0 => ?_) (fun k hk => ?_)
    · have := h 0 h0
      rw [path_sum] at this
      rw [this]
      by_cases h1 : 1 < n
      · simp [h1, show 0 < n - 1 by omega]
      · simp [h1, show ¬ 0 < n - 1 by omega]
    · have := h (k + 1) hk
      rw [path_sum] at this
      rw [this, add_comm]
      congr 1
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel]
      · by_cases h1 : k + 2 < n
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]
  conn X h := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => intro hk; rw [← h k (by omega)]; exact ih (by omega)

/-- The third vertex is joined to the first one. -/
lemma ntree_first (n : ℕ) (hn : n % 3 = 2) (h5 : 5 ≤ n) :
    NTree n (fun i => if i = 0 then 0 else i) (fun i => if i = 0 then 2 else i + 1) where
  lts i hi := by split_ifs <;> omega
  ltt i hi := by split_ifs <;> omega
  simple i _ j _ h := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · exact hi.trans hj.symm
      · simp only [hi, hj, ite_true, ite_false] at h; omega
    · by_cases hj : j = 0
      · simp only [hi, hj, ite_true, ite_false, false_and, false_or] at h; omega
      · simp only [hi, hj, ite_false] at h; omega
  acyclic δ h := by
    have h0 : δ 0 = 0 := by
      have := h 0 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this; simpa using this
    have h1 : δ 1 = 0 := by
      have := h 1 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this
      simpa [show 1 < n - 1 by omega] using this
    have h2 : δ 2 = 0 := by
      have := h 2 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this
      simpa [show 2 < n - 1 by omega, show 2 ≤ n - 1 by omega, h0, h1] using this
    have h3 : ∀ i, i + 2 < n - 1 → δ (i + 2) = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => h2
      | succ i ih =>
        intro hi
        have := h (i + 3) (by omega)
        rw [path_sum' _ _ _ _ _ (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), show i + 3 - 1 = i + 2 by omega,
          ih (by omega)] at this
        simpa using this
    intro i hi
    rcases i with _ | _ | i
    exacts [h0, h1, h3 i hi]
  nonsing X h := by
    have h0 : X 0 = X 2 := by
      have := h 0 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this; simpa using this
    have h1 : X 1 = X 2 := by
      have := h 1 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this
      simpa [show 1 < n - 1 by omega] using this
    have h2 : X 2 = X 3 := by
      have := h 2 (by omega); rw [path_sum' _ _ _ _ _ (by omega)] at this
      simp [show 2 < n - 1 by omega, show 2 ≤ n - 1 by omega, h0, h1] at this
      calc X 2 = (X 3 + X 2) + X 2 := by rw [this, zero_add]
        _ = X 3 := by rw [add_assoc, two, add_zero]
    have h3 := path_zero (n - 2) (by omega) (fun i => X (i + 2))
      (fun _ => by rw [ite_eq_left (by omega)]; exact h2) (fun k hk => by
        have := h (k + 3) (by omega)
        rw [path_sum' _ _ _ _ _ (by omega)] at this
        simp only [show ¬ (0 = k + 3) by omega, show ¬ (2 = k + 3) by omega, ite_false, add_zero,
          show k + 3 ≠ 0 by omega, show k + 3 ≠ 0 + 1 by omega, ne_eq, not_false_eq_true, and_true,
          show 1 ≤ k + 3 ∧ k + 3 ≤ n - 1 by omega, and_self, ite_true, show k + 3 - 1 = k + 2 by omega] at this
        show X (k + 3) = X (k + 2) + _
        rw [this, add_comm]
        congr 1
        by_cases h1 : k + 3 < n - 1
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)])
    have h20 : X 2 = 0 := h3 0 (by omega)
    intro k hk
    rcases k with _ | _ | k
    · rw [h0, h20]
    · rw [zero_add, h1, h20]
    · exact h3 k (by omega)
  conn X h := by
    have e0 : X 0 = X 2 := by simpa using h 0 (by omega)
    have e1 : X 1 = X 2 := by simpa using h 1 (by omega)
    have h3 : ∀ i, i + 2 < n → X (i + 2) = X 0 := by
      intro i
      induction i with
      | zero => exact fun _ => e0.symm
      | succ i ih =>
        intro hi
        have := h (i + 2) (by omega)
        simp only [show i + 2 ≠ 0 by omega, ite_false] at this
        rw [show i + 1 + 2 = i + 2 + 1 by ring, ← this, ih (by omega)]
    intro k hk
    rcases k with _ | _ | k
    exacts [rfl, by rw [zero_add, e1, e0], h3 k hk]

/-- The third vertex is joined to vertex number `j ≥ 4`. -/
lemma ntree_later (n j : ℕ) (hn : n % 3 = 2) (hj : 4 ≤ j) (hjn : j < n) :
    NTree n (fun i => if i = 3 then 2 else i) (fun i => if i = 3 then j else i + 1) where
  lts i hi := by split_ifs <;> omega
  ltt i hi := by split_ifs <;> omega
  simple i _ j _ h := by split_ifs at h <;> omega
  acyclic δ h := by
    have g := fun k hk => (path_sum' (n - 1) 3 2 j k (by omega) δ δ).symm.trans (h k hk)
    have h0 : δ 0 = 0 := by
      simpa [show 0 < n - 1 by omega, show j ≠ 0 by omega] using g 0 (by omega)
    have h1 : δ 1 = 0 := by
      simpa [show 1 < n - 1 by omega, show 1 ≤ n - 1 by omega, show j ≠ 1 by omega, h0] using g 1 (by omega)
    have h2 : δ 2 = 0 := by
      simpa [show 3 ≤ n - 1 by omega, show j ≠ 3 by omega] using g 3 (by omega)
    have h3 : δ 3 = 0 := by
      simpa [show 2 < n - 1 by omega, show 2 ≤ n - 1 by omega, show j ≠ 2 by omega, h1, h2] using g 2 (by omega)
    have h4 : ∀ i, i + 3 < n - 1 → δ (i + 3) = 0 := by
      intro i
      induction i with
      | zero => exact fun _ => h3
      | succ i ih =>
        intro hi
        have := g (i + 4) (by omega)
        rw [ite_eq_left (by omega), ite_eq_right (show ¬ (2 = i + 4) by omega),
          show i + 4 - 1 = i + 3 by omega, ih (by omega), h3] at this
        simpa using this
    intro i hi
    rcases i with _ | _ | _ | i
    exacts [h0, h1, h2, h4 i hi]
  nonsing X h := by
    have g := fun k hk => (h k hk).trans (path_sum' (n - 1) 3 2 j k (by omega)
      (fun i => X (if i = 3 then j else i + 1)) (fun i => X (if i = 3 then 2 else i)))
    have h0 : X 0 = X 1 := by
      simpa [show 0 < n - 1 by omega, show j ≠ 0 by omega] using g 0 (by omega)
    have h1 : X 1 = X 2 + X 0 := by
      simpa [show 1 < n - 1 by omega, show 1 ≤ n - 1 by omega, show j ≠ 1 by omega] using g 1 (by omega)
    have h2 : X 2 = 0 := by rw [h0] at h1; simpa using h1
    have h3 : X 3 = 0 := by
      have := g 3 (by omega)
      simpa [show 3 ≤ n - 1 by omega, show j ≠ 3 by omega, h2] using this
    have h4 : X 1 = X j := by
      have := g 2 (by omega)
      simp [show 2 < n - 1 by omega, show 2 ≤ n - 1 by omega, show j ≠ 2 by omega, h2, h3] at this
      calc X 1 = X 1 + (X j + X j) := by rw [two, add_zero]
        _ = (X 1 + X j) + X j := by ring
        _ = X j := by rw [← this, zero_add]
    have h5 := path_zero (n - 4) (by omega) (fun i => X (i + 4))
      (fun _ => by
        have := g 4 (by omega)
        simp only [↓reduceIte, h2, ite_self, add_zero, show ¬ (2 = 4) by omega, ne_eq, not_true,
          and_false, show (4 : ℕ) ≠ 3 by omega, not_false_eq_true, and_true, show 3 + 1 = 4 by rfl,
          show (4 : ℕ) + 1 = 5 by rfl] at this
        show X 4 = _
        rw [this]
        by_cases h1 : 4 < n - 1
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)]) (fun k hk => by
        have := g (k + 5) (by omega)
        rw [ite_eq_right (show ¬ (2 = k + 5) by omega)] at this
        simp only [↓reduceIte, h2, ite_self, add_zero,
          show k + 5 ≠ 3 by omega, show k + 5 ≠ 3 + 1 by omega, ne_eq, not_false_eq_true, and_true,
          show 1 ≤ k + 5 ∧ k + 5 ≤ n - 1 by omega, and_self, show k + 5 - 1 = k + 4 by omega,
          show ¬ (k + 4 = 3) by omega] at this
        show X (k + 5) = X (k + 4) + _
        rw [this, add_comm]
        congr 1
        by_cases h1 : k + 5 < n - 1
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1, ite_eq_right (by omega)])
    have hj0 : X j = 0 := by
      have := h5 (j - 4) (by omega)
      rwa [show j - 4 + 4 = j by omega] at this
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · rw [h0, h4, hj0]
    · rw [zero_add, h4, hj0]
    · exact h2
    · exact h3
    · exact h5 k (by omega)
  conn X h := by
    have e0 : X 0 = X 1 := by simpa using h 0 (by omega)
    have e1 : X 1 = X 2 := by simpa using h 1 (by omega)
    have e2 : X 2 = X 3 := by simpa using h 2 (by omega)
    have e3 : X 2 = X j := by simpa using h 3 (by omega)
    have h3 : ∀ i, i + 4 < n → X (i + 4) = X 4 := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        have := h (i + 4) (by omega)
        simp only [show i + 4 ≠ 3 by omega, ite_false] at this
        rw [show i + 1 + 4 = i + 4 + 1 by ring, ← this, ih (by omega)]
    have h4 := h3 (j - 4) (by omega)
    rw [show j - 4 + 4 = j by omega] at h4
    intro k hk
    rcases k with _ | _ | _ | _ | k
    · rfl
    · rw [zero_add, e0]
    · rw [e0, e1]
    · rw [e0, e1, e2]
    · rw [h3 k hk, ← h4, ← e3, e0, e1]

end Klein
