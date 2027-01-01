import PairLine.Pick

/-! Matchings that miss different points, and odd rings. -/

namespace PairLine

open Classical Equiv

/-- Two matchings that miss different vertices `r` and `w` are joined by an alternating path. -/
theorem path_ring {V : Type*} [Finite V] {M N : V → V} (MM : ∀ v, M (M v) = v) (NN : ∀ v, N (N v) = v) {r w : V}
    (hM : ∀ v, M v = v ↔ v = r) (hN : ∀ v, N v = v ↔ v = w) (hrw : r ≠ w) :
    ∃ (s : ℕ) (v : ℕ → V), 1 ≤ s ∧ v 0 = r ∧ v (2 * s) = w ∧
      (∀ i, i % 2 = 0 → v (i + 1) = N (v i)) ∧ (∀ i, i % 2 = 1 → v (i + 1) = M (v i)) ∧
      (∀ i j, i ≤ 2 * s → j ≤ 2 * s → v i = v j → i = j) ∧
      (∀ i, i ≤ 2 * s → ∃ j, j ≤ 2 * s ∧ M (v i) = v j) ∧ ∀ i, i ≤ 2 * s → ∃ j, j ≤ 2 * s ∧ N (v i) = v j := by
  let m : Equiv.Perm V := ⟨M, M, MM, MM⟩
  let n : Equiv.Perm V := ⟨N, N, NN, NN⟩
  have mm : m * m = 1 := by ext v; exact MM v
  have nn : n * n = 1 := by ext v; exact NN v
  set σ := m * n with hσ
  have mr : m r = r := (hM r).2 rfl
  have mi : m⁻¹ = m := inv_eq_of_mul_eq_one_left mm
  have ni : n⁻¹ = n := inv_eq_of_mul_eq_one_left nn
  have cj : m * σ * m⁻¹ = σ⁻¹ := by
    rw [hσ, mul_inv_rev, mi, ni, ← mul_assoc, mm, one_mul]
  have mz : ∀ i : ℤ, m ((σ ^ i) r) = (σ ^ (-i)) r := fun i => by
    have h1 : m * σ ^ i * m⁻¹ = σ ^ (-i) := by rw [← conj_zpow, cj, inv_zpow, zpow_neg]
    have := congrArg (fun e : Equiv.Perm V => e r) h1
    simp only [Equiv.Perm.mul_apply, mi, mr] at this
    exact this
  have nz : ∀ i : ℤ, n ((σ ^ i) r) = (σ ^ (-i - 1)) r := fun i => by
    have h1 : n = m * σ := by rw [hσ, ← mul_assoc, mm, one_mul]
    have h2 : n ((σ ^ i) r) = m ((σ ^ (i + 1)) r) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, h1, Equiv.Perm.mul_apply]
    rw [h2, mz]; congr 2; ring
  -- the length of the orbit
  set L := Function.minimalPeriod σ r with hL
  have L0 : 0 < L := Function.minimalPeriod_pos_of_mem_periodicPts
    ((Function.Injective.mem_periodicPts σ.injective) r)
  have eqv : ∀ i j : ℤ, (σ ^ i) r = (σ ^ j) r ↔ (L : ℤ) ∣ j - i := fun i j => by
    have h1 : (σ ^ i) r = (σ ^ j) r ↔ (σ ^ (j - i)) r = r := by
      rw [sub_eq_neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg, Equiv.Perm.inv_eq_iff_eq, eq_comm]
    rw [h1]
    exact MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := r)
  have sr : ∀ i : ℤ, (L : ℤ) ∣ i ↔ (σ ^ i) r = r := fun i => by
    have := eqv 0 i
    rw [zpow_zero, Equiv.Perm.one_apply, sub_zero] at this
    rw [← this, eq_comm]
  obtain ⟨s, hs⟩ : ∃ s, L = 2 * s + 1 := by
    by_contra h
    obtain ⟨l, hl⟩ : ∃ l, L = 2 * l := ⟨L / 2, by
      by_contra h'; exact h ⟨L / 2, by omega⟩⟩
    have h1 : m ((σ ^ (l : ℤ)) r) = (σ ^ (l : ℤ)) r := by
      rw [mz, eqv]; exact ⟨1, by rw [hl]; push_cast; ring⟩
    have h2 := (sr l).2 ((hM _).1 h1)
    have := Int.le_of_dvd (by omega) h2
    omega
  have sw : (σ ^ (s : ℤ)) r = w := by
    refine (hN _).1 ?_
    change n _ = _
    rw [nz, eqv]; exact ⟨1, by rw [hs]; push_cast; ring⟩
  have s1 : 1 ≤ s := by
    by_contra h
    have : s = 0 := by omega
    rw [this] at sw
    exact hrw sw
  let e : ℕ → ℤ := fun i => if i % 2 = 0 then i / 2 else - (i / 2 : ℕ) - 1
  have fixr : ∀ i : ℤ, ¬ (L : ℤ) ∣ i → M ((σ ^ i) r) ≠ (σ ^ i) r := fun i hi h =>
    hi ((sr i).2 ((hM _).1 h))
  have nd : ∀ k : ℤ, k ≠ 0 → -L < k → k < L → ¬ (L : ℤ) ∣ k := fun k h0 h1 h2 h => by
    rcases lt_or_gt_of_ne h0 with h3 | h3
    · have := Int.le_of_dvd (by omega) ((dvd_neg).2 h); omega
    · have := Int.le_of_dvd h3 h; omega
  have ev : ∀ i, i % 2 = 0 → e i = (i / 2 : ℕ) := fun i h => by simp only [e, ite_eq_left h]; push_cast; rfl
  have od : ∀ i, i % 2 = 1 → e i = - (i / 2 : ℕ) - 1 := fun i h => by
    simp only [e, ite_eq_right (show ¬ i % 2 = 0 by omega)]
  have st0 : ∀ i, i % 2 = 0 → (σ ^ e (i + 1)) r = N ((σ ^ e i) r) := by
    intro i h
    change _ = n _
    rw [nz, od _ (by omega), ev _ h]; congr 3; omega
  have st1 : ∀ i, i % 2 = 1 → (σ ^ e (i + 1)) r = M ((σ ^ e i) r) := by
    intro i h
    change _ = m _
    rw [mz, ev _ (by omega), od _ h]; congr 2; omega
  have e0 : (σ ^ e 0) r = r := by simp [e]
  have e2 : (σ ^ e (2 * s)) r = w := by rw [ev _ (by omega), show 2 * s / 2 = s by omega, sw]
  refine ⟨s, fun i => (σ ^ e i) r, s1, e0, e2, st0, st1, fun i j hi hj h => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have h := (eqv _ _).1 h
    by_contra hij
    revert h
    rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;>
      [rw [ev _ h1, ev _ h2]; rw [ev _ h1, od _ h2]; rw [od _ h1, ev _ h2]; rw [od _ h1, od _ h2]] <;>
      exact nd _ (by omega) (by omega) (by omega)
  · by_cases h0 : i = 0
    · exact ⟨0, by omega, by subst h0; simp only [e0]; exact mr⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · refine ⟨i - 1, by omega, ?_⟩
      have := st1 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      simp only [this, MM]
    · exact ⟨i + 1, by omega, (st1 i h).symm⟩
  · by_cases h0 : i = 2 * s
    · exact ⟨2 * s, le_rfl, by subst h0; simp only [e2]; exact (hN w).2 rfl⟩
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · exact ⟨i + 1, by omega, (st0 i h).symm⟩
    · refine ⟨i - 1, by omega, ?_⟩
      have := st0 (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      simp only [this, NN]

variable {X Q : Type*} [Fintype X] [Fintype Q] {ι : Q → Q} {π : Q → X}

/-- An odd ring. The matching `m` misses its first point and maps the others to each other. -/
structure OddRing (ι : Q → Q) (π : Q → X) (ε : Q → ZMod 2) (m : X → Option Q) (s : ℕ) (u : ℕ → X)
    (d : ℕ → Q) : Prop where
  one : 1 ≤ s
  miss : Miss ι π (u 0) m
  st : ∀ i, i ≤ 2 * s → π (d i) = u i
  nx : ∀ i, i < 2 * s → π (ι (d i)) = u (i + 1)
  nl : π (ι (d (2 * s))) = u 0
  inj : ∀ i j, i ≤ 2 * s → j ≤ 2 * s → u i = u j → i = j
  pres : ∀ i, i ≤ 2 * s → ∃ j, j ≤ 2 * s ∧ mate ι π m (u i) = u j
  odd : ∑ i ∈ Finset.range (2 * s + 1), ε (d i) = 1

/-- If every point can be missed, the signs `ε` of the edges come from signs of the points, or there is an
odd ring of sign 1. -/
theorem odd_or_even (D : Darts ι π) (ε : Q → ZMod 2) (hε : ∀ q, ε (ι q) = ε q)
    (h : ∀ x, ∃ m, Miss ι π x m) :
    (∃ δ : X → ZMod 2, ∀ q, ε q = δ (π q) + δ (π (ι q))) ∨ ∃ m s u d, OddRing ι π ε m s u d := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hno, hring⟩ := hno
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  choose m hm l using fun x => exists_light (Miss ι π x) (h x)
  -- half of every edge
  let o : X → ℕ := fun x => Fintype.equivFin X x
  have oi : ∀ x y, o x = o y → x = y := fun x y h => (Fintype.equivFin X).injective (Fin.ext h)
  let γ : Q → ZMod 2 := fun q => if o (π q) < o (π (ι q)) then ε q else 0
  have hγ : ∀ q, γ q + γ (ι q) = ε q := by
    intro q
    simp only [γ, D.inv, hε]
    rcases lt_trichotomy (o (π q)) (o (π (ι q))) with h | h | h
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero]
    · exact absurd (oi _ _ h).symm (D.ne q)
    · rw [ite_eq_right (by omega), ite_eq_left h, zero_add]
  apply hno
  refine ⟨fun x => ∑ v, (m x v).elim 0 γ, fun q => ?_⟩
  set x := π q with hx
  set y := π (ι q) with hy
  have xy : x ≠ y := (D.ne q).symm
  have fixm : ∀ x v, mate ι π (m x) v = v ↔ v = x := fun x v =>
    ⟨mate_eq D (hm x), fun h => by rw [h]; exact mate_t D (hm x)⟩
  obtain ⟨s, u, s1, u0, ul, e0, e1, inj, p1, p2⟩ := path_ring (mate_mate D (hm x)) (mate_mate D (hm y))
    (fixm x) (fixm y) xy
  have uy : ∀ i, i < 2 * s → u i ≠ y := fun i hi h => by
    have := inj i (2 * s) (by omega) le_rfl (h.trans ul.symm); omega
  have ux : ∀ i, 0 < i → i ≤ 2 * s → u i ≠ x := fun i hi hi' h => by
    have := inj i 0 hi' (by omega) (h.trans u0.symm); omega
  have ed : ∀ i, ∃ r, i < 2 * s → (if i % 2 = 0 then m y (u i) else m x (u i)) = some r := by
    intro i
    by_cases hi : i < 2 * s
    · split_ifs with h
      · obtain ⟨r, hr⟩ := ex_dart D (hm y) (uy i hi); exact ⟨r, fun _ => hr⟩
      · obtain ⟨r, hr⟩ := ex_dart D (hm x) (ux i (by omega) hi.le); exact ⟨r, fun _ => hr⟩
    · exact ⟨q, fun h => absurd h hi⟩
  choose d' hd' using ed
  have d1 : ∀ i, i < 2 * s → i % 2 = 0 → m y (u i) = some (d' i) := fun i hi h => by
    have := hd' i hi; rwa [ite_eq_left h] at this
  have d2 : ∀ i, i < 2 * s → i % 2 = 1 → m x (u i) = some (d' i) := fun i hi h => by
    have := hd' i hi; rwa [ite_eq_right (by omega)] at this
  have st : ∀ i, i < 2 * s → π (d' i) = u i := fun i hi => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    exacts [(hm y).start _ _ (d1 i hi h), (hm x).start _ _ (d2 i hi h)]
  have nx : ∀ i, i < 2 * s → π (ι (d' i)) = u (i + 1) := fun i hi => by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [e0 i h, mate_some D (d1 i hi h)]
    · rw [e1 i h, mate_some D (d2 i hi h)]
  -- the sign of the path
  have sgn : ∑ i ∈ Finset.range (2 * s), ε (d' i) = ε q := by
    by_contra hne
    refine hring ⟨m x, s, u, fun i => if i < 2 * s then d' i else ι q, s1, by rw [u0]; exact hm x, ?_, ?_, ?_,
      inj, p1, ?_⟩
    · intro i hi
      by_cases h : i < 2 * s
      · simp only [h, ite_true]; exact st i h
      · simp only [h, ite_false]; rw [show i = 2 * s by omega, ul]
    · intro i hi; simp only [hi, ite_true]; exact nx i hi
    · simp only [lt_irrefl, ite_false, D.inv]; exact u0.symm
    · rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ite_false, hε]
      rw [Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (Finset.mem_range.1 hi)]]
      generalize ∑ i ∈ Finset.range (2 * s), ε (d' i) = A at hne ⊢
      generalize ε q = B at hne ⊢
      revert A B; decide
  -- outside the path the two matchings agree
  let K : Set X := {v | ∀ i, i ≤ 2 * s → u i ≠ v}
  have ag : ∀ v ∈ K, m x v = m y v := by
    have K1 : ∀ v ∈ K, mate ι π (m x) v ∈ K := fun v hv i hi h => by
      obtain ⟨j, hj, h'⟩ := p1 i hi
      exact hv j hj (by rw [← h', h, mate_mate D (hm x)])
    have K2 : ∀ v ∈ K, mate ι π (m y) v ∈ K := fun v hv i hi h => by
      obtain ⟨j, hj, h'⟩ := p2 i hi
      exact hv j hj (by rw [← h', h, mate_mate D (hm y)])
    have k1 : x ∉ K := fun h => h 0 (by omega) u0
    have k2 : y ∉ K := fun h => h _ le_rfl ul
    exact agree (hm x) (hm y) k1 (l x _ (splice D (hm x) (hm y) K1 K2 k1 k2))
      (l y _ (splice D (hm y) (hm x) K2 K1 k2 k1))
  rw [← sgn]
  have sum1 : ∀ v ∉ K, ∃ i, i ∈ Finset.range (2 * s + 1) ∧ u i = v := fun v hv => by
    by_contra h
    push Not at h
    exact hv fun i hi => h i (Finset.mem_range.2 (by omega))
  rw [← Finset.sum_add_distrib]
  have e2 : ∑ v, ((m x v).elim 0 γ + (m y v).elim 0 γ) =
      ∑ i ∈ Finset.range (2 * s + 1), ((m x (u i)).elim 0 γ + (m y (u i)).elim 0 γ) := by
    rw [← Finset.sum_image (s := Finset.range (2 * s + 1)) (g := u)
      (f := fun v => (m x v).elim 0 γ + (m y v).elim 0 γ) fun i hi j hj h => inj i j
        (by have := Finset.mem_range.1 (Finset.mem_coe.1 hi); omega)
        (by have := Finset.mem_range.1 (Finset.mem_coe.1 hj); omega) h]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_
    have : v ∈ K := by
      by_contra h
      exact hv (Finset.mem_image.2 (sum1 v h))
    rw [ag v this]; exact CharTwo.add_self_eq_zero _
  rw [e2]
  -- both ends of every edge of the path
  have key : ∀ n, n < 2 * s → ∑ i ∈ Finset.range (n + 1), ((m x (u i)).elim 0 γ + (m y (u i)).elim 0 γ) =
      ∑ i ∈ Finset.range n, ε (d' i) + γ (d' n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero, d1 0 hn rfl, u0,
        ((hm x).none_iff x).2 rfl]
      simp
    | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, ← hγ (d' n)]
      have : (m x (u (n + 1))).elim 0 γ + (m y (u (n + 1))).elim 0 γ = γ (ι (d' n)) + γ (d' (n + 1)) := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h
        · have h1 := (hm y).back _ _ (d1 n (by omega) h)
          rw [nx n (by omega)] at h1
          rw [h1, d2 (n + 1) hn (by omega)]; exact add_comm _ _
        · have h1 := (hm x).back _ _ (d2 n (by omega) h)
          rw [nx n (by omega)] at h1
          rw [h1, d1 (n + 1) hn (by omega)]; rfl
      rw [this]; ring
  obtain ⟨n, hn⟩ : ∃ n, 2 * s = n + 1 := ⟨2 * s - 1, by omega⟩
  have h2 : ∑ i ∈ Finset.range (2 * s), ((m x (u i)).elim 0 γ + (m y (u i)).elim 0 γ) =
      ∑ i ∈ Finset.range n, ε (d' i) + γ (d' n) := by rw [hn]; exact key n (by omega)
  have h3 : ∑ i ∈ Finset.range (2 * s), ε (d' i) = ∑ i ∈ Finset.range n, ε (d' i) + ε (d' n) := by
    rw [hn, Finset.sum_range_succ]
  rw [Finset.sum_range_succ, h2, h3, ul, ((hm y).none_iff y).2 rfl]
  have h1 := (hm x).back _ _ (d2 n (by omega) (by omega))
  rw [nx n (by omega), ← hn, ul] at h1
  rw [h1, ← hγ (d' n)]
  simp only [Option.elim]; ring

end PairLine
