import Sparse.Cover

/-! The shortest closed walk that does not lift, as a function on `ZMod L`, is a cycle without short
chords (`SPARSE.md`, section 3). -/

namespace Sparse

open HardCase OddOrders NoChainLarge

universe u

variable {E G : Type u} [Group E] [Group G] {π : E →* G} {A B C : E} {a b c : G} {D : Subgroup G}

lemma val_succ {L : ℕ} [NeZero L] (hL : 1 < L) (k : ZMod L) :
    (k + 1).val = if k.val + 1 = L then 0 else k.val + 1 := by
  have h3 : (1 : ZMod L).val = 1 := by
    have := ZMod.val_natCast_of_lt (n := L) (a := 1) hL
    simpa using this
  have := ZMod.val_lt k
  split_ifs with h
  · rw [ZMod.val_add, h3, h, Nat.mod_self]
  · rw [ZMod.val_add_of_lt (by rw [h3]; omega), h3]

/-- The nodes of the curve, numbered by integers. -/
def ndZ (a b : G) (D : Subgroup G) {L : ℕ} (y : ZMod L → G) (t : ℤ) : Nd a b D :=
  nod a b D y ((t / 2 : ℤ) : ZMod L) (decide (t % 2 = 1))

/-- **The curve**, with a line above it. -/
theorem Cov.geo_line (V : Cov π A B C a b c D) (H : Pts a b c D) (hG : NoShort a b D) :
    ∃ (L : ℕ) (y : ZMod L → G), 5 ≤ L ∧ Geo a b D y ∧ (¬ ∀ k, y (k + 1) = y k * a * c) ∧
      (∀ k, Op π A B C k → 2 * L ≤ k) ∧ ∃ (ν : E) (Q : ℤ → Nd A B (Dt B C)), ν ≠ 1 ∧ π ν = 1 ∧
        (∀ t, Ed (Q t) (Q (t + 1))) ∧ (∀ t, Q (t + 2 * L) = mv ν (Q t)) ∧
          ∀ t, V.pn (Q t) = ndZ a b D y t := by
  obtain ⟨n, ν, q, hmin, hn, hν, hν', hq, hqn, hq0⟩ := V.walk
  -- sides
  have hside : ∀ i ≤ n, ((q i).isLeft ↔ i % 2 = 0) := by
    intro i hi
    have h := rn_seq hq (i := 0) i (by omega)
    rw [zero_add] at h
    obtain ⟨W, hW⟩ := h
    have := walk_side W
    rw [hW, hq0] at this
    rw [this]; exact eq_comm
  obtain ⟨L, rfl⟩ : ∃ L, n = 2 * L := by
    have h1 := (hside n le_rfl).1 (by
      rw [hqn]; rcases h : q 0 with u | u
      · rfl
      · rw [h] at hq0; simp at hq0)
    exact ⟨n / 2, by omega⟩
  -- distances
  have met : ∀ i j x, i ≤ j → j ≤ 2 * L → Rn x (V.pn (q i)) (V.pn (q j)) → j - i ≤ x ∨ 2 * L ≤ j - i + x := by
    intro i j x h1 h2 hX
    have r1 := rn_seq hq (i := 0) i (by omega)
    have r2 := rn_seq hq (i := i) (j - i) (by omega)
    have r3 := rn_seq hq (i := j) (2 * L - j) (by omega)
    rw [zero_add] at r1
    rw [show i + (j - i) = j by omega] at r2
    rw [show j + (2 * L - j) = 2 * L by omega, hqn] at r3
    exact V.metric hmin hν hν' r1 r2 r3 (by omega) hX
  have dist : ∀ i j, i < j → j < 2 * L → V.pn (q i) ≠ V.pn (q j) := by
    intro i j h1 h2 h
    have := met i j 0 h1.le h2.le (h ▸ ⟨.nil, rfl⟩)
    omega
  have pn0 : V.pn (q (2 * L)) = V.pn (q 0) := by rw [hqn, V.pn_mv hν']
  -- points and hexagons
  have hP : ∀ i, ∃ P : G ⧸ D, i ≤ L → V.pn (q (2 * i)) = Sum.inl P := by
    intro i
    by_cases h : i ≤ L
    · have := (hside (2 * i) (by omega)).2 (by omega)
      rcases h1 : q (2 * i) with u | u
      · exact ⟨_, fun _ => rfl⟩
      · rw [h1] at this; simp at this
    · exact ⟨((1 : G) : G ⧸ D), fun h' => absurd h' h⟩
  have hK : ∀ i, ∃ h : G ⧸ Subgroup.closure {a, b}, i < L → V.pn (q (2 * i + 1)) = Sum.inr h := by
    intro i
    by_cases h : i < L
    · have := (hside (2 * i + 1) (by omega)).not.2 (by omega)
      rcases h1 : q (2 * i + 1) with u | u
      · rw [h1] at this; simp at this
      · exact ⟨_, fun _ => rfl⟩
    · exact ⟨hx a b 1, fun h' => absurd h' h⟩
  choose P hP using hP
  choose K hK using hK
  have i0 : ∀ i < L, Inc (P i) (K i) := by
    intro i hi
    have h1 : Ed (V.pn (q (2 * i))) (V.pn (q (2 * i + 1))) := V.pn_ed (hq (2 * i) (by omega))
    rwa [hP i hi.le, hK i hi] at h1
  have i1 : ∀ i < L, Inc (P (i + 1)) (K i) := by
    intro i hi
    have h1 : Ed (V.pn (q (2 * i + 1))) (V.pn (q (2 * i + 1 + 1))) := V.pn_ed (hq (2 * i + 1) (by omega))
    rwa [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hP (i + 1) (by omega), hK i hi] at h1
  have PL : P L = P 0 := by
    have := pn0
    rw [hP L le_rfl, show 0 = 2 * 0 from rfl, hP 0 (by omega)] at this
    exact Sum.inl.inj this
  have nP : ∀ i j, i < j → j < L → P i ≠ P j := fun i j h1 h2 h => by
    refine dist (2 * i) (2 * j) (by omega) (by omega) ?_
    rw [hP i (by omega), hP j (by omega), h]
  have nK : ∀ i j, i < j → j < L → K i ≠ K j := fun i j h1 h2 h => by
    refine dist (2 * i + 1) (2 * j + 1) (by omega) (by omega) ?_
    rw [hK i (by omega), hK j (by omega), h]
  -- the length
  have L5 : 5 ≤ L := by
    by_contra hL
    have hL : L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 4 := by omega
    rcases hL with rfl | rfl | rfl | rfl
    · -- two points of one hexagon of the tiling
      have e1 := hq 0 (by omega)
      have e2 := hq 1 (by omega)
      rw [show 1 + 1 = 2 * 1 from rfl, hqn] at e2
      rcases h0 : q 0 with u | u
      swap
      · rw [h0] at hq0; simp at hq0
      rcases h1 : q (0 + 1) with v | v
      · rw [h0, h1] at e1; exact e1
      rw [h0, h1] at e1
      rw [show q 1 = q (0 + 1) from rfl, h1, h0] at e2
      obtain ⟨X, rfl, rfl⟩ := e1
      obtain ⟨Y, h2, h3⟩ := (e2 : Inc (ν • (X : E ⧸ Dt B C)) (hx A B X))
      have h4 : π (ν * X) = π X := by rw [map_mul, hν', one_mul]
      have h5 : ((π Y : G) : G ⧸ D) = π X := by
        have : V.pn (Sum.inl (Y : E ⧸ Dt B C)) = V.pn (Sum.inl ((ν * X : E) : E ⧸ Dt B C)) := by rw [h2]; rfl
        rw [V.pn_pt, V.pn_pt, h4] at this
        exact Sum.inl.inj this
      have h6 : X⁻¹ * Y ∈ Subgroup.closure {A, B} := QuotientGroup.eq.1 h3.symm
      have h7 : hx a b (π X) = hx a b (π Y) :=
        QuotientGroup.eq.2 (by rw [← map_inv, ← map_mul]; exact V.mapT h6)
      have hB : B ∈ Dt B C := Subgroup.subset_closure (by simp)
      have hYX : ((X : E) : E ⧸ Dt B C) = Y := by
        rcases same H h7 h5.symm with h8 | h8
        · have := V.iT _ h6 (by rw [map_mul, map_inv, h8, inv_mul_cancel])
          rw [inv_mul_eq_one] at this; rw [this]
        · have := V.iT _ (Subgroup.mul_mem _ h6 (Subgroup.subset_closure (show B ∈ ({A, B} : Set E) by simp)))
            (by rw [map_mul, map_mul, map_inv, h8, V.hB, inv_mul_cancel_left, H.b2])
          rw [mul_assoc, inv_mul_eq_one] at this
          rw [this, QuotientGroup.mk_mul_of_mem _ hB]
      refine hν (V.free hν' (u := Sum.inl (X : E ⧸ Dt B C)) ?_)
      rw [mv_pt, hYX]; exact congrArg Sum.inl h2.symm
    · refine nK 0 1 (by omega) (by omega) (inc2 H hG (nP 0 1 (by omega) (by omega)) (i0 0 (by omega))
        (i1 0 (by omega)) ?_ (i0 1 (by omega)))
      rw [← PL]; exact i1 1 (by omega)
    · refine inc3 H hG (nP 0 1 (by omega) (by omega)) (nP 1 2 (by omega) (by omega))
        (nP 0 2 (by omega) (by omega)).symm (i0 0 (by omega)) (i1 0 (by omega)) (i0 1 (by omega))
        (i1 1 (by omega)) (i0 2 (by omega)) ?_ (nK 0 1 (by omega) (by omega)) (nK 1 2 (by omega) (by omega))
        (nK 0 2 (by omega) (by omega)).symm
      rw [← PL]; exact i1 2 (by omega)
    · refine inc4 H hG (nP 0 1 (by omega) (by omega)) (nP 1 2 (by omega) (by omega))
        (nP 2 3 (by omega) (by omega)) (nP 0 3 (by omega) (by omega)).symm (i0 0 (by omega))
        (i1 0 (by omega)) (i0 1 (by omega)) (i1 1 (by omega)) (i0 2 (by omega)) (i1 2 (by omega))
        (i0 3 (by omega)) ?_ (nK 0 1 (by omega) (by omega)) (nK 1 2 (by omega) (by omega))
        (nK 2 3 (by omega) (by omega)) (nK 0 3 (by omega) (by omega)).symm
      rw [← PL]; exact i1 3 (by omega)
  -- the elements
  have hY : ∀ i, ∃ x : G, i < L → (x : G ⧸ D) = P i ∧ hx a b x = K i ∧ ((x * a : G) : G ⧸ D) = P (i + 1) := by
    intro i
    by_cases h : i < L
    · obtain ⟨x, hx⟩ := stp H (i0 i h) (i1 i h) (by
        by_cases h1 : i + 1 = L
        · rw [h1, PL]; exact (nP 0 i (by omega) h).symm
        · exact nP i (i + 1) (by omega) (by omega))
      exact ⟨x, fun _ => hx⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose Y hY using hY
  have : NeZero L := ⟨by omega⟩
  have hv : ∀ k : ZMod L, k.val < L := ZMod.val_lt
  have hs := val_succ (L := L) (by omega)
  have adj : ∀ k : ZMod L, ((Y k.val * a : G) : G ⧸ D) = Y (k + 1).val := by
    intro k
    have := hv k
    rw [(hY _ (hv k)).2.2, (hY _ (hv (k + 1))).1, hs]
    split_ifs with h
    · rw [h, PL]
    · rfl
  have hnod : ∀ (k : ZMod L) (e : Bool), nod a b D (fun k : ZMod L => Y k.val) k e =
      V.pn (q (2 * k.val + if e then 1 else 0)) := by
    intro k e
    have := hv k
    cases e
    · simp only [nod, Bool.false_eq_true, ite_false, add_zero]; rw [(hY _ this).1, hP _ this.le]
    · simp only [nod, ite_true]; rw [(hY _ this).2.1, hK _ this]
  refine ⟨L, fun k => Y k.val, L5, ⟨adj, ?_, ?_, ?_⟩, ?_, hmin,
    ν, fun t => mv (ν ^ (t / (2 * L))) (q (t % (2 * L)).toNat), hν, hν', ?_, ?_, ?_⟩
  · intro k l h
    rw [(hY _ (hv k)).1, (hY _ (hv l)).1] at h
    apply ZMod.val_injective
    rcases lt_trichotomy k.val l.val with h1 | h1 | h1
    · exact absurd h (nP _ _ h1 (hv l))
    · exact h1
    · exact absurd h.symm (nP _ _ h1 (hv k))
  · intro k l h
    rw [(hY _ (hv k)).2.1, (hY _ (hv l)).2.1] at h
    apply ZMod.val_injective
    rcases lt_trichotomy k.val l.val with h1 | h1 | h1
    · exact absurd h (nK _ _ h1 (hv l))
    · exact h1
    · exact absurd h.symm (nK _ _ h1 (hv k))
  · intro k l e e' X _ hX
    have hr := rn_of_seg hX
    rw [hnod, hnod] at hr
    have h1 := hv k
    have h2 := hv l
    have c : ∀ z : ℤ, l = k + (((l.val : ℤ) - k.val + z * L : ℤ) : ZMod L) := by intro z; simp
    rcases le_total (2 * k.val + if e then 1 else 0) (2 * l.val + if e' then 1 else 0) with h | h
    · rcases met _ _ _ h (by split_ifs <;> omega) hr with h3 | h3
      · refine ⟨_, c 0, ?_⟩; split_ifs at * <;> omega
      · refine ⟨_, c (-1), ?_⟩; split_ifs at * <;> omega
    · rcases met _ _ _ h (by split_ifs <;> omega) hr.symm with h3 | h3
      · refine ⟨_, c 0, ?_⟩; split_ifs at * <;> omega
      · refine ⟨_, c 1, ?_⟩; split_ifs at * <;> omega
  · -- not the boundary of a coset of `⟨a, c⟩`
    intro hac
    have hac' : ∀ i < L, Y i = Y 0 * (a * c) ^ i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := hac (i : ZMod L)
        beta_reduce at h1
        rw [hs, ZMod.val_natCast_of_lt (by omega), ite_eq_right (by omega)] at h1
        rw [h1, ih (by omega), pow_succ]; simp only [mul_assoc]
    have hL1 : (a * c) ^ L = 1 := by
      have h1 := hac ((L - 1 : ℕ) : ZMod L)
      beta_reduce at h1
      rw [hs, ZMod.val_natCast_of_lt (by omega), ite_eq_left (by omega), hac' (L - 1) (by omega)] at h1
      have h2 : Y 0 = Y 0 * (a * c) ^ L := by
        conv_lhs => rw [h1]
        rw [show L = L - 1 + 1 by omega, pow_succ]; simp only [mul_assoc, Nat.add_sub_cancel]
      exact (mul_right_injective (Y 0) (by simpa using h2)).symm
    have hL2 := V.iR L hL1
    obtain ⟨X, hX, hXY⟩ : ∃ X : E, q 0 = Sum.inl (X : E ⧸ Dt B C) ∧ π X = Y 0 := by
      rcases nd_cases (q 0) with ⟨X, h⟩ | ⟨X, h⟩
      · have h1 := hP 0 (by omega)
        rw [mul_zero, h, V.pn_pt, ← (hY 0 (by omega)).1] at h1
        obtain ⟨d, hd, h2⟩ := V.liftD (QuotientGroup.eq.1 (Sum.inl.inj h1))
        exact ⟨X * d, by rw [h, QuotientGroup.mk_mul_of_mem _ hd], by rw [map_mul, h2, mul_inv_cancel_left]⟩
      · rw [h] at hq0; simp at hq0
    have hπ : ∀ i < L, π (X * (A * C) ^ i) = Y i := fun i hi => by
      rw [map_mul, map_pow, map_mul, V.hA, V.hC, hXY, hac' i hi]
    have hu : ∀ {u v w}, Ed u v → Ed u w → V.pn v = V.pn w → v = w := V.nb_uniq hmin (by omega)
    have hC : C ∈ Dt B C := Subgroup.subset_closure (by simp)
    have hq' : ∀ i ≤ L, q (2 * i) = Sum.inl ((X * (A * C) ^ i : E) : E ⧸ Dt B C) := by
      intro i
      induction i with
      | zero => intro _; rw [mul_zero, pow_zero, mul_one]; exact hX
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have e1 := hq (2 * i) (by omega)
        have e2 := hq (2 * i + 1) (by omega)
        rw [h1] at e1
        have h2 : q (2 * i + 1) = Sum.inr (hx A B (X * (A * C) ^ i)) := by
          refine hu e1 (inc_mk (D := Dt B C) _) ?_
          rw [hK i (by omega), V.pn_hx, hπ i (by omega), (hY i (by omega)).2.1]
        rw [h2] at e2
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
        have h3 : ((X * (A * C) ^ (i + 1) : E) : E ⧸ Dt B C) = (X * (A * C) ^ i * A : E) := by
          rw [pow_succ, ← mul_assoc, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ hC]
        rw [h3]
        refine hu e2 (show Inc _ _ from ⟨X * (A * C) ^ i * A, rfl,
          QuotientGroup.mk_mul_of_mem _ (Subgroup.subset_closure (by simp))⟩) ?_
        rw [show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hP _ hi, V.pn_pt, map_mul, hπ i (by omega), V.hA,
          (hY i (by omega)).2.2]
    have h1 := hq' L le_rfl
    rw [hL2, mul_one, ← hX, hqn] at h1
    exact hν (V.free hν' h1)

  · intro t
    beta_reduce
    have h0 : (0 : ℤ) < 2 * L := by omega
    have h1 := Int.emod_nonneg t h0.ne'
    have h2 := Int.emod_lt_of_pos t h0
    have h3 := Int.mul_ediv_add_emod t (2 * L)
    by_cases h : t % (2 * L) + 1 = 2 * L
    · have e1 : (t + 1) / (2 * L) = t / (2 * L) + 1 := by
        rw [show t + 1 = (t / (2 * L) + 1) * (2 * L) by linarith, Int.mul_ediv_cancel _ h0.ne']
      have e2 : (t + 1) % (2 * L) = 0 := by
        rw [show t + 1 = (t / (2 * L) + 1) * (2 * L) by linarith, Int.mul_emod_left]
      rw [e1, e2, Int.toNat_zero, zpow_add_one, mv_mul, ← hqn]
      refine mv_ed _ ?_
      have := hq (t % (2 * L)).toNat (by omega)
      rwa [show (t % (2 * L)).toNat + 1 = 2 * L by omega] at this
    · have e1 : (t + 1) / (2 * L) = t / (2 * L) := by
        rw [Int.ediv_eq_iff_of_pos h0]
        constructor <;> linarith [lt_of_le_of_ne (show t % (2 * L) + 1 ≤ 2 * L by omega) h]
      have e2 : (t + 1) % (2 * L) = t % (2 * L) + 1 := by
        have := Int.mul_ediv_add_emod (t + 1) (2 * L)
        rw [e1] at this; linarith
      rw [e1, e2]
      refine mv_ed _ ?_
      have := hq (t % (2 * L)).toNat (by omega)
      rwa [show (t % (2 * L)).toNat + 1 = (t % (2 * L) + 1).toNat by omega] at this
  · intro t
    beta_reduce
    have h0 : (2 * L : ℤ) ≠ 0 := by omega
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self h0, Int.add_emod_right, add_comm (t / _), zpow_add, zpow_one,
      mv_mul]
  · intro t
    beta_reduce
    have h0 : (0 : ℤ) < 2 * L := by omega
    have h1 := Int.emod_nonneg t h0.ne'
    have h2 := Int.emod_lt_of_pos t h0
    have h3 := Int.mul_ediv_add_emod t (2 * L)
    rw [V.pn_mv (by rw [map_zpow, hν', one_zpow]), ndZ, hnod]
    congr 2
    have h4 : t / 2 = (t / (2 * L)) * L + (t % (2 * L)) / 2 := by
      have : t = 2 * ((t / (2 * L)) * L) + t % (2 * L) := by linarith
      omega
    have h5 : (((t / 2 : ℤ) : ZMod L)).val = ((t % (2 * L)) / 2).toNat := by
      rw [h4]
      have : (((t / (2 * L)) * L + (t % (2 * L)) / 2 : ℤ) : ZMod L) = (((t % (2 * L)) / 2).toNat : ℕ) := by
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t % (2 * L) / 2 by omega)
        rw [hn]; simp
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [h5]
    have h6 : t % 2 = (t % (2 * L)) % 2 := by
      have : t = 2 * ((t / (2 * L)) * L) + t % (2 * L) := by linarith
      omega
    rw [h6]
    by_cases h : (t % (2 * L)) % 2 = 1 <;> simp only [h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- **The curve.** -/
theorem Cov.geo (V : Cov π A B C a b c D) (H : Pts a b c D) (hG : NoShort a b D) :
    ∃ (L : ℕ) (y : ZMod L → G), 5 ≤ L ∧ Geo a b D y ∧ (¬ ∀ k, y (k + 1) = y k * a * c) ∧
      ∀ k, Op π A B C k → 2 * L ≤ k := by
  obtain ⟨L, y, h1, h2, h3, h4, -⟩ := V.geo_line H hG
  exact ⟨L, y, h1, h2, h3, h4⟩

end Sparse
