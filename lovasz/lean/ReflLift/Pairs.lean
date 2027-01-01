import ReflMap.Inst

/-! If points on a common hexagon have at most `L` common neighbours and a point has `m ≥ 28L + 4` neighbours,
there are at least `3m + 2` points. The parity of `m` is not used.

For points `p, q` let `h` be the number of common neighbours and `e` the number of lines at `p` whose other two
points are neighbours of `q`. Then `2h ≤ m + e`, and the sum of `e` over `q` is at most `mL`. If there were at
most `3m + 1` points, some `q` that is no neighbour of `p` would have `h` within `L` of `m/2`. The function
`F = 5 ∑_{x ∈ N(p) ∩ N(q)} 1_{N(x)} + m (1_{N(p)} + 1_{N(q)})` then contradicts the inequality of Cauchy and Schwarz. -/

namespace ReflLift

set_option linter.unusedSectionVars false

open Finset
open Classical

universe u

lemma cubic {m L M d : ℤ} (hm : m = 28 * L + 4 + M) (M0 : 0 ≤ M) (L0 : 0 ≤ L) (d1 : d ≤ 2 * L) (d2 : -(2 * L) ≤ d) :
    0 < 2 * m * (5 * (m + d) + 4 * m) ^ 2 -
      (3 * m + 1) * (25 * (m + d) ^ 2 + 130 * (m + d) * L + 16 * m * m + 8 * m * (m + d)) := by
  have e : 2 * m * (5 * (m + d) + 4 * m) ^ 2 -
      (3 * m + 1) * (25 * (m + d) ^ 2 + 130 * (m + d) * L + 16 * m * m + 8 * m * (m + d)) =
      (15 * m ^ 3 - 100 * m * L ^ 2 - 390 * m ^ 2 * L - 49 * m ^ 2 - 100 * L ^ 2 - 130 * m * L) +
      d * (6 * m ^ 2 - 390 * m * L - 58 * m - 130 * L) + 25 * (m + 1) * ((2 * L - d) * (2 * L + d)) := by ring
  rw [e]
  have f : 0 ≤ 25 * (m + 1) * ((2 * L - d) * (2 * L + d)) :=
    mul_nonneg (by rw [hm]; positivity) (mul_nonneg (by linarith) (by linarith))
  have g1 : 0 < (15 * m ^ 3 - 100 * m * L ^ 2 - 390 * m ^ 2 * L - 49 * m ^ 2 - 100 * L ^ 2 - 130 * m * L) +
      (2 * L) * (6 * m ^ 2 - 390 * m * L - 58 * m - 130 * L) := by rw [hm]; ring_nf; positivity
  have g2 : 0 < (15 * m ^ 3 - 100 * m * L ^ 2 - 390 * m ^ 2 * L - 49 * m ^ 2 - 100 * L ^ 2 - 130 * m * L) -
      (2 * L) * (6 * m ^ 2 - 390 * m * L - 58 * m - 130 * L) := by rw [hm]; ring_nf; positivity
  rcases le_total 0 (6 * m ^ 2 - 390 * m * L - 58 * m - 130 * L) with h | h
  · have := mul_nonneg (show 0 ≤ d + 2 * L by linarith) h
    linarith
  · have := mul_nonneg_of_nonpos_of_nonpos (show d - 2 * L ≤ 0 by linarith) h
    linarith

/-- The inequality at the end. -/
lemma arith {m L h v e : ℕ} (hL : 28 * L + 4 ≤ m) (hv : v ≤ 3 * m + 1) (h1 : m + 2 * e ≤ 2 * h + 2 * L)
    (h2 : 2 * h ≤ m + e) : v * (25 * (h * (h * m + m * L)) + 40 * (m * (h * L)) + 4 * (m * m * (m + h))) <
      2 * ((5 * h + 2 * m) * m) ^ 2 := by
  have h3 : 2 * h ≤ m + 2 * L := by omega
  have h4 : m ≤ 2 * h + 2 * L := by omega
  have m0 : 0 < m := by omega
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ hv) ?_
  have key : (3 * m + 1) * (25 * (h * (h + L)) + 40 * (h * L) + 4 * (m * (m + h))) < 2 * m * (5 * h + 2 * m) ^ 2 := by
    zify at *
    obtain ⟨d, hd⟩ : ∃ d : ℤ, 2 * (h : ℤ) = m + d := ⟨2 * h - m, by ring⟩
    have d1 : d ≤ 2 * L := by linarith
    have d2 : -(2 * L) ≤ d := by linarith
    have hM : (m : ℤ) = 28 * L + 4 + (m - 28 * L - 4) := by ring
    have M0 : (0 : ℤ) ≤ m - 28 * L - 4 := by linarith
    have L0 : (0 : ℤ) ≤ L := by positivity
    have e1 : 4 * (2 * m * (5 * h + 2 * m) ^ 2 - (3 * m + 1) * (25 * (h * (h + L)) + 40 * (h * L) + 4 * (m * (m + h)))) =
        2 * (m : ℤ) * (5 * (2 * h) + 4 * m) ^ 2 -
          (3 * m + 1) * (25 * (2 * h) ^ 2 + 130 * (2 * h) * L + 16 * m * m + 8 * m * (2 * h)) := by ring
    have e2 := cubic hM M0 L0 d1 d2
    rw [hd] at e1
    linarith
  calc _ = m * ((3 * m + 1) * (25 * (h * (h + L)) + 40 * (h * L) + 4 * (m * (m + h)))) := by ring
    _ < m * (2 * m * (5 * h + 2 * m) ^ 2) := Nat.mul_lt_mul_of_pos_left key m0
    _ = _ := by ring

lemma cs {P : Type u} [Fintype P] (f : P → ℕ) : (∑ z, f z) ^ 2 ≤ Fintype.card P * ∑ z, f z ^ 2 := by
  have h1 : ∑ z, ∑ w, 2 * (f z * f w) ≤ ∑ z, ∑ w, (f z ^ 2 + f w ^ 2) :=
    sum_le_sum fun z _ => sum_le_sum fun w _ => by
      have := two_mul_le_add_sq (f z) (f w)
      linarith
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, card_univ, smul_eq_mul] at h1
  rw [sq]; linarith

section
variable {P T : Type u} [Fintype P] [Fintype T] {A : P → P → Prop} {N : P → Finset P} {m L : ℕ}
  {tr : T → Finset P}
  (hN : ∀ p q, q ∈ N p ↔ A p q) (hs : ∀ p q, A p q → A q p) (hc : ∀ p, (N p).card = m)
  (hL : ∀ p q, A p q → (N p ∩ N q).card ≤ L) (h3 : ∀ t, (tr t).card = 3)
  (h2 : ∀ p q, p ≠ q → A p q → 2 ≤ (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card)
  (hd : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (ht : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → A p q)
  (hi : ∀ p, ¬ A p p)

/-- the lines at `p` whose other points are neighbours of `q` -/
noncomputable def ex (N : P → Finset P) (tr : T → Finset P) (p q : P) : ℕ :=
  ((univ.filter fun t => p ∈ tr t).filter fun t => (tr t).erase p ⊆ N q).card

include h3 h2 hd hN hi in
/-- At most half of the neighbours, up to these lines. -/
lemma com_le (p q : P) : 2 * (N p ∩ N q).card ≤ m + ex N tr p q := by
  set F := univ.filter fun t => p ∈ tr t with hF
  have h1 : ∑ x ∈ N p ∩ N q, (F.filter fun t => x ∈ tr t).card =
      ∑ t ∈ F, ((N p ∩ N q).filter fun x => x ∈ tr t).card := by
    simp only [card_filter]; exact sum_comm
  have h4 : (N p ∩ N q).card * 2 ≤ ∑ x ∈ N p ∩ N q, (F.filter fun t => x ∈ tr t).card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have h5 := (hN _ _).1 (mem_inter.1 hx).1
    have := h2 p x (fun h => hi p (by rw [← h] at h5; exact h5)) h5
    rwa [hF, filter_filter]
  have h5 : ∑ t ∈ F, ((N p ∩ N q).filter fun x => x ∈ tr t).card ≤
      ∑ t ∈ F, (1 + if (tr t).erase p ⊆ N q then 1 else 0) := by
    refine sum_le_sum fun t htp => ?_
    have h6 : ((N p ∩ N q).filter fun x => x ∈ tr t) ⊆ ((tr t).erase p).filter fun x => x ∈ N q := by
      intro x hx
      obtain ⟨h7, h8⟩ := mem_filter.1 hx
      obtain ⟨h9, h10⟩ := mem_inter.1 h7
      exact mem_filter.2 ⟨mem_erase.2 ⟨fun h => hi p (by rw [h] at h9; exact (hN _ _).1 h9), h8⟩, h10⟩
    have h7 : ((tr t).erase p).card = 2 := by rw [card_erase_of_mem (mem_filter.1 htp).2, h3]
    split_ifs with h
    · have := card_le_card h6
      have := card_filter_le ((tr t).erase p) fun x => x ∈ N q
      omega
    · have h8 : ((tr t).erase p).filter (fun x => x ∈ N q) ⊂ (tr t).erase p := by
        refine (filter_subset _ _).ssubset_of_ne fun h9 => h fun x hx => ?_
        rw [← h9] at hx; exact (mem_filter.1 hx).2
      have := card_le_card h6
      have := card_lt_card h8
      omega
  rw [sum_add_distrib, sum_const, hd, smul_eq_mul, mul_one, ← card_filter] at h5
  change _ ≤ m + (F.filter _).card; omega

include h3 hd hN hs hL ht in
/-- All these lines together. -/
lemma sum_ex (p : P) : ∑ q, ex N tr p q ≤ m * L := by
  have h1 : ∑ q, ex N tr p q = ∑ t ∈ univ.filter (fun t => p ∈ tr t), (univ.filter fun q => (tr t).erase p ⊆ N q).card := by
    simp only [ex, card_filter]; exact sum_comm
  rw [h1, ← hd p, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun t htp => ?_
  obtain ⟨x, y, hxy, e⟩ := card_eq_two.1 (show ((tr t).erase p).card = 2 by
    rw [card_erase_of_mem (mem_filter.1 htp).2, h3])
  have hx := mem_erase.1 (show x ∈ (tr t).erase p by rw [e]; simp)
  have hy := mem_erase.1 (show y ∈ (tr t).erase p by rw [e]; simp)
  refine le_trans (card_le_card fun q hq => ?_) (hL x y (ht t x hx.2 y hy.2 hxy))
  have hq := (mem_filter.1 hq).2
  rw [e] at hq
  exact mem_inter.2 ⟨(hN _ _).2 (hs _ _ ((hN _ _).1 (hq (by simp)))),
    (hN _ _).2 (hs _ _ ((hN _ _).1 (hq (by simp))))⟩

include hN hs hc in
lemma sum_com (X : Finset P) (p : P) : ∑ q ∈ X, (N p ∩ N q).card = ∑ z ∈ N p, (X ∩ N z).card := by
  have h1 : ∀ q, (N p ∩ N q).card = ∑ z ∈ N p, if z ∈ N q then 1 else 0 := fun q => by
    rw [← card_filter]; congr 1
  have h4 : ∀ z, (X ∩ N z).card = ∑ q ∈ X, if z ∈ N q then 1 else 0 := fun z => by
    rw [← card_filter]; congr 1; ext q
    simp only [mem_inter, mem_filter]
    exact and_congr_right' ⟨fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h)), fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h))⟩
  simp only [h1, h4]; exact sum_comm

include hN hs hc hL h3 h2 hd ht hi

/-- **Many points.** -/
theorem many [Nonempty P] (hm : 28 * L + 4 ≤ m) : 3 * m + 2 ≤ Fintype.card P := by
  by_contra hcon
  have hv : Fintype.card P ≤ 3 * m + 1 := by omega
  obtain ⟨p⟩ := ‹Nonempty P›
  -- a point that is no neighbour
  have s1 : ∑ q, (N p ∩ N q).card = m * m := by
    rw [sum_com hN hs hc, sum_congr rfl fun z _ => by rw [univ_inter, hc z], sum_const, hc, smul_eq_mul]
  have s2 := sum_ex (tr := tr) hN hs hL h3 hd ht p
  have s3 : ∑ q ∈ N p, (N p ∩ N q).card ≤ m * L := by
    rw [← hc p, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun q hq => hL _ _ ((hN _ _).1 hq)
  set R := univ \ insert p (N p) with hR
  have pn : p ∉ N p := fun h => hi p ((hN _ _).1 h)
  have cR : R.card + (m + 1) = Fintype.card P := by
    have := card_sdiff_add_card_eq_card (subset_univ (insert p (N p)))
    rwa [card_insert_of_notMem pn, hc, card_univ] at this
  have exp : m ≤ ex N tr p p := by
    have := com_le hN h3 h2 hd hi p p
    rw [inter_self, hc] at this; omega
  have s4 : m * m + (∑ q ∈ R, ex N tr p q) ≤ (∑ q ∈ R, (N p ∩ N q).card) + 2 * (m * L) := by
    have e1 := sum_sdiff (f := fun q => (N p ∩ N q).card) (subset_univ (insert p (N p)))
    have e2 := sum_sdiff (f := fun q => ex N tr p q) (subset_univ (insert p (N p)))
    rw [sum_insert pn, ← hR] at e1 e2
    rw [inter_self, hc, s1] at e1
    omega
  obtain ⟨q, hq, hqe⟩ : ∃ q ∈ R, m + 2 * ex N tr p q ≤ 2 * (N p ∩ N q).card + 2 * L := by
    by_contra hc'
    push Not at hc'
    have h5 : ∑ q ∈ R, (2 * (N p ∩ N q).card + 2 * L + 1) ≤ ∑ q ∈ R, (m + 2 * ex N tr p q) :=
      sum_le_sum fun q hq => hc' q hq
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h5
    have h6 : R.card ≤ 2 * m := by omega
    have h7 : R.card * (m - 2 * L - 1) ≤ 2 * m * (m - 2 * L - 1) := Nat.mul_le_mul_right _ h6
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 * L + 1 := ⟨m - 2 * L - 1, by omega⟩
    have h8 : m - 2 * L - 1 = k := by omega
    rw [h8] at h7
    have e3 : R.card * m = R.card * k + 2 * (R.card * L) + R.card := by rw [hk]; ring
    have e4 : m * m = m * k + 2 * (m * L) + m := by nth_rw 2 [hk]; ring
    have e5 : 2 * m * k = 2 * (m * k) := by ring
    omega
  clear s1 s2 s3 s4 exp
  have com := com_le hN h3 h2 hd hi p q
  set X := N p ∩ N q with hX
  set h := X.card with hh
  -- the function
  let F : P → ℕ := fun z => 5 * (X ∩ N z).card + m * ((if z ∈ N p then 1 else 0) + if z ∈ N q then 1 else 0)
  have sN : ∀ (Y : Finset P), ∑ z, (if z ∈ Y then 1 else 0) = Y.card := fun Y => by
    rw [← card_filter]; congr 1; ext; simp
  have sX : ∀ y, ∑ z ∈ N y, (X ∩ N z).card = ∑ x ∈ X, (N y ∩ N x).card := fun y => (sum_com hN hs hc X y).symm
  have f1 : ∑ z, F z = (5 * h + 2 * m) * m := by
    have e1 : ∑ z, (X ∩ N z).card = h * m := by
      have h1 : ∀ z, (X ∩ N z).card = ∑ x ∈ X, if z ∈ N x then 1 else 0 := fun z => by
        rw [← card_filter]; congr 1; ext x
        simp only [mem_inter, mem_filter]
        exact and_congr_right' ⟨fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h)), fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h))⟩
      simp only [h1]
      rw [sum_comm, sum_congr rfl fun x _ => by rw [sN, hc x], sum_const, smul_eq_mul]
    simp only [F, sum_add_distrib, ← mul_sum, sN, hc, e1]; ring
  have cs' : ((5 * h + 2 * m) * m) ^ 2 ≤ Fintype.card P * ∑ z, F z ^ 2 := by
    rw [← f1]; exact cs F
  -- its squares
  have g1 : 2 * ∑ z, (X ∩ N z).card ^ 2 ≤ h * (h * m + m * L) := by
    have e1 : ∑ z, (X ∩ N z).card ^ 2 = ∑ x ∈ X, ∑ x' ∈ X, (N x ∩ N x').card := by
      rw [sum_congr rfl fun x _ => (sX x).symm]
      have h1 : ∀ x, ∑ z ∈ N x, (X ∩ N z).card = ∑ z, if x ∈ N z then (X ∩ N z).card else 0 := fun x => by
        rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
        ext z; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h)), fun h => (hN _ _).2 (hs _ _ ((hN _ _).1 h))⟩
      simp only [h1]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, sq, filter_mem_eq_inter]
    rw [e1, mul_sum, hh, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x _ => ?_
    have h1 : ∑ x' ∈ X, 2 * (N x ∩ N x').card ≤ ∑ x' ∈ X, (m + ex N tr x x') :=
      sum_le_sum fun x' _ => com_le hN h3 h2 hd hi x x'
    have h4 : ∑ x' ∈ X, ex N tr x x' ≤ ∑ x', ex N tr x x' := sum_le_sum_of_subset (subset_univ _)
    have h5 := sum_ex (tr := tr) hN hs hL h3 hd ht x
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h1
    omega
  have g2 : ∀ y, (∀ x ∈ X, A y x) → ∑ z ∈ N y, (X ∩ N z).card ≤ h * L := fun y hy => by
    rw [sX, hh, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x hx => hL _ _ (hy x hx)
  have g3 := g2 p fun x hx => (hN _ _).1 (mem_inter.1 hx).1
  have g4 := g2 q fun x hx => (hN _ _).1 (mem_inter.1 hx).2
  have f2 : ∑ z, F z ^ 2 = 25 * ∑ z, (X ∩ N z).card ^ 2 +
      10 * m * ((∑ z ∈ N p, (X ∩ N z).card) + ∑ z ∈ N q, (X ∩ N z).card) + m * m * (2 * m + 2 * h) := by
    have e1 : ∀ z, F z ^ 2 = 25 * (X ∩ N z).card ^ 2 + 10 * m * ((if z ∈ N p then (X ∩ N z).card else 0) +
        if z ∈ N q then (X ∩ N z).card else 0) + m * m * ((if z ∈ N p then 1 else 0) + (if z ∈ N q then 1 else 0) +
          2 * if z ∈ X then 1 else 0) := fun z => by
      have : z ∈ X ↔ z ∈ N p ∧ z ∈ N q := mem_inter
      by_cases k1 : z ∈ N p <;> by_cases k2 : z ∈ N q <;> simp only [F, this, k1, k2, and_self, and_true, and_false,
        ite_true, ite_false] <;> ring
    have e2 : ∀ y, ∑ z, (if z ∈ N y then (X ∩ N z).card else 0) = ∑ z ∈ N y, (X ∩ N z).card := fun y => by
      rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
      ext; simp
    rw [sum_congr rfl fun z _ => e1 z]
    simp only [sum_add_distrib, ← mul_sum, sN, hc, e2]; rw [← hh]; ring
  have fin := arith hm hv hqe com
  have f3 : 2 * ∑ z, F z ^ 2 ≤ 25 * (h * (h * m + m * L)) + 40 * (m * (h * L)) + 4 * (m * m * (m + h)) := by
    rw [f2]
    have h5 := Nat.mul_le_mul_left (20 * m) (Nat.add_le_add g3 g4)
    have e5 : 20 * m * (h * L + h * L) = 40 * (m * (h * L)) := by ring
    have e6 : m * m * (2 * m + 2 * h) = 2 * (m * m * (m + h)) := by ring
    have e7 : 20 * m * ((∑ z ∈ N p, (X ∩ N z).card) + ∑ z ∈ N q, (X ∩ N z).card) =
      2 * (10 * m * ((∑ z ∈ N p, (X ∩ N z).card) + ∑ z ∈ N q, (X ∩ N z).card)) := by ring
    omega
  have f4 := Nat.mul_le_mul_left (Fintype.card P) f3
  rw [show Fintype.card P * (2 * ∑ z, F z ^ 2) = 2 * (Fintype.card P * ∑ z, F z ^ 2) by ring] at f4
  omega

end

end ReflLift
