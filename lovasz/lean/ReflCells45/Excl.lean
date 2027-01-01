import ReflCells45.Tri

/-! There is no rotation group of order `3m(m-3)` for `m = 15, 21, 33, 35, 39, 45`. -/

namespace ReflCells45

open Subgroup MulAction

universe u

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {R : Type u} [Group R] [Finite R] {z s : R} {m : ℕ}

namespace Tri

lemma sylow {q t : ℕ} [hq : Fact q.Prime] {x : R} (hx : orderOf x = q) (hc : Nat.card R = q * t) (ht : ¬ q ∣ t) :
    ∃ P : Sylow q R, zpowers x = P := by
  have t0 : t ≠ 0 := fun h => ht (h ▸ dvd_zero q)
  refine ⟨Sylow.ofCard (zpowers x) ?_, (Sylow.coe_ofCard _ _).symm⟩
  rw [Nat.card_zpowers, hx, hc, Nat.factorization_mul hq.out.ne_zero t0, Finsupp.add_apply,
    hq.out.factorization_self, Nat.factorization_eq_zero_of_not_dvd ht, pow_one]

/-- The number of Sylow subgroups. -/
lemma num (T : Tri z s m) {q u : ℕ} [hq : Fact q.Prime] (P : Sylow q R) {x : R} (hx : zpowers x = P) (hx1 : x ≠ 1)
    (hxs : x ∈ zpowers s) (m0 : 0 < m) (hc : Nat.card R = m * u) :
    Nat.card (Sylow q R) ∣ u ∧ Nat.card (Sylow q R) % q = 1 ∧ Nat.card (Sylow q R) ≠ 1 := by
  have hP : (P : Subgroup R) ≤ zpowers s := by rw [← hx, zpowers_le]; exact hxs
  refine ⟨?_, ?_, ?_⟩
  · rw [P.card_eq_index_normalizer]
    refine (index_dvd_of_le (le_norm P hP)).trans ?_
    have h1 := (zpowers s).card_mul_index
    rw [Nat.card_zpowers, T.os, hc] at h1
    rw [Nat.eq_of_mul_eq_mul_left m0 h1]
  · have := card_sylow_modEq_one q R
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hq.out.one_lt] at this
  · rw [P.card_eq_index_normalizer]
    exact norm_ne P T hP (by change x ∈ (P : Subgroup R); rw [← hx]; exact mem_zpowers x) hx1

lemma ord (T : Tri z s m) (m0 : 0 < m) {i q : ℕ} (i0 : i ≠ 0) (h : m = i * q) : orderOf (s ^ i) = q := by
  rw [orderOf_pow_of_dvd i0 (by rw [T.os, h]; exact dvd_mul_right _ _), T.os, h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero i0)]

lemma bot (T : Tri z s m) (hm : Odd m) : 4 ∣ Nat.card R := by
  have := T.four hm ⊥ (by rw [mem_bot]; exact T.z1)
  rwa [index_bot] at this

lemma no_35 (T : Tri z s 35) (hc : Nat.card R = 3360) : False := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have o5 := T.ord (by norm_num) (i := 5) (q := 7) (by norm_num) (by norm_num)
  have o7 := T.ord (by norm_num) (i := 7) (q := 5) (by norm_num) (by norm_num)
  obtain ⟨P, hx⟩ := sylow (t := 480) o5 (by rw [hc]) (by norm_num)
  have h51 : s ^ 5 ≠ 1 := fun h => by rw [h, orderOf_one] at o5; omega
  have hxs : ∀ i : ℕ, s ^ i ∈ zpowers s := fun i => pow_mem (mem_zpowers s) i
  have hP : (P : Subgroup R) ≤ zpowers s := by rw [← hx, zpowers_le]; exact hxs 5
  obtain ⟨n1, n2, n3⟩ := T.num (u := 96) P hx h51 (hxs 5) (by norm_num) (by rw [hc])
  have n4 : Nat.card (Sylow 7 R) = 8 := by
    have : ∀ n < 97, n ∣ 96 → n % 7 = 1 → n ≠ 1 → n = 8 := by decide
    exact this _ (by have := Nat.le_of_dvd (by norm_num) n1; omega) n1 n2 n3
  have h57 : (s ^ 5) ^ 7 = 1 := by rw [← pow_mul]; exact T.sm
  have k7 : s ^ 7 ∈ Kr 7 R := mem_of_comm (l := 5) P hx h57 n4 (by norm_num) (by rw [← pow_mul]; exact T.sm)
    (by rw [← pow_add, ← pow_add])
  have k5 := x_notMem P T hP hx h51
  have i7 := q_dvd P T hP hx h51 h57
  have i8 := n_dvd P
  have i3 := T.three (by decide) (Kr 7 R) fun h => k5 (pow_mem h 5)
  have c1 := T.sq_le (Kr 7 R) (hxs 7) k7
  have c2 := (Kr 7 R).card_mul_index
  rw [o7] at c1
  rw [n4] at i8
  rw [hc] at c2
  have i : 168 ∣ (Kr 7 R).index := by omega
  obtain ⟨t, ht⟩ := i
  rw [ht] at c2
  have t0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h] at c2; omega
  have : Nat.card (Kr 7 R) * t = 20 := by nlinarith
  nlinarith

/-- `N = ⟨s⟩` or smaller is impossible. -/
lemma no_small (T : Tri z s m) {q : ℕ} [hq : Fact q.Prime] (hq3 : 3 < q) (P : Sylow q R) (hx : zpowers (s ^ 3) = P)
    (hx1 : s ^ 3 ≠ 1) (hN : Nat.card (normalizer (P : Set R)) ≤ m) : False := by
  have hP : (P : Subgroup R) ≤ zpowers s := by rw [← hx, zpowers_le]; exact pow_mem (mem_zpowers s) 3
  have h1 : zpowers s = normalizer (P : Set R) :=
    Subgroup.eq_of_le_of_card_ge (le_norm P hP) (by rw [Nat.card_zpowers, T.os]; exact hN)
  refine transfer P T hq3 (x := s ^ 3) (by change s ^ 3 ∈ (P : Subgroup R); rw [← hx]; exact mem_zpowers _) hx1 rfl ?_
  rw [← h1, zpowers_le, mem_centralizer_iff]
  intro h hh
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hP hh)
  rw [← zpow_add_one, ← zpow_one_add, add_comm]

lemma z_ker (T : Tri z s m) (N : Subgroup R) [N.Normal] (hz : z ∈ N) : s ^ 3 ∈ N := by
  have h := congrArg (QuotientGroup.mk' N) T.z3
  rw [map_pow, map_mul, show QuotientGroup.mk' N z = 1 from (QuotientGroup.eq_one_iff _).2 hz, one_mul, ← map_pow, map_one] at h
  exact (QuotientGroup.eq_one_iff _).1 h

/-- `s` does not commute with `z sⁱ z`. -/
lemma no_comm (T : Tri z s m) {i : ℕ} (hi : s ^ i ≠ 1) (h : s * (z * s ^ i * z) = z * s ^ i * z * s) : False := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left T.z2
  have h1 : z * s * z = s⁻¹ * z * s⁻¹ := by
    have h3 : z * s * z * (s * z * s) = 1 := by
      have := T.z3
      rw [pow_succ, pow_two] at this
      simpa only [mul_assoc] using this
    rw [eq_inv_of_mul_eq_one_left h3, mul_inv_rev, mul_inv_rev, hzi, mul_assoc]
  have h2 : z * s * z * s ^ i = s ^ i * (z * s * z) := by
    have := congrArg (fun y => z * y * z) h
    simp only [mul_assoc] at this ⊢
    simpa only [T.z2, mul_one, ← mul_assoc z z, one_mul] using this
  rw [h1] at h2
  have c : s⁻¹ * s ^ i = s ^ i * s⁻¹ := ((Commute.refl s).inv_left.pow_right i).eq
  have h3 : s⁻¹ * (z * s ^ i) * s⁻¹ = s⁻¹ * (s ^ i * z) * s⁻¹ := by
    calc s⁻¹ * (z * s ^ i) * s⁻¹ = s⁻¹ * z * (s ^ i * s⁻¹) := by simp only [mul_assoc]
      _ = s⁻¹ * z * s⁻¹ * s ^ i := by rw [← c]; simp only [mul_assoc]
      _ = s ^ i * (s⁻¹ * z * s⁻¹) := h2
      _ = (s ^ i * s⁻¹) * z * s⁻¹ := by simp only [mul_assoc]
      _ = s⁻¹ * (s ^ i * z) * s⁻¹ := by rw [← c]; simp only [mul_assoc]
  have h4 := mul_left_cancel (mul_right_cancel h3)
  refine hi ?_
  have := T.F (i : ℤ) (by rw [zpow_natCast, h4, mul_assoc, T.z2, mul_one]; exact pow_mem (mem_zpowers s) i)
  rwa [zpow_natCast] at this

lemma no_15 (T : Tri z s 15) (hc : Nat.card R = 540) : False := by
  classical
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have o3 := T.ord (by norm_num) (i := 3) (q := 5) (by norm_num) (by norm_num)
  have o5 := T.ord (by norm_num) (i := 5) (q := 3) (by norm_num) (by norm_num)
  obtain ⟨P, hx⟩ := sylow (t := 108) o3 (by rw [hc]) (by norm_num)
  have h31 : s ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at o3; omega
  have h51 : s ^ 5 ≠ 1 := fun h => by rw [h, orderOf_one] at o5; omega
  have hxs : ∀ i : ℕ, s ^ i ∈ zpowers s := fun i => pow_mem (mem_zpowers s) i
  have hP : (P : Subgroup R) ≤ zpowers s := by rw [← hx, zpowers_le]; exact hxs 3
  obtain ⟨n1, n2, n3⟩ := T.num (u := 36) P hx h31 (hxs 3) (by norm_num) (by rw [hc])
  have n4 : Nat.card (Sylow 5 R) = 6 ∨ Nat.card (Sylow 5 R) = 36 := by
    have : ∀ n < 37, n ∣ 36 → n % 5 = 1 → n ≠ 1 → n = 6 ∨ n = 36 := by decide
    exact this _ (by have := Nat.le_of_dvd (by norm_num) n1; omega) n1 n2 n3
  rcases n4 with n4 | n4
  swap
  · refine T.no_small (by norm_num) P hx h31 ?_
    have h1 := (normalizer (P : Set R)).card_mul_index
    rw [← P.card_eq_index_normalizer, n4, hc] at h1
    omega
  have h35 : (s ^ 3) ^ 5 = 1 := by rw [← pow_mul]; exact T.sm
  have k5 : s ^ 5 ∈ Kr 5 R := mem_of_comm (l := 3) P hx h35 n4 (by norm_num) (by rw [← pow_mul]; exact T.sm)
    (by rw [← pow_add, ← pow_add])
  have k3 := x_notMem P T hP hx h31
  have i5 := q_dvd P T hP hx h31 h35
  have i6 := n_dvd P
  have i4 := T.four (by decide) (Kr 5 R) fun h => k3 (T.z_ker _ h)
  have c1 := T.sq_le (Kr 5 R) (hxs 5) k5
  have c2 := (Kr 5 R).card_mul_index
  rw [o5] at c1
  rw [n4] at i6
  rw [hc] at c2
  have i : 60 ∣ (Kr 5 R).index := by omega
  obtain ⟨t, ht⟩ := i
  rw [ht] at c2
  have t0 : 0 < t := Nat.pos_of_ne_zero fun h => by rw [h] at c2; omega
  have c3 : Nat.card (Kr 5 R) * t = 9 := by nlinarith
  have c4 : Nat.card (Kr 5 R) = 9 := by nlinarith
  -- the group of order 9 is commutative, and `s³` acts trivially on it
  have com := (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := Kr 5 R) (by rw [c4]; norm_num)).is_comm.comm
  let σ : MulAut (Kr 5 R) := MulAut.conjNormal (s ^ 3)
  have σ5 : σ ^ 5 = 1 := by rw [← map_pow, h35, map_one]
  let C : Subgroup (Kr 5 R) := MonoidHom.eqLocus (σ : Kr 5 R →* Kr 5 R) (MonoidHom.id _)
  have hC : ∀ k, k ∈ C ↔ σ k = k := fun k => Iff.rfl
  have cc : Nat.card C = 9 := by
    have : Fintype (Kr 5 R) := Fintype.ofFinite _
    let g : Function.End (Kr 5 R) := fun k => σ k
    have e2 : ∀ j : ℕ, ∀ k, (g ^ j) k = (σ ^ j) k := by
      intro j
      induction j with
      | zero => intro k; rfl
      | succ j ih =>
        intro k
        rw [pow_succ, pow_succ]
        exact ih (g k)
    have e1 := Equiv.Perm.card_fixedPoints_modEq (p := 5) (n := 1) (f := g) (by
      funext k
      rw [pow_one, e2, σ5]; rfl)
    rw [← Nat.card_eq_fintype_card, c4, ← Nat.card_eq_fintype_card] at e1
    have e3 : Nat.card (Function.fixedPoints g) = Nat.card C := rfl
    rw [e3] at e1
    have e4 : Nat.card C ∣ 9 := by rw [← c4]; exact card_subgroup_dvd_card C
    have : ∀ n < 10, n ∣ 9 → 9 ≡ n [MOD 5] → n = 9 := by decide
    exact this _ (by have := Nat.le_of_dvd (by norm_num) e4; omega) e4 e1
  have Ct : C = ⊤ := Subgroup.eq_top_of_card_eq _ (by rw [cc, c4])
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left T.z2
  have hy : z * s ^ 5 * z ∈ Kr 5 R := by
    have := (inferInstance : (Kr 5 R).Normal).conj_mem _ k5 z; rwa [hzi] at this
  have y3 : s ^ 3 * (z * s ^ 5 * z) = z * s ^ 5 * z * s ^ 3 := by
    have h1 : σ ⟨_, hy⟩ = ⟨_, hy⟩ := (hC _).1 (by rw [Ct]; trivial)
    have h2 := congrArg Subtype.val h1
    rw [MulAut.conjNormal_apply] at h2
    exact mul_inv_eq_iff_eq_mul.1 h2
  have y5 : s ^ 5 * (z * s ^ 5 * z) = z * s ^ 5 * z * s ^ 5 := congrArg Subtype.val (com ⟨_, k5⟩ ⟨_, hy⟩)
  refine T.no_comm (i := 5) h51 ?_
  have h6 : s = s ^ 3 * s ^ 3 * (s ^ 5) ^ 2 := by
    rw [← pow_add, ← pow_mul, ← pow_add, show 3 + 3 + 5 * 2 = 15 + 1 by norm_num, pow_succ, T.sm, one_mul]
  have g3 : Commute (s ^ 3) (z * s ^ 5 * z) := y3
  have g5 : Commute (s ^ 5) (z * s ^ 5 * z) := y5
  have g := (g3.mul_left g3).mul_left (g5.pow_left 2)
  rw [← h6] at g
  exact g.eq

lemma no_39 (T : Tri z s 39) (hc : Nat.card R = 4212) : False := by
  classical
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have o3 := T.ord (by norm_num) (i := 3) (q := 13) (by norm_num) (by norm_num)
  obtain ⟨P, hx⟩ := sylow (t := 324) o3 (by rw [hc]) (by norm_num)
  have h31 : s ^ 3 ≠ 1 := fun h => by rw [h, orderOf_one] at o3; omega
  have hP : (P : Subgroup R) ≤ zpowers s := by rw [← hx, zpowers_le]; exact pow_mem (mem_zpowers s) 3
  obtain ⟨n1, n2, n3⟩ := T.num (u := 108) P hx h31 (pow_mem (mem_zpowers s) 3) (by norm_num) (by rw [hc])
  have n4 : Nat.card (Sylow 13 R) = 27 := by
    have : ∀ n < 109, n ∣ 108 → n % 13 = 1 → n ≠ 1 → n = 27 := by decide
    exact this _ (by have := Nat.le_of_dvd (by norm_num) n1; omega) n1 n2 n3
  have hA := le_norm P hP
  set N := normalizer (P : Set R) with hN
  have cN : Nat.card N = 156 := by
    have h1 := N.card_mul_index
    rw [hN, ← P.card_eq_index_normalizer, n4, hc, ← hN] at h1
    omega
  set C := centralizer (P : Set R) with hCd
  by_cases hNC : N ≤ C
  · exact transfer P T (by norm_num) (x := s ^ 3)
      (by change s ^ 3 ∈ (P : Subgroup R); rw [← hx]; exact mem_zpowers _) h31 rfl hNC
  have cA : Nat.card (zpowers s) = 39 := by rw [Nat.card_zpowers, T.os]
  have hAC : zpowers s ≤ C := by
    rw [zpowers_le, mem_centralizer_iff]
    intro h hh
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hP hh)
    rw [← zpow_add_one, ← zpow_one_add, add_comm]
  have hCN : C ≤ N := by
    intro y hy
    have hy' := mem_centralizer_iff.1 hy
    rw [mem_set_normalizer_iff]
    intro h
    constructor
    · intro hh; rw [← hy' h hh, mul_inv_cancel_right]; exact hh
    · intro hh
      have := hy' _ hh
      have e : h = y * h * y⁻¹ := by
        rw [mul_assoc y, mul_assoc, inv_mul_cancel_right] at this
        have h3 := mul_left_cancel (a := y) (b := h) (c := h * y⁻¹ * y) (by simp)
        have h4 : y * h * y⁻¹ * y = y * (y * h * y⁻¹) := hy' _ hh
        rw [inv_mul_cancel_right] at h4
        exact mul_left_cancel h4
      rw [e]; exact hh
  have cC : Nat.card C ∣ 156 := by rw [← cN]; exact Subgroup.card_dvd_of_le hCN
  have cC' : Nat.card C ≠ 156 := fun h => hNC (Subgroup.eq_of_le_of_card_ge hCN (by rw [cN, h])).ge
  have rC : (zpowers s).relIndex C = 1 ∨ (zpowers s).relIndex C = 2 := by
    have h1 := ((zpowers s).subgroupOf C).card_mul_index
    have h2 : Nat.card ((zpowers s).subgroupOf C) = 39 := by
      rw [← cA]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAC).toEquiv
    rw [h2] at h1
    change 39 * (zpowers s).relIndex C = _ at h1
    rw [← h1] at cC cC'
    obtain ⟨t, ht⟩ := cC
    have h3 : (zpowers s).relIndex C * t = 4 := by nlinarith
    have h4 : (zpowers s).relIndex C ∣ 4 := ⟨t, h3.symm⟩
    have : ∀ n < 5, n ∣ 4 → n ≠ 4 → n = 1 ∨ n = 2 := by decide
    exact this _ (by have := Nat.le_of_dvd (by norm_num) h4; omega) h4 (fun h => cC' (by rw [h]))
  have hinC : ∀ w ∈ C, w ^ 39 = 1 → w ∈ zpowers s := by
    intro w hw h39
    have h2 : w ^ 2 ∈ zpowers s := by
      rcases rC with h | h
      · exact pow_mem (relIndex_eq_one.1 h hw) 2
      · exact Subgroup.sq_mem_of_index_two (H := (zpowers s).subgroupOf C) h ⟨w, hw⟩
    have h3 : w = (w ^ 2) ^ 20 := by rw [← pow_mul, show 2 * 20 = 39 + 1 by norm_num, pow_succ, h39, one_mul]
    rw [h3]; exact pow_mem h2 _
  have hnorm : ∀ y ∈ N, ∀ a ∈ zpowers s, y * a * y⁻¹ ∈ zpowers s := by
    intro y hy a ha
    have h1 : y * s * y⁻¹ ∈ zpowers s := by
      refine hinC _ ?_ (by rw [conj_pow, T.sm, mul_one, mul_inv_cancel])
      rw [mem_centralizer_iff]
      intro p hp
      have h2 : y⁻¹ * p * y ∈ (P : Set R) := by
        have := (mem_set_normalizer_iff.1 hy (y⁻¹ * p * y)).2
        refine this ?_
        rwa [show y * (y⁻¹ * p * y) * y⁻¹ = p by group]
      have h3 := mem_centralizer_iff.1 (hAC (mem_zpowers s)) _ h2
      have h4 := congrArg (fun v => y * v * y⁻¹) h3
      simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using h4
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
    rw [← conj_zpow]; exact zpow_mem h1 i
  have hinN : ∀ w ∈ N, w ^ 39 = 1 → w ∈ zpowers s := by
    intro w hw h39
    haveI : ((zpowers s).subgroupOf N).Normal := ⟨fun a ha y => hnorm y y.2 a ha⟩
    have h1 := ((zpowers s).subgroupOf N).card_mul_index
    have h2 : Nat.card ((zpowers s).subgroupOf N) = 39 := by
      rw [← cA]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv
    rw [h2, cN] at h1
    have h3 := ((zpowers s).subgroupOf N).pow_index_mem ⟨w, hw⟩
    rw [show ((zpowers s).subgroupOf N).index = 4 by omega] at h3
    have h4 : w ^ 4 ∈ zpowers s := h3
    have h5 : w = (w ^ 4) ^ 10 := by rw [← pow_mul, show 4 * 10 = 39 + 1 by norm_num, pow_succ, h39, one_mul]
    rw [h5]; exact pow_mem h4 _
  -- the double coset `N z ⟨s⟩`
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left T.z2
  let f : N × zpowers s → R := fun p => p.1 * z * p.2
  have hf : ¬ Function.Injective f := by
    intro h
    have := Nat.card_le_card_of_injective f h
    rw [Nat.card_prod, cN, cA, hc] at this
    omega
  refine hf ?_
  rintro ⟨⟨y, hy⟩, ⟨a, ha⟩⟩ ⟨⟨y', hy'⟩, ⟨a', ha'⟩⟩ h
  have h1 : y * z * a = y' * z * a' := h
  have h2 : y'⁻¹ * y = z * (a' * a⁻¹) * z := by
    have h3 : y = y' * z * a' * a⁻¹ * z := by
      rw [← h1, mul_inv_cancel_right, mul_assoc, T.z2, mul_one]
    conv_lhs => rw [h3]
    simp only [mul_assoc, inv_mul_cancel_left]
  have h4 : a' * a⁻¹ ∈ zpowers s := mul_mem ha' (inv_mem ha)
  obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h4
  have h39 : (a' * a⁻¹) ^ 39 = 1 := by
    rw [← hi, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, T.sm, one_zpow]
  have h5 : z * (a' * a⁻¹) * z ∈ zpowers s := by
    refine hinN _ (by rw [← h2]; exact mul_mem (inv_mem hy') hy) ?_
    have := conj_pow (a := z) (b := a' * a⁻¹) (i := 39)
    rw [hzi, h39, mul_one, T.z2] at this
    exact this
  have h6 : a' * a⁻¹ = 1 := by rw [← hi]; exact T.F i (by rw [hi]; exact h5)
  have h7 : a = a' := (mul_inv_eq_one.1 h6).symm
  rw [h6, mul_one, T.z2] at h2
  have h8 : y = y' := (inv_mul_eq_one.1 h2).symm
  subst h7 h8; rfl

/-- **No such group.** -/
theorem excl (T : Tri z s m) (hm : m ∈ [15, 21, 33, 35, 39, 45]) (hc : Nat.card R = 3 * m * (m - 3)) : False := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact T.no_15 hc
  · have := T.bot (by decide); omega
  · have := T.bot (by decide); omega
  · exact T.no_35 hc
  · exact T.no_39 hc
  · have := T.bot (by decide); omega

end Tri

end ReflCells45
