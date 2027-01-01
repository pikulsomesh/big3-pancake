import Mathlib.GroupTheory.Transfer
import ReflCells45.Main

/-! Finite groups with elements `z`, `s`, `z² = (zs)³ = 1`, where `s` has odd order `m` and `⟨s⟩ ∩ z⟨s⟩z = 1`:
counting lemmas with Sylow subgroups. -/

namespace ReflCells45

open Subgroup MulAction

universe u

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- The hypotheses on the rotation group. -/
structure Tri {R : Type u} [Group R] (z s : R) (m : ℕ) : Prop where
  z2 : z * z = 1
  z1 : z ≠ 1
  z3 : (z * s) ^ 3 = 1
  os : orderOf s = m
  F : ∀ i : ℤ, z * s ^ i * z ∈ zpowers s → s ^ i = 1

variable {R : Type u} [Group R] [Finite R] {z s : R} {m : ℕ}

namespace Tri

omit [Finite R] in
/-- An element of odd order with trivial square is trivial. -/
lemma odd_one {x : R} {k : ℕ} (hk : Odd k) (h1 : x ^ k = 1) (h2 : x * x = 1) : x = 1 := by
  obtain ⟨t, rfl⟩ := hk
  rwa [pow_succ, pow_mul, pow_two, h2, one_pow, one_mul] at h1

omit [Finite R] in
lemma sm (T : Tri z s m) : s ^ m = 1 := by rw [← T.os]; exact pow_orderOf_eq_one s

/-- **Parity.** -/
lemma four (T : Tri z s m) (hm : Odd m) (N : Subgroup R) [N.Normal] (hz : z ∉ N) : 4 ∣ N.index := by
  classical
  have : Fintype (R ⧸ N) := Fintype.ofFinite _
  let f : R →* Equiv.Perm (R ⧸ N) := MulAction.toPermHom R (R ⧸ N)
  let σ : R →* ℤˣ := Equiv.Perm.sign.comp f
  have u2 : ∀ x : ℤˣ, x * x = 1 := Int.units_mul_self
  have hs : σ s = 1 := odd_one hm (by rw [← map_pow, T.sm, map_one]) (u2 _)
  have hzs : σ (z * s) = 1 := odd_one (k := 3) (by decide) (by rw [← map_pow, T.z3, map_one]) (u2 _)
  have h1 : Equiv.Perm.sign (f z) = 1 := by
    rw [map_mul, hs, mul_one] at hzs; exact hzs
  have h2 : f z ^ 2 = 1 := by rw [← map_pow, pow_two, T.z2, map_one]
  have h0 : Fintype.card (Function.fixedPoints (f z)) = 0 := by
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨p, hp⟩ => hz ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    have h3 := QuotientGroup.eq.1 (show ((g : R) : R ⧸ N) = (z * g : R) from hp.symm)
    have h4 := ‹N.Normal›.conj_mem _ h3 g
    rwa [show g * (g⁻¹ * (z * g)) * g⁻¹ = z by group] at h4
  have h3 := Equiv.Perm.sign_of_pow_two_eq_one h2
  rw [h0, h1, Nat.sub_zero] at h3
  have h5 : Even (Fintype.card (R ⧸ N) / 2) := by
    by_contra h
    rw [(Nat.not_even_iff_odd.1 h).neg_one_pow] at h3
    exact absurd h3 (by decide)
  have h6 : 2 ∣ Fintype.card (R ⧸ N) := by
    have h7 : orderOf ((z : R) : R ⧸ N) = 2 := by
      refine orderOf_eq_prime ?_ fun h => hz ((QuotientGroup.eq_one_iff _).1 h)
      rw [pow_two, ← QuotientGroup.mk_mul, T.z2]; rfl
    rw [← h7]; exact orderOf_dvd_card
  rw [Subgroup.index, Nat.card_eq_fintype_card]
  obtain ⟨e, he⟩ := h5
  omega

/-- If `s` is not in a normal subgroup, then `3` divides its index. -/
lemma three (T : Tri z s m) (hm : Odd m) (N : Subgroup R) [N.Normal] (hs : s ∉ N) : 3 ∣ N.index := by
  have h7 : orderOf ((z * s : R) : R ⧸ N) = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime ?_ fun h => hs ?_
    · rw [← QuotientGroup.mk_pow, T.z3]; rfl
    · rw [QuotientGroup.mk_mul] at h
      have hz : (z : R ⧸ N) * z = 1 := by rw [← QuotientGroup.mk_mul, T.z2]; rfl
      have e : (z : R ⧸ N) = s := by
        rw [← mul_right_inj (z : R ⧸ N), h, hz]
      refine (QuotientGroup.eq_one_iff _).1 (odd_one hm ?_ ?_)
      · rw [← QuotientGroup.mk_pow, T.sm]; rfl
      · rw [← e]; exact hz
  rw [← h7]; exact orderOf_dvd_natCard _

/-- A normal subgroup with an element of order `q` of `⟨s⟩` has at least `q²` elements. -/
lemma sq_le (T : Tri z s m) (N : Subgroup R) [hN : N.Normal] {x : R} (hx : x ∈ zpowers s) (hxN : x ∈ N) :
    orderOf x * orderOf x ≤ Nat.card N := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left T.z2
  have conj : ∀ i : ℕ, (z * x * z) ^ i = z * x ^ i * z := fun i => by
    have := conj_pow (a := z) (b := x) (i := i)
    rwa [hzi] at this
  have hy : z * x * z ∈ N := by have := hN.conj_mem x hxN z; rwa [hzi] at this
  let f : Fin (orderOf x) × Fin (orderOf x) → N := fun p =>
    ⟨x ^ (p.1 : ℕ) * (z * x * z) ^ (p.2 : ℕ), mul_mem (pow_mem hxN _) (pow_mem hy _)⟩
  have hf : Function.Injective f := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h1 : x ^ (i : ℕ) * (z * x * z) ^ (j : ℕ) = x ^ (i' : ℕ) * (z * x * z) ^ (j' : ℕ) := congrArg Subtype.val h
    have h2 : z * (x ^ (j : ℕ) * (x ^ (j' : ℕ))⁻¹) * z = (x ^ (i : ℕ))⁻¹ * x ^ (i' : ℕ) := by
      have h3 : (z * x * z) ^ (j : ℕ) * ((z * x * z) ^ (j' : ℕ))⁻¹ = (x ^ (i : ℕ))⁻¹ * x ^ (i' : ℕ) := by
        rw [mul_inv_eq_iff_eq_mul, mul_assoc (x ^ (i : ℕ))⁻¹, ← h1, inv_mul_cancel_left]
      rw [← h3, conj, conj, mul_inv_rev, mul_inv_rev, hzi]
      simp only [mul_assoc]
      rw [← mul_assoc z z, T.z2, one_mul]
    have hxp : ∀ i : ℕ, x ^ i ∈ zpowers s := fun i => pow_mem hx i
    obtain ⟨l, hl⟩ := mem_zpowers_iff.1 (mul_mem (hxp j) (inv_mem (hxp j')))
    have h4 : x ^ (j : ℕ) * (x ^ (j' : ℕ))⁻¹ = 1 := by
      have := T.F l (by rw [hl, h2]; exact mul_mem (inv_mem (hxp _)) (hxp _))
      rwa [hl] at this
    rw [h4, mul_one, T.z2] at h2
    have e1 := pow_injOn_Iio_orderOf j.2 j'.2 (mul_inv_eq_one.1 h4)
    have e2 := pow_injOn_Iio_orderOf i.2 i'.2 (inv_mul_eq_one.1 h2.symm)
    exact Prod.ext (Fin.ext e2) (Fin.ext e1)
  have := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_eq_fintype_card] using this

section Sylow
variable {q : ℕ} [hq : Fact q.Prime] (P : Sylow q R) {x : R}

omit [Finite R] hq in
lemma le_norm (hP : (P : Subgroup R) ≤ zpowers s) : zpowers s ≤ normalizer (P : Set R) := by
  rw [zpowers_le, mem_set_normalizer_iff]
  intro h
  obtain h1 | h1 := Classical.em (h ∈ zpowers s)
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 h1
    rw [show s * s ^ i * s⁻¹ = s ^ i by rw [← zpow_one_add, add_comm, zpow_add_one, mul_inv_cancel_right]]
  · refine ⟨fun h2 => absurd (hP h2) h1, fun h2 => absurd ?_ h1⟩
    have h3 := mul_mem (mul_mem (inv_mem (mem_zpowers s)) (hP h2)) (mem_zpowers s)
    rwa [show s⁻¹ * (s * h * s⁻¹) * s = h by group] at h3

omit [Finite R] hq in
/-- `P` is not normal. -/
lemma not_conj (T : Tri z s m) (hP : (P : Subgroup R) ≤ zpowers s) (hx : x ∈ P) (hx1 : x ≠ 1) : z * x * z ∉ P := by
  intro h
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hP hx)
  exact hx1 (T.F i (hP h))

omit [Finite R] hq in
lemma norm_ne (T : Tri z s m) (hP : (P : Subgroup R) ≤ zpowers s) (hx : x ∈ P) (hx1 : x ≠ 1) :
    (normalizer (P : Set R)).index ≠ 1 := by
  intro h
  rw [index_eq_one] at h
  have h1 : z ∈ normalizer (P : Set R) := by rw [h]; trivial
  have h2 := (mem_set_normalizer_iff.1 h1 x).1 hx
  rw [inv_eq_of_mul_eq_one_left T.z2] at h2
  exact not_conj P T hP hx hx1 h2

/-- **Burnside's transfer.** -/
lemma transfer (T : Tri z s m) (hq3 : 3 < q) (hx : x ∈ P) (hx1 : x ≠ 1) (h3 : x = s ^ 3)
    (hN : normalizer (P : Set R) ≤ centralizer (P : Set R)) : False := by
  have hc : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := fun a ha b hb =>
    (mem_centralizer_iff.1 (hN (Subgroup.le_normalizer hb)) a ha)
  let f := MonoidHom.transferSylow P hN
  have c1 : ∀ u v : P, u * v = v * u := fun u v => Subtype.ext (hc u u.2 v v.2)
  have key : ∀ u : P, ∀ k : ℕ, k ≠ 0 → k < q → u ^ k = 1 → u = 1 := by
    intro u k k0 kq h
    obtain ⟨e, he⟩ := (P.2 : IsPGroup q P) u
    have hco : Nat.Coprime k (q ^ e) := by
      refine Nat.Coprime.pow_right _ (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq.out).2 fun h => ?_))
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero k0) h
      omega
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hco (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one he))
  have f1 : f z = 1 := key _ 2 (by norm_num) (by omega) (by rw [← map_pow, pow_two, T.z2, map_one])
  have f2 : f x = 1 := by
    have h4 : f (z * s) ^ 3 = 1 := by rw [← map_pow, T.z3, map_one]
    rw [map_mul, f1, one_mul, ← map_pow, ← h3] at h4; exact h4
  have h5 := MonoidHom.ker_transferSylow_disjoint P hN P P.2
  exact hx1 (disjoint_def.1 h5 f2 hx)

/-- The kernel of the action on the Sylow subgroups. -/
def Kr (q : ℕ) (R : Type u) [Group R] : Subgroup R := (MulAction.toPermHom R (Sylow q R)).ker

instance : (Kr q R).Normal := by unfold Kr; infer_instance

omit [Finite R] hq in
lemma mem_Kr {y : R} : y ∈ Kr q R ↔ ∀ Q : Sylow q R, y • Q = Q := by
  rw [Kr, MonoidHom.mem_ker, Equiv.Perm.ext_iff]; rfl

omit [Finite R] hq in
lemma Kr_le : Kr q R ≤ normalizer (P : Set R) := fun y hy => Sylow.smul_eq_iff_mem_normalizer.1 (mem_Kr.1 hy P)

lemma fix_x (hx : zpowers x = P) {Q : Sylow q R} (h : x • Q = Q) : Q = P := by
  have h1 : (P : Subgroup R) ≤ normalizer (Q : Set R) := by
    rw [← hx, zpowers_le]; exact Sylow.smul_eq_iff_mem_normalizer.1 h
  have h2 : Q ∈ fixedPoints P (Sylow q R) := ((P : Subgroup R).sylow_mem_fixedPoints_iff).2 h1
  rw [IsPGroup.sylow_mem_fixedPoints_iff P.2] at h2
  exact Sylow.ext (P.3 Q.2 h2)

/-- The generator of `P` is not in the kernel. -/
lemma x_notMem (T : Tri z s m) (hP : (P : Subgroup R) ≤ zpowers s) (hx : zpowers x = P) (hx1 : x ≠ 1) : x ∉ Kr q R := by
  intro h
  have hxP : x ∈ P := by change x ∈ (P : Subgroup R); rw [← hx]; exact mem_zpowers x
  refine norm_ne P T hP hxP hx1 ?_
  rw [← P.card_eq_index_normalizer, Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun Q Q' => (fix_x P hx (mem_Kr.1 h Q)).trans (fix_x P hx (mem_Kr.1 h Q')).symm⟩, ⟨P⟩⟩

/-- `q` divides the index of the kernel. -/
lemma q_dvd (T : Tri z s m) (hP : (P : Subgroup R) ≤ zpowers s) (hx : zpowers x = P) (hx1 : x ≠ 1)
    (hxq : x ^ q = 1) : q ∣ (Kr q R).index := by
  have h7 : orderOf ((x : R) : R ⧸ Kr q R) = q := by
    refine orderOf_eq_prime ?_ fun h => x_notMem P T hP hx hx1 ((QuotientGroup.eq_one_iff _).1 h)
    rw [← QuotientGroup.mk_pow, hxq]; rfl
  conv_lhs => rw [← h7]
  exact orderOf_dvd_natCard _

include P in
lemma n_dvd : Nat.card (Sylow q R) ∣ (Kr q R).index := by
  rw [P.card_eq_index_normalizer]; exact index_dvd_of_le (Kr_le P)

/-- If there are `q + 1` Sylow subgroups, an element of prime order that commutes with `P` is in the kernel. -/
lemma mem_of_comm (hx : zpowers x = P) (hxq : x ^ q = 1) (hn : Nat.card (Sylow q R) = q + 1) {y : R} {l : ℕ}
    [hl : Fact l.Prime] (hlq : ¬ l ∣ q) (hy : y ^ l = 1) (hc : y * x = x * y) : y ∈ Kr q R := by
  classical
  have : Fintype (Sylow q R) := Fintype.ofFinite _
  have hYp : IsPGroup l (zpowers y) := by
    refine IsPGroup.of_card_dvd_pow (n := 1) ?_
    rw [Nat.card_zpowers, pow_one]; exact orderOf_dvd_of_pow_eq_one hy
  have h1 := hYp.card_modEq_card_fixedPoints (Sylow q R)
  have hyP : y • P = P := by
    rw [Sylow.smul_eq_iff_mem_normalizer, mem_set_normalizer_iff]
    have hc2 : ∀ i : ℤ, y * x ^ i * y⁻¹ = x ^ i := fun i => by
      rw [((show Commute y x from hc).zpow_right i).eq, mul_inv_cancel_right]
    have hc3 : ∀ i : ℤ, y⁻¹ * x ^ i * y = x ^ i := fun i => by
      rw [mul_assoc, ← ((show Commute y x from hc).zpow_right i).eq, inv_mul_cancel_left]
    intro h
    change h ∈ (P : Subgroup R) ↔ y * h * y⁻¹ ∈ (P : Subgroup R)
    rw [← hx]
    constructor
    · intro h2
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 h2
      rw [hc2]; exact h2
    · intro h2
      obtain ⟨i, hi⟩ := mem_zpowers_iff.1 h2
      have : h = x ^ i := by rw [← hc3, hi]; group
      rw [this]; exact zpow_mem (mem_zpowers x) i
  have up : ∀ Q : Sylow q R, y • Q = Q → Q ∈ fixedPoints (zpowers y) (Sylow q R) := by
    intro Q hQ
    rw [(zpowers y).sylow_mem_fixedPoints_iff, zpowers_le]
    exact Sylow.smul_eq_iff_mem_normalizer.1 hQ
  obtain ⟨Q, hQ, hQP⟩ : ∃ Q : Sylow q R, y • Q = Q ∧ Q ≠ P := by
    by_contra hno
    push Not at hno
    have h2 : fixedPoints (zpowers y) (Sylow q R) = {P} := by
      ext Q
      rw [Set.mem_singleton_iff]
      refine ⟨fun h => hno Q (h ⟨y, mem_zpowers y⟩), ?_⟩
      rintro rfl; exact up _ hyP
    rw [h2, hn, Nat.card_unique] at h1
    have h3 := (Nat.modEq_iff_dvd' (by omega)).1 h1.symm
    exact hlq (by simpa using h3)
  rw [mem_Kr]
  -- the orbit of `Q`
  have hxi : ∀ i : ℕ, x ^ i • Q = Q → q ∣ i := by
    intro i h
    by_contra hi
    have hco : Nat.Coprime i q := ((Nat.Prime.coprime_iff_not_dvd hq.out).2 hi).symm
    refine hQP (fix_x P hx ?_)
    have e1 : x ∈ zpowers (x ^ i) := by
      have h5 : (x ^ i) ^ (Nat.gcdA i q) = x := by
        have h6 := Nat.gcd_eq_gcd_ab i q
        rw [hco.gcd_eq_one] at h6
        have : x ^ (((i : ℤ) * Nat.gcdA i q + q * Nat.gcdB i q)) = x := by
          rw [← h6]; simp
        rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hxq, one_zpow, mul_one] at this
        exact this
      exact mem_zpowers_iff.2 ⟨_, h5⟩
    have e2 : x ^ i ∈ normalizer (Q : Set R) := Sylow.smul_eq_iff_mem_normalizer.1 h
    exact Sylow.smul_eq_iff_mem_normalizer.2 ((zpowers_le.2 e2) e1)
  let g : Option (Fin q) → Sylow q R := fun o => o.elim P fun i => x ^ (i : ℕ) • Q
  have hxP : ∀ i : ℕ, x ^ i • P = P := fun i => by
    rw [Sylow.smul_eq_iff_mem_normalizer]
    refine Subgroup.le_normalizer ?_
    rw [← hx]; exact pow_mem (mem_zpowers x) i
  have hg : Function.Injective g := by
    have h7 : ∀ i : ℕ, x ^ i • Q ≠ P := fun i h => hQP (by
      rw [← hxP i] at h; exact smul_left_cancel _ h)
    have h8 : ∀ i j : Fin q, (i : ℕ) ≤ j → x ^ (i : ℕ) • Q = x ^ (j : ℕ) • Q → i = j := by
      intro i j hij h
      rw [show (j : ℕ) = i + (j - i) by omega, pow_add, mul_smul] at h
      have := hxi _ (smul_left_cancel _ h).symm
      have h9 := Nat.eq_zero_of_dvd_of_lt this (by have := j.2; omega)
      exact Fin.ext (by omega)
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (h7 _)
    · exact absurd h (h7 _)
    · rcases le_total (i : ℕ) j with h9 | h9
      · rw [h8 i j h9 h]
      · rw [h8 j i h9 h.symm]
  have hs : Function.Surjective g := by
    refine ((Fintype.bijective_iff_injective_and_card g).2 ⟨hg, ?_⟩).2
    rw [Fintype.card_option, Fintype.card_fin, ← hn, Nat.card_eq_fintype_card]
  intro Q'
  obtain ⟨o, rfl⟩ := hs Q'
  rcases o with _ | i
  · exact hyP
  · change y • x ^ (i : ℕ) • Q = x ^ (i : ℕ) • Q
    rw [← mul_smul, ((show Commute y x from hc).pow_right i).eq, mul_smul, hQ]

end Sylow

end Tri

end ReflCells45
