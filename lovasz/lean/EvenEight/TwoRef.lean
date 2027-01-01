import EvenEight.Turn
import EvenEight.Two

/-! With a central reflection in `D ∩ aDa` and 8 neighbours, neighbours have only one common neighbour. -/

namespace EvenEight

universe u

open Finset HardCase PathTheorem TheoremD
open ReflEvenCore (normal_K quot_facts)
open HardCase.Pts (smul_mk)
open EvenOverlap (Ref)
open Explode (flag2)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The third point of a hexagon is the only common neighbour. -/
theorem one_of_ref [Fintype G] (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) {n : ℕ} (h2n : 2 ≤ n) {B : ℕ} (R : Ref a b c D n) {Cs : List Cert}
    {ks : List (List (List ℕ))} (hC : (Cs.all fun C => C.ok && decide (C.live.length ≤ B)) = true)
    (hks : goodAll (2 * n) Cs ks = true) (hv : B < Nat.card (G ⧸ D)) (p q : G ⧸ D) (hpq : Adj a b D p q) :
    (univ.filter fun s => Adj a b D p s ∧ Adj a b D q s).card ≤ 1 := by
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have ecb : ∀ i : ℕ, (c * b) ^ i = ((b * c) ^ i)⁻¹ := fun i => by rw [← inv_pow, mul_inv_rev, ib, ic]
  -- the rotations in `D ∩ aDa`
  obtain ⟨K, hin⟩ : ∃ K : Subgroup G, ∀ x, x ∈ K ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D := by
    refine ⟨Subgroup.zpowers (b * c) ⊓ D.map (MulAut.conj a).toMonoidHom, fun x => ?_⟩
    rw [Subgroup.mem_inf]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hx'
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx'
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      rwa [show a * (a * y * a) * a = y by simp only [mul_assoc, ha2, ← mul_assoc a a, one_mul, mul_one]]
    · intro h
      refine Subgroup.mem_map.2 ⟨_, h, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      simp only [mul_assoc, ha2, ← mul_assoc a a, one_mul, mul_one]
  have hnorm : K.Normal := normal_K H I xa xb xc hin
  have hKz : K ≤ Subgroup.zpowers (b * c) := fun x hx => ((hin x).1 hx).1
  have hbcK : b * c ∉ K := fun h => by
    have h1 := ((hin _).1 (K.inv_mem h)).2
    rw [show (b * c)⁻¹ = (c * b) ^ (1 : ℤ) by rw [mul_inv_rev, ib, ic, zpow_one], R.rot] at h1
    have := Int.le_of_dvd (by norm_num) h1
    omega
  let π : G →* G ⧸ K := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hk : π.ker = K := QuotientGroup.ker_mk' _
  obtain ⟨Iq, Hq, hKD, χq, hχ⟩ := quot_facts H I xa xb xc hπ (by rw [hk]; exact hKz) (by rwa [hk])
  have hvq : Nat.card ((G ⧸ K) ⧸ D.map π) = Nat.card (G ⧸ D) := Subgroup.index_map_eq _ hπ hKD
  have hback : ∀ x, π x ∈ D.map π → x ∈ D := by
    rintro x ⟨y, hy, h⟩
    have h1 : y⁻¹ * x ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    exact (D.mul_mem_cancel_left (D.inv_mem hy)).1 (hKD h1)
  have hm : (π b * π c) ^ (2 * n) = 1 := by
    have h1 : ((b * c) ^ (2 * n))⁻¹ ∈ K := by
      refine (hin _).2 ⟨Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _), ?_⟩
      rw [← ecb, ← zpow_natCast, R.rot]
      push_cast; rfl
    rw [← map_mul, ← map_pow]
    exact MonoidHom.mem_ker.1 (by rw [hk]; exact inv_mem_iff.1 h1)
  have hinv : ((π b * π c) ^ n)⁻¹ = (π b * π c) ^ n := by
    rw [inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul, hm]
  have e2 : Cert.ev (π a) (π b) (π c) (wd (2 * n)) = (π b * π c) ^ n := ev_two Iq n
  have e1 : Cert.ev (π a) (π b) (π c) (wd (2 * n + 1)) = (π b * π c) ^ n * π b := by
    rw [wd_succ, Cert.ev_append, e2, show 1 + 2 * n % 2 = 1 by omega]; simp [Cert.ev, Cert.lt]
  have hcb : ∀ i : ℕ, (π c * π b) ^ i = ((π b * π c) ^ i)⁻¹ := fun i => by
    rw [← map_mul, ← map_pow, ecb, map_inv, map_pow, map_mul]
  have hcen : π a * ((π b * π c) ^ n * π b) * π a = (π b * π c) ^ n * π b := by
    have h1 := congrArg π R.cen
    simp only [map_mul, zpow_natCast, map_pow] at h1
    rw [hcb, hinv] at h1
    have h2 : π b * (π b * π c) ^ n = (π b * π c) ^ n * π b := by
      have h3 : SemiconjBy (π b) (π b * π c) (π c * π b) := by
        change π b * (π b * π c) = π c * π b * π b
        rw [← mul_assoc, Iq.b2, one_mul, mul_assoc, Iq.b2, mul_one]
      rw [(h3.pow_right n).eq, hcb, hinv]
    rw [h1, h2]
  have hrr : ((π b * π c) ^ n * π b) * ((π b * π c) ^ n * π b) = 1 := by
    have h3 : SemiconjBy (π b) (π b * π c) (π c * π b) := by
      change π b * (π b * π c) = π c * π b * π b
      rw [← mul_assoc, Iq.b2, one_mul, mul_assoc, Iq.b2, mul_one]
    calc _ = (π b * π c) ^ n * (π b * (π b * π c) ^ n) * π b := by group
      _ = (π b * π c) ^ n * ((π b * π c) ^ n)⁻¹ * (π b * π b) := by
        rw [(h3.pow_right n).eq, hcb]; group
      _ = 1 := by rw [mul_inv_cancel, one_mul, Iq.b2]
  -- an element of `D` that stays in `D` modulo `K` when conjugated by `a`
  have stay : ∀ x ∈ D, π x = 1 ∨ π x = (π b * π c) ^ n * π b → ((x * a : G) : G ⧸ D) = (a : G) := by
    intro x hx h
    refine (QuotientGroup.eq.2 ?_).symm
    rw [ia, ← mul_assoc]
    refine hback _ ?_
    rcases h with h | h
    · rw [map_mul, map_mul, h, mul_one, Iq.a2]; exact Subgroup.one_mem _
    · rw [map_mul, map_mul, h, hcen, ← h]; exact Subgroup.mem_map_of_mem π hx
  obtain ⟨hne, g, hp, hq⟩ := hpq
  obtain ⟨e, rfl, rfl, -⟩ := flag2 H hp hq hne
  have turn : ∀ s, Adj a b D ((e : G) : G ⧸ D) s ∧ Adj a b D ((e * a : G) : G ⧸ D) s →
      s = ((e * (b * a) : G) : G ⧸ D) := by
    rintro s ⟨⟨h1, g1, h2, h3⟩, h4, g2, h5, h6⟩
    obtain ⟨f, k1, k2, -⟩ := flag2 H h2 h3 h1
    obtain ⟨f', l1, l2, -⟩ := flag2 H h5 h6 h4
    obtain ⟨x, hx, hxf⟩ : ∃ x ∈ D, f = e * x := ⟨e⁻¹ * f, QuotientGroup.eq.1 k1.symm, by group⟩
    obtain ⟨y, hy, hyf⟩ : ∃ y ∈ D, f' = e * a * y := ⟨(e * a)⁻¹ * f', QuotientGroup.eq.1 l1.symm, by group⟩
    have h7 : (e * x * a)⁻¹ * (e * a * y * a) ∈ D := QuotientGroup.eq.1 (by rw [← hxf, ← hyf, k2, l2])
    obtain ⟨z, hz, hzz⟩ : ∃ z ∈ D, z = (e * x * a)⁻¹ * (e * a * y * a) := ⟨_, h7, rfl⟩
    have h8 : a * x * a * z * a * y⁻¹ = 1 := by
      rw [hzz]; simp only [mul_inv_rev, ia, mul_assoc]
      simp only [← mul_assoc a a, ha2, one_mul, mul_inv_cancel_left, inv_mul_cancel_left,
        mul_inv_cancel]
    have hs : s = e • ((x * a : G) : G ⧸ D) := by rw [← k2, hxf, mul_assoc, smul_mk]
    obtain ⟨i, hi, e3⟩ := exists_wd' Iq (by omega : 0 < 2 * n) hm Hq.D_eq (Subgroup.mem_map_of_mem π hx)
    obtain ⟨j, hj, e4⟩ := exists_wd' Iq (by omega : 0 < 2 * n) hm Hq.D_eq (Subgroup.mem_map_of_mem π hz)
    obtain ⟨k, hkk, e5⟩ := exists_wd' Iq (by omega : 0 < 2 * n) hm Hq.D_eq
      (Subgroup.mem_map_of_mem π (D.inv_mem hy))
    have hrel : Cert.ev (π a) (π b) (π c) (rel3 i j k) = 1 := by
      rw [ev_rel3, ← e3, ← e4, ← e5, ← map_one π, ← h8]; simp only [map_mul]
    have hpar : (i + j + k) % 2 = 1 := by
      have h3 := congrArg χq hrel
      rw [ev_rel3] at h3
      simp only [map_mul, hχ, xa, map_one] at h3
      rw [chi_wd (by rw [hχ, xb]) (by rw [hχ, xc]), chi_wd (by rw [hχ, xb]) (by rw [hχ, xc]),
        chi_wd (by rw [hχ, xb]) (by rw [hχ, xc])] at h3
      have hp : ∀ i : ℕ, ((-1 : ℤˣ)) ^ i = if i % 2 = 0 then 1 else -1 := fun i => by
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · rw [(Nat.even_iff.2 h).neg_one_pow, ite_eq_left h]
        · rw [(Nat.odd_iff.2 h).neg_one_pow, ite_eq_right (by omega)]
      rw [hp i, hp j, hp k] at h3
      rcases Nat.mod_two_eq_zero_or_one i with e1 | e1 <;>
        rcases Nat.mod_two_eq_zero_or_one j with e2 | e2 <;>
        rcases Nat.mod_two_eq_zero_or_one k with e3 | e3 <;>
        rw [e1, e2, e3] at h3 <;> first | omega | exact absurd h3 (by decide)
    by_cases hi2 : 2 ≤ i ∧ i ≠ 2 * n ∧ i ≠ 2 * n + 1
    · have := card_le_of_rel3 Hq Iq (by omega : 0 < 2 * n) hm (by rw [e1]; exact hcen) (by rw [e1]; exact hrr)
        hC hks hi hj hkk hi2.1 hi2.2.1 hi2.2.2 hpar hrel
      rw [hvq] at this
      omega
    -- `s` is `eaD` or the third point
    have h9 : ((a : G) : G ⧸ D) = ((x * a : G) : G ⧸ D) → False := fun h => h4 (by
      rw [hs, ← h, smul_mk])
    have h10 : ((b * (b * x) * a : G) : G ⧸ D) = ((x * a : G) : G ⧸ D) := by
      rw [← mul_assoc b b, I.b2, one_mul]
    have hbx : ((b * x * a : G) : G ⧸ D) = (a : G) → s = ((e * (b * a) : G) : G ⧸ D) := fun h => by
      rw [hs, ← h10, mul_assoc b, ← smul_mk b, h, smul_mk, smul_mk]
    have hbD := D.mul_mem H.b_mem hx
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 * n ∨ i = 2 * n + 1) with rfl | rfl | rfl | rfl
    · exact (h9 (stay x hx (Or.inl (by rw [e3]; simp [wd]))).symm).elim
    · refine hbx (stay _ hbD (Or.inl ?_))
      rw [map_mul, e3]; simp [wd, Cert.ev, Cert.lt, Iq.b2]
    · refine hbx (stay _ hbD (Or.inr ?_))
      have h3 : SemiconjBy (π b) (π b * π c) (π c * π b) := by
        change π b * (π b * π c) = π c * π b * π b
        rw [← mul_assoc, Iq.b2, one_mul, mul_assoc, Iq.b2, mul_one]
      rw [map_mul, e3, e2, (h3.pow_right n).eq, hcb, hinv]
    · exact (h9 (stay x hx (Or.inr (by rw [e3, e1]))).symm).elim
  refine card_le_one.2 fun s hs s' hs' => ?_
  rw [turn s (mem_filter.1 hs).2, turn s' (mem_filter.1 hs').2]

end EvenEight
