import Order4.Small
import HardCase.ShortWords

/-! Theorem K of `lovasz/ORDER4.md`: `(ab)³ = 1` and `|ac| = 4` or `|bc| = 4` give a Hamilton
cycle. -/

namespace Order4

universe u

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G] {a b c : G}

namespace Four4
variable {χ : G →* ℤˣ} (H : Four4 a b c χ)
include H

/-- `n = 4`, `β = 2`: the number of points is a power of 3. In the group of the points, `ab` and
`c(ab)c` generate a normal 3-group, which is transitive on the points. -/
lemma odd42 [Finite G] (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((4 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (1 + 1) • pt a b c) :
    Odd (Nat.card (G ⧸ Subgroup.closure {b, c})) := by
  set K := Subgroup.zpowers ((b * c) ^ 4) with hK
  have hN : K.Normal := H.normal hn
  -- the permutations of the points
  let ψ : G →* Equiv.Perm (G ⧸ Subgroup.closure {b, c}) := MulAction.toPermHom _ _
  have hψ : ∀ x ∈ K, ψ x = 1 := by
    intro x hx
    ext p
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    change ((x * g : G) : G ⧸ Subgroup.closure {b, c}) = (g : G)
    refine (QuotientGroup.eq.2 (H.N_le (n := 4) ?_)).symm
    have := hN.conj_mem x hx g⁻¹
    rwa [inv_inv, mul_assoc] at this
  set A := ψ a with hA
  set B := ψ b with hB
  set C := ψ c with hC
  have A2 : A * A = 1 := by rw [hA, ← map_mul, H.B.I.a2, map_one]
  have B2 : B * B = 1 := by rw [hB, ← map_mul, H.B.I.b2, map_one]
  have C2 : C * C = 1 := by rw [hC, ← map_mul, H.B.I.c2, map_one]
  have ia : A⁻¹ = A := inv_eq_of_mul_eq_one_left A2
  have ib : B⁻¹ = B := inv_eq_of_mul_eq_one_left B2
  have ic : C⁻¹ = C := inv_eq_of_mul_eq_one_left C2
  -- commuting involutions
  have comm : ∀ x y : Equiv.Perm (G ⧸ Subgroup.closure {b, c}), x⁻¹ = x → y⁻¹ = y →
      (x * y) ^ 2 = 1 → x * y = y * x := by
    intro x y hx hy hxy
    rw [pow_two] at hxy
    rw [eq_inv_of_mul_eq_one_left hxy, mul_inv_rev, hx, hy]
  have cinv : ∀ x : Equiv.Perm (G ⧸ Subgroup.closure {b, c}), x⁻¹ = x →
      (C * x * C)⁻¹ = C * x * C := fun x hx => by
    rw [mul_inv_rev, mul_inv_rev, hx, ic, mul_assoc]
  set A' := C * A * C with hA'
  set B' := C * B * C with hB'
  have k1 : A * A' = A' * A := comm _ _ ia (cinv _ ia) (by
    have : (A * A') ^ 2 = ψ ((a * c) ^ 4) := by
      rw [hA']; simp only [map_mul, pow_succ, pow_zero, one_mul, mul_assoc]; rfl
    rw [this, H.h4, map_one])
  have k2 : A * B' = B' * A := comm _ _ ia (cinv _ ib) (by
    have : (A * B') ^ 2 = ψ ((a * (c * (b * c) ^ 1)) ^ 2) := by
      rw [hB']; simp only [map_mul, pow_succ, pow_zero, one_mul, mul_assoc]; rfl
    rw [this, hψ _ (H.rho_mem hn hk)])
  have k3 : B * B' = B' * B := comm _ _ ib (cinv _ ib) (by
    have : (B * B') ^ 2 = ψ ((b * c) ^ 4) := by
      rw [hB']; simp only [map_mul, pow_succ, pow_zero, one_mul, mul_assoc]; rfl
    rw [this, hψ _ (Subgroup.mem_zpowers _)])
  have conjC : ∀ x : Equiv.Perm (G ⧸ Subgroup.closure {b, c}),
      C * (C * x * C) * C = x := fun x => by
    rw [← mul_assoc, ← mul_assoc, C2, one_mul, mul_assoc, C2, mul_one]
  have Cmul : ∀ x y : Equiv.Perm (G ⧸ Subgroup.closure {b, c}),
      C * (x * y) * C = (C * x * C) * (C * y * C) := fun x y => by
    simp only [mul_assoc]; rw [← mul_assoc C C, C2, one_mul]
  have k4 : B * A' = A' * B := by
    have h1 : C * (A * B') * C = C * (B' * A) * C := congrArg (fun x => C * x * C) k2
    have h2 := (Cmul A B').symm.trans (h1.trans (Cmul B' A))
    have h3 : C * B' * C = B := conjC B
    rw [h3] at h2
    exact h2.symm
  set t := A * B with ht
  set t' := A' * B' with ht'
  have t3 : t ^ 3 = 1 := by rw [ht, hA, hB, ← map_mul, ← map_pow, H.h3, map_one]
  have hCt : C * t * C = t' := Cmul A B
  have hCt' : C * t' * C = t := by rw [← hCt, conjC]
  have t3' : t' ^ 3 = 1 := by
    have : (C * t * C⁻¹) ^ 3 = C * t ^ 3 * C⁻¹ := conj_pow
    rw [ic, hCt, t3, mul_one, C2] at this
    exact this
  have hAt : A * t * A = t⁻¹ := by
    rw [ht, mul_inv_rev, ia, ib, ← mul_assoc, A2, one_mul]
  have hBt : B * t * B = t⁻¹ := by
    rw [ht, mul_inv_rev, ia, ib, mul_assoc, mul_assoc, B2, mul_one]
  have hAt' : A * t' * A = t' := by
    have : A * t' = t' * A := by rw [ht', ← mul_assoc, k1, mul_assoc, k2, ← mul_assoc]
    rw [this, mul_assoc, A2, mul_one]
  have hBt' : B * t' * B = t' := by
    have : B * t' = t' * B := by rw [ht', ← mul_assoc, k4, mul_assoc, k3, ← mul_assoc]
    rw [this, mul_assoc, B2, mul_one]
  have htt : t * t' = t' * t := by
    have h1 : A * t' = t' * A := by rw [ht', ← mul_assoc, k1, mul_assoc, k2, ← mul_assoc]
    have h2 : B * t' = t' * B := by rw [ht', ← mul_assoc, k4, mul_assoc, k3, ← mul_assoc]
    rw [ht, mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  -- the 3-group
  have pz : ∀ x : Equiv.Perm (G ⧸ Subgroup.closure {b, c}), x ^ 3 = 1 →
      IsPGroup 3 (Subgroup.zpowers x) := by
    rintro x hx ⟨_, k, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (x ^ k) ^ (3 ^ 1) = 1
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, one_zpow]
  let T := Subgroup.zpowers t ⊔ Subgroup.zpowers t'
  have hT : IsPGroup 3 T := by
    refine (pz t t3).to_sup_of_normal_right' (pz t' t3') ?_
    rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
    have hc : ∀ k : ℤ, t * t' ^ k * t⁻¹ = t' ^ k := fun k => by
      have : t * t' ^ k = t' ^ k * t := (Commute.zpow_right (show Commute t t' from htt) k)
      rw [this, mul_inv_cancel_right]
    intro x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, (hc k).symm⟩
    · rintro ⟨k, hk'⟩
      refine ⟨k, ?_⟩
      change t' ^ k = t * x * t⁻¹ at hk'
      change t' ^ k = x
      rw [← hc k] at hk'
      exact mul_left_cancel (mul_right_cancel hk')
  have htT : t ∈ T := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
  have htT' : t' ∈ T := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  have hnorm : ∀ y : Equiv.Perm (G ⧸ Subgroup.closure {b, c}), y⁻¹ = y → y * t * y ∈ T →
      y * t' * y ∈ T → ∀ x ∈ T, y * x * y ∈ T := by
    intro y hy h1 h2 x hx
    have h3 : T ≤ T.comap (MulAut.conj y).toMonoidHom := by
      refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le, Subgroup.mem_comap] <;>
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hy] <;> assumption
    have h4 := h3 hx
    rw [Subgroup.mem_comap] at h4
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hy] using h4
  let o : G ⧸ Subgroup.closure {b, c} := ((1 : G) : G ⧸ Subgroup.closure {b, c})
  have hDo : ∀ x ∈ Subgroup.closure ({b, c} : Set G), ψ x o = o := fun x hx => by
    change ((x * 1 : G) : G ⧸ Subgroup.closure {b, c}) = _
    rw [mul_one]; exact (QuotientGroup.eq.2 (by simpa using hx)).symm
  have hall : ∀ g : G, ∃ x ∈ T, ψ g o = x o := by
    intro g
    have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.B.gen]; trivial
    have step : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧
        ∀ g, (∃ x ∈ T, ψ g o = x o) → ∃ x ∈ T, ψ (y * g) o = x o := by
      have mv : ∀ y : G, (ψ y) * (ψ y) = 1 → (∀ x ∈ T, ψ y * x * ψ y ∈ T) →
          (∃ x ∈ T, ψ y o = x o) → ∀ g, (∃ x ∈ T, ψ g o = x o) →
          ∃ x ∈ T, ψ (y * g) o = x o := by
        rintro y hy h1 ⟨z, hz, hz'⟩ g ⟨x, hx, hx'⟩
        refine ⟨ψ y * x * ψ y * z, T.mul_mem (h1 x hx) hz, ?_⟩
        rw [map_mul, Equiv.Perm.mul_apply, hx', Equiv.Perm.mul_apply, ← hz',
          Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply (ψ y) (ψ y), hy]
        rfl
      rintro y (rfl | rfl | rfl)
      · refine ⟨inv_eq_of_mul_eq_one_left H.B.I.a2, mv _ A2 (hnorm A ia
          (by rw [hAt]; exact T.inv_mem htT) (by rw [hAt']; exact htT')) ⟨t, htT, ?_⟩⟩
        rw [ht, Equiv.Perm.mul_apply, hB, hDo b H.B.b_mem]
      · exact ⟨inv_eq_of_mul_eq_one_left H.B.I.b2, mv _ B2 (hnorm B ib
          (by rw [hBt]; exact T.inv_mem htT) (by rw [hBt']; exact htT'))
          ⟨1, T.one_mem, hDo _ H.B.b_mem⟩⟩
      · exact ⟨inv_eq_of_mul_eq_one_left H.B.I.c2, mv _ C2 (hnorm C ic
          (by rw [hCt]; exact htT') (by rw [hCt']; exact htT)) ⟨1, T.one_mem, hDo _ H.B.c_mem⟩⟩
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨1, T.one_mem, by rw [map_one]⟩
    | mul_left y hy z _ ih => exact (step y hy).2 _ ih
    | inv_mul_cancel y hy z _ ih => rw [(step y hy).1]; exact (step y hy).2 _ ih
  have hfact : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨m, hm⟩ := hT.card_orbit o
  have huniv : MulAction.orbit T o = Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨x, hx, hx'⟩ := hall g
    refine ⟨⟨x, hx⟩, ?_⟩
    change x o = _
    rw [← hx']
    change ((g * 1 : G) : G ⧸ Subgroup.closure {b, c}) = _
    rw [mul_one]
  rw [huniv, Nat.card_congr (Equiv.Set.univ _)] at hm
  rw [hm]; exact Odd.pow (by decide)

/-- `(ac)²` is not in `⟨b, c⟩`. -/
lemma ac2 {n : ℕ} : (a * c) ^ 2 ∉ Subgroup.zpowers ((b * c) ^ n) := fun e => by
  have := Subgroup.mul_mem _ (H.N_le e) H.B.c_mem
  rw [pow_two] at this
  simp only [mul_assoc, H.B.I.c2, mul_one] at this
  rw [← mul_assoc] at this
  exact H.aca this

/-- **At most six neighbours.** -/
theorem small [Fintype G] [DecidableEq G]
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : (nbrs a (Subgroup.closure {b, c})).ncard ≤ 6)
    (h6 : (nbrs a (Subgroup.closure {b, c})).ncard = 6 →
      ∃ g ∈ Subgroup.closure {b, c}, a • c • pt a b c = g • pt a b c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ (n : ℤ) ∣ k :=
    ⟨_, fun k => MulAction.zpow_smul_eq_iff_minimalPeriod_dvd⟩
  have hn0 : 0 < n := by
    have h1 := (hn (orderOf (b * c))).1 (by rw [zpow_natCast, pow_orderOf_eq_one, one_smul])
    exact Nat.pos_of_dvd_of_pos (by exact_mod_cast h1) (orderOf_pos _)
  have hinj : ∀ i j : ℤ, (b * c) ^ i • pt a b c = (b * c) ^ j • pt a b c ↔ (n : ℤ) ∣ i - j := by
    intro i j
    rw [← hn, sub_eq_neg_add, zpow_add, mul_smul, zpow_neg, inv_smul_eq_iff]
  have hnb : ∀ x ∈ Subgroup.closure ({b, c} : Set G),
      x • pt a b c ∈ nbrs a (Subgroup.closure {b, c}) := fun x hx => ⟨x, hx, rfl⟩
  have hfin : (nbrs a (Subgroup.closure ({b, c} : Set G))).Finite := Set.toFinite _
  have hsame : ∀ i j : Fin n, (n : ℤ) ∣ (i : ℤ) - j → i = j := by
    intro i j hij
    have := Int.eq_zero_of_abs_lt_dvd hij (by rw [abs_lt]; constructor <;> omega)
    exact Fin.ext (by omega)
  have hnd : n ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := by
    have : Finite (nbrs a (Subgroup.closure ({b, c} : Set G))) := hfin
    have h1 := Nat.card_le_card_of_injective
      (fun i : Fin n => (⟨_, hnb _ (H.r_mem i)⟩ : nbrs a (Subgroup.closure ({b, c} : Set G))))
      fun i j hij => hsame i j ((hinj _ _).1 (congrArg Subtype.val hij))
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have hac := H.ac2 (n := n)
  by_cases hrefl : ∃ k : ℤ, b • pt a b c = (b * c) ^ k • pt a b c
  · -- `b` moves `aD` like a rotation
    obtain ⟨β, hβn, hβ⟩ : ∃ β < n, b • pt a b c = (b * c) ^ β • pt a b c := by
      obtain ⟨k, hk⟩ := hrefl
      refine ⟨(k % n).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos k (by exact_mod_cast hn0 : (0 : ℤ) < n)
        omega
      · rw [hk, ← zpow_natCast, hinj, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
        exact Int.dvd_self_sub_emod
    have h0 : β ≠ 0 := by
      rintro rfl
      rw [pow_zero, one_smul] at hβ
      exact H.b_ne hβ
    have h1 : β ≠ 1 := by
      rintro rfl
      rw [pow_one, H.bc_smul, smul_left_cancel_iff] at hβ
      exact H.c_ne hβ
    have hn6 : n ≤ 6 := hnd.trans hd
    have hcases : (n = 3 ∧ β = 2) ∨ (n = 4 ∧ β = 2) ∨ (n = 4 ∧ β = 3) ∨ (n = 5 ∧ β = 2) ∨
        (n = 5 ∧ β = 3) ∨ (n = 5 ∧ β = 4) ∨ (n = 6 ∧ β = 5) ∨
        (n = 6 ∧ (β = 2 ∨ β = 3 ∨ β = 4)) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hβ'⟩
    · exact (H.case32 hn hβ).elim
    · exact absurd hv (Nat.not_even_iff_odd.2 (H.odd42 hn hβ))
    · refine hamilton_oct H.B.I H.B.gen H.h3 H.h4 χ H.xa H.xb H.xc (H.normal hn)
        (H.conj_a_eq hn) ?_ hac
      have e : c * b * c * b * c = c * (b * c) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [e]; exact H.rho_mem hn hβ
    · exact (H.case52 hn hβ).elim
    · exact (H.case53 hn hβ).elim
    · exact (H.case54 hn hβ).elim
    · exact (H.case65 hn hβ).elim
    · -- `acaD` is a neighbour of `D`
      exfalso
      obtain ⟨g, hg, hq⟩ := h6 (by omega)
      obtain ⟨i, hi⟩ : ∃ i : ℤ, a • c • pt a b c = (b * c) ^ i • pt a b c := by
        rcases ((dihedral H.B.I).2.2 g).1 hg with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact ⟨i, by rw [hq, ← hi]⟩
        · change (b * c) ^ i = b * g at hi
          refine ⟨-i + β, ?_⟩
          have h2 : g = (b * c) ^ (-i) * b := by
            rw [← H.flip, hi, ← mul_assoc, H.B.I.b2, one_mul]
          rw [hq, h2, mul_smul, hβ, smul_smul, zpow_add, zpow_natCast]
      have h3 := H.c_aca
      rw [hi] at h3
      have h4 : c = (b * c) ^ (-1 : ℤ) * b := by
        rw [zpow_neg_one, mul_inv_rev, inv_mul_cancel_right,
          inv_eq_of_mul_eq_one_left H.B.I.c2]
      have h5 : c • (b * c) ^ i • pt a b c = (b * c) ^ (-1 - i + β) • pt a b c := by
        have h8 : c * (b * c) ^ i = (b * c) ^ (-1 - i) * b := by
          have : c * (b * c) ^ i = (b * c) ^ (-1 : ℤ) * b * (b * c) ^ i := by rw [← h4]
          rw [this, mul_assoc, H.flip, ← mul_assoc, ← zpow_add]; rfl
        rw [smul_smul, h8, mul_smul, hβ, smul_smul, ← zpow_natCast, ← zpow_add]
      rw [h5, hinj] at h3
      push_cast at h3
      have hβ3 : β = 3 := by omega
      subst hβ3
      have h7 : i % 6 = 1 ∨ i % 6 = 4 := by push_cast at h3; omega
      refine H.case63 hn hβ (i % 6).toNat (by omega) ?_
      rw [hi, ← zpow_natCast, hinj]
      push_cast
      omega
  · -- the two rotation orbits are different
    push Not at hrefl
    have h2n : 2 * n ≤ (nbrs a (Subgroup.closure ({b, c} : Set G))).ncard := by
      have : Finite (nbrs a (Subgroup.closure ({b, c} : Set G))) := hfin
      have hne : ∀ i j : ℤ, (b * c) ^ i • pt a b c ≠ ((b * c) ^ j * b) • pt a b c := by
        intro i j e
        refine hrefl (-j + i) ?_
        rw [zpow_add, mul_smul, e, mul_smul, zpow_neg, inv_smul_smul]
      have h1 := Nat.card_le_card_of_injective
        (fun i : Fin n ⊕ Fin n => (Sum.elim (fun i : Fin n => ⟨_, hnb _ (H.r_mem i)⟩)
          (fun i : Fin n => ⟨_, hnb _ (Subgroup.mul_mem _ (H.r_mem i) H.B.b_mem)⟩) i :
            nbrs a (Subgroup.closure ({b, c} : Set G)))) (by
        rintro (i | i) (j | j) hij
        · exact congrArg Sum.inl (hsame i j ((hinj _ _).1 (congrArg Subtype.val hij)))
        · exact absurd (congrArg Subtype.val hij) (hne _ _)
        · exact absurd (congrArg Subtype.val hij).symm (hne _ _)
        · have h2 : ((b * c) ^ (i : ℤ) * b) • pt a b c = ((b * c) ^ (j : ℤ) * b) • pt a b c :=
            congrArg Subtype.val hij
          have e : ∀ k : ℤ, (b * c) ^ k * b = b * (b * c) ^ (-k) := fun k => by
            rw [H.flip, neg_neg]
          rw [e, e, mul_smul, mul_smul, smul_left_cancel_iff, hinj] at h2
          refine congrArg Sum.inr (hsame i j ?_)
          rw [← dvd_neg]; convert h2 using 1; ring)
      rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Nat.card_coe_set_eq] at h1
      omega
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · -- `baD = caD`, so `a` fixes `caD`
      exfalso
      have h1 : b • pt a b c = c • pt a b c := by
        have h2 := (hinj 1 0).2 (by simp)
        have h3 : c • pt a b c = b • (b * c) ^ (1 : ℤ) • pt a b c := by
          rw [smul_smul, zpow_one, ← mul_assoc, H.B.I.b2, one_mul]
        rw [h3, h2, zpow_zero, one_smul]
      have h4 : a • b • pt a b c = b • pt a b c := by
        change ((a * (b * a) : G) : G ⧸ Subgroup.closure {b, c}) = (b * a : G)
        rw [← mul_assoc, H.B.braid]; exact QuotientGroup.mk_mul_of_mem _ H.B.b_mem
      rw [h1] at h4
      have h6 := H.c_aca
      rw [h4, smul_smul, H.B.I.c2, one_smul] at h6
      exact H.c_ne h6.symm
    · exact hamilton_cube H.B.I H.B.gen H.h3 H.h4 χ H.xa H.xb H.xc (H.normal hn) hac
    · -- a reflection fixes `aD`
      exfalso
      obtain ⟨g, hg, hq⟩ := h6 (by omega)
      have h3 := H.c_aca
      rw [hq, smul_smul] at h3
      have h7 : (g⁻¹ * c * g) • pt a b c = pt a b c := by
        rw [mul_assoc, mul_smul, h3, inv_smul_smul]
      have hodd : χ (b * (g⁻¹ * c * g)) = 1 := by
        rw [map_mul, map_mul, map_mul, H.xb, H.xc, map_inv, mul_comm (χ g)⁻¹, mul_assoc (-1 : ℤˣ),
          inv_mul_cancel]; decide
      obtain ⟨k, hk⟩ := H.even_mem (Subgroup.mul_mem _ H.B.b_mem
        (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) H.B.c_mem) hg)) hodd
      refine hrefl k ?_
      rw [← hk, mul_smul, h7]

/-- **The loop meets four points.** -/
theorem hamilton_four [Fintype G] [DecidableEq G]
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  classical
  have hw : ∀ i, HardCase.walk a (fun _ => c) i = (a * c) ^ i := walk_const c
  have P : Pts a b c (Subgroup.closure {b, c}) := ⟨H.B.hex, H.B.I.c2, rfl, H.B.gen, H.B.a_notMem⟩
  have W : ShortWalk a b c (Subgroup.closure {b, c}) 4 fun _ => c := by
    refine ⟨fun _ => Or.inr rfl, by rw [hw, H.h4], ?_⟩
    have n1 : a * c ∉ Subgroup.closure {b, c} := fun e =>
      H.B.a_notMem ((Subgroup.mul_mem_cancel_right _ H.B.c_mem).1 e)
    have n2 : (a * c) ^ 2 ∉ Subgroup.closure {b, c} := fun e => H.aca (by
      have : (a * c) ^ 2 = a * c * a * c := by rw [pow_two]; simp only [mul_assoc]
      rw [this] at e; exact (Subgroup.mul_mem_cancel_right _ H.B.c_mem).1 e)
    have n3 : (a * c) ^ 3 ∉ Subgroup.closure {b, c} := fun e => n1 (by
      have : (a * c) ^ 3 = (a * c)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, H.h4])
      rw [this] at e; exact (Subgroup.inv_mem_iff _).1 e)
    have key : ∀ i j, i < j → j < 4 → ((HardCase.walk a (fun _ => c) i : G) :
        G ⧸ Subgroup.closure {b, c}) ≠ (HardCase.walk a (fun _ => c) j : G) := by
      intro i j hij hj e
      rw [hw, hw] at e
      have e1 := QuotientGroup.eq.1 e
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
      rw [add_assoc, pow_add, inv_mul_cancel_left] at e1
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl
      exacts [n1 (by simpa using e1), n2 e1, n3 e1]
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    exacts [absurd e (key i j h hj), h, absurd e.symm (key j i h hi)]
  set Z := walkPoints a (Subgroup.closure {b, c}) 4 fun _ => c with hZ
  have hcard : Z.card = 4 := W.card_points
  have z0 : ((1 : G) : G ⧸ Subgroup.closure {b, c}) ∈ Z :=
    mem_walkPoints.2 ⟨0, by omega, by rw [hw, pow_zero]⟩
  have z1 : pt a b c ∈ Z := mem_walkPoints.2 ⟨1, by omega, by
    rw [hw, pow_one]; exact (QuotientGroup.mk_mul_of_mem _ H.B.c_mem).symm⟩
  have z2 : a • c • pt a b c ∈ Z := mem_walkPoints.2 ⟨2, by omega, by
    rw [hw]
    have : (a * c) ^ 2 = a * (c * a) * c := by rw [pow_two]; simp only [mul_assoc]
    rw [this]; exact (QuotientGroup.mk_mul_of_mem _ H.B.c_mem).symm⟩
  have ne1 : ((1 : G) : G ⧸ Subgroup.closure {b, c}) ≠ pt a b c := fun e =>
    H.B.a_notMem (by simpa using QuotientGroup.eq.1 e)
  have ne2 : ((1 : G) : G ⧸ Subgroup.closure {b, c}) ≠ a • c • pt a b c := fun e =>
    H.aca (by
      have := QuotientGroup.eq.1 (show ((1 : G) : G ⧸ Subgroup.closure {b, c}) =
        (a * (c * a) : G) from e)
      rwa [inv_one, one_mul, ← mul_assoc] at this)
  by_cases hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard
  swap
  · exact H.small hv (by omega) fun h => absurd h.ge hd
  rcases forest_or_six P hd hv hcard ⟨_, z0, _, z1, ne1, 1, by simp [tri], by simp [tri]⟩ with
    ⟨S, hS, hSc⟩ | ⟨hd6, hall⟩
  · exact W.hamiltonian (by omega) H.B.I H.B.braid hS (by rw [← hZ, hcard]; exact hSc)
  · refine H.small hv hd6.le fun _ => ?_
    obtain ⟨t, ht1, ht2⟩ := hall _ z0 _ z2 ne2
    obtain ⟨k, hk, hkt⟩ := P.exists_flag ht1
    have hkD : k ∈ Subgroup.closure {b, c} := by simpa using QuotientGroup.eq.1 hk.symm
    rw [← hkt] at ht2
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at ht2
    rcases ht2 with e | e | e
    · exact absurd (hk.symm.trans e.symm) ne2
    · exact ⟨k, hkD, e⟩
    · exact ⟨k * b, Subgroup.mul_mem _ hkD H.B.b_mem, e⟩

end Four4

/-- The theorem for `|ac| = 4`. -/
theorem hamilton_cycle_ac [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (h4 : (a * c) ^ 4 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have braid := braid_of_pow I h3
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  have B : Base a b c (Subgroup.closure {b, c}) := ⟨I, braid, rfl, haD, hgen⟩
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact B.hamiltonian.2 (Nat.not_even_iff_odd.1 hv)
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  by_cases haca : a * c * a ∈ Subgroup.closure {b, c}
  · exact hamilton_two B h4 χ xa xb xc haca hv
  · exact Four4.hamilton_four ⟨B, h3, h4, xa, xb, xc, haca⟩ hv

/-- **Theorem K** (`lovasz/ORDER4.md`). Let `G` be a finite group generated by three distinct
involutions `a, b, c` with `(ab)³ = 1`, and let `ac` or `bc` have order 4. Then the Cayley graph of
`G` for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_order4 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (h4 : orderOf (a * c) = 4 ∨ orderOf (b * c) = 4) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases h4 with h4 | h4
  · exact hamilton_cycle_ac a b c ha hb hc hab hac hbc hgen h3 (h4 ▸ pow_orderOf_eq_one _)
  · have h3' : (b * a) ^ 3 = 1 := by
      rw [← inv_eq_one, ← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left (by
        rw [← pow_two, ← ha, pow_orderOf_eq_one] : a * a = 1), inv_eq_of_mul_eq_one_left (by
        rw [← pow_two, ← hb, pow_orderOf_eq_one] : b * b = 1), h3]
    have := hamilton_cycle_ac b a c hb ha hc hab.symm hbc hac
      (by rw [Set.insert_comm]; exact hgen) h3' (h4 ▸ pow_orderOf_eq_one _)
    rwa [Set.insert_comm] at this

end Order4
