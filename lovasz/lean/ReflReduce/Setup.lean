import ReflReduce.Rain
import ReflLiftAb.Final

/-! The curve in the quotient by `N`. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb ReflEvenCore
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] [Finite Q] {a b c r : G} {φ : G →* Q} {χ : G →* ℤˣ} {k : ℤ} {d : ℕ}

/-- The data of the curve in the quotient. -/
structure Dat (a b c r : G) (φ : G →* Q) (k : ℤ) (d : ℕ) (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ) : Prop where
  I' : Invs (φ a) (φ b) (φ c)
  H : Pts (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ)
  xa : χ' (φ a) = -1
  xb : χ' (φ b) = -1
  xc : χ' (φ c) = -1
  E : Fl (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) χ' (φ r) n
  R : Ring (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) χ' (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP
  ord : orderOf (φ c * φ b) = d
  cD : Nat.card ((Subgroup.closure {b, c}).map φ) = 2 * orderOf (φ c * φ b)
  N0 : 0 < N
  N2 : 2 * N < d
  pos : ¬ nP → k = N + d * e
  ne : nP → k = -N + d * e

theorem quot_data (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hd : d ∣ orderOf (c * b)) (hk : φ.ker = S.N)
    (hφ : Function.Surjective φ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h3 : 3 ≤ d) :
    ∃ χ' n N nP e, Dat a b c r φ k d χ' n N nP e := by
  have H := S.pts hk hφ
  have hs : ∀ j : ℤ, (φ c * φ b) ^ j = 1 ↔ (d : ℤ) ∣ j := fun j => by
    rw [← map_mul, ← map_zpow, S.kN hk]
    refine ⟨S.pow_N hd, ?_⟩
    rintro ⟨q, rfl⟩
    rw [← S.Xpow]; exact S.XN q
  have hord : orderOf (φ c * φ b) = d := by
    refine Nat.dvd_antisymm (orderOf_dvd_iff_zpow_eq_one.2 ((hs d).2 dvd_rfl) |> Int.natCast_dvd_natCast.1) ?_
    exact Int.natCast_dvd_natCast.1 ((hs _).1 (by rw [zpow_natCast, pow_orderOf_eq_one]))
  have xs : χ (c * b) = 1 := by rw [map_mul, xb, xc]; decide
  have hker : φ.ker ≤ χ.ker := by
    rw [hk]
    rintro _ ⟨i, j, rfl⟩
    have h1 : χ (Xx b c d) = 1 := by rw [map_pow, xs, one_pow]
    have h2 : χ (Zz a b c d) = 1 := by rw [map_mul, map_mul, h1, xa]; decide
    rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, h1, h2, one_zpow, one_zpow, one_mul]
  let χ' : Q →* ℤˣ := (φ.liftOfSurjective hφ) ⟨χ, hker⟩
  have hχ : ∀ x, χ' (φ x) = χ x := fun x => MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ, hker⟩ x
  have ya : χ' (φ a) = -1 := by rw [hχ, xa]
  have yb : χ' (φ b) = -1 := by rw [hχ, xb]
  have yc : χ' (φ c) = -1 := by rw [hχ, xc]
  have n1 : ∀ x, χ' x = -1 → x ≠ 1 := fun x h h' => by rw [h', map_one] at h; exact absurd h (by decide)
  have hcm : φ c ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ S.cD
  have I' : Invs (φ a) (φ b) (φ c) := by
    refine ⟨H.a2, H.b2, H.c2, n1 _ ya, n1 _ yb, n1 _ yc, fun h => H.a_notMem (h ▸ H.b_mem),
      fun h => H.a_notMem (by rw [h]; exact hcm), fun h => ?_⟩
    rw [h, H.c2, orderOf_one] at hord; omega
  have cb : ∀ x ∈ Subgroup.zpowers (φ b * φ c), ∃ j : ℤ, x = (φ c * φ b) ^ j := by
    rintro _ ⟨j, rfl⟩
    refine ⟨-j, ?_⟩
    change (φ b * φ c) ^ j = _
    rw [zpow_neg, ← inv_zpow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have xs' : χ' (φ c * φ b) = 1 := by rw [map_mul, yb, yc]; decide
  have xr : χ' (φ r) = -1 := by rw [S.eq, map_mul, map_zpow, map_mul, map_mul, map_zpow, xs', yb]; simp
  have hara : φ a * φ r * φ a = φ r := by rw [← map_mul, ← map_mul, S.ara hk]
  have hrD : φ r ∈ (Subgroup.closure {b, c}).map φ := Subgroup.mem_map_of_mem _ (S.rD hk)
  have hk1 : ¬ (d : ℤ) ∣ 2 * k := fun h => by
    have h1 : (d : ℤ) ∣ 2 := by
      have := S.cop.symm.dvd_of_dvd_mul_right h; exact this
    have := Int.le_of_dvd (by norm_num) h1
    omega
  have hrb : ∀ j : ℕ, (φ r * φ b) ^ j = (φ c * φ b) ^ (k * j) := fun j => by
    rw [S.eq, map_mul, mul_assoc, H.b2, mul_one, map_zpow, map_mul, zpow_mul, zpow_natCast]
  obtain ⟨n, E⟩ := exists_fl (r := φ r) H I' ya yb yc hrD (fun h => by
      obtain ⟨j, hj⟩ := cb _ h
      rw [hj, map_zpow, xs', one_zpow] at xr; exact absurd xr (by decide))
    (by rw [hara]; exact hrD) (fun x hx h => by
      obtain ⟨j, rfl⟩ := cb _ hx
      obtain ⟨u, hu, h⟩ := h
      have h1 : a * (c * b) ^ j * a = u * (u⁻¹ * (a * (c * b) ^ j * a)) := by group
      have h2 := S.lap_rot hu (n := u⁻¹ * (a * (c * b) ^ j * a)) (by
        have h3 : φ u = φ (a * (c * b) ^ j * a) := by rw [h]; simp only [map_mul, map_zpow]
        rw [← S.kN hk, map_mul, map_inv, h3, inv_mul_cancel]) h1
      have := (S.kN hk).2 h2
      rwa [map_zpow, map_mul] at this) (fun h => by
      rw [hrb, hs] at h
      exact hk1 (by rw [mul_comm]; exact_mod_cast h))
  have cD : Nat.card ((Subgroup.closure {b, c}).map φ) = 2 * orderOf (φ c * φ b) := by
    rw [H.D_eq, card_dihedral I', ← orderOf_inv (φ b * φ c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have hrk : ∀ j : ℤ, (d : ℤ) ∣ k - j → φ r = (φ c * φ b) ^ j * φ b := fun j hj => by
    have h1 : (φ c * φ b) ^ k = (φ c * φ b) ^ j := by
      rw [← sub_add_cancel k j, zpow_add, (hs _).2 hj, one_mul]
    rw [S.eq, map_mul, map_zpow, map_mul, h1]
  have hdp : (0 : ℤ) < d := by omega
  have e0 := Int.emod_add_mul_ediv k d
  have e1 := Int.emod_nonneg k hdp.ne'
  have e2 := Int.emod_lt_of_pos k hdp
  have e3 : k % d ≠ 0 := fun h => hk1 ((Int.dvd_of_emod_eq_zero h).mul_left 2)
  have e4 : 2 * (k % d) ≠ d := fun h => hk1 ⟨1 + 2 * (k / d), by linear_combination -2 * e0 + h⟩
  have mk : ∀ (N : ℕ) (nP : Prop) (e : ℤ), 0 < N → 2 * N < d → (¬ nP → k = N + d * e) → (nP → k = -N + d * e) →
      ∃ χ' n N nP e, Dat a b c r φ k d χ' n N nP e := by
    intro N nP e N0 N2 p1 p2
    have Rr : Rf (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) χ' (φ r) N nP := by
      refine ⟨hrD, xr, E.com, E.sq, fun h => ?_, fun h => ?_, N0, by rw [hord]; omega⟩
      · rw [hrk N ⟨e, by rw [p1 h]; ring⟩, zpow_natCast]
      · rw [hrk (-N) ⟨e, by rw [p2 h]; ring⟩, H.bb, ← zpow_natCast, ← zpow_add, neg_add_cancel,
          zpow_zero]
    have P := pl_dat H ya yb Rr I' yc E (by rw [hord]; exact N2)
    have R : Ring (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) χ' (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1)
        fun _ => nP :=
      ⟨bas_dat H ya yb Rr, fun _ => by rw [hord]; omega, P.far, ⟨_, dat_sym H Rr⟩, fun _ => rfl, fun _ => Iff.rfl⟩
    exact ⟨χ', n, N, nP, e, I', H, ya, yb, yc, E, R, hord, cD, N0, N2, p1, p2⟩
  by_cases h : 2 * (k % d) < d
  · refine mk (k % d).toNat False (k / d) (by omega) (by omega) (fun _ => ?_) (fun h => h.elim)
    rw [Int.toNat_of_nonneg e1]; linarith
  · refine mk (d - k % d).toNat True (k / d + 1) (by omega) (by omega) (fun h => absurd trivial h) (fun _ => ?_)
    rw [Int.toNat_of_nonneg (by omega)]; linarith

/-- The number of points. -/
lemma card_points (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hk : φ.ker = S.N)
    (hφ : Function.Surjective φ) : Nat.card (G ⧸ Subgroup.closure {b, c}) =
      Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) * orderOf (Xx b c d) := by
  have : Fintype (Q ⧸ (Subgroup.closure {b, c}).map φ) := Fintype.ofFinite _
  have e := (Equiv.sigmaFiberEquiv (ShortRel.down φ (Subgroup.closure {b, c}))).symm
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_const_nat (m := orderOf (Xx b c d)), Finset.card_univ,
    Nat.card_eq_fintype_card]
  intro p _
  rw [← S.deg_eq hk hφ, ← ShortRel.card_above hφ p]; rfl

end ReflReduce
