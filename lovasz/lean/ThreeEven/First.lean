import ThreeEven.Three
import ThreeEven.CaseOne

/-! One circle if the reflection of the overlap commutes with `ab` (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open ThreeRefl (Down nu π_nu)
open ReflEvenCore (quot_facts)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n : ℤ} {χ : G →* ℤˣ}

lemma Ref.half (R : Ref a b c D n) : Half a b c D n := ⟨R.pos, R.rot, R.ref⟩

section
variable {Q : Type u} [Group Q] {φ : G →* Q} {D' : Subgroup Q} {χ' : Q →* ℤˣ} (S : Down a b c D χ φ D' χ')
include S

/-- The overlap in a quotient. -/
lemma Half.map (hh : Half a b c D n) : Half (φ a) (φ b) (φ c) D' n where
  pos := hh.pos
  rot i := by rw [← hh.rot i, ← mem_D S]; simp only [map_mul, map_zpow]
  ref i := by rw [← hh.ref i, ← mem_D S]; simp only [map_mul, map_zpow]

end

lemma bc_notMem (H : Pts a b c D) (hh : Half a b c D n) {N : Subgroup G} (hN : ∀ x ∈ N, a * x * a ∈ D) : b * c ∉ N :=
  fun h => by
    have h1 := hN _ h
    have e : b * c = (c * b) ^ (-1 : ℤ) := by rw [zpow_neg_one, mul_inv_rev, ib H, ic H]
    rw [e, hh.rot] at h1
    have := hh.pos
    have := Int.le_of_dvd (by norm_num) (dvd_neg.1 h1)
    omega

lemma zpow_bc (H : Pts a b c D) (j : ℤ) : (c * b) ^ j ∈ Subgroup.zpowers (b * c) := by
  have e : c * b = (b * c)⁻¹ := by rw [mul_inv_rev, ib H, ic H]
  rw [e]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _

/-- **One circle if the reflection of the overlap commutes with `ab`.** -/
theorem one_first [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (R : Ref a b c D n) (hn : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) : One H := by
  obtain ⟨ν, hν⟩ : ∃ ν, ν = (c * b) ^ (2 * n) := ⟨_, rfl⟩
  have hpow : ∀ l : ℤ, ν ^ l = (c * b) ^ (2 * n * l) := fun l => by rw [hν, ← zpow_mul]
  have hnorm : (Subgroup.zpowers ν).Normal := ⟨fun x hx y => by
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [hpow, zx H R xa xb xc y _ (Dvd.intro l rfl), mul_inv_cancel_right,
      show ((χ y : ℤˣ) : ℤ) * (2 * n * l) = 2 * n * (((χ y : ℤˣ) : ℤ) * l) by ring, ← hpow]
    exact Subgroup.zpow_mem_zpowers _ _⟩
  let φ : G →* G ⧸ Subgroup.zpowers ν := QuotientGroup.mk' _
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hk : φ.ker = Subgroup.zpowers ν := QuotientGroup.ker_mk' _
  have hkS : φ.ker ≤ Subgroup.zpowers (b * c) := by rw [hk, Subgroup.zpowers_le, hν]; exact zpow_bc H _
  have hkr : ∀ x ∈ φ.ker, a * x * a ∈ D := fun x hx => by
    rw [hk] at hx
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [hpow]; exact (R.rot _).2 (Dvd.intro l rfl)
  obtain ⟨I', H', hKD, χ', hχ⟩ := quot_facts H I xa xb xc hφ hkS (bc_notMem H (Ref.half R) hkr)
  have : Fintype (G ⧸ Subgroup.zpowers ν) := Fintype.ofFinite _
  have S : Down a b c D χ φ (D.map φ) χ' := ⟨H, I, xa, xb, xc, H', I', hχ, hkS, hφ⟩
  have hh := Half.map S (Ref.half R)
  have R' : Ref (φ a) (φ b) (φ c) (D.map φ) n := ⟨hh.pos, hh.rot, hh.ref, by
    have h1 := congrArg φ R.cen
    simpa only [map_mul, map_zpow] using h1⟩
  have hz : (φ c * φ b) ^ (2 * n) = 1 := by
    have h1 : φ ((c * b) ^ (2 * n)) = 1 := φ.mem_ker.1 (by rw [hk, ← hν]; exact Subgroup.mem_zpowers ν)
    simpa only [map_mul, map_zpow] using h1
  have hv' : Even (Nat.card ((G ⧸ Subgroup.zpowers ν) ⧸ D.map φ)) := by
    have h1 : Nat.card ((G ⧸ Subgroup.zpowers ν) ⧸ D.map φ) = Nat.card (G ⧸ D) := Subgroup.index_map_eq _ hφ hKD
    rwa [h1]
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ 2 * n)
  have ho : orderOf (φ c * φ b) = N := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
    · rw [← zpow_natCast, ← hN, hz]
    · have h1 : a * (c * b) ^ ((orderOf (φ c * φ b) : ℕ) : ℤ) * a ∈ D := hkr _ (φ.mem_ker.2 (by
        rw [map_zpow, map_mul, zpow_natCast, pow_orderOf_eq_one]))
      rw [R.rot, hN] at h1
      exact Int.natCast_dvd_natCast.1 h1
  have hnu : nu b c φ = (c * b) ^ (2 * n) := by rw [nu, ho, hN, zpow_natCast]
  refine one_of_fk S hv' (one_base H' I' R' S.xa' S.xb' S.xc' hz hn hv') fun k hk1 k1 => ?_
  have k0 : k ≠ 0 := fun h0 => by
    rw [h0, zero_pow (Nat.card_pos (α := φ.ker)).ne'] at hk1
    exact zero_ne_one hk1
  have hker : ∀ u, φ u = 1 → ∃ m : ℤ, u = (c * b) ^ (2 * n * m) := fun u hu => by
    have h3 : u ∈ φ.ker := φ.mem_ker.2 hu
    rw [hk] at h3
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h3
    exact ⟨m, by rw [← hm, hpow]⟩
  by_cases hS : Special a b c D n
  · refine ⟨c * b, N, D.mul_mem H.c_mem H.b_mem, by omega, by rw [hnu, hN, zpow_natCast], fun μ hμ => ?_⟩
    have m0 : μ ≠ 0 := fun h => k0 (by rw [← hμ, h, zero_pow (by omega)])
    obtain ⟨st, h1, h2, h3⟩ := case_one H R xa xb xc (D.map φ) hφ hker hS m0 (by rw [hN, zpow_natCast, hμ]) k1
    exact ⟨st, h1, h2, fun f hf fs => h3 f (by rw [← hnu]; exact hf) fs⟩
  · obtain ⟨st, h1, h2⟩ := case_two (D.map φ) hφ hker H R xa xb xc hn hv hS
    refine ⟨nu b c φ, 1, by rw [hnu]; exact s_mem H _, one_pos, pow_one _, fun μ hμ =>
      ⟨st, h1, fun y => by rw [π_nu, one_mul], fun f hf _ => h2 k k0 k1 f (by rw [← hnu]; exact hf)⟩⟩

/-- **One circle for any reflection in the overlap with `(rb)² ∈ K₀`.** -/
theorem one_of_half [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hh : Half a b c D n) (hn : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) : One H := by
  obtain ⟨K₀, hK⟩ : ∃ K₀ : Subgroup G, ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D :=
    ⟨Subgroup.zpowers (b * c) ⊓ D.comap (MulAut.conj a).toMonoidHom, fun x => by
      rw [Subgroup.mem_inf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia H]⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (c * b) ^ n * b := ⟨_, rfl⟩
  have rD : r ∈ D := by rw [hr]; exact D.mul_mem (s_mem H _) H.b_mem
  have raD : a * r * a ∈ D := by rw [hr]; exact (hh.ref n).2 (by simp)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (a * b)⁻¹ * r * (a * b) * r⁻¹ := ⟨_, rfl⟩
  obtain ⟨κK, κ3⟩ := EvenHalf.commutator_mem H I xa xb xc hK rD raD ((hK _).2 (by
    have e : (r * b) ^ 2 = (c * b) ^ (2 * n) := by
      rw [hr, mul_assoc, H.b2, mul_one, ← zpow_natCast, ← zpow_mul, mul_comm]; rfl
    rw [e]; exact ⟨zpow_bc H _, (hh.rot _).2 dvd_rfl⟩))
  rw [← hκ] at κK κ3
  have hKr : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : (Subgroup.zpowers κ).Normal := by
    refine ⟨fun x hx y => ?_⟩
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [EvenHalf.conj_K H I xa xb xc hK (Subgroup.zpow_mem _ κK i), ← zpow_mul]
    exact Subgroup.zpow_mem_zpowers _ _
  let φ : G →* G ⧸ Subgroup.zpowers κ := QuotientGroup.mk' _
  have hφ : Function.Surjective φ := QuotientGroup.mk'_surjective _
  have hk : φ.ker = Subgroup.zpowers κ := QuotientGroup.ker_mk' _
  have hkK : φ.ker ≤ K₀ := by rw [hk, Subgroup.zpowers_le]; exact κK
  obtain ⟨I', H', hKD, χ', hχ⟩ := quot_facts H I xa xb xc hφ (hkK.trans hKr)
    (bc_notMem H hh fun x hx => ((hK x).1 (hkK hx)).2)
  have : Fintype (G ⧸ Subgroup.zpowers κ) := Fintype.ofFinite _
  have S : Down a b c D χ φ (D.map φ) χ' := ⟨H, I, xa, xb, xc, H', I', hχ, hkK.trans hKr, hφ⟩
  have h1 := Half.map S hh
  have R : Ref (φ a) (φ b) (φ c) (D.map φ) n := ⟨h1.pos, h1.rot, h1.ref, by
    have h2 : φ κ = 1 := φ.mem_ker.1 (by rw [hk]; exact Subgroup.mem_zpowers κ)
    have h3 : a * r * a = b * (κ * r) * b := by
      have e : κ * r = b * (a * r * a) * b := by
        rw [hκ, inv_mul_cancel_right, mul_inv_rev, ia H, ib H]; simp only [mul_assoc]
      rw [e]; simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul, mul_one]
    have h4 : φ (a * r * a) = φ b * φ r * φ b := by
      rw [h3]; simp only [map_mul, h2, one_mul]
    rw [hr] at h4
    simp only [map_mul, map_zpow] at h4 ⊢
    have h5 := H'.b2
    rw [h4]; simp only [mul_assoc]; rw [h5, mul_one]⟩
  have hv' : Even (Nat.card ((G ⧸ Subgroup.zpowers κ) ⧸ D.map φ)) := by
    have h2 : Nat.card ((G ⧸ Subgroup.zpowers κ) ⧸ D.map φ) = Nat.card (G ⧸ D) := Subgroup.index_map_eq _ hφ hKD
    rwa [h2]
  refine one_of_fk S hv' (one_first H' I' S.xa' S.xb' S.xc' R hn hv').weak fun k hk1 k1 => ?_
  have k0 : k ≠ 0 := fun h0 => by
    rw [h0, zero_pow (Nat.card_pos (α := φ.ker)).ne'] at hk1
    exact zero_ne_one hk1
  exact ⟨nu b c φ, 1, Subgroup.pow_mem _ (D.mul_mem H.c_mem H.b_mem) _, one_pos, pow_one _, fun μ hμ =>
    ⟨fun _ => 2, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl, fun f hf _ => zero_three S hh (by rw [hκ, hr]) κ3 hk k0 k1 hf⟩⟩

end ThreeEven
