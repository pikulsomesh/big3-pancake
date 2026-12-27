import OverlapOrder3.Main
import OverlapOrder3.Pattern
import OverlapOrder3.Far
import OverlapOrder3.Lift
import OverlapOrder3.Cycle

/-! The exception `(ac)³ ∈ K` of Theorem 3 in `ODD_OVERLAP.md`, for large `|bc| / |K|`. -/

set_option linter.unusedSectionVars false

namespace OverlapOrder3

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop HexMap Order3

universe u

variable {G : Type u} [Group G] {a b c : G} {n : ℕ} {χ : G →* ℤˣ}

namespace Setup
variable (S : Setup a b c n χ)
include S

/-- `K ≤ D`. -/
lemma K_le : Subgroup.zpowers ((b * c) ^ n) ≤ Subgroup.closure {b, c} := by
  rw [Subgroup.zpowers_le]
  exact Subgroup.pow_mem _ (Subgroup.mul_mem _ S.bD S.cD) _

lemma K_even {x : G} (h : x ∈ Subgroup.zpowers ((b * c) ^ n)) : χ x = 1 := by
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
  rw [map_zpow, map_pow, map_mul, S.xb, S.xc]; simp

lemma a_not : a ∉ Subgroup.closure {b, c} := by
  have := S.not_refl 0
  rwa [zpow_zero, mul_one] at this

/-- Every subgroup of `K` is normal. -/
lemma sub_normal {M : Subgroup G} (hM : M ≤ Subgroup.zpowers ((b * c) ^ n)) : M.Normal := by
  have hK := S.normal
  refine ⟨fun x hx g => ?_⟩
  -- conjugation is a power map on the cyclic group `K`
  have h1 := hK.conj_mem _ (Subgroup.mem_zpowers ((b * c) ^ n)) g
  obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hM hx)
  rw [← conj_zpow, ← he, ← zpow_mul, mul_comm, zpow_mul]
  exact M.zpow_mem hx e

section
variable (M : Subgroup G) [M.Normal] (hM : M ≤ Subgroup.zpowers ((b * c) ^ n))
  (hc : (a * c) ^ 3 ∈ M) (hgen : Subgroup.closure {a, b, c} = ⊤) (h4 : 4 ∣ Nat.card (G ⧸ M))

/-- The quotient by a subgroup of `K` that contains `(ac)³`, with the names of `Order3`: there the
two products of order 3 are `ab` and `bc`. -/
def trio : Trio (G ⧸ M) where
  a := QuotientGroup.mk b
  b := QuotientGroup.mk a
  c := QuotientGroup.mk c
  χ := QuotientGroup.lift M χ fun _ hx => S.K_even (hM hx)
  a2 := by rw [← QuotientGroup.mk_mul, S.b2, QuotientGroup.mk_one]
  b2 := by rw [← QuotientGroup.mk_mul, S.a2, QuotientGroup.mk_one]
  c2 := by rw [← QuotientGroup.mk_mul, S.c2, QuotientGroup.mk_one]
  hab := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have : (b * a) ^ 3 = 1 := by
      have h := S.braid
      calc (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = (a * b * a) * (a * b * a) := by rw [h]
        _ = a * b * (a * a) * b * a := by simp only [mul_assoc]
        _ = 1 := by rw [S.a2, mul_one, mul_assoc a, S.b2, mul_one, S.a2]
    rw [this]; exact M.one_mem
  hbc := by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hc
  gen := by
    have h1 : ({(b : G ⧸ M), (a : G ⧸ M), (c : G ⧸ M)} : Set (G ⧸ M)) =
        QuotientGroup.mk' M '' {a, b, c} := by
      rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, Set.insert_comm]; rfl
    rw [h1, ← MonoidHom.map_closure, hgen]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
  xa := S.xb
  xb := S.xa
  xc := S.xc
  nab := fun h => by
    have h1 := S.K_le (hM (QuotientGroup.eq.1 h))
    exact S.a_not (by simpa [mul_assoc] using Subgroup.mul_mem _ S.bD h1)
  nbc := fun h => by
    have h1 := S.K_le (hM (QuotientGroup.eq.1 h.symm))
    exact S.a_not (by simpa [mul_assoc] using Subgroup.mul_mem _ S.cD h1)
  nac := fun h => by
    have h1 := hM (QuotientGroup.eq.1 h)
    rw [inv_eq_of_mul_eq_one_left S.b2] at h1
    exact S.bc_not h1
  card4 := h4
  not_comm := fun h => by
    -- otherwise `a` inverts `bc` modulo `M`
    have h1 : (b * a * (b * c))⁻¹ * (b * c * (b * a)) ∈ M := by
      apply QuotientGroup.eq.1
      simpa only [← QuotientGroup.mk_mul] using h.eq
    have ia := inv_eq_of_mul_eq_one_left S.a2
    have ib := inv_eq_of_mul_eq_one_left S.b2
    have ic := inv_eq_of_mul_eq_one_left S.c2
    have bL : ∀ x, b * (b * x) = x := fun x => by rw [← mul_assoc, S.b2, one_mul]
    have cL : ∀ x, c * (c * x) = x := fun x => by rw [← mul_assoc, S.c2, one_mul]
    have e : a * (c * b) * a = b * c * ((b * a * (b * c))⁻¹ * (b * c * (b * a))) := by
      simp only [mul_inv_rev, ia, ib, ic, mul_assoc, bL, cL]
    have hD : c * b ∈ Subgroup.closure {b, c} := Subgroup.mul_mem _ S.cD S.bD
    have h2 := S.overlap _ hD (by
      rw [e]; exact Subgroup.mul_mem _ (Subgroup.mul_mem _ S.bD S.cD) (S.K_le (hM h1)))
    have h3 := Subgroup.inv_mem _ h2
    rw [mul_inv_rev, ib, ic] at h3
    exact S.bc_not h3

lemma trio_mem {x : G} : (x : G ⧸ M) ∈ (S.trio M hM hc hgen h4).Dp ↔ x ∈ Subgroup.closure {b, c} := by
  have h1 : (S.trio M hM hc hgen h4).Dp = (Subgroup.closure {b, c}).map (QuotientGroup.mk' M) := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton]; rfl
  rw [h1, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have h2 := S.K_le (hM (QuotientGroup.eq.1 e))
    have := Subgroup.mul_mem _ hy h2
    rwa [mul_inv_cancel_left] at this
  · exact fun h => ⟨x, h, rfl⟩

/-- If `M` contains the powers of `abac` in `K`, the quotient satisfies the conditions `Big`. -/
lemma trio_big (ht : ∀ i : ℤ, (a * b * a * c) ^ i ∈ Subgroup.zpowers ((b * c) ^ n) →
    (a * b * a * c) ^ i ∈ M) : (S.trio M hM hc hgen h4).Big n := by
  set T := S.trio M hM hc hgen h4 with hT
  have mD : ∀ {x : G}, (x : G ⧸ M) ∈ T.Dp ↔ x ∈ Subgroup.closure {b, c} := S.trio_mem M hM hc hgen h4
  have et : ∀ i : ℤ, T.t ^ i = (((a * b * a * c) ^ i : G) : G ⧸ M) := fun i => rfl
  have one : ∀ i : ℤ, (a * b * a * c) ^ i ∈ Subgroup.zpowers ((b * c) ^ n) → T.t ^ i = 1 := fun i h => by
    rw [et, QuotientGroup.eq_one_iff]; exact ht i h
  refine ⟨fun j h => ?_, fun d hd h => ?_, fun i h => ?_, fun i h => ?_, fun i h => ?_⟩
  · have h1 : a * (b * c) ^ j * a ∈ Subgroup.closure {b, c} := mD.1 h
    have h2 := S.overlap _ (Subgroup.zpow_mem _ (Subgroup.mul_mem _ S.bD S.cD) j) h1
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h2
    have h3 : (b * c) ^ ((n : ℤ) * i - j) = 1 := by
      rw [zpow_sub, zpow_mul, zpow_natCast, hi, mul_inv_cancel]
    have h4 := (Int.natCast_dvd_natCast.2 S.dvd).trans (orderOf_dvd_iff_zpow_eq_one.2 h3)
    have := (Int.dvd_mul_right (n : ℤ) i).sub h4
    simpa using this
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective d
    have h1 : a * x * a ∈ Subgroup.closure {b, c} := mD.1 h
    exact S.K_even (S.overlap _ (mD.1 hd) h1)
  · rw [et, mD] at h
    exact one i (S.mem_K h)
  · exact S.not_refl i (mD.1 h)
  · exact one i (S.mem_K' (mD.1 h))

end
end Setup
end OverlapOrder3
