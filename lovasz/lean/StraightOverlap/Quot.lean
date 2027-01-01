import StraightOverlap.Lift
import Straight.Three

/-! The covering of the Cayley graph of `G` over the one of `G/⟨z⟩`, where `z` is a rotation in `D` and
in `aDa` (`STRAIGHT_OVERLAP.md`, section 1). -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

/-- `z` is inverted by `a`, `b` and `c`. -/
def Inverted (a b c z : G) : Prop := ∀ y ∈ ({a, b, c} : Set G), y * z * y⁻¹ = z⁻¹

section
variable (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b)
include I

lemma tt : a * b * a * (a * b * a) = 1 := by
  calc _ = a * (b * (a * a) * b) * a := by simp only [mul_assoc]
    _ = 1 := by rw [I.a2, mul_one, I.b2, mul_one, I.a2]

include h3 in
/-- A rotation of `D` that `a` maps to a rotation of `D` is inverted by `a`, `b` and `c`. -/
lemma inverted_of_rot {x : G} (h1 : x ∈ Subgroup.zpowers (a * b * a * c))
    (h2 : a * x * a ∈ Subgroup.zpowers (a * b * a * c)) : Inverted a b c x := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have rot : ∀ y ∈ Subgroup.zpowers (a * b * a * c), a * b * a * y * (a * b * a) = y⁻¹ ∧
      c * y * c = y⁻¹ := by
    rintro y ⟨n, rfl⟩
    have k1 := HardCase.conj_zpow_left (tt I) I.c2 n
    have k2 := HardCase.conj_zpow_right (tt I) I.c2 n
    rw [zpow_neg] at k1 k2
    exact ⟨k1, k2⟩
  have hb : b * x * b = x⁻¹ := by
    have k := (rot _ h2).1
    have e : a * b * a * (a * x * a) * (a * b * a) = a * (b * x * b) * a := by
      calc _ = a * b * (a * a) * x * (a * a) * b * a := by simp only [mul_assoc]
        _ = _ := by rw [I.a2, mul_one, mul_one]; simp only [mul_assoc]
    have k' : a * (b * x * b) * a = a * x⁻¹ * a := by
      rw [← e, k, mul_inv_rev, mul_inv_rev, ia, mul_assoc]
    exact mul_left_cancel (mul_right_cancel k')
  have ha : a * x * a = x⁻¹ := by
    have k := (rot _ h1).1
    have e : a * b * a * x * (a * b * a) = b * (a * (b * x * b) * a) * b := by
      conv_lhs => rw [h3]
      simp only [mul_assoc]
    rw [e, hb] at k
    have k2 : a * x⁻¹ * a = x := by
      calc a * x⁻¹ * a = b * (b * (a * x⁻¹ * a) * b) * b := by
            simp only [← mul_assoc, I.b2, one_mul]
            rw [mul_assoc _ b b, I.b2, mul_one]
        _ = b * x⁻¹ * b := by rw [k]
        _ = (b * x * b)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, ib, mul_assoc]
        _ = x := by rw [hb, inv_inv]
    calc a * x * a = (a * x⁻¹ * a)⁻¹ := by rw [mul_inv_rev, mul_inv_rev, inv_inv, ia, mul_assoc]
      _ = x⁻¹ := by rw [k2]
  rintro y (rfl | rfl | rfl)
  · rw [ia]; exact ha
  · rw [ib]; exact hb
  · rw [ic]; exact (rot _ h1).2

end

section
variable {z : G} (hgen : Subgroup.closure {a, b, c} = ⊤) (hz : Inverted a b c z)
include hgen hz

lemma Inverted.conj (g : G) : g * z * g⁻¹ = z ∨ g * z * g⁻¹ = z⁻¹ := by
  have key : ∀ x ∈ ({a, b, c} : Set G), x * z * x⁻¹ = z⁻¹ ∧ x * z⁻¹ * x⁻¹ = z ∧
      x⁻¹ * z * x = z⁻¹ ∧ x⁻¹ * z⁻¹ * x = z := by
    intro x hx
    have h := hz x hx
    have h2 : x * z⁻¹ * x⁻¹ = z := by
      calc x * z⁻¹ * x⁻¹ = (x * z * x⁻¹)⁻¹ := by group
        _ = z := by rw [h, inv_inv]
    refine ⟨h, h2, ?_, ?_⟩
    · calc x⁻¹ * z * x = x⁻¹ * (x * z⁻¹ * x⁻¹) * x := by rw [h2]
        _ = z⁻¹ := by group
    · calc x⁻¹ * z⁻¹ * x = x⁻¹ * (x * z * x⁻¹) * x := by rw [h]
        _ = z := by group
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction_left with
  | one => left; simp
  | mul_left x hx y _ ih =>
    obtain ⟨k1, k2, -, -⟩ := key x hx
    have e : x * y * z * (x * y)⁻¹ = x * (y * z * y⁻¹) * x⁻¹ := by group
    rcases ih with h | h <;> rw [e, h]
    exacts [Or.inr k1, Or.inl k2]
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨-, -, k1, k2⟩ := key x hx
    have e : x⁻¹ * y * z * (x⁻¹ * y)⁻¹ = x⁻¹ * (y * z * y⁻¹) * x := by group
    rcases ih with h | h <;> rw [e, h]
    exacts [Or.inr k1, Or.inl k2]

lemma Inverted.normal : (Subgroup.zpowers z).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨j, rfl⟩ g
  have e : g * z ^ j * g⁻¹ = (g * z * g⁻¹) ^ j := (conj_zpow).symm
  change g * z ^ j * g⁻¹ ∈ _
  rw [e]
  rcases Inverted.conj hgen hz g with h | h <;> rw [h]
  · exact ⟨j, rfl⟩
  · exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers z)) j

end

/-- `c` is not a rotation. -/
lemma c_not_rot [Finite G] (I : TheoremD.Invs a b c) :
    c ∉ Subgroup.zpowers (a * b * a * c) := by
  intro h
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have ht1 : a * b * a ≠ 1 := fun h => I.b1 (by
    have h1 : a * b = a := by
      calc a * b = a * b * a * a := by rw [mul_assoc (a * b), I.a2, mul_one]
        _ = a := by rw [h, one_mul]
    simpa using h1)
  have hcard := card_two (tt I) I.c2 ht1 I.c1
  have hle : Subgroup.closure {a * b * a, c} ≤ Subgroup.zpowers (a * b * a * c) := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · have := (Subgroup.zpowers (a * b * a * c)).mul_mem (Subgroup.mem_zpowers _) h
      rwa [mul_assoc (a * b * a), I.c2, mul_one] at this
    · exact h
  have h1 := Subgroup.card_le_of_le hle
  rw [hcard, Nat.card_zpowers] at h1
  have := orderOf_pos (a * b * a * c)
  omega

section Quotient
variable (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) {N : Subgroup G} [N.Normal]

/-- The images of `a, b, c` in `G/N` are distinct involutions if `N` is in `D` and `c` is not in `N`. -/
lemma invs_quot {D : Subgroup G} (hD : D = Subgroup.closure {a * b * a, c}) (ha : a ∉ D) (hND : N ≤ D)
    (hc : c ∉ N) (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) :
    TheoremD.Invs (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have cD : c ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have tD : a * b * a ∈ D := by rw [hD]; exact Subgroup.subset_closure (by simp)
  have hb : b ∉ D := fun h => ha (by
    have : a = b * (a * b * a) * b := by
      rw [h3]
      calc a = b * b * a * (b * b) := by rw [I.b2, one_mul, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [this]; exact D.mul_mem (D.mul_mem h tD) h)
  have hab : a * b ∉ D := fun h => ha (by
    have : a = (a * b)⁻¹ * (a * b * a) := by group
    rw [this]; exact D.mul_mem (D.inv_mem h) tD)
  refine ⟨?_, ?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact congrArg (QuotientGroup.mk (s := N)) I.a2
  · exact congrArg (QuotientGroup.mk (s := N)) I.b2
  · exact congrArg (QuotientGroup.mk (s := N)) I.c2
  · exact ha (hND ((QuotientGroup.eq_one_iff a).1 h))
  · exact hb (hND ((QuotientGroup.eq_one_iff b).1 h))
  · exact hc ((QuotientGroup.eq_one_iff c).1 h)
  · have := QuotientGroup.eq.1 h
    rw [ia] at this
    exact hab (hND this)
  · have := QuotientGroup.eq.1 h
    rw [ia] at this
    refine ha ?_
    have h4 := D.mul_mem (hND this) (D.inv_mem cD)
    rwa [mul_inv_cancel_right] at h4
  · have := QuotientGroup.eq.1 h
    rw [ib] at this
    refine hb ?_
    have h4 := D.mul_mem (hND this) (D.inv_mem cD)
    rwa [mul_inv_cancel_right] at h4

lemma braid_quot (h3 : a * b * a = b * a * b) :
    (a : G ⧸ N) * (b : G ⧸ N) * (a : G ⧸ N) = (b : G ⧸ N) * (a : G ⧸ N) * (b : G ⧸ N) :=
  congrArg (QuotientGroup.mk (s := N)) h3

lemma gen_quot (hgen : Subgroup.closure {a, b, c} = ⊤) :
    Subgroup.closure {(a : G ⧸ N), (b : G ⧸ N), (c : G ⧸ N)} = ⊤ := by
  have : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure {a, b, c}) =
      Subgroup.closure {(a : G ⧸ N), (b : G ⧸ N), (c : G ⧸ N)} := by
    rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]; rfl
  rw [← this, hgen]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)

lemma D_quot : Subgroup.closure {(a : G ⧸ N) * (b : G ⧸ N) * (a : G ⧸ N), (c : G ⧸ N)} =
    Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure {a * b * a, c}) := by
  rw [MonoidHom.map_closure, Set.image_pair]; rfl

end Quotient

/-- The Cayley graph of `G` covers the one of `G/⟨z⟩`. The symmetry is multiplication by `z` on the
left. -/
lemma cover3 [Finite G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) {z : G}
    [(Subgroup.zpowers z).Normal]
    (I' : TheoremD.Invs (a : G ⧸ Subgroup.zpowers z) (b : G ⧸ Subgroup.zpowers z)
      (c : G ⧸ Subgroup.zpowers z)) :
    Cover (hexes3 I h3) (hexes3 I' (braid_quot h3)) (fun x => (x : G ⧸ Subgroup.zpowers z))
      (fun x => z * x) where
  surj := QuotientGroup.mk_surjective
  πτ _ := rfl
  πα _ := rfl
  πβ _ := rfl
  ζτ x := (mul_assoc z x c).symm
  ζα x := (mul_assoc z x a).symm
  ζβ x := (mul_assoc z x b).symm
  πζ x := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z).2 (Subgroup.mem_zpowers z), one_mul]
  fib x y h := by
    have h1 : x⁻¹ * y ∈ Subgroup.zpowers z := QuotientGroup.eq.1 h
    have h2 := ‹(Subgroup.zpowers z).Normal›.conj_mem _ h1 x
    obtain ⟨j, hj⟩ := (isOfFinOrder_of_finite z).mem_powers_iff_mem_zpowers.2 h2
    refine ⟨j, ?_⟩
    have h3 : ∀ (j : ℕ) (x : G), (fun x => z * x)^[j] x = z ^ j * x := fun j x => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    rw [h3]
    have h4 : z ^ j = x * (x⁻¹ * y) * x⁻¹ := hj
    rw [h4]; group

end Straight
