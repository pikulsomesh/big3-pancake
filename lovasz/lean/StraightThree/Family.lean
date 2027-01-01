import StraightThree.Abelian
import StraightRot.Main
import EvenSix.Main
import ReflSmall.Main

/-! `|abac| = 3 |K|` with a ring of three hexagons: the two families and the two groups of order 48
(`STRAIGHT_THREE.md`, sections 7 and 8). The theorems for an even order of `bc` cover all of them. -/

namespace StraightThree

universe u

open Finset Straight SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

section
variable (I : TheoremD.Invs a b c)
include I

/-- The elements of `⟨b, c⟩`. -/
lemma mem_bc {x : G} (hx : x ∈ Subgroup.closure {b, c}) :
    ∃ n : ℤ, x = (b * c) ^ n ∨ x = (b * c) ^ n * b := by
  obtain ⟨n, h | h⟩ := (HardCase.mem_dihedral I.b2 I.c2).1 hx
  · exact ⟨n, Or.inl h⟩
  · refine ⟨n - 1, Or.inr ?_⟩
    rw [h, zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
    simp only [mul_assoc, I.b2, mul_one]

lemma bc_mem : b * c ∈ Subgroup.closure {b, c} :=
  Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma conj_b (n : ℤ) : b * (b * c) ^ n = (b * c) ^ (-n) * b := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have h1 : (b * (b * c) * b⁻¹) ^ n = b * (b * c) ^ n * b⁻¹ := conj_zpow
  have h2 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
    rw [mul_inv_rev, ib, inv_eq_of_mul_eq_one_left I.c2, ← mul_assoc, I.b2, one_mul]
  rw [h2, inv_zpow, ← zpow_neg, ib] at h1
  rw [h1, mul_assoc, I.b2, mul_one]

end

/-- **The family `(ac)³ ∈ N`.** Here `N` is a normal subgroup of `D = ⟨aba, c⟩` that contains `(abac)³`, and the
number of cosets of `D` is even. -/
theorem cycle_family [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) {N : Subgroup G} [N.Normal]
    (hND : N ≤ Subgroup.closure {a * b * a, c})
    (hv : Even (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c})))
    (h1 : (c : G ⧸ N) * (a * c) = a * (c * a)) (h2 : ((a : G ⧸ N) * b * a * c) ^ 3 = 1) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have a2' : (a : G ⧸ N) * a = 1 := congrArg (QuotientGroup.mk (s := N)) I.a2
  have b2' : (b : G ⧸ N) * b = 1 := congrArg (QuotientGroup.mk (s := N)) I.b2
  have c2' : (c : G ⧸ N) * c = 1 := congrArg (QuotientGroup.mk (s := N)) I.c2
  have br' : (b : G ⧸ N) * (a * b) = a * (b * a) := by
    have := (braid_quot (N := N) braid).symm
    simpa only [mul_assoc] using this
  have key : ∀ n, Odd n → ((b : G ⧸ N) * c) ^ n = 1 → False := by
    intro n hn hu
    have h4 := odd_points a2' b2' c2' br' h1 h2 (gen_quot hgen) hn hu
    rw [Nat.card_eq_fintype_card, card_points hND] at h4
    exact Nat.not_odd_iff_even.2 hv h4
  have hm : Even (orderOf (b * c)) := by
    by_contra h
    refine key _ (Nat.not_even_iff_odd.1 h) ?_
    have h5 := congrArg (QuotientGroup.mk (s := N)) (pow_orderOf_eq_one (b * c))
    exact h5
  refine EvenSix.hamilton_cycle_of_rotations a b c ha hb hc hab hac hbc hgen h3 hm fun x hx hx' => ?_
  obtain ⟨n, h | h⟩ := mem_bc I hx
  · exact ⟨n, h.symm⟩
  exfalso
  have hbcχ : ∀ n : ℤ, χ ((b * c) ^ n) = 1 := fun n => by
    rw [map_zpow, map_mul, xb, xc]; simp
  obtain ⟨k, h' | h'⟩ := mem_bc I hx'
  · have h6 := congrArg χ h'
    rw [h, map_mul, map_mul, map_mul, hbcχ, hbcχ, xa, xb] at h6
    exact absurd h6 (by decide)
  · rw [h] at h'
    have h7 : (a : G ⧸ N) * (((b : G ⧸ N) * c) ^ n * b) * a = ((b : G ⧸ N) * c) ^ k * b :=
      congrArg (QuotientGroup.mk (s := N)) h'
    exact key 3 (by decide) (cube_of_refl a2' b2' c2' br' h1 h2 h7)

/-- **The groups over the one of order 48.** Here `u` is inverted by `a` and `c`. -/
theorem cycle_fortyeight [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {u : G} (ua : a * u = u⁻¹ * a) (uc : c * u = u⁻¹ * c)
    (h : a * c * a * c * a = u * (b * c * b)) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  -- `a` inverts `(bc)²`
  have hw : b * c * b = u⁻¹ * (a * c * a * c * a) := by rw [h, inv_mul_cancel_left]
  have ua' : a * u⁻¹ = u * a := by
    have := congrArg (fun w => u * w * u⁻¹) ua
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
    exact this.symm
  have uca : Commute u (c * a) := by
    change u * (c * a) = c * a * u
    rw [mul_assoc, ua, ← mul_assoc, ← mul_assoc]
    have := congrArg (fun w => u * w * u⁻¹) uc
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
    rw [this]
  have hx2 : a * (b * c) ^ 2 * a = ((b * c) ^ 2)⁻¹ := by
    have e1 : (b * c) ^ 2 = b * c * b * c := by rw [pow_two]; simp only [mul_assoc]
    have e2 : ((b * c) ^ 2)⁻¹ = c * a * (c * a) * (c * a) * u := by
      rw [e1, hw]
      simp only [mul_inv_rev, ia, ic, inv_inv, mul_assoc]
    rw [e2, e1, hw]
    calc a * (u⁻¹ * (a * c * a * c * a) * c) * a = a * u⁻¹ * (a * (c * a * (c * a) * (c * a))) := by
          simp only [mul_assoc]
      _ = u * (a * a) * (c * a * (c * a) * (c * a)) := by rw [ua']; simp only [mul_assoc]
      _ = u * (c * a * (c * a) * (c * a)) := by rw [I.a2, mul_one]
      _ = _ := ((uca.mul_right uca).mul_right uca).eq
  have hx2k : ∀ k : ℤ, a * ((b * c) ^ 2) ^ k * a = ((b * c) ^ 2) ^ (-k) := fun k => by
    have h1 : (a * (b * c) ^ 2 * a⁻¹) ^ k = a * ((b * c) ^ 2) ^ k * a⁻¹ := conj_zpow
    rw [ia, hx2, inv_zpow, ← zpow_neg] at h1
    exact h1.symm
  by_cases hr : ∃ r ∈ Subgroup.closure {b, c}, r ∉ Subgroup.zpowers (b * c) ∧
      a * r * a ∈ Subgroup.closure {b, c}
  · obtain ⟨r, hr1, hr2, hr3⟩ := hr
    refine ReflSmall.hamilton_cycle_of_sq_mem ha hb hc hab hac hbc hgen h3 hr1 hr2 hr3 ?_
    obtain ⟨n, hn | hn⟩ := mem_bc I hr1
    · exact absurd ⟨n, hn.symm⟩ hr2
    · have e : (r * b) ^ 2 = ((b * c) ^ 2) ^ n := by
        rw [hn, mul_assoc, I.b2, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      rw [e, hx2k]
      exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (bc_mem I) _) _
  push Not at hr
  have hrot : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} →
      x ∈ Subgroup.zpowers (b * c) := fun x hx hx' => by
    by_contra h1
    exact hr x hx h1 hx'
  by_cases hm : Even (orderOf (b * c))
  · exact EvenSix.hamilton_cycle_of_rotations a b c ha hb hc hab hac hbc hgen h3 hm hrot
  -- the order of `bc` is odd: two neighbours
  refine EvenFour.hamilton_cycle_of_four a b c ha hb hc hab hac hbc hgen h3 hrot ?_
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 hm
  have hx : a * (b * c) * a = (b * c)⁻¹ := by
    have e : ((b * c) ^ 2) ^ ((k : ℤ) + 1) = b * c := by
      have h1 : ((b * c) ^ 2) ^ (k + 1) = b * c := by
        rw [← pow_mul, show 2 * (k + 1) = orderOf (b * c) + 1 by omega, pow_succ, pow_orderOf_eq_one,
          one_mul]
      exact_mod_cast h1
    have h1 := hx2k ((k : ℤ) + 1)
    rwa [zpow_neg, e] at h1
  have hxk : ∀ n : ℤ, (b * c) ^ n * a = a * (b * c) ^ (-n) := fun n => by
    have h1 : (a * (b * c) * a⁻¹) ^ n = a * (b * c) ^ n * a⁻¹ := conj_zpow
    rw [ia, hx, inv_zpow, ← zpow_neg] at h1
    rw [h1, ← mul_assoc, ← mul_assoc, I.a2, one_mul]
  have hsub : {p : G ⧸ Subgroup.closure {b, c} | ∃ x ∈ Subgroup.closure {b, c}, p = (x * a : G)} ⊆
      {((a : G) : G ⧸ Subgroup.closure {b, c}), ((b * a : G) : G ⧸ Subgroup.closure {b, c})} := by
    rintro p ⟨x, hx, rfl⟩
    have hz : ∀ n : ℤ, (b * c) ^ n ∈ Subgroup.closure {b, c} := fun n => Subgroup.zpow_mem _ (bc_mem I) n
    obtain ⟨n, h | h⟩ := mem_bc I hx
    · left
      rw [h, hxk]
      exact (QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact hz _)).symm
    · right
      have e : x * a = b * a * (b * c) ^ n := by
        have h1 := conj_b I (-n)
        rw [neg_neg] at h1
        rw [h, ← h1, mul_assoc, hxk, neg_neg, mul_assoc]
      rw [e]
      exact (QuotientGroup.eq.2 (by rw [inv_mul_cancel_left]; exact hz _)).symm
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans ?_)
  rw [Set.ncard_singleton]; omega

end StraightThree
