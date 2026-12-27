import OddOverlap.Walks
import CoreLoop.Main

/-! A walk that closes up in a normal subgroup `K = ⟨(bc)ⁿ⟩` of any order and leaves an odd number
`g` of cycles at its points. Modulo the odd part `O` of `K` these `g` cycles are one, because
`2`-elements of `K` fix each of them. So the lifting lemma for normal subgroups of odd order
applies to `O`. -/

namespace CReflect

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop OddOverlap Finset

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- A subgroup of a cyclic normal subgroup is normal. -/
lemma normal_pow {ζ : G} (h : (Subgroup.zpowers ζ).Normal) (m : ℕ) :
    (Subgroup.zpowers (ζ ^ m)).Normal := by
  refine ⟨fun y hy g => ?_⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (h.conj_mem ζ (Subgroup.mem_zpowers _) g)
  refine Subgroup.mem_zpowers_iff.2 ⟨j * i, ?_⟩
  rw [← conj_zpow, ← conj_pow, ← hj]
  simp only [← zpow_natCast, ← zpow_mul]
  ring_nf

/-- The number of cycles that are left at the points of a walk that ends in `((bc)ⁿ)^κ`. -/
noncomputable def left (b c : G) (n r : ℕ) (x : ℕ → G) (κ : ℤ) : ℕ := by
  classical
  exact Int.gcd (κ + ∑ i ∈ range r, if x i = b then (1 : ℤ) else -1) (orderOf ((b * c) ^ n))

/-- The odd part `⟨(bc)^{n'}⟩` of `⟨(bc)ⁿ⟩`. Modulo it there is one cycle on the points of the
walk. -/
theorem odd_part [Finite G] {n r : ℕ} {x : ℕ → G} (W : Closes a b c n r x) (I : Invs a b c)
    (braid : a * b * a = b * a * b) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    {κ : ℤ} (hw : walk a x r = ((b * c) ^ n) ^ κ) (hodd : Odd (left b c n r x κ)) :
    ∃ n', OddNormal a b c n' ∧ Ker b c n' ≤ Ker b c n ∧
      ∀ y y' : G, (y : G ⧸ Subgroup.closure {b, c}) ∈ walkPoints a (Subgroup.closure {b, c}) r x →
        (y' : G ⧸ Subgroup.closure {b, c}) ∈ walkPoints a (Subgroup.closure {b, c}) r x →
        ∃ κ ∈ Ker b c n', (fac a b c W.coreWalk.col).Reachable (κ * y) y' := by
  classical
  set ζ := (b * c) ^ n with hζ
  set m : ℤ := κ + ∑ i ∈ range r, if x i = b then (1 : ℤ) else -1 with hm
  have hodd' : Odd (Int.gcd m (orderOf ζ)) := by
    unfold left at hodd; convert hodd
  obtain ⟨s, q, hq, hsq⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos ζ).ne'
  have hpow : (b * c) ^ (n * 2 ^ s) = ζ ^ 2 ^ s := pow_mul _ _ _
  have hdvd : n * 2 ^ s ∣ orderOf (b * c) := by
    have h1 : orderOf ζ = orderOf (b * c) / n := by
      rw [hζ, orderOf_pow' _ W.pos.ne', Nat.gcd_eq_right W.dvd]
    refine ⟨q, ?_⟩
    rw [mul_assoc, ← hsq, h1, Nat.mul_div_cancel' W.dvd]
  have hle : Ker b c (n * 2 ^ s) ≤ Ker b c n := by
    rw [Subgroup.zpowers_le, hpow]; exact Subgroup.npow_mem_zpowers _ _
  -- `m` is prime to `2 ^ s`
  have hcop : IsCoprime m ((2 : ℤ) ^ s) := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rw [pow_zero]; exact isCoprime_one_right
    · refine IsCoprime.pow_right ?_
      rcases Int.even_or_odd' m with ⟨t, h | h⟩
      · exfalso
        have h2 : (2 : ℤ) ∣ (Int.gcd m (orderOf ζ) : ℤ) := by
          refine Int.dvd_coe_gcd ⟨t, h⟩ ?_
          rw [hsq]; push_cast
          exact Dvd.dvd.mul_right (dvd_pow_self _ hs.ne') _
        have h3 : 2 ∣ Int.gcd m (orderOf ζ) := by exact_mod_cast h2
        exact Nat.not_even_iff_odd.2 hodd' (even_iff_two_dvd.2 h3)
      · exact ⟨1, -t, by rw [h]; ring⟩
  obtain ⟨p, p', hp⟩ := hcop
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  refine ⟨n * 2 ^ s, ⟨Nat.mul_pos W.pos (by positivity), hdvd, ?_, ?_⟩, hle, fun y y' hy hy' => ?_⟩
  · rw [hpow]; exact normal_pow W.normal _
  · rw [hpow, orderOf_pow' _ (by positivity), hsq, Nat.gcd_eq_right (Dvd.intro _ rfl),
      Nat.mul_div_cancel_left _ (by positivity)]
    exact hq
  · have hstep : ∀ μ ∈ Ker b c n,
        (fac a b c W.coreWalk.col).Reachable μ (μ * ζ ^ m) := by
      intro μ hμ
      have h1 := W.coreWalk.run I hbD hcD braid xb xc W.pos le_rfl hμ
      have h2 : turns b ((b * c) ^ n) x r * walk a x r = ζ ^ m := by
        rw [turns_eq, hw, ← zpow_add, add_comm]
      rwa [mul_assoc, h2] at h1
    have hz : ∀ i : ℤ, ζ ^ i ∈ Ker b c n := fun i => Subgroup.zpow_mem_zpowers _ _
    have hsteps : ∀ (j : ℕ) (i : ℤ),
        (fac a b c W.coreWalk.col).Reachable (ζ ^ i) (ζ ^ (i + m * j)) := by
      intro j i
      induction j with
      | zero => simp
      | succ j ih =>
        refine ih.trans ?_
        have := hstep _ (hz (i + m * j))
        rw [← zpow_add] at this
        convert this using 2
        push_cast; ring
    have hstepsZ : ∀ j i : ℤ,
        (fac a b c W.coreWalk.col).Reachable (ζ ^ i) (ζ ^ (i + m * j)) := by
      intro j i
      obtain ⟨t, rfl | rfl⟩ := Int.eq_nat_or_neg j
      · exact hsteps t i
      · have := hsteps t (i + m * -t)
        rw [show i + m * -(t : ℤ) + m * t = i by ring] at this
        exact this.symm
    obtain ⟨k, hk, h1⟩ := W.coreWalk.exists_reach I hbD hcD braid xb xc W.pos rfl hy
    obtain ⟨k', hk', h2⟩ := W.coreWalk.exists_reach I hbD hcD braid xb xc W.pos rfl hy'
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    obtain ⟨i', rfl⟩ := Subgroup.mem_zpowers_iff.1 hk'
    have hO : ζ ^ (2 ^ s * (p' * (i' - i))) ∈ Ker b c (n * 2 ^ s) := by
      refine Subgroup.mem_zpowers_iff.2 ⟨p' * (i' - i), ?_⟩
      rw [hpow, ← zpow_natCast ζ, ← zpow_mul]; push_cast; rfl
    refine ⟨_, hO, ?_⟩
    have h3 := W.coreWalk.reach_mul hbD hcD (hle hO) h1
    refine h3.symm.trans (SimpleGraph.Reachable.trans ?_ h2)
    have h4 := hstepsZ (p * (i' - i)) (2 ^ s * (p' * (i' - i)) + i)
    rw [show (2 : ℤ) ^ s * (p' * (i' - i)) + i + m * (p * (i' - i)) = i' by
      linear_combination (i' - i) * hp] at h4
    rwa [zpow_add] at h4

end CReflect
