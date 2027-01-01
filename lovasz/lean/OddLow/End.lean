import OddLow.Low
import OddLow.Pure
import MixedLow.End

/-! A closed chain of three hexagons, `|bc|` odd, few short values, `D ∩ aDa = 1`: twin ears. As
`MixedLow.End`. -/

namespace OddLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix hiding almost
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open MixedAll
open MixedLow hiding almost
open OverlapDense (Ears)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} [Fintype G]
  (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hD : Nat.card D = 2 * orderOf (c * b))
include H I xa xb xc T hF hD

/-- **Few short values, with a mixed chain**: twin ears. The condition is that of
`MixedLow.hamilton_cycle_of_sets`. Nothing is asked of `(ac)³`. -/
theorem ears_of_sets (h3 : (a * b) ^ 3 = 1) (hodd : Odd (orderOf (c * b)))
    (h4 : 4292470 ≤ orderOf (c * b))
    {x : ℕ} (hx0 : 0 < x) (hxm : x < orderOf (c * b)) (hM : Dense.Mixed a b c x)
    (hm : ∀ x, 0 < x → 2 * x ≤ orderOf (c * b) → (∀ y, 0 < y → y < x → ¬ Val a b c y) → ∀ δ,
      1974 * (US a b c x).card + 668 * (VS a b c δ x).card + 1000000 ≤ orderOf (c * b)) :
    ∃ col f, Ears a b c D col f := by
  obtain ⟨y, ht⟩ := Dense.tc_of_mixed H xb xc hF hx0 hxm (zpow_natCast _ _) hM
  obtain ⟨α, sg, tc, hB⟩ := SmallTurns.exists_best H hF ⟨_, _, _, _, _, _, ht⟩
  obtain ⟨⟨g, B⟩, hB', hl, h0⟩ := Dense.curve_of_best H xa xb xc tc hB
  obtain ⟨x', hx2, a0, a1, e0, e2, hmin⟩ : ∃ x', 2 * x' ≤ orderOf (c * b) ∧ α 0 = x' ∧ α 1 = x' ∧
      sg 0 = !sg 1 ∧ sg 2 = sg 1 ∧ ∀ p y δ, SmallTurns.TC a b c p p y (!δ) δ δ → x' ≤ p := by
    rcases hB with ⟨δ, x', hx2, r0, r1, s0, s1, s2, hmin⟩ | ⟨-, -, -, -, hno⟩
    · exact ⟨x', hx2, r0, r1, by rw [s0, s1], by rw [s1, s2], hmin⟩
    · exact absurd ht (hno _ _ true)
  -- a pure chain with signs `-` and a smaller turn
  by_cases hpure : ∀ p, SmallTurns.TC a b c p p p false false false → x' ≤ p
  swap
  · push Not at hpure
    have hP : ∃ p, SmallTurns.TC a b c p p p false false false := hpure.imp fun _ h => h.1
    obtain ⟨p, h5, h6⟩ := hpure
    have h7 : Nat.find hP ≤ p := Nat.find_min' hP h5
    exact ears_of_least_pure H I xa xb xc T hF hD (x := Nat.find hP)
      (by omega) (Nat.find_spec hP) (fun p hp => Nat.find_min' hP hp)
      (fun p y δ hp => by have := hmin p y δ hp; omega) h4
  have hval : ∀ x, 0 < x → x < orderOf (c * b) → Val a b c x → x' ≤ x := by
    rintro x hx0 hxm (h | h | h)
    · obtain ⟨y, h⟩ := Dense.tc_of_mixed H xb xc hF hx0 hxm (zpow_natCast _ _) h
      exact hmin _ _ true h
    · obtain ⟨y, h⟩ := Dense.tc_of_mixed H xb xc hF (p := orderOf (c * b) - x) (by omega) (by omega) (by
        rw [zpow_neg, zpow_natCast]
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_add, Nat.sub_add_cancel hxm.le, pow_orderOf_eq_one]) h
      have h1 := (h.rev H).rot
      rw [Nat.sub_sub_self hxm.le] at h1
      exact hmin _ _ false h1
    · exact hpure _ (MixedLarge.tc_of_pure H hx0 hxm h)
  have p0 := h0 0
  have p1 := h0 1
  obtain ⟨s, S⟩ := ChainsQ.Mix.exists_sol H hF xa xb xc T B (fun _ => Iff.rfl) hB'
  have R := ChainsQ.Mix.nice_of_best H hF xa xb xc T B (fun _ => Iff.rfl) I hB'
  have q0 := tc.p0
  have q1 := tc.q0
  have hm := hm x' (by omega) hx2 (fun y y0 y1 h => by have := hval y y0 (by omega) h; omega) (sg 1)
  obtain ⟨A, hA⟩ : ∃ A, (US a b c x').card = A := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, (VS a b c (sg 1) x').card = N := ⟨_, rfl⟩
  rw [hA, hN] at hm
  obtain ⟨L, M, hL, hDF, hLM, hL2, hM2⟩ : ∃ L M, {p | Tri (oth a b c (D) g
      fun k => α k - 1) p}.ncard ≤ L ∧ (DF a b c (D) g fun k => α k - 1).card ≤ M ∧
      246 * L + 50 * M ≤ 296 * A + 100 * N ∧ L ≤ A ∧
      1640 * L + 334 * M ≤ 1974 * A + 668 * N := by
    have key := card_dbl_tri H hF xa xb xc T B (fun _ => Iff.rfl) (x := x')
      (by show α 0 - 1 + 1 = x'; omega) (by show α 1 - 1 + 1 = x'; omega) hmin hpure e0 e2
    have eD : (Dbl a b c (D) g fun k => α k - 1).ncard =
        (DF a b c (D) g fun k => α k - 1).card := by
      rw [DF, ← BagTree.ncard_setOf]; rfl
    rw [eD, hA, hN] at key
    rcases key with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨A, A + 2 * N, by omega, by omega, by omega, by omega, by omega⟩
    · exact ⟨0, 2 * A + 2 * N, by omega, by omega, by omega, by omega, by omega⟩
  rcases ears_or_almost_low H I hF xa xb xc T B S R hl hD hL hDF
    (by show 2 * (α 0 - 1 + 1) ≤ orderOf (c * b); omega) (by omega) with
    h | ⟨Z, X, hX, hZX, e1, e2⟩
  · exact h
  exfalso
  have hsum : ∑ k, (fun k => α k - 1) k = (α 0 - 1) + (α 1 - 1) + (α 2 - 1) := Fin.sum_univ_three _
  have t2 := B.turn 2
  simp only at t2 hsum
  rw [hsum] at e2
  have hm' : (1974 * A + 668 * N + 1000000 : ℤ) ≤ orderOf (c * b) := by exact_mod_cast hm
  have hLM' : (246 * L + 50 * M : ℤ) ≤ 296 * A + 100 * N := by exact_mod_cast hLM
  have m0 : (0 : ℤ) ≤ orderOf (c * b) := by positivity
  have e1' : 45 * ChainsInt.err (trh a b (D)) Z ≤
      (246 * L + 50 * M + 109651) * orderOf (c * b) := by rw [Chains.err_eq]; exact_mod_cast e1
  have hZ : 300 * ChainsInt.err (trh a b (D)) Z ≤
      orderOf (c * b) * orderOf (c * b) := by nlinarith
  by_cases hv : 5 * Fintype.card (G ⧸ D) < 18 * orderOf (c * b)
  · -- few points: there is no mixed chain
    exact no_mixed H xb xc T hodd h3 hv Z hZ x hM
  · -- many points: two points of the curve on many exploded hexagons
    have k0 := exploded_X H xb xc T B hZX 0
    have k1 := exploded_X H xb xc T B hZX 1
    obtain ⟨n, h1, h2⟩ := join3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1)
    exact thin_end H xb xc T (by omega) Z hZ (pne3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1))
      (mem_trh.2 h1) (mem_trh.2 h2) (by omega) (by omega)

/-- **A small value**: twin ears if `x` or `-x` is a pair value of a mixed chain or `-x` is a pure value,
`x > 0` and `2642 x + 1000000 ≤ |bc|`. -/
theorem ears_of_small_value (h3 : (a * b) ^ 3 = 1) (hodd : Odd (orderOf (c * b)))
    (h4 : 4292470 ≤ orderOf (c * b)) {x : ℕ} (hx0 : 0 < x)
    (hx : 2642 * x + 1000000 ≤ orderOf (c * b)) (hv : Val a b c x) :
    ∃ col f, Ears a b c D col f := by
  obtain rfl := H.D_eq
  by_cases hP : ∃ x : ℕ, 0 < x ∧ x < orderOf (c * b) ∧ Dense.Mixed a b c x
  · obtain ⟨y, y0, ym, hM⟩ := hP
    refine ears_of_sets H I xa xb xc T hF hD h3 hodd h4 y0 ym hM fun z _ _ hz δ => ?_
    have h0 : z ≤ x := by
      by_contra h
      exact hz x hx0 (by omega) hv
    have h1 : (US a b c z).card ≤ z := (Finset.card_filter_le _ _).trans (Finset.card_range z).le
    have h2 := card_VS_le H h3 hF δ z
    omega
  push Not at hP
  have noM : ∀ p y δ, TC a b c p p y (!δ) δ δ → False := fun p y δ h => by
    obtain ⟨z, h1, h2, h5⟩ := Chains.mixed_of_tc H h
    exact hP z h1 h2 h5
  have hxm : x < orderOf (c * b) := by omega
  have ht : TC a b c x x x false false false := by
    rcases hv with h | h | h
    · exact absurd h (hP x hx0 hxm)
    · obtain ⟨y, h⟩ := Dense.tc_of_mixed H xb xc hF (p := orderOf (c * b) - x) (by omega) (by omega) (by
        rw [zpow_neg, zpow_natCast]
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_add, Nat.sub_add_cancel hxm.le, pow_orderOf_eq_one]) h
      exact (noM _ _ true h).elim
    · exact MixedLarge.tc_of_pure H hx0 hxm h
  have hP' : ∃ p, TC a b c p p p false false false := ⟨x, ht⟩
  have h7 : Nat.find hP' ≤ x := Nat.find_min' hP' ht
  exact ears_of_least_pure H I xa xb xc T hF hD (x := Nat.find hP') (by omega) (Nat.find_spec hP')
    (fun p hp => Nat.find_min' hP' hp) (fun p y δ h => (noM p y δ h).elim) h4

end

end OddLow
