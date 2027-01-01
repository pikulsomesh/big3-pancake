import OddTop.Low
import OddLow.Main
import MixedTop.Main
import OddLow.Low
import OddLow.Pure
import MixedLow.End

/-! A mixed closed chain of three hexagons, not too many pure and mixed values: twin ears, or at most
`12 m` points. Then the numbers for at most `12 m` points give twin ears in all cases. -/

namespace OddTop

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

/-- **Twin ears or few points**, with a mixed chain and the bounds of `MixedTop.weak_short`. -/
theorem ears_or_few_points (h4 : 4292470 ≤ orderOf (c * b))
    {x : ℕ} (hx0 : 0 < x) (hxm : x < orderOf (c * b)) (hM : Dense.Mixed a b c x)
    (hm : ∀ x, 0 < x → 2 * x ≤ orderOf (c * b) → (∀ y, 0 < y → y < x → ¬ Val a b c y) → ∀ δ,
      150 * (US a b c x).card ≤ orderOf (c * b) ∧ 35 * (VS a b c δ x).card ≤ orderOf (c * b)) :
    (∃ col f, Ears a b c D col f) ∨ Fintype.card (G ⧸ D) ≤ 12 * orderOf (c * b) := by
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
    exact Or.inl <| OddLow.ears_of_least_pure H I xa xb xc T hF hD (x := Nat.find hP)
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
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨L, M, hL, hDF, hLM⟩ : ∃ L M, {p | Tri (oth a b c (D) g
      fun k => α k - 1) p}.ncard ≤ L ∧ (DF a b c (D) g fun k => α k - 1).card ≤ M ∧
      (L = A ∧ M = A + 2 * N ∨ L = 0 ∧ M = 2 * A + 2 * N) := by
    have key := card_dbl_tri H hF xa xb xc T B (fun _ => Iff.rfl) (x := x')
      (by show α 0 - 1 + 1 = x'; omega) (by show α 1 - 1 + 1 = x'; omega) hmin hpure e0 e2
    have eD : (Dbl a b c (D) g fun k => α k - 1).ncard =
        (DF a b c (D) g fun k => α k - 1).card := by
      rw [DF, ← BagTree.ncard_setOf]; rfl
    rw [eD, hA, hN] at key
    rcases key with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact ⟨A, A + 2 * N, by omega, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2 * A + 2 * N, by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩
  exact ears_or_few H I hF xa xb xc T B S R hl hD hL hDF
    (by show 2 * (α 0 - 1 + 1) ≤ orderOf (c * b); omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)

/-- **A mixed chain, `|bc| ≥ 4292470` odd**: twin ears. Nothing is asked of `(ac)³`. -/
theorem ears_of_mixed (h3 : (a * b) ^ 3 = 1) (hodd : Odd (orderOf (c * b)))
    (h4 : 4292470 ≤ orderOf (c * b))
    {x : ℕ} (hx0 : 0 < x) (hxm : x < orderOf (c * b)) (hM : Dense.Mixed a b c x) :
    ∃ col f, Ears a b c D col f := by
  obtain rfl := H.D_eq
  rcases ears_or_few_points H I xa xb xc T hF hD h4 hx0 hxm hM fun x x0 hx hv δ =>
    MixedTop.weak_short H h3 hF hodd (by omega) x0 hx hv δ with h | h
  · exact h
  · exact OddLow.ears_of_sets H I xa xb xc T hF hD h3 hodd h4 hx0 hxm hM fun x _ _ hv δ =>
      MixedTop.few_short H h3 hF xa xb xc hD hodd (by omega) h hv δ

end

end OddTop
