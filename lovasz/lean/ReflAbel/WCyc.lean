import ReflAbel.WParity
import ShortChains.Special
import Dense.RingCyc
import Dense.RingPair

/-! Cycles of the 2-factor. Partly a copy of `EvenChain.Cyc` for the weaker structure `ReflAbel.Rg`. -/

namespace ReflAbelW

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ} [NeZero L] {g : ZMod L → G} {y n : ℕ}

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ g y) [Finite G]
include H xa xb xc R

lemma not_inner {x : G} (h : ∀ k, (x : G ⧸ D) ≠ g k) : ¬ Inner b c g (fun _ => y - 1) x := fun h' => by
  obtain ⟨l, hl⟩ := InC.on H (R.cv H xb xc) (Inner.inC H h')
  exact h l hl

include I

/-- A part of a point without cut edges. -/
lemma run {u : G} (hu : Cut a b c g (fun _ => y - 1) (fun _ => False) u) {N : ℕ}
    (hn : ∀ d, 0 < d → d < N → ¬ Cut a b c g (fun _ => y - 1) (fun _ => False) (u * (c * b) ^ d))
    {l : ℕ} (hl : l < N) : Rx a b c g y u (u * (c * b) ^ l) ∧ Rx a b c g y u (u * (c * b) ^ l * c) := by
  have C := R.cv H xb xc
  have sg : ∀ {v}, Cut a b c g (fun _ => y - 1) (fun _ => False) v → χ v = 1 := by
    intro v hv
    obtain ⟨k, j, s, -, -, rfl⟩ := cut_Uc H xa xb xc R hv
    exact chi_Uc H xa xb xc R _ _ _
  refine arc H I C (fun j _ h => ?_) (fun j hj => step_b H I C fun h => ?_) hl
  · obtain ⟨k, hk⟩ := InC.on H C h
    exact Cut.not_P H C hu k (by rw [← hk, p_pow H])
  · obtain ⟨v, hv, -, h2⟩ := InB.pt H C h
    rcases h2 with h2 | h2
    · have := congrArg χ h2
      rw [map_mul, chi_pow xb xc, xc, sg hu, sg hv] at this
      exact absurd this (by decide)
    · rw [← pow_b H] at h2
      exact hn (j + 1) (by omega) hj (mul_right_cancel h2 ▸ hv)

lemma curve_P (k : ZMod L) : Rx a b c g y (g 0) (g k) := by
  have C := R.cv H xb xc
  have h1 : ∀ k, Rx a b c g y (g k) (g (k + 1)) := fun k => by
    rw [R.B.next k (by simp)]; exact to_nxt H I xa xb xc C k
  have h2 : ∀ n : ℕ, Rx a b c g y (g 0) (g n) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero]
    | succ n ih => rw [Nat.cast_succ]; exact ih.trans (h1 _)
  have := h2 k.val
  rwa [ZMod.natCast_zmod_val] at this

/-- All elements of an ordinary point are on one cycle. -/
lemma ord_full {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (hx' : (x' : G ⧸ D) = x) :
    Rx a b c g y x x' :=
  full_heal H I xa xb xc (R.cv H xb xc) h.1 (fun v hv hv' => by
    obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc R hv
    exact absurd hv'.symm (h.2 k j s h0 hj)) hx'

/-- At the points of the curve, the elements that are not inner form one cycle. -/
lemma curve_stay {x x' : G} (h : (∃ k, (x : G ⧸ D) = g k) ∧ ¬ Inner b c g (fun _ => y - 1) x)
    (hr : Rx a b c g y x x') : (∃ k, (x' : G ⧸ D) = g k) ∧ ¬ Inner b c g (fun _ => y - 1) x' := by
  have C := R.cv H xb xc
  have t := R.y2
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact h
  | @cons p q w h1 _ ih =>
    refine ih ?_
    obtain ⟨⟨k, hk⟩, hi⟩ := h
    have hB : ¬ InB a b c g (fun _ => y - 1) (fun _ => False) p := fun h3 => by
      obtain ⟨u', hu', h4, -⟩ := InB.pt H C h3
      exact Cut.not_P H C hu' k (h4.symm.trans hk)
    obtain ⟨s, hs, rfl, h2, -⟩ := Invs.adj_iff h1
    rcases hs with rfl | rfl | rfl
    · have h3 : iC b c g y p := by
        by_contra h3
        exact h2 (ShortChains.col_a h3 hB).symm
      have key : ∃ l, p * s = g l ∨ p * s = ou b c g y l := by
        rcases (iC_iff H xa xb xc R).1 h3 with ⟨l, rfl⟩ | ⟨l, rfl⟩ | h4
        · refine ⟨l - 1, Or.inr ?_⟩
          have e := R.st (l - 1)
          rw [sub_add_cancel] at e
          rw [e, ou, W]; simp only [ite_true, ← mul_assoc]; rw [H.aa]
        · refine ⟨l + 1, Or.inl ?_⟩
          rw [R.st, ou, W]; simp only [ite_true, ← mul_assoc]
        · exact absurd (by
            obtain ⟨k, j, h0, hj, h5⟩ := h4
            exact ⟨k, j, h0, Nat.le_sub_one_of_lt hj, h5⟩) hi
      have inn : ∀ {z}, Inner b c g (fun _ => y - 1) z → iN b c g y z := by
        rintro z ⟨k, j, h0, hj, h5⟩
        exact ⟨k, j, h0, by have : j ≤ y - 1 := hj; omega, h5⟩
      obtain ⟨l, h5 | h5⟩ := key
      · exact ⟨⟨l, by rw [h5]⟩, fun h6 => g_not_iN H xa xb xc R l (h5 ▸ inn h6)⟩
      · exact ⟨⟨l, by rw [h5, ou_p H xa xb xc R]⟩, fun h6 => ou_not_iN H xa xb xc R l (h5 ▸ inn h6)⟩
    · refine ⟨⟨k, by rw [H.pb]; exact hk⟩, ?_⟩
      rintro ⟨l, j, h0, hj, h3 | h3⟩
      · exact hi ⟨l, j, h0, hj, Or.inr (by rw [← h3, H.bb])⟩
      · exact hi ⟨l, j, h0, hj, Or.inl (mul_right_cancel h3)⟩
    · refine ⟨⟨k, by rw [pc H]; exact hk⟩, fun h3 => ?_⟩
      have h4 := ShortChains.InC.mul_c H (Inner.inC H h3)
      rw [cc H] at h4
      exact h2 (ShortChains.col_c H C h4).symm

omit I in
/-- The cycle of an ordinary point stays there. -/
lemma ord_eq {x x' : G} (h : Ord a b c D g y (x : G ⧸ D)) (hr : Rx a b c g y x x') :
    (x' : G ⧸ D) = x := by
  have C := R.cv H xb xc
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons u v w h1 _ ih =>
    have e : (v : G ⧸ D) = u := by
      obtain ⟨s, hs, rfl, h2, -⟩ := Invs.adj_iff h1
      rcases hs with rfl | rfl | rfl
      · refine absurd ?_ h2
        refine (ShortChains.col_a (fun h3 => ?_) (fun h3 => ?_)).symm
        · obtain ⟨k, hk⟩ := InC.on H C h3
          exact h.1 k hk
        · obtain ⟨u', hu', h4, -⟩ := InB.pt H C h3
          obtain ⟨k, j, s, h0, hj, rfl⟩ := cut_Uc H xa xb xc R hu'
          exact h.2 k j s h0 hj h4
      · exact H.pb _
      · exact pc H _
    rw [ih (by rw [e]; exact h), e]

end

end ReflAbelW
