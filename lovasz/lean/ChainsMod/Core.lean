import OddSharp.ThreeMain
import Chains.Final

/-! Closed chains of three hexagons when `D ∩ aDa = 1`: twin ears, or an almost exact set. As
`Chains.Main`, but the two bags of the leaf hexagon are deleted before the tree is made. -/

namespace ChainsMod

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders Dense DenseSharp OverlapDense OddSharp
open OverlapDense (X₁ bag₁ U₁ bag_of_bag₁)
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Chains (err err_eq)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {sg : ZMod 3 → Bool}
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  (hE : ∀ k, neg k ↔ sg k = false) (hB : Best a b c (fun k => i k + 1) sg) (I : Invs a b c)
  [Fintype G]
include H hF xa xb xc T B hE hB I

/-- **Twin ears or an almost exact set**, for a chosen chain with at most `d` dirty points and at most
`M` points in two bands. No band contains a point of `Z`. -/
theorem ears_or_almost (hl : neg l₀) (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) {d M Q K : ℕ} (hd : dn a b c D g i neg ≤ d)
    (hM : (Dbl a b c D g i).ncard ≤ M) (hm : 1000 * (d + 8) + 800 * (M + 5) ≤ orderOf (c * b))
    (hQ : Q = 4 * (d + 9) + 2 * (M + 4) + 2000)
    (hK : K = 246 * (d + 9) + 100 * (M + 4) + 100000) (hKm : 10 * K ≤ orderOf (c * b))
    (hS : 8640 * (M + 4) ≤ orderOf (c * b)) :
    (∃ col f, Ears a b c D col f) ∨
    ∃ Z A : Finset (G ⧸ D), (∀ p q, Bd a b c D g i p q → p ∉ Z) ∧ Disjoint A Z ∧
      45 * err a b D Z ≤ (K + 1) * orderOf (c * b) ∧
      A.card ≤ 2 * ∑ k, i k + 6 * (M + 4) + Q ∧
      100 * (2 * orderOf (c * b)) ≤ 100 * A.card + 220 * Q ∧
      2 * Z.card ≤ A.card + 2 * Q ∧ A.card ≤ 2 * Z.card + 3 * Q ∧
      A.card + Z.card ≤ Fintype.card (G ⧸ D) ∧
      22 * Fintype.card (G ⧸ D) ≤ 22 * (A.card + Z.card) + K := by
  have h6 : 1000000 ≤ orderOf (c * b) := by linarith
  have h7 : 300 * (4 * (d + 9) + 2 * (M + 4) + 2000) ≤ orderOf (c * b) := by linarith
  rcases ears_or_normal H hF xa xb xc T B hE hB I hl hx hD hd hM h6 hm h7 with
    h | ⟨σ, e, K₀, z₀, f, Af, BB, bU, ⟨N⟩, cS⟩
  · exact Or.inl h
  right
  obtain ⟨Z, A, z1, h⟩ := Chains.almost (geoL H xb xc T) (deg_hx H xb xc)
    (ManyNeighbours.cut_hx H hF hD) BB N bU hS
    (bad_del (φ := Subtype.val) (fun p hp => rbag_val _ hp) Finset.subset_union_left
      (bad_clean H xb xc T B K₀ z₀ cS)) hQ hK hKm
  refine ⟨Z, A, fun p q h hp => ?_, ?_⟩
  · obtain ⟨h1', h2⟩ := z1 p hp
    obtain ⟨h1, k1, k2⟩ := grow_not.1 h1'
    rw [mem_Xd] at h1
    have h3 := clean_band h h1
    have h4 := bag3_of_cl K₀ H z₀ h1 h3 (cl_band h h1)
    have hq : q ∉ X₁ H K₀ z₀ f := grow_not.2 ⟨fun h => h3 (mem_Xd.1 h), h4 ▸ k1, h4 ▸ k2⟩
    have h5 : q = p := Finset.card_le_one.1 h2.le q
      (mem_bp.2 ⟨hq, (bag_of_bag₁ H K₀ z₀ Af hq h1').2 h4.symm⟩) p (mem_bp.2 ⟨h1', rfl⟩)
    obtain ⟨k, j, s, -, -, e1, e2⟩ := h
    exact nb_ne' H _ s (by rw [← e1, ← e2, h5])
  · unfold err
    exact_mod_cast h

end

lemma mixed_num {x m M : ℕ} (hm : 20000 * x + 1100000 ≤ m) (hM : M + 2 = 2 * x) :
    1000 * (6 * x + 8) + 800 * (M + 5) ≤ m ∧
      ∃ Q K, Q = 4 * (6 * x + 9) + 2 * (M + 4) + 2000 ∧
        K = 246 * (6 * x + 9) + 100 * (M + 4) + 100000 ∧ 10 * K ≤ m ∧
        Q = 28 * x + 2040 ∧ K = 1676 * x + 102414 ∧ 8640 * (M + 4) ≤ m := by
  refine ⟨by linarith, 28 * x + 2040, 1676 * x + 102414, by linarith, by linarith, by linarith, rfl,
    rfl, by linarith⟩

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} [Fintype G]
  (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1) (hD : Nat.card D = 2 * orderOf (c * b))
include H I xa xb xc T hF hD

/-- **All 3-chains pure**: twin ears. -/
theorem ears_of_pure (hN : NoChain 2 a b D) (hC : ¬ NoChain 3 a b D) (hac3 : (a * c) ^ 3 ≠ 1)
    (hP : ∀ x : ℕ, 0 < x → x < orderOf (c * b) → ¬ Mixed a b c x)
    (hm : 4292470 ≤ orderOf (c * b)) : ∃ col f, Ears a b c D col f := by
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF (exists_tc H xa xb xc hN hC)
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  obtain ⟨x, hα, he⟩ : ∃ x, (∀ k, α k = x) ∧ ∀ k, sg k = false := by
    rcases hB with ⟨δ, x, -, r0, r1, e0, e1, e2, -⟩ | ⟨x, h1, h2, -⟩
    · rw [r0, r1, e0, e1, e2] at tc
      obtain ⟨x, h1, h2, h3⟩ := Chains.mixed_of_tc H tc
      exact absurd h3 (hP x h1 h2)
    · exact ⟨x, h1, h2⟩
  have hx3 : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (c * b) := by
    intro _ k
    rw [he, he, he, hα, hα, hα] at tc
    have h4 : ¬ orderOf (c * b) ≤ x + 1 := fun h => hac3 (order3_of_tc H tc h)
    have := tc.p0
    rw [hα]; omega
  have hd := Chains.dn_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB' he
  have hM := Chains.dbl_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB' he
  have hxm := hx3 he 0
  rcases ears_or_almost H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl hx3 hD hd hM (by omega)
    (Q := 2068) (K := 104090) (by norm_num) (by norm_num) (by omega) (by omega) with
    h | ⟨Z, A, z1, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact h
  exfalso
  have hsum : ∑ k, (α k - 1) = 3 * (x - 1) := by
    simp only [hα]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hsum] at z3
  rw [hα] at hxm
  have k0 := Chains.exploded H xb xc T B z1 0
  have k1 := Chains.exploded H xb xc T B z1 1
  simp only [hα] at k0 k1
  obtain ⟨n, h1, h2⟩ := join3 H xb xc B (show (0 : ZMod 3) ≠ 1 by decide)
  refine ChainsInt.pure_end H xb xc T (by omega) Z ?_
    (fun h => absurd (B.inj 0 1 h) (by decide)) (mem_trh.2 h1) (mem_trh.2 h2)
    (S := Finset.univ.filter fun h => (g 0 : G ⧸ D) ∈ trh a b D h ∧ ∀ p ∈ trh a b D h, p ≠ g 0 → p ∉ Z)
    (S' := Finset.univ.filter fun h => (g 1 : G ⧸ D) ∈ trh a b D h ∧ ∀ p ∈ trh a b D h, p ≠ g 1 → p ∉ Z)
    (fun h hh => (Finset.mem_filter.1 hh).2) (fun h hh => (Finset.mem_filter.1 hh).2)
    (by omega) (by omega)
  rw [err_eq]
  have : (4292470 : ℤ) ≤ orderOf (c * b) := by exact_mod_cast hm
  push_cast at z2
  nlinarith

/-- **A mixed 3-chain with a small pair value `x` or `-x`**, for `|bc|` odd: twin ears. -/
theorem ears_of_mixed (hodd : Odd (orderOf (c * b))) (h3 : (a * b) ^ 3 = 1)
    {x : ℕ} (hx0 : 0 < x) (hm : 20000 * x + 1100000 ≤ orderOf (c * b))
    (hM : Mixed a b c x ∨ Mixed a b c (-x)) : ∃ col f, Ears a b c D col f := by
  have hxm : x < orderOf (c * b) := by omega
  obtain ⟨y, δ, ht⟩ : ∃ y δ, TC a b c x x y (!δ) δ δ := by
    rcases hM with h | h
    · obtain ⟨y, h⟩ := tc_of_mixed H xb xc hF hx0 hxm (zpow_natCast _ _) h
      exact ⟨y, true, h⟩
    · obtain ⟨y, h⟩ := tc_of_mixed H xb xc hF (p := orderOf (c * b) - x) (by omega) (by omega) (by
        rw [zpow_neg, zpow_natCast]
        refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← pow_add, Nat.sub_add_cancel hxm.le, pow_orderOf_eq_one]) h
      have h1 := (h.rev H).rot
      rw [Nat.sub_sub_self hxm.le] at h1
      exact ⟨_, false, h1⟩
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF ⟨_, _, _, _, _, _, ht⟩
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  obtain ⟨a0, a1, hne⟩ : α 0 ≤ x ∧ α 1 ≤ x ∧ ¬ ∀ k, sg k = false := by
    rcases hB with ⟨δ', x', -, r0, r1, e0, e1, -, hmin⟩ | ⟨-, -, -, -, hno⟩
    · have := hmin _ _ _ ht
      refine ⟨by omega, by omega, fun he => ?_⟩
      rw [he] at e0 e1; rw [← e1] at e0; cases e0
    · exact absurd ht (hno _ _ _)
  have p0 := h0 0
  have p1 := h0 1
  have hd := Chains.dn_mixed H hF xa xb xc T B (fun _ => Iff.rfl) hB'
  have hM' := Chains.dbl_mixed H hF xa xb xc T B (fun _ => Iff.rfl) hB'
  have t2 := B.turn 2
  obtain ⟨M, hM0⟩ : ∃ M, M + 2 = 2 * x := ⟨2 * x - 2, Nat.sub_add_cancel (by linarith)⟩
  replace hd : dn a b c D g (fun k => α k - 1) (fun k => sg k = false) ≤ 6 * x :=
    hd.trans (by clear hd hM'; omega)
  replace hM' : (Dbl a b c D g fun k => α k - 1).ncard ≤ M := hM'.trans (by clear hd hM'; omega)
  obtain ⟨m1, Q, K, hQ, hK, m2, hQ', hK', m3⟩ := mixed_num hm hM0
  rcases ears_or_almost H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl (fun h => absurd h hne) hD
    (d := 6 * x) (M := M) hd hM' m1 hQ hK m2 m3 with
    h | ⟨Z, A, -, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact h
  exfalso
  have hsum : ∑ k, (α k - 1) = (α 0 - 1) + (α 1 - 1) + (α 2 - 1) := Fin.sum_univ_three _
  rw [hsum] at z3
  clear hd hM' hQ hK
  have hv : 5 * Fintype.card (G ⧸ D) < 18 * orderOf (c * b) := by omega
  have key := ChainsInt.no_mixed H xb xc T hodd h3 hv Z (by
    rw [err_eq]
    have h1 : ((K : ℤ) + 1) = 1676 * x + 102415 := by rw [hK']; push_cast; ring
    have h2 : (20000 * x + 1100000 : ℤ) ≤ orderOf (c * b) := by exact_mod_cast hm
    rw [h1] at z2
    nlinarith)
  exact hM.elim (key _) (key _)

end

end ChainsMod
