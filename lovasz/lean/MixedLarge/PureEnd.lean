import MixedLarge.PureTree
import Chains.Final

/-! A pure chain with a small turn: a Hamilton cycle, also when there are mixed chains with larger pair
values. -/

namespace MixedLarge

set_option linter.unusedSectionVars false

open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Chains (err exploded)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {σ : Prop}
  {e : ZMod 3 → Bool}

section
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg) (hE : ∀ k, neg k ↔ e k = false)
  (hB : BestP a b c (fun k => i k + 1) e) (I : Invs a b c) [Fintype G]

include H hF xa xb xc T B hE hB I

omit I in
/-- A point of a band is not on the curve. -/
lemma band_off {q r : G ⧸ D} (h : Bd a b c D g i q r) : ¬ OnC a b c D g i neg q := by
  obtain ⟨k, h⟩ := h
  rintro (⟨l, hl⟩ | ⟨l, hl, h2⟩)
  · exact BK3.notP H xb xc T B h l hl
  · obtain ⟨j, s, h0, hj, h1, -⟩ := h
    refine no_U H hF xa xb xc T B hE hB h0 hj hl (s := s) ?_
    rw [pt_W H, ← h1, h2]

/-- No point is in two bands. -/
lemma dbl_pure : (Dbl a b c D g i).ncard ≤ 0 := by
  have : Dbl a b c D g i = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro p ⟨q, r, h1, h2, h3⟩
    exact clean_pure H hF xa xb xc T B hE hB I (band_off H hF xa xb xc T B hE hB h1)
      (Or.inr ⟨q, h1, Or.inr ⟨r, Or.inl ⟨h2, h3⟩⟩⟩)
  rw [this, Set.ncard_empty]

/-- Only the points of the curve are dirty. -/
lemma dn_pure : dn a b c D g i neg ≤ 6 := by
  refine le_trans (Set.ncard_le_ncard (fun p hp => ?_) (Set.toFinite _))
    (card_onC3 (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg))
  by_contra h
  exact clean_pure H hF xa xb xc T B hE hB I h hp

/-- **A Hamilton cycle or an almost exact set**, for a chosen chain with at most `d` dirty points and
at most `M` points in two bands. `A` are the points in huge parts. No band contains a point of `Z`. -/
theorem ham_or_almost (hl : neg l₀)
    (hD : Nat.card D = 2 * orderOf (c * b)) {d M Q K : ℕ} (hd : dn a b c D g i neg ≤ d)
    (hM : (Dbl a b c D g i).ncard ≤ M) (hm : 1000 * d + 800 * (M + 4) ≤ orderOf (c * b))
    (hQ : Q = 4 * (d + 1) + 2 * (M + 4) + 2000)
    (hK : K = 246 * (d + 1) + 100 * (M + 4) + 100000) (hKm : 10 * K ≤ orderOf (c * b)) (hS : 8640 * (M + 4) ≤ orderOf (c * b)) :
    (∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) ∨
    ∃ Z A : Finset (G ⧸ D), (∀ p q, Bd a b c D g i p q → p ∉ Z) ∧ Disjoint A Z ∧
      45 * err a b D Z ≤ (K + 1) * orderOf (c * b) ∧
      A.card ≤ 2 * ∑ k, i k + 6 * (M + 4) + Q ∧
      100 * (2 * orderOf (c * b)) ≤ 100 * A.card + 220 * Q ∧
      2 * Z.card ≤ A.card + 2 * Q ∧ A.card ≤ 2 * Z.card + 3 * Q ∧
      A.card + Z.card ≤ Fintype.card (G ⧸ D) ∧
      22 * Fintype.card (G ⧸ D) ≤ 22 * (A.card + Z.card) + K := by
  have h6 : 1000000 ≤ orderOf (c * b) := by linarith
  have h7 : 300 * (4 * (d + 1) + 2 * (M + 4) + 2000) ≤ orderOf (c * b) := by linarith
  rcases ham_or_normal H hF xa xb xc T B hE hB I hl hD hd hM h6 hm h7 with
    h | ⟨σ, e, K₀, z₀, BB, bU, ⟨N⟩, cS⟩
  · exact Or.inl h
  right
  obtain ⟨Z, A, z1, h⟩ := Chains.almost (geoL H xb xc T) (deg_hx H xb xc)
    (ManyNeighbours.cut_hx H hF hD) BB N bU hS (bad_clean H xb xc T B K₀ z₀ cS) hQ hK hKm
  refine ⟨Z, A, fun p q h hp => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := z1 p hp
    rw [mem_Xd] at h1
    have h3 := clean_band h h1
    have h4 := bag3_of_cl K₀ H z₀ h1 h3 (cl_band h h1)
    have h5 : q = p := Finset.card_le_one.1 h2.le q (mem_bp.2 ⟨fun h => h3 (mem_Xd.1 h), h4.symm⟩)
      p (mem_bp.2 ⟨fun h => h1 (mem_Xd.1 h), rfl⟩)
    obtain ⟨k, j, s, -, -, e1, e2⟩ := h
    exact nb_ne' H _ s (by rw [← e1, ← e2, h5])
  · unfold err
    exact_mod_cast h

end

/-- **A least pure chain below all mixed pair values.** There is a pure chain with signs `-` and turn `x`,
no such chain has a smaller turn, and all mixed chains have pair values at least `x`, in both senses.
If `|bc| ≥ 4210850`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_least_pure [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {x : ℕ} (hx2 : 2 * x ≤ orderOf (c * b)) (hx : TC a b c x x x false false false)
    (hmin : ∀ p, TC a b c p p p false false false → x ≤ p)
    (hM : ∀ p y δ, TC a b c p p y (!δ) δ δ → x ≤ p) (hm : 4210850 ≤ orderOf (c * b)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc, H, T, hcb, hD⟩ := setting I hgen braid hbip hF
  have x0 := hx.p0
  obtain ⟨g, B⟩ := bas_of_tc (α := fun _ => x) (e := fun _ => false) H xa xb xc hx
  have hB : BestP a b c (fun k => (fun _ : ZMod 3 => x - 1) k + 1) (fun _ => false) :=
    ⟨x, hx2, fun _ => Nat.sub_add_cancel x0, fun _ => rfl, hmin, hM⟩
  have hd := dn_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB I
  have hM := dbl_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB I
  rcases ham_or_almost (l₀ := 0) H hF xa xb xc T B (fun _ => Iff.rfl) hB I rfl hD hd hM (by omega)
    (Q := 2036) (K := 102122) (by norm_num) (by norm_num) (by omega) (by omega) with
    ⟨col, h1, h2⟩ | ⟨Z, A, z1, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact I.hamiltonian h1 h2
  exfalso
  have hsum : ∑ k : ZMod 3, (x - 1) = 3 * (x - 1) := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hsum] at z3
  obtain ⟨n, h1, h2⟩ := join3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1)
  have k0 := exploded H xb xc T B z1 0
  have k1 := exploded H xb xc T B z1 1
  refine ChainsInt.pure_end H xb xc T (by omega) Z ?_ (pne3 H xb xc B (by decide : (0 : ZMod 3) ≠ 1))
    (mem_trh.2 h1) (mem_trh.2 h2)
    (S := Finset.univ.filter fun h => (g 0 : G ⧸ _) ∈ trh a b _ h ∧
      ∀ p ∈ trh a b _ h, p ≠ g 0 → p ∉ Z)
    (S' := Finset.univ.filter fun h => (g 1 : G ⧸ _) ∈ trh a b _ h ∧
      ∀ p ∈ trh a b _ h, p ≠ g 1 → p ∉ Z)
    (fun h hh => (Finset.mem_filter.1 hh).2) (fun h hh => (Finset.mem_filter.1 hh).2)
    (by omega) (by omega)
  rw [Chains.err_eq]
  have : (4210850 : ℤ) ≤ orderOf (c * b) := by exact_mod_cast hm
  push_cast at z2
  nlinarith

end MixedLarge
