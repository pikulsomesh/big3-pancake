import Chains.Almost
import Chains.Dirty
import DenseSharp.TreeMain

/-! **Closed chains of three hexagons: a Hamilton cycle or an almost exact set**, with errors that do
not depend on common neighbours (`CHAINS.md`, sections 3 to 5, the cases (P) and (M)). -/

namespace Chains

set_option linter.unusedSectionVars false

open Dense hiding ham_or_normal
open DenseSharp HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding cut_hx Wt cv wz ph bag3 card_bags3 bag3_eq bags3 joins3 hamilton3 ph_false
  ph_other cv_inj exists_bags_three
open SmallTurns hiding Hx exists_bags_three
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The error of a set `Z` of points: the sum of `(|h ∩ Z| - 1)²` over all hexagons `h`. -/
noncomputable def err {G : Type u} [Group G] [Fintype G] (a b : G) (D : Subgroup G)
    (Z : Finset (G ⧸ D)) : ℤ :=
  ∑ h : ManyNeighbours.Hx a b, (((trh a b D h).filter fun p => p ∈ Z).card - 1 : ℤ) ^ 2

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {l₀ : ZMod 3} {sg : ZMod 3 → Bool}
variable (H : Pts a b c D) (hF : ∀ x ∈ D, a * x * a ∈ D → x = 1)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
  (hE : ∀ k, neg k ↔ sg k = false) (hB : Best a b c (fun k => i k + 1) sg) (I : Invs a b c)
  [Fintype G]
include H hF xa xb xc T B hE hB I

/-- **A Hamilton cycle or an almost exact set**, for a chosen chain with at most `d` dirty points and
at most `M` points in two bands. `A` are the points in huge parts. No band contains a point of `Z`. -/
theorem ham_or_almost (hl : neg l₀) (hx : (∀ k, sg k = false) → ∀ k, i k + 3 ≤ orderOf (c * b))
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
  rcases ham_or_normal H hF xa xb xc T B hE hB I hl hx hD hd hM h6 hm h7 with
    h | ⟨σ, e, K₀, z₀, BB, bU, ⟨N⟩, cS⟩
  · exact Or.inl h
  right
  obtain ⟨Z, A, z1, h⟩ := almost (geoL H xb xc T) (deg_hx H xb xc)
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

omit hF xa hE hB I in
/-- The exploded lines at `P_k` have both other points off `Z`. -/
lemma exploded {Z : Finset (G ⧸ D)} (hZ : ∀ p q, Bd a b c D g i p q → p ∉ Z) (k : ZMod 3) :
    i k ≤ (Finset.univ.filter fun h : ManyNeighbours.Hx a b => (g k : G ⧸ D) ∈ trh a b D h ∧
      ∀ p ∈ trh a b D h, p ≠ g k → p ∉ Z).card := by
  have t := B.turn k
  have h1 := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := Finset.univ.filter fun h : ManyNeighbours.Hx a b => (g k : G ⧸ D) ∈ trh a b D h ∧
      ∀ p ∈ trh a b D h, p ≠ g k → p ∉ Z)
    (fun j : Fin (i k) => hx a b (g k * (c * b) ^ (j.1 + 1)))
    (fun j _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      mem_trh.2 (onP3 H xb xc B k _), fun p hp hne => by
        obtain ⟨s, rfl⟩ := on_nb H (mem_trh.1 hp) (by rw [p_pow H]; exact hne)
        exact hZ _ _ ⟨k, j.1 + 1, s, by omega, j.2, rfl, rfl⟩⟩))
    fun j _ j' _ h => by
      have := hx_num H xb xc (by have := j.2; omega) (by have := j'.2; omega) h
      exact Fin.ext (by omega)
  rwa [Finset.card_univ, Fintype.card_fin] at h1

end

/-- The last pattern of `Best` as a mixed value. -/
lemma mixed_of_tc {G : Type u} [Group G] {a b c : G} {D : Subgroup G} (H : Pts a b c D) {p y : ℕ}
    {δ : Bool} (h : TC a b c p p y (!δ) δ δ) :
    ∃ x : ℕ, 0 < x ∧ x < orderOf (c * b) ∧ Mixed a b c x := by
  have key : ∀ {p y}, TC a b c p p y false true true → Mixed a b c p := by
    intro p y h
    refine ⟨y, ?_⟩
    have h1 := h.rel
    have e : (b * a)⁻¹ = a * b := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2]
    unfold MixedWith
    rw [zpow_natCast, zpow_natCast, e]
    simp only [W, Bool.false_eq_true, ite_false, ite_true] at h1
    rw [← h1]; simp only [mul_assoc]
  cases δ
  · have h1 := (h.rev H).rot
    exact ⟨_, h1.p0, h1.p1, key h1⟩
  · exact ⟨p, h.p0, h.p1, key h⟩

/-- **Case (P): all 3-chains are pure.**

`G` is a finite group generated by distinct involutions `a, b, c` with `(ab)³ = 1`, `D = ⟨b, c⟩`,
`D ∩ aDa = 1`, and `m = |bc| ≥ 1.1 · 10⁶`, of either parity. There is a closed chain of 3 hexagons
(`hC`), and no mixed one (`hP`: no relation `r^x w⁻¹ r^x w r^y w = 1` with `0 < x < m`, where
`r = cb`, `w = ba`). *Points* are the cosets of `D`, *lines* the hexagons, `trh a b D h` is the set of
the three points of `h`.

Then the Cayley graph has a Hamilton cycle, or there are a set `Z` of points and three points
`P 0, P 1, P 2` with:
* the sum of `(|h ∩ Z| - 1)²` over all lines `h` is at most `2270 m`;
* `3 m - 10⁴ ≤ v ≤ 9 m + 10⁴` for the number `v` of points, `m - 10⁴ ≤ |Z| ≤ 3 m + 10⁴`;
* the three points `P k` are different and any two are on a common line;
* at least `33 m / 100` lines through `P k` have both other points off `Z` (the exploded lines).

There is no condition on common neighbours, on `v` or on `|ac|`. -/
theorem hamilton_or_almost_pure {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hC : ¬ NoChain 3 a b (Subgroup.closure {b, c}))
    (hP : ∀ x : ℕ, 0 < x → x < orderOf (b * c) → ¬ Mixed a b c x)
    (hm : 1100000 ≤ orderOf (b * c)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ (Z : Finset (G ⧸ Subgroup.closure {b, c})) (P : ZMod 3 → G ⧸ Subgroup.closure {b, c}),
      err a b (Subgroup.closure {b, c}) Z ≤ 2270 * orderOf (b * c) ∧
      3 * orderOf (b * c) ≤ Fintype.card (G ⧸ Subgroup.closure {b, c}) + 10000 ∧
      Fintype.card (G ⧸ Subgroup.closure {b, c}) ≤ 9 * orderOf (b * c) + 10000 ∧
      orderOf (b * c) ≤ Z.card + 10000 ∧ Z.card ≤ 3 * orderOf (b * c) + 10000 ∧
      Function.Injective P ∧
      (∀ k l, ∃ h : ManyNeighbours.Hx a b, P k ∈ trh a b (Subgroup.closure {b, c}) h ∧
        P l ∈ trh a b (Subgroup.closure {b, c}) h) ∧
      ∀ k, 33 * orderOf (b * c) ≤ 100 * (Finset.univ.filter fun h : ManyNeighbours.Hx a b =>
        P k ∈ trh a b (Subgroup.closure {b, c}) h ∧
          ∀ p ∈ trh a b (Subgroup.closure {b, c}) h, p ≠ P k → p ∉ Z).card := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl
      (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  by_cases hac3 : (a * c) ^ 3 = 1
  · left
    have h3' : (b * a) ^ 3 = 1 := by
      have h4 : (a * b)⁻¹ = b * a := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
      rw [← h4, inv_pow, h3, inv_one]
    have key := Order3.hamilton_cycle_of_two_order3 b a c hb ha hc hab.symm hbc hac
      (by rw [Set.insert_comm]; exact hgen) h3' hac3
    rwa [Set.insert_comm] at key
  obtain ⟨χ, xa, xb, xc, H, T, hcb, hD⟩ := setting I hgen braid hbip hF
  rw [hcb] at hm hP ⊢
  obtain ⟨α, sg, tc, hB⟩ := exists_best H hF (exists_tc H xa xb xc (noChain_two I.a2 I.a1 hF) hC)
  obtain ⟨⟨g, B⟩, hB', ⟨l, hl⟩, h0⟩ := curve_of_best H xa xb xc tc hB
  obtain ⟨x, hα, he⟩ : ∃ x, (∀ k, α k = x) ∧ ∀ k, sg k = false := by
    rcases hB with ⟨δ, x, -, r0, r1, e0, e1, e2, -⟩ | ⟨x, h1, h2, -⟩
    · rw [r0, r1, e0, e1, e2] at tc
      obtain ⟨x, h1, h2, h3⟩ := mixed_of_tc H tc
      exact absurd h3 (hP x h1 h2)
    · exact ⟨x, h1, h2⟩
  have hx3 : (∀ k, sg k = false) → ∀ k, α k - 1 + 3 ≤ orderOf (c * b) := by
    intro _ k
    rw [he, he, he, hα, hα, hα] at tc
    have h4 : ¬ orderOf (c * b) ≤ x + 1 := fun h => hac3 (order3_of_tc H tc h)
    have := tc.p0
    rw [hα]; omega
  have hd := dn_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB' he
  have hM := dbl_pure H hF xa xb xc T B (fun _ => Iff.rfl) hB' he
  have hxm := hx3 he 0
  rcases ham_or_almost H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl hx3 hD hd hM (by omega)
    (Q := 2036) (K := 102122) (by norm_num) (by norm_num) (by omega) (by omega) with ⟨col, h1, h2⟩ | ⟨Z, A, z1, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact Or.inl (I.hamiltonian h1 h2)
  have hsum : ∑ k, (α k - 1) = 3 * (x - 1) := by
    simp only [hα]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [hsum] at z3
  rw [hα] at hxm
  refine Or.inr ⟨Z, fun k => g k, ?_, by omega, by omega, by omega, by omega, fun k l h => B.inj k l h,
    fun k l => ?_, fun k => ?_⟩
  · push_cast at z2
    have : (0 : ℤ) ≤ orderOf (c * b) := by positivity
    linarith
  · by_cases hkl : k = l
    · subst hkl
      exact ⟨hx a b (g k), mem_trh.2 (on_self H _), mem_trh.2 (on_self H _)⟩
    · obtain ⟨n, h1, h2⟩ := join3 H xb xc B hkl
      exact ⟨_, mem_trh.2 h1, mem_trh.2 h2⟩
  · have h1 := exploded H xb xc T B z1 k
    simp only [hα] at h1
    refine le_trans ?_ (Nat.mul_le_mul_left 100 h1)
    omega

lemma mixed_num {x m M : ℕ} (hm : 20000 * x + 1100000 ≤ m) (hM : M + 2 = 2 * x) :
    1000 * (6 * x) + 800 * (M + 4) ≤ m ∧
      ∃ Q K, Q = 4 * (6 * x + 1) + 2 * (M + 4) + 2000 ∧
        K = 246 * (6 * x + 1) + 100 * (M + 4) + 100000 ∧ 10 * K ≤ m ∧
        Q = 28 * x + 2008 ∧ K = 1676 * x + 100446 ∧ 8640 * (M + 4) ≤ m := by
  refine ⟨by linarith, 28 * x + 2008, 1676 * x + 100446, by linarith, by linarith, by linarith, rfl,
    rfl, by linarith⟩

/-- **Case (M): a mixed 3-chain with a small pair value.**

The setting of `hamilton_or_almost_pure`; now there is a mixed 3-chain with pair value `x > 0` in one of
the two senses (`hM`), and `20000 x + 1.1 · 10⁶ ≤ m = |bc|`. Then the Cayley graph has a Hamilton cycle,
or there is a set `Z` of points with:
* the sum of `(|h ∩ Z| - 1)²` over all lines `h` is at most `(38 x + 2240) m`;
* `3 m - 135 x - 10⁴ ≤ v ≤ 3 m + 172 x + 10⁴` for the number `v` of points;
* `m - 73 x - 10⁴ ≤ |Z| ≤ m + 50 x + 10⁴`. -/
theorem hamilton_or_almost_mixed {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    {x : ℕ} (hx0 : 0 < x) (hm : 20000 * x + 1100000 ≤ orderOf (b * c))
    (hM : Mixed a b c x ∨ Mixed a b c (-x)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    ∃ Z : Finset (G ⧸ Subgroup.closure {b, c}),
      err a b (Subgroup.closure {b, c}) Z ≤ (38 * x + 2240) * orderOf (b * c) ∧
      3 * orderOf (b * c) ≤ Fintype.card (G ⧸ Subgroup.closure {b, c}) + 135 * x + 10000 ∧
      Fintype.card (G ⧸ Subgroup.closure {b, c}) ≤ 3 * orderOf (b * c) + 172 * x + 10000 ∧
      orderOf (b * c) ≤ Z.card + 73 * x + 10000 ∧ Z.card ≤ orderOf (b * c) + 50 * x + 10000 := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl
      (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  obtain ⟨χ, xa, xb, xc, H, T, hcb, hD⟩ := setting I hgen braid hbip hF
  rw [hcb] at hm ⊢
  have hxm : x < orderOf (c * b) := by omega
  -- a mixed relation with pair value `x`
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
  have hd := dn_mixed H hF xa xb xc T B (fun _ => Iff.rfl) hB'
  have hM := dbl_mixed H hF xa xb xc T B (fun _ => Iff.rfl) hB'
  have t2 := B.turn 2
  obtain ⟨M, hM0⟩ : ∃ M, M + 2 = 2 * x := ⟨2 * x - 2, Nat.sub_add_cancel (by linarith)⟩
  have hd' : dn a b c (Subgroup.closure {b, c}) g (fun k => α k - 1) (fun k => sg k = false) ≤
      6 * x := hd.trans (by clear hd hM; omega)
  have hM' : (Dbl a b c (Subgroup.closure {b, c}) g fun k => α k - 1).ncard ≤ M := by
    refine hM.trans ?_
    clear hd hM hd'
    omega
  have num : 1000 * (6 * x) + 800 * (M + 4) ≤ orderOf (c * b) ∧
      ∃ Q K, Q = 4 * (6 * x + 1) + 2 * (M + 4) + 2000 ∧
        K = 246 * (6 * x + 1) + 100 * (M + 4) + 100000 ∧ 10 * K ≤ orderOf (c * b) ∧
        Q = 28 * x + 2008 ∧ K = 1676 * x + 100446 ∧ 8640 * (M + 4) ≤ orderOf (c * b) := by
    exact mixed_num hm hM0
  obtain ⟨m1, Q, K, hQ, hK, m2, hQ', hK', m3⟩ := num
  rcases ham_or_almost H hF xa xb xc T B (fun _ => Iff.rfl) hB' I hl (fun h => absurd h hne) hD
    (d := 6 * x) (M := M) hd' hM' m1 hQ hK m2 m3 with
    ⟨col, h1, h2⟩ | ⟨Z, A, -, -, z2, z3, z4, z5, z6, z7, z8⟩
  · exact Or.inl (I.hamiltonian h1 h2)
  have hsum : ∑ k, (α k - 1) = (α 0 - 1) + (α 1 - 1) + (α 2 - 1) := Fin.sum_univ_three _
  rw [hsum] at z3
  clear hd hM hd' hM' hQ hK
  refine Or.inr ⟨Z, ?_, by omega, by omega, by omega, by omega⟩
  have h1 : K + 1 ≤ 45 * (38 * x + 2240) := by omega
  have h2 : ((K + 1 : ℕ) : ℤ) *
      orderOf (c * b) ≤ (45 * (38 * x + 2240) : ℕ) * orderOf (c * b) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  push_cast at z2 h2
  linarith

end Chains
