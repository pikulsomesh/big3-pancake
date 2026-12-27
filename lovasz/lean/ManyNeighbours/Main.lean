import ManyNeighbours.Choice
import ShortChains.Theorem1

/-! **Theorem 1 of `MANY_NEIGHBOURS.md`**: closed chains of 4 hexagons, no closed chain of 3
hexagons, and `|bc|` large; no condition on common neighbours. -/

namespace ManyNeighbours

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (T : Lin (On a b D)) (B : Bas a b c D χ 4 g i neg)
include H xb xc T B

/-- A hexagon at `U_k` whose two other points are off the curve and not in `Y`. -/
lemma clu_U2 {k : ZMod 4} (Y : Set (G ⧸ D)) (hY : Y.ncard ≤ 6)
    (hm : 20 ≤ orderOf (c * b)) :
    ∃ j, 0 < j ∧ j < orderOf (c * b) ∧
      ∀ s, ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k * (c * b) ^ j) s : G) ∧
        ((nb a b (nxt a b c g i k * (c * b) ^ j) s : G) : G ⧸ D) ∉ Y := by
  set u := nxt a b c g i k with hu
  let X : Set (G ⧸ D) := {p | OnC a b c D g i neg p} ∪ Y
  have hX : X.ncard ≤ 14 := by
    have h2 := Set.ncard_union_le {p | OnC a b c D g i neg p} Y
    have h3 := card_onC (a := a) (b := b) (c := c) (D := D) (g := g) (i := i) (neg := neg)
    exact h2.trans (by omega)
  have hon : ∀ j s, On a b D (nb a b (u * (c * b) ^ j) s : G) (hx a b (u * (c * b) ^ j)) :=
    fun j s => On.nb H _ _
  have hne : ∀ j s, (u : G ⧸ D) ≠ (nb a b (u * (c * b) ^ j) s : G) := fun j s h => by
    refine nb_ne H (u * (c * b) ^ j) s ?_
    rw [← h, p_pow H]
  have hou : ∀ j, On a b D (u : G ⧸ D) (hx a b (u * (c * b) ^ j)) := fun j => ⟨_, rfl, p_pow H _ _⟩
  by_contra hcon
  have hbad : ∀ t : Fin (orderOf (c * b) - 1), ∃ s,
      ((nb a b (u * (c * b) ^ (t.1 + 1)) s : G) : G ⧸ D) ∈ X := by
    intro t
    by_contra ht
    push Not at ht
    exact hcon ⟨t.1 + 1, by omega, by have := t.2; omega, fun s => ⟨fun h => ht s (Or.inl h),
      fun h => ht s (Or.inr h)⟩⟩
  choose s hs using hbad
  have hinj : Function.Injective fun t : Fin (orderOf (c * b) - 1) => (⟨_, hs t⟩ : X) := by
    intro t t' h
    have h1 := Subtype.ext_iff.1 h
    simp only at h1
    have h2 := T.two (hne (t.1 + 1) (s t)) (hou _) (hon _ _) (hou (t'.1 + 1)) (by
      rw [h1]; exact hon _ _)
    have := hx_num H xb xc (by have := t.2; omega) (by have := t'.2; omega) h2
    exact Fin.ext (by omega)
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at h1
  omega

/-- One cluster at a third point; its points may be in bands. -/
lemma clu_unit_U2 {k : ZMod 4} (hn : neg k) {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b))
    (h : ∀ s, ¬ OnC a b c D g i neg (nb a b (nxt a b c g i k * (c * b) ^ j) s : G)) :
    Clu a b c D g i neg (fun _ => ()) fun _ : Unit => nxt a b c g i k * (c * b) ^ j := by
  obtain ⟨h1, h2⟩ := free_U H xb xc T B hn h0 hj
  refine ⟨fun _ => Or.inr ⟨k, hn, p_pow H _ _⟩, fun _ => rfl, fun _ => untouched H B h1 h2,
    fun q => h q.2, ?_⟩
  rintro ⟨_, s⟩ ⟨_, s'⟩ h
  by_contra hs
  have : s' = !s := by cases s <;> cases s' <;> simp_all
  subst this
  exact sep H xb xc T B h2 (nb_ne' H _ s) (On.nb H _ _) (On.nb H _ _) h

/-- Two clusters. -/
lemma clu_bool2 {k k' : ZMod 4} (hk : i k + 3 ≤ orderOf (c * b)) (hn : neg k') {j : ℕ}
    (cU : Clu a b c D g i neg (fun _ => ()) fun _ : Unit => nxt a b c g i k' * (c * b) ^ j)
    (h2 : ∀ s s', ¬ (Bs a b c D g i) (nb a b (g k * (c * b) ^ (i k + 2)) s' : G)
      (nb a b (nxt a b c g i k' * (c * b) ^ j) s : G)) :
    Clu a b c D g i neg (fun p => decide (¬ ∃ k, p = (g k : G ⧸ D)))
      fun z : Bool => if z then nxt a b c g i k' * (c * b) ^ j else g k * (c * b) ^ (i k + 2) := by
  have cP := clu_unit_P H xb xc T B hk
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun q => ?_, ?_⟩
  · cases z
    · exact cP.onC ()
    · exact cU.onC ()
  · cases z
    · simp only [Bool.false_eq_true, ite_false, p_pow H]
      simpa using ⟨k, rfl⟩
    · simp only [ite_true, p_pow H]
      simpa using fun l => third H xb xc T B (l := l) hn
  · cases z
    · exact cP.free ()
    · exact cU.free ()
  · obtain ⟨z, s⟩ := q
    cases z
    · exact cP.off ((), s)
    · exact cU.off ((), s)
  · rintro ⟨z, s⟩ ⟨z', s'⟩ h
    cases z <;> cases z'
    · have := cP.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]
    · exact absurd h (h2 s' s)
    · exact absurd ((Bs a b c D g i).symm h) (h2 s s')
    · have := cU.sep ((), s) ((), s') h
      rw [(Prod.mk.inj this).2]

include I xa

/-- **The 2-factor with one cycle**, for a chain as in `exists_good`. -/
theorem one_cycle (hF : BagTree.Free a D) (hD : Nat.card D = 2 * orderOf (c * b))
    (hm : 1000000000000000000 ≤ orderOf (c * b)) (hn : ∃ k, neg k)
    (h2 : ∑ k, (i k + 1) ≤ 2 * orderOf (c * b)) {k₀ k₁ : ZMod 4} (hkk : k₀ ≠ k₁)
    (hk : ∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁)
    (h3 : 1000 * (i k₀ + i k₁ + 4) ≤ 514 * orderOf (c * b)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have h2' : ∑ k, i k ≤ 2 * orderOf (c * b) :=
    (Finset.sum_le_sum fun k _ => Nat.le_succ _).trans h2
  -- a tree, for an odd number of bags
  have tree : ∀ {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G}, Fintype.card Z ≤ 2 →
      Clu a b c D g i neg f e → Odd (Nat.card (BagT a b c D g i neg f e)) →
      ∃ S : Finset G, (∀ s ∈ S, ∀ p ∈ tri a b D s, p ∉ X0 a b c D g i neg e) ∧
        JoinsV a b (fun x : G => bagOf a b c D g i neg f e (x : G ⧸ D)) S ∧
        2 * S.card + 1 ≤ Nat.card (BagT a b c D g i neg f e) := by
    intro Z _ f e hZ K hodd
    have BB := bagged H xb xc T B hZ K hF hD (by omega) hkk hk h2' h3
    rw [Nat.card_eq_fintype_card] at hodd
    obtain ⟨S, s1, s2⟩ := BB.exists_forest hm hodd
    obtain ⟨S', t1, t2, t3⟩ := joins_of_forest H s1 s2
    exact ⟨S', fun s hs p hp h => t1 s hs p hp (mem_Xf.2 h), t2, t3⟩
  obtain ⟨k', hk'⟩ := hn
  obtain ⟨k, hk3⟩ : ∃ k, i k + 3 ≤ orderOf (c * b) := by
    by_contra hcon
    push Not at hcon
    have a0 := hcon 0
    have a1 := hcon 1
    have a2 := hcon 2
    have a3 := hcon 3
    rw [sum4] at h2
    omega
  -- the hexagon at `U`
  set Y : Set (G ⧸ D) := ⋃ s : Bool, {q | (Bs a b c D g i)
    ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D) q} with hY
  have hYc : Y.ncard ≤ 6 := by
    have := ncard_iUnion_le' (n := 3) (s := fun s : Bool => {q | (Bs a b c D g i)
      ((nb a b (g k * (c * b) ^ (i k + 2)) s : G) : G ⧸ D) q})
      fun s => three_points H xb xc T B _
    rwa [Fintype.card_bool] at this
  obtain ⟨j, j0, jm, hj⟩ := clu_U2 H xb xc T B (k := k') Y hYc (by omega)
  have cU := clu_unit_U2 H xb xc T B hk' j0 jm fun s => (hj s).1
  rcases Nat.even_or_odd (Nat.card (VT a b c D g i neg fun _ => ())) with hp | hp
  · have cB := clu_bool2 H xb xc T B hk3 hk' cU fun s s' h =>
      (hj s).2 (Set.mem_iUnion.2 ⟨s', h⟩)
    have e1 := card_VT cU
    have e2 := card_VT cB
    rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e1
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e2
    have e3 := card_bags cB
    rw [Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at e3
    obtain ⟨S, s1, s2, s3⟩ := tree (by simp) cB (by
      obtain ⟨n, hn⟩ := hp
      exact ⟨n - 2, by omega⟩)
    exact hamilton_bool H I xa xb xc T B cB s1 s2 s3
  · have e3 := card_bags cU
    rw [Nat.card_eq_fintype_card (α := Unit), Fintype.card_unit] at e3
    obtain ⟨S, s1, s2, s3⟩ := tree (by simp) cU (by
      obtain ⟨n, hn⟩ := hp
      exact ⟨n - 1, by omega⟩)
    exact hamilton_unit H I xa xb xc T B cU s1 s2 s3

end

/-- **Theorem 1 of `MANY_NEIGHBOURS.md`.** A finite group is generated by distinct involutions
`a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩` and `D ∩ aDa = 1`. If there is no closed chain of at most 3
hexagons, there is one of 4 hexagons, and `|bc| ≥ 10¹⁸`, then the Cayley graph has a Hamilton
cycle. There is no condition on common neighbours, on parity, or on the number of points. -/
theorem hamilton_cycle_of_four_chain {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hN : NoChain 3 a b (Subgroup.closure {b, c})) (hC : ¬ NoChain 4 a b (Subgroup.closure {b, c}))
    (hm : 10 ^ 18 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hJ : Common a (Subgroup.closure {b, c}) 500000
  · exact ShortChains.hamilton_cycle_of_four_chain a b c ha hb hc hab hac hbc hgen h3 hF hN hC hJ
      (le_trans (by norm_num) hm)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen,
      BagTree.notMem_of_free I.a2 I.a1 hF⟩
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have hD := card_dihedral I
  rw [hcb] at hm hD
  have hm' : 1000000000000000000 ≤ orderOf (c * b) := le_trans (by norm_num) hm
  have T := lin_of_noChain H hN
  unfold Common at hJ
  push Not at hJ
  obtain ⟨p, q, hpq, hJ⟩ := hJ
  obtain ⟨g, i, neg, B, hn, h2, k₀, k₁, hkk, hk, h4⟩ :=
    exists_good H xa xb xc T (by omega) hpq hJ
  obtain ⟨col, c1, c2⟩ := one_cycle H I xa xb xc T B hF hD hm' hn h2 hkk hk h4
  exact I.hamiltonian c1 c2

end ManyNeighbours
