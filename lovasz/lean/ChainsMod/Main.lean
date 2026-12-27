import ChainsMod.Core
import ChainsMod.Cube
import NoChainLarge.OverlapMain
import OddSharp.ChainMod

/-! **`K = ⟨b, c⟩ ∩ a⟨b, c⟩a` of odd order and inside `⟨bc⟩`**: closed chains of three hexagons modulo
`K`, and what is left for `|bc| / |K| ≥ 10¹⁸`. -/

namespace ChainsMod

set_option linter.unusedSectionVars false

open HardCase OddOrders ManyNeighbours ShortChains OddShort OverlapDense Dense
open HardCase.Pts (cr)
open TheoremD hiding Good Good.const Good.connected
open OddOverlap (NoShortMod OddNormal Ker)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- No relation `a x₁ ⋯ a x_s ∈ K` with `1 ≤ s ≤ r` and all `xᵢ ∈ D \ (K ∪ Kb)`: no closed chain of at
most `r` hexagons modulo `K`. -/
def NoChainMod {G : Type u} [Group G] (r : ℕ) (a b : G) (D K : Subgroup G) : Prop :=
  ∀ l : List G, l ≠ [] → l.length ≤ r → (∀ x ∈ l, x ∈ D ∧ x ∉ K ∧ x * b ∉ K) →
    (l.map fun x => a * x).prod ∉ K

/-- `x` is a pair value of a mixed closed chain of three hexagons modulo `K`. -/
def MixedMod {G : Type u} [Group G] (a b c : G) (K : Subgroup G) (x : ℤ) : Prop :=
  ∃ y : ℤ, (c * b) ^ x * (b * a)⁻¹ * ((c * b) ^ x * (b * a)) * ((c * b) ^ y * (b * a)) ∈ K

lemma noChain_quo {G Q : Type u} [Group G] [Group Q] {a b c : G} {K : Subgroup G} {χ : G →* ℤˣ}
    {π : G →* Q} {χq : Q →* ℤˣ} {n r : ℕ} (E : Quo a b c K χ π χq n)
    (hC : ¬ NoChainMod r a b (Subgroup.closure {b, c}) K) :
    ¬ NoChain r (π a) (π b) ((Subgroup.closure {b, c}).map π) := by
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K := fun x => by rw [← MonoidHom.mem_ker, E.kerK]
  refine fun hN4 => hC ?_
  intro l l1 l2 l3 l4
  refine hN4 (l.map π) (by simpa using l1) (by simpa using l2) (fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k1, k2, k3⟩ := l3 y hy
    refine ⟨Subgroup.mem_map_of_mem π k1, fun h => k2 ((hK1 y).1 h), fun h => k3 ((hK1 _).1 ?_)⟩
    rw [map_mul, h, E.invs.b2]
  · rw [← hK1, map_list_prod] at l4
    rw [← l4]
    simp [List.map_map, Function.comp_def]

lemma mixed_quo {G Q : Type u} [Group G] [Group Q] {a b c : G} {K : Subgroup G} {χ : G →* ℤˣ}
    {π : G →* Q} {χq : Q →* ℤˣ} {n : ℕ} (E : Quo a b c K χ π χq n) (x : ℤ) :
    Mixed (π a) (π b) (π c) x ↔ MixedMod a b c K x := by
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K := fun x => by rw [← MonoidHom.mem_ker, E.kerK]
  refine exists_congr fun y => ?_
  rw [← hK1, MixedWith]
  simp only [map_mul, map_inv, map_zpow]

/-- **Reduction to the quotient by `K`.** The case left has `|bc|` odd and an even number of points. -/
theorem hamilton_of_quo {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hm : 21000 ≤ orderOf (b * c) / Nat.card K)
    (key : ∀ (χ : G →* ℤˣ), Pts a b c (Subgroup.closure {b, c}) → Invs a b c →
      χ a = -1 → χ b = -1 → χ c = -1 → ∀ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (π : G →* Q)
      (χq : Q →* ℤˣ), Quo a b c K χ π χq (orderOf (b * c) / Nat.card K) →
      Odd (orderOf (π c * π b)) → Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map π)) →
      ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  rcases Nat.even_or_odd (orderOf (b * c)) with hev | hodd'
  · -- `|bc|` even
    have hKe : (Subgroup.closure {b, c} ⊓
        (Subgroup.closure {b, c}).map (MulAut.conj a).toMonoidHom : Subgroup G) = K := by
      have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
      ext x
      rw [hK, Subgroup.mem_inf]
      refine and_congr_right fun _ => ?_
      rw [Subgroup.mem_map]
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have : a * (a * y * a) * a = y := by
          rw [mul_assoc a y a, ← mul_assoc a a, I.a2, one_mul, mul_assoc, I.a2, mul_one]
        rwa [this]
      · intro h
        exact ⟨_, h, by rw [mul_assoc a x a, ← mul_assoc a a, I.a2, one_mul, mul_assoc, I.a2, mul_one]⟩
    refine Explode.hamilton_cycle_of_even a b c ha hb hc hab hac hbc hgen h3 hev
      (fun x hx hxa => hrot ((hK x).2 ⟨hx, hxa⟩)) (by rw [hKe]; exact hodd) ?_
    have h2 := Explode.card_nbrs (D := Subgroup.closure {b, c}) I.a2
    rw [hKe, PathTheorem.card_dihedral I] at h2
    change 42000 ≤ (nbrs a (Subgroup.closure {b, c})).ncard
    have h5 : 21000 * Nat.card K ≤ orderOf (b * c) :=
      (Nat.mul_le_mul_right _ (by omega)).trans (Nat.div_mul_le_self _ _)
    exact Nat.le_of_mul_le_mul_right (c := Nat.card K) (by omega) Nat.card_pos
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨Q, iQ, fQ, π, χq, E⟩ := exists_quo I H xa xb xc hK hrot hodd (by omega)
  have hoq : Odd (orderOf (π c * π b)) := by
    rw [E.ord']
    refine Nat.Odd.of_mul_left (n := Nat.card K) ?_
    rw [Nat.div_mul_cancel]
    · exact hodd'
    · rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hrot
  exact key χ H I xa xb xc Q iQ fQ π χq E hoq (by rw [E.idx]; exact hv)

lemma cube_quo {G Q : Type u} [Group G] [Group Q] {a b c : G} {K : Subgroup G} {χ : G →* ℤˣ}
    {π : G →* Q} {χq : Q →* ℤˣ} {n : ℕ} (E : Quo a b c K χ π χq n) (hcube : (a * c) ^ 3 ∉ K) :
    (π a * π c) ^ 3 ≠ 1 := by
  rw [← map_mul, ← map_pow, Ne, ← MonoidHom.mem_ker, E.kerK]; exact hcube

lemma card_quo {G Q : Type u} [Group G] [Group Q] [Fintype Q] {a b c : G} {K : Subgroup G}
    {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {n : ℕ} (E : Quo a b c K χ π χq n) :
    Nat.card ((Subgroup.closure {b, c}).map π) = 2 * orderOf (π c * π b) := by
  rw [E.pts.D_eq, PathTheorem.card_dihedral E.invs, E.ord, E.ord']

/-- **All closed chains of three hexagons modulo `K` are pure.** A finite group is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`. `K = ⟨b, c⟩ ∩ a⟨b, c⟩a` has odd order and contains only powers of
`bc`, and `(ac)³ ∉ K`. There is a closed chain of at most 3 hexagons modulo `K`, none is mixed, and
`|bc| / |K| ≥ 4292470`. Then the Cayley graph has a Hamilton cycle. `|bc|` may be even or odd. -/
theorem hamilton_cycle_of_pure_mod {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hcube : (a * c) ^ 3 ∉ K) (hC : ¬ NoChainMod 3 a b (Subgroup.closure {b, c}) K)
    (hP : ∀ x : ℕ, 0 < x → x < orderOf (b * c) / Nat.card K → ¬ MixedMod a b c K x)
    (hm : 4292470 ≤ orderOf (b * c) / Nat.card K) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_of_quo ha hb hc hab hac hbc hgen h3 hK hrot hodd (by omega) ?_
  intro χ H I xa xb xc Q _ _ π χq E _ _
  have hN2 := noChain_two (b := π b) E.invs.a2 E.invs.a1 E.triv
  obtain ⟨cq, f, h⟩ := ears_of_pure E.pts E.invs E.sa E.sb E.sc (two_of_noChain E.pts hN2) E.triv
    (card_quo E) hN2 (noChain_quo E hC) (cube_quo E hcube)
    (fun x h1 h2 h4 => hP x h1 (by rwa [E.ord'] at h2) ((mixed_quo E x).1 h4)) (by rwa [E.ord'])
  exact ears_lift E.odd H I xb xc E.surj E.ker E.pts E.invs h

/-- **A mixed closed chain of three hexagons modulo `K` with a small pair value** `x` or `-x`, `x > 0` and
`20000 x + 1100000 ≤ |bc| / |K|`. The group and `K` are as above; nothing is asked of `(ac)³`. Then the
Cayley graph has a Hamilton cycle. `|bc|` may be even or odd. -/
theorem hamilton_cycle_of_mixed_mod {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    {x : ℕ} (hx0 : 0 < x) (hm : 20000 * x + 1100000 ≤ orderOf (b * c) / Nat.card K)
    (hM : MixedMod a b c K x ∨ MixedMod a b c K (-x)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_of_quo ha hb hc hab hac hbc hgen h3 hK hrot hodd (by omega) ?_
  intro χ H I xa xb xc Q _ _ π χq E hoq _
  have hN2 := noChain_two (b := π b) E.invs.a2 E.invs.a1 E.triv
  obtain ⟨cq, f, h⟩ := ears_of_mixed E.pts E.invs E.sa E.sb E.sc (two_of_noChain E.pts hN2) E.triv
    (card_quo E) hoq (by rw [← map_mul, ← map_pow, h3, map_one]) hx0 (by rwa [E.ord'])
    (hM.imp (mixed_quo E _).2 (mixed_quo E _).2)
  exact ears_lift E.odd H I xb xc E.surj E.ker E.pts E.invs h

/-- **A closed chain of four hexagons modulo `K` and none of three**, `|bc| / |K| ≥ 10¹⁸`. -/
theorem hamilton_cycle_of_four_mod {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hN : NoChainMod 3 a b (Subgroup.closure {b, c}) K)
    (hC : ¬ NoChainMod 4 a b (Subgroup.closure {b, c}) K)
    (hm : 10 ^ 18 ≤ orderOf (b * c) / Nat.card K) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_of_quo ha hb hc hab hac hbc hgen h3 hK hrot hodd (by omega) ?_
  intro χ H I xa xb xc Q _ _ π χq E _ hvq
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K := fun x => by rw [← MonoidHom.mem_ker, E.kerK]
  have hN3 : NoChain 3 (π a) (π b) ((Subgroup.closure {b, c}).map π) := by
    intro l l1 l2 l3 l4
    have ex : ∀ x ∈ l, ∃ y ∈ Subgroup.closure {b, c}, π y = x := fun x hx => (l3 x hx).1
    choose! f f1 f2 using ex
    refine hN (l.map f) (by simpa using l1) (by simpa using l2) (fun y hy => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨-, h2, h4⟩ := l3 x hx
      refine ⟨f1 x hx, fun h => h2 (by rw [← f2 x hx]; exact (hK1 _).2 h), fun h => h4 ?_⟩
      have h5 := (hK1 _).2 h
      rw [map_mul, f2 x hx] at h5
      calc x = x * π b * π b := by rw [mul_assoc, E.invs.b2, mul_one]
        _ = _ := by rw [h5, one_mul]
    · rw [← hK1, map_list_prod, List.map_map, List.map_map, ← l4]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      simp only [Function.comp_apply, map_mul, f2 x hx]
  by_cases hJ : Common (π a) ((Subgroup.closure {b, c}).map π) 500000
  · exact col_of_bags E.pts E.invs E.triv (bags_four E.odd H I xa xb xc E.surj E.ker E.pts E.invs
      E.sa E.sb E.sc hvq hN3 (noChain_quo E hC) hJ (by rw [E.ord']; omega))
  · obtain ⟨cq, f, h⟩ := ears_of_many E.pts E.invs E.sa E.sb E.sc (lin_of_noChain E.pts hN3) E.triv
      (card_quo E) (by rw [E.ord']; exact hm) hJ
    exact ears_lift E.odd H I xb xc E.surj E.ker E.pts E.invs h

/-- **What is left for `|bc| / |K| ≥ 10¹⁸`.** `K = ⟨b, c⟩ ∩ a⟨b, c⟩a` has odd order and contains only
powers of `bc`. Then the Cayley graph has a Hamilton cycle, or there are mixed closed chains of three
hexagons modulo `K`, and each of their pair values `x`, in both senses, has
`20000 x + 1100000 > |bc| / |K|`. -/
theorem hamilton_cycle_or_mixed_mod {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hm : 10 ^ 18 ≤ orderOf (b * c) / Nat.card K) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
      (∃ x : ℕ, 0 < x ∧ x < orderOf (b * c) / Nat.card K ∧ MixedMod a b c K x) ∧
      ∀ x : ℕ, 0 < x → MixedMod a b c K x ∨ MixedMod a b c K (-x) →
        orderOf (b * c) / Nat.card K < 20000 * x + 1100000 := by
  by_cases hs : ∃ x : ℕ, 0 < x ∧ 20000 * x + 1100000 ≤ orderOf (b * c) / Nat.card K ∧
      (MixedMod a b c K x ∨ MixedMod a b c K (-x))
  · obtain ⟨x, h1, h2, h4⟩ := hs
    exact Or.inl (hamilton_cycle_of_mixed_mod ha hb hc hab hac hbc hgen h3 hK hrot hodd h1 h2 h4)
  by_cases hP : ∃ x : ℕ, 0 < x ∧ x < orderOf (b * c) / Nat.card K ∧ MixedMod a b c K x
  · refine Or.inr ⟨hP, fun x h1 h2 => ?_⟩
    by_contra h4
    exact hs ⟨x, h1, not_lt.1 h4, h2⟩
  left
  by_cases hcube : (a * c) ^ 3 ∈ K
  · exact hamilton_of_cube_mem a b c ha hb hc hab hac hbc hgen h3 hK hrot hodd hcube
      (le_trans (by norm_num) hm)
  by_cases h4 : NoChainMod 4 a b (Subgroup.closure {b, c}) K
  · exact NoChainLarge.hamilton_cycle_of_noShort_overlap ha hb hc hab hac hbc hgen h3 hK hrot hodd h4
      (le_trans (by norm_num) hm)
  by_cases h5 : NoChainMod 3 a b (Subgroup.closure {b, c}) K
  · exact hamilton_cycle_of_four_mod ha hb hc hab hac hbc hgen h3 hK hrot hodd h5 h4 hm
  · exact hamilton_cycle_of_pure_mod ha hb hc hab hac hbc hgen h3 hK hrot hodd hcube h5
      (fun x h1 h2 h6 => hP ⟨x, h1, h2, h6⟩) (le_trans (by norm_num) hm)

end ChainsMod
