import Reflection.Chain3
import Reflection.FourBags
import OddOverlap.Main

/-! Theorem B of `ODD_OVERLAP.md`: `K = D ∩ aDa` has odd order and contains only powers of `bc`, and
`G/K` has a closed chain of 3 or 4 hexagons. -/

namespace OddShort

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker NoShortMod)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G Q : Type u} [Group G] [Group Q] [Fintype G] [Fintype Q] {a b c : G} {D : Subgroup G}
  {n : ℕ} {π : G →* Q} {χ : G →* ℤˣ} {χq : Q →* ℤˣ}
  (O : OddNormal a b c n) (H : Pts a b c D) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π)
  (hker : π.ker = Ker b c n)
  (Hq : Pts (π a) (π b) (π c) (D.map π)) (Iq : Invs (π a) (π b) (π c))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
include O H I xa xb xc hπ hker Hq Iq ya yb yc

open Four in
/-- From a curve of the quotient with hexagons for the special vertices to a tree on bags. -/
theorem bags_of_chx {g : ZMod 4 → Q} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop} {l₀ : ZMod 4} {σ : Prop}
    (T : Lin (On (π a) (π b) (D.map π))) (Bq : Bas (π a) (π b) (π c) (D.map π) χq 4 g i neg)
    {e : Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ → Q}
    (K : Four.Chx (π a) (π b) (π c) (D.map π) g i neg l₀ σ e) (hn : σ → neg l₀)
    {J : ℕ} (hJ : Common (π a) (D.map π) J) (hm : 500000 * J ≤ orderOf (π c * π b))
    (cS : Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ) ≤ 80 * J + 41)
    (hodd : Odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ))) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_common Hq hJ
  obtain ⟨x, hx⟩ : ∃ x : Q, Four.Dirty (π a) (π b) (π c) (D.map π) g i neg
      (rep (π a) (π b) (π c) (D.map π) g i x) := by
    refine ⟨g 0, ?_⟩
    rw [Four.rep_not]
    · exact Four.dirtyP Hq yb yc T Bq 0
    · rintro ⟨k', j, h0, hj, h2⟩
      have h3 : hx (π a) (π b) (g 0) = hx (π a) (π b) (g k' * (π c * π b) ^ j) := by
        rcases h2 with h2 | h2 <;> rw [h2]
        rw [hx_b Hq]
      have h4 := on_self Hq (g 0)
      have t := Bq.turn k'
      rw [h3] at h4
      obtain rfl := Four.exP Hq yb yc T Bq h0 (by omega) (by omega) h4
      have := hx_num0 Hq yb yc (by omega) h3.symm
      omega
  let z₀ : Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ := ⟨_, x, hx, rfl⟩
  refine ⟨Four.Wt (π a) (π b) (π c) (D.map π) g i neg l₀ σ e, inferInstance, _, Four.bag3 K Hq z₀,
    Four.bags3 Hq Iq ya yb yc T Bq K hJ hm z₀ cS, ?_, by omega, fun S h1 h2 h3 => ?_⟩
  · have h1 := Four.card_bags3 K Hq
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg l₀ σ), by omega⟩
  · exact Four.lift4 O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K hn z₀
      (fun s hs p hp h => h1 s hs p hp ((Set.Finite.mem_toFinset _).2 h)) h2 h3

/-- The bags for a 4-chain of the quotient. -/
theorem bags_four (hv : Even (Nat.card (Q ⧸ D.map π)))
    (hN : NoChain 3 (π a) (π b) (D.map π)) (hC : ¬ NoChain 4 (π a) (π b) (D.map π))
    {J : ℕ} (hJ : Common (π a) (D.map π) J) (hm : 500000 * J ≤ orderOf (π c * π b)) :
    ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
      Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
      30000 ≤ orderOf (π c * π b) ∧
      ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
        JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
        ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have J1 := one_le_common Hq hJ
  have T := lin_of_noChain Hq hN
  -- the relation
  obtain ⟨x₁, x₂, x₃, x₄, h1, h2, h3, h4, h⟩ : ∃ x₁ x₂ x₃ x₄ : Q,
      (x₁ ∈ D.map π ∧ x₁ ≠ 1 ∧ x₁ ≠ π b) ∧ (x₂ ∈ D.map π ∧ x₂ ≠ 1 ∧ x₂ ≠ π b) ∧
      (x₃ ∈ D.map π ∧ x₃ ≠ 1 ∧ x₃ ≠ π b) ∧ (x₄ ∈ D.map π ∧ x₄ ≠ 1 ∧ x₄ ≠ π b) ∧
      π a * x₁ * (π a * x₂) * (π a * x₃) * (π a * x₄) = 1 := by
    unfold NoChain at hC
    push Not at hC
    obtain ⟨l, l1, l2, l3, l4⟩ := hC
    have l5 : l.length = 4 := by
      by_contra h
      exact hN l l1 (by omega) l3 l4
    match l, l5 with
    | [x₁, x₂, x₃, x₄], _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l3
      exact ⟨x₁, x₂, x₃, x₄, l3.1, l3.2.1, l3.2.2.1, l3.2.2.2, by simpa [mul_assoc] using l4⟩
  obtain ⟨y, adj, hne⟩ := exists_steps Hq h1 h2 h3 h4 h
  obtain ⟨g, i, neg, Bq, hs⟩ := exists_sense Hq ya yb yc T adj hne (by omega)
  rcases hs with ⟨⟨l₀, hl⟩, k, hk⟩ | ⟨p1, p2⟩
  · have main : ∀ σ : Prop, Odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ σ)) →
        ∃ (W : Type u) (_ : Finite W) (X₀ : Finset (Q ⧸ D.map π)) (bag : Q ⧸ D.map π → W),
          Bags (π a) (D.map π) X₀ bag (orderOf (π c * π b)) ∧ Odd (Nat.card W) ∧
          30000 ≤ orderOf (π c * π b) ∧
          ∀ S : Finset Q, (∀ e ∈ S, ∀ p ∈ tri (π a) (π b) (D.map π) e, p ∉ X₀) →
            JoinsV (π a) (π b) (fun x : Q => bag (x : Q ⧸ D.map π)) S → 2 * S.card + 1 ≤ Nat.card W →
            ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x :=
      fun σ hodd => by
        have cS := (Four.card_sp (l₀ := l₀) (σ := σ) Hq Iq ya yb yc T Bq ⟨l₀, hl⟩).trans
          (Nat.succ_le_succ (Four.card_dirty Hq yb yc T Bq hJ))
        obtain ⟨e, K⟩ := Four.exists_chx (l₀ := l₀) (σ := σ) Hq Iq ya yb yc T Bq hJ hl hk (by omega)
        exact bags_of_chx O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K (fun _ => hl) hJ hm cS hodd
    have h1 := Four.card_split Hq Iq ya yb yc T Bq hl
    rcases Nat.even_or_odd (Nat.card (Four.Vt (π a) (π b) (π c) (D.map π) g i neg l₀ False)) with
      h | h
    · exact main True (by rw [h1]; exact h.add_one)
    · exact main False h
  · -- nothing is exploded and all steps are positive: the number of cycles is `v - 3`
    obtain ⟨e, K⟩ := Four.exists_chx_pos (l₀ := 0) (σ := False) Hq Iq ya yb yc T Bq id p1 p2
      (by omega)
    have nb0 : ∀ p q, ¬ Four.Bd (π a) (π b) (π c) (D.map π) g i p q := by
      rintro p q ⟨k, j, s, h0, hj, -⟩; rw [p2] at hj; omega
    have hdi : ∀ p, Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p ↔ ∃ k, p = (g k : Q ⧸ D.map π) := by
      intro p
      constructor
      · rintro ((h | ⟨k, h, -⟩) | ⟨q, h, -⟩)
        exacts [h, absurd h (p1 k), absurd h (nb0 _ _)]
      · exact fun h => Or.inl (Or.inl h)
    have hcl : ∀ p : Q ⧸ D.map π, Four.cl (π a) (π b) (π c) (D.map π) g i p = {p} := by
      intro p; ext q
      exact ⟨fun h => h.resolve_right (nb0 _ _), Or.inl⟩
    -- one special vertex
    have cS : Nat.card (Four.Sp (π a) (π b) (π c) (D.map π) g i neg 0 False) = 1 := by
      obtain ⟨z, hz⟩ : ∃ z, ∀ z' : Four.Sp (π a) (π b) (π c) (D.map π) g i neg 0 False, z' = z :=
        Four.sp_pos Hq Iq ya yb yc T Bq id p1 p2
      exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => (hz x).trans (hz y).symm⟩, ⟨z⟩⟩
    have cC : Nat.card (Four.Cl (π a) (π b) (π c) (D.map π) g i neg) + 4 =
        Nat.card (Q ⧸ D.map π) := by
      have e2 : {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p} =
          Set.range fun k => (g k : Q ⧸ D.map π) := by
        ext p; rw [Set.mem_setOf_eq, hdi]; exact exists_congr fun k => eq_comm
      have e3 : {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}.ncard = 4 := by
        rw [e2, ← Set.image_univ, Set.ncard_image_of_injective _ fun k l h => Bq.inj k l h,
          Set.ncard_univ, Nat.card_zmod]
      have e4 := Set.ncard_add_ncard_compl {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}
      have e5 : Nat.card (Four.Cl (π a) (π b) (π c) (D.map π) g i neg) =
          {p | Four.Dirty (π a) (π b) (π c) (D.map π) g i neg p}ᶜ.ncard := by
        rw [← Nat.card_coe_set_eq]
        symm
        refine Nat.card_congr (Equiv.ofBijective (fun p => ⟨{p.1}, p.1, p.2, (hcl _).symm⟩) ⟨?_, ?_⟩)
        · intro p q h
          exact Subtype.ext (Set.singleton_injective (Subtype.ext_iff.1 h))
        · rintro ⟨_, p, hp, rfl⟩
          exact ⟨⟨p, hp⟩, Subtype.ext (hcl p).symm⟩
      omega
    refine bags_of_chx O H I xa xb xc hπ hker Hq Iq ya yb yc T Bq K (fun h => h.elim) hJ hm
      (by omega) ?_
    rw [Nat.card_sum, cS]
    obtain ⟨t, ht⟩ := hv
    exact ⟨t - 2, by omega⟩

end

/-- **Theorem B of `ODD_OVERLAP.md`.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`; `D = ⟨b, c⟩`. The group `K = D ∩ aDa` has odd order and contains only powers of
`bc`. There is a relation `a x₁ ⋯ a x_s ∈ K` with `1 ≤ s ≤ 4` and all `xᵢ ∈ D \ (K ∪ Kb)`
(`¬ NoShortMod`), that is, a closed chain of 3 or 4 hexagons in `G/K`. If `(ac)³ ∈ K`, then
`(ac)³ = 1`. Two different points have at most `J` common neighbours (`Common`). If
`500000 J ≤ |bc| / |K|`, then the Cayley graph has a Hamilton cycle. -/
theorem theoremB {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hC : ¬ NoShortMod a b (Subgroup.closure {b, c}) K)
    (h3' : (a * c) ^ 3 ∈ K → (a * c) ^ 3 = 1)
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J)
    (hm : 500000 * J ≤ orderOf (b * c) / Nat.card K) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  by_cases h4 : (a * c) ^ 3 = 1
  · have h3' : (b * a) ^ 3 = 1 := by
      have h5 : (a * b)⁻¹ = b * a := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
      rw [← h5, inv_pow, h3, inv_one]
    have key := Order3.hamilton_cycle_of_two_order3 b a c hb ha hc hab.symm hbc hac
      (by rw [Set.insert_comm]; exact hgen) h3' h4
    rwa [Set.insert_comm] at key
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
  have J1 := one_le_common H hJ
  obtain ⟨Q, _, _, π, χq, E⟩ := exists_quo I H xa xb xc hK hrot hodd (by omega)
  have hKD : π.ker ≤ Subgroup.closure {b, c} := by
    rw [E.kerK]; exact fun x hx => ((hK x).1 hx).1
  have hJq := Reflection.common_quot E.surj hKD hJ
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K := fun x => by rw [← MonoidHom.mem_ker, E.kerK]
  have hm' : 500000 * J ≤ orderOf (π c * π b) := by rw [E.ord']; exact hm
  refine col_of_bags E.pts E.invs E.triv ?_
  by_cases hN : NoChain 3 (π a) (π b) ((Subgroup.closure {b, c}).map π)
  · refine bags_four E.odd H I xa xb xc E.surj E.ker E.pts E.invs E.sa E.sb E.sc
      (by rw [E.idx]; exact hv) hN (fun hN4 => hC ?_) hJq hm'
    intro l l1 l2 l3 l4
    refine hN4 (l.map π) (by simpa using l1) (by simpa using l2) (fun x hx => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k1, k2, k3⟩ := l3 y hy
      refine ⟨Subgroup.mem_map_of_mem π k1, fun h => k2 ((hK1 y).1 h), fun h => k3 ((hK1 _).1 ?_)⟩
      rw [map_mul, h, E.invs.b2]
    · rw [← hK1, map_list_prod] at l4
      rw [← l4]
      simp [List.map_map, Function.comp_def]
  · exact bags_three E.odd H I xa xb xc E.surj E.ker E.pts E.invs E.sa E.sb E.sc E.triv hN
      (fun h => h4 (h3' ((hK1 _).1 (by rw [map_pow, map_mul]; exact h)))) hJq (by omega)

/-- **Corollary: no condition on relations.** Theorem B together with Theorem A
(`OddOverlap.theoremA`), where `m' = |bc| / |K|` also has to be large compared with
`log v / log m'`. -/
theorem hamilton_cycle_of_odd_overlap {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrot : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (h3' : (a * c) ^ 3 ∈ K → (a * c) ^ 3 = 1)
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J)
    (hm : 500000 * J ≤ orderOf (b * c) / Nat.card K)
    (hl : 20000 * (Real.log (Nat.card (G ⧸ Subgroup.closure {b, c})) /
      Real.log (orderOf (b * c) / Nat.card K : ℕ) + 1) ≤ (orderOf (b * c) / Nat.card K : ℕ)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hC : NoShortMod a b (Subgroup.closure {b, c}) K
  · exact OddOverlap.theoremA ha hb hc hab hac hbc hgen h3 hK hrot hodd hC hl
  · exact theoremB ha hb hc hab hac hbc hgen h3 hK hrot hodd hC h3' hJ hm

end OddShort
