import SmallM.Many
import SmallM.Few
import SmallM.Line
import Sparse.Main

/-! **`|bc| ≥ 7` without very short relations, `|bc| = 5` and `6` without short relations** (`SMALL_M.md`, Theorem A, and `SPARSE.md`, Theorem S): a Hamilton cycle,
whatever the order of `ac` and the number of points are. -/

namespace SmallM

open HardCase CoreLoop Finset
open NoChainLarge hiding cs
open PathTheorem hiding pts ev
open OddOrders hiding ev
open Sparse
open Tiling (triM Few Qi)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
  instDecidableEqSum

universe u

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {y g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop} {Z : Type}

/-- **The tree**: a set of free hexagons that joins all bags. -/
theorem Cu.tree [Fintype G] (K : Cu a b c D χ L y g i neg) (hw : Wind a b D y)
    (hmany : ManyM a b c D g i neg (Nm (orderOf (c * b)))) (h7 : 5 ≤ orderOf (c * b)) (h20 : orderOf (c * b) ≤ 20)
    (h5 : orderOf (c * b) ≤ 6 → Five a b c D)
    (hd : orderOf (c * b) ≤ 6 → ∀ A : Finset (G ⧸ D), 4 ≤ A.card → A.card ≤ bn (orderOf (c * b)) →
      ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) ≤ (5 * A.card - 10) / 3)
    {k₀ : ZMod L} (hk₀ : neg k₀) {k₁ : ZMod L} (hk₁ : i k₁ + 3 ≤ orderOf (c * b)) (f : G ⧸ D → Z) [Fintype Z]
    (hZ : Fintype.card Z ≤ 2)
    (hZp : ∀ z, ∃ e, Fr a b c g i neg e ∧ ∃ p ∈ tri a b D e, OnC a b c D g i neg p ∧ f p = z)
    (hodd : Odd (Nat.card (Ver a b c D g i neg Z))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (ver f : G → Ver a b c D g i neg Z) S ∧
      2 * S.card + 1 ≤ Nat.card (Ver a b c D g i neg Z) := by
  have : NeZero L := ⟨K.C.pos.ne'⟩
  have : Fintype (Ver a b c D g i neg Z) := Fintype.ofFinite _
  have : Fintype (HF a b c g i neg) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  obtain ⟨S, hS, hcard⟩ := SysM.exists_forest (toSysM K f hw hZ hk₀ hk₁ hZp hmany h5 hd) h7 h20 hodd
  refine ⟨(S.image rp).image Subtype.val, ?_, K.joins f ?_, ?_⟩
  · intro e he
    obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact t.2
  · have h1 : classes (joinS (th f : HF a b c g i neg → Finset (Ver a b c D g i neg Z)) (S : Set _)) = 1 := by
      rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
    rw [← h1]
    congr 1
    unfold joinS
    congr 1
    ext x x'
    constructor
    · rintro ⟨t, ht, h2, h3⟩
      obtain ⟨t', ht', rfl⟩ := mem_image.1 (mem_coe.1 ht)
      exact ⟨t', mem_coe.2 ht', h2, h3⟩
    · rintro ⟨t, ht, h2, h3⟩
      exact ⟨rp t, mem_coe.2 (mem_image_of_mem _ (mem_coe.1 ht)), h2, h3⟩
  · have := (card_image_le (s := S.image rp) (f := Subtype.val)).trans (card_image_le (s := S))
    omega

/-- The order of `ac` is at least 5. -/
lemma five_le [Finite G] (H : Pts a b c D) (hG : NoShort a b D) (hbc : b ≠ c) (hc : c ≠ 1) : 5 ≤ orderOf (a * c) := by
  by_contra h
  have h0 := orderOf_pos (a * c)
  refine hG (List.replicate (orderOf (a * c)) c) (fun h' => ?_) (by simp; omega) (fun x hx => ?_) ?_
  · have := congrArg List.length h'
    simp at this; exact h0.ne' (by rwa [orderOf_eq_zero_iff])
  · rw [(List.mem_replicate.1 hx).2]; exact ⟨H.c_mem, hc, hbc.symm⟩
  · rw [List.map_replicate, List.prod_replicate, pow_orderOf_eq_one]

end

/-- **Both cases.** A relation that does not hold in the tiling has at least 19 letters `a` for `|bc| = 6` and at least 29 for
`|bc| = 5`. -/
theorem cycle_of_noShort {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hG : NoShort a b (Subgroup.closure {b, c})) (hl : 4 ≤ orderOf (a * c)) (hm5 : 5 ≤ orderOf (b * c))
    (h20 : orderOf (b * c) ≤ 20)
    (hrel : orderOf (b * c) ≤ 6 → ∀ ω : List (Fin 3), ω.count 0 ≤ (if orderOf (b * c) = 5 then 28 else 18) → (ω.map ![a, b, c]).prod = 1 →
      (triM (orderOf (a * c)) (orderOf (b * c)) hl hm5).toCoxeterSystem.wordProd ω = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine cycle_of_colour a b c ha hb hc hab hac hbc hgen h3 hG fun χ D H hG I xa xb xc hDcard hcb hv => ?_
  have hl5 := five_le H hG hbc (fun h => by rw [h, orderOf_one] at hc; omega)
  obtain ⟨L, y, π, hL, geo, hy, hw, hπ, inj, ⟨x, ⟨ω, hω, rfl⟩, hx, hx1⟩⟩ := exists_line H hG xa xb xc hl hm5
    (triM (orderOf (a * c)) (orderOf (b * c)) hl hm5).toCoxeterSystem
  have hL6 : orderOf (b * c) ≤ 6 → (if orderOf (b * c) = 5 then 28 else 18) < L := fun h => by
    by_contra hlt
    exact hx1 (hrel h ω (by omega) (by rw [← Tiling.map_word hπ]; exact hx))
  obtain ⟨y, g, i, neg, hw, geo, C, hg, ⟨k₀, hk₀⟩, k₁, hk₁⟩ :=
    direction_of H xa xb xc hG hL (by omega) geo hy (P := Wind a b D) hw (hw.rev H geo)
  have K : Cu a b c D χ L y g i neg := ⟨H, hG, I, xa, xb, xc, hDcard, by omega, hL, geo, C, hg⟩
  have S : Qi (triM (orderOf (a * c)) (orderOf (b * c)) hl hm5).toCoxeterSystem a b c π (L - 1) :=
    ⟨⟨hπ 0, hπ 1, hπ 2⟩, inj⟩
  have hmany := Cu.manyM K hw S hl5 hcb hm5 h20 (fun h => by have := hL6 h; split_ifs at this <;> omega)
    (fun h => by have := hL6 (by omega); rw [ite_eq_left (by omega)] at this; omega) hl5 rfl
  obtain rfl := H.D_eq
  have h5 : orderOf (c * b) ≤ 6 → Five a b c (Subgroup.closure {b, c}) := fun h =>
    five_of hπ (R := L - 1) (by have := hL6 (by omega); split_ifs at this <;> omega) inj
  have hd : orderOf (c * b) ≤ 6 → ∀ A : Finset (G ⧸ Subgroup.closure {b, c}), 4 ≤ A.card → A.card ≤ bn (orderOf (c * b)) →
      ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) ≤ (5 * A.card - 10) / 3 := fun h A h1 h2 => by
    have := hL6 (by omega)
    have h3 := dens3' S H hG hl5 rfl A (by
      rw [← hcb] at h h2
      unfold bn at h2
      split_ifs at this h2 <;> omega)
    rwa [e3, ite_eq_right (by omega)] at h3
  rw [hcb] at hmany hm5 h20
  exact K.finish_of (fun f _ hZ hZp hodd => Cu.tree K hw hmany hm5 h20 h5 hd hk₀ hk₁ f hZ hZp hodd) ⟨k₀, hk₀⟩ ⟨k₁, hk₁⟩ hv

/-- **Theorem A for `7 ≤ |bc| ≤ 20`, and Theorem S.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`. Let `D = ⟨b, c⟩` and suppose that there is no relation `a x₁ a x₂ ⋯ a x_r = 1` with `1 ≤ r ≤ 4` and all
`xᵢ ∈ D \ {1, b}` (`NoShort`). If `|bc| ≥ 7`, then the Cayley graph for `a, b, c` has a Hamilton cycle. There
is no condition on the order of `ac`, on the number of cosets of `D` or on parities. -/
theorem hamilton_cycle_of_noShort {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hG : NoShort a b (Subgroup.closure {b, c})) (hm : 7 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases h21 : 21 ≤ orderOf (b * c)
  · exact Sparse.hamilton_cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hG h21
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have haD : a ∉ Subgroup.closure {b, c} := fun h => hG [a] (by simp) (by simp)
    (by simpa using ⟨h, fun h' => by rw [h', orderOf_one] at ha; omega, hab⟩) (by simp [I.a2])
  have braid := PathTheorem.braid_of_pow I h3
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have hl5 := five_le H hG hbc (fun h => by rw [h, orderOf_one] at hc; omega)
  exact cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hG (by omega) (by omega) (by omega) fun h => by omega

/-- **Theorem A for `|bc| = 6`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`,
`|bc| = 6` and `|ac| ≥ 5`. If every relation of `a, b, c` with at most 18 letters `a` holds in the group with the relations
`a² = b² = c² = (ab)³ = (bc)⁶ = (ac)ˡ = 1`, `l = |ac|`, then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_six {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : 5 ≤ orderOf (a * c)) (hm : orderOf (b * c) = 6)
    (hrel : ∀ ω : List (Fin 3), ω.count 0 ≤ 18 → (ω.map ![a, b, c]).prod = 1 →
      (triM (orderOf (a * c)) (orderOf (b * c)) (by omega) (by omega)).toCoxeterSystem.wordProd ω = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨π, hπ⟩ := Tiling.exists_map (by omega) (by omega)
    (triM (orderOf (a * c)) (orderOf (b * c)) (by omega) (by omega)).toCoxeterSystem I.a2 I.b2 I.c2 h3
    (pow_orderOf_eq_one (b * c)) (pow_orderOf_eq_one (a * c))
  have hG : NoShort a b (Subgroup.closure {b, c}) := noShort_of hπ hl (R := 18) (by omega) (by
    rintro _ ⟨ω, h1, rfl⟩ h2
    exact hrel ω h1 (by rw [← Tiling.map_word hπ]; exact h2))
  exact cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hG (by omega) (by omega) (by omega) fun _ => by
    simpa only [hm, show ¬ (6 : ℕ) = 5 by norm_num, ite_false] using hrel

/-- **Theorem A for `|bc| = 5`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`,
`|bc| = 5` and `|ac| ≥ 5`. If every relation of `a, b, c` with at most 28 letters `a` holds in the group with the relations
`a² = b² = c² = (ab)³ = (bc)⁵ = (ac)ˡ = 1`, `l = |ac|`, then the Cayley graph for `a, b, c` has a Hamilton cycle. -/
theorem hamilton_cycle_of_five {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hl : 5 ≤ orderOf (a * c)) (hm : orderOf (b * c) = 5)
    (hrel : ∀ ω : List (Fin 3), ω.count 0 ≤ 28 → (ω.map ![a, b, c]).prod = 1 →
      (triM (orderOf (a * c)) (orderOf (b * c)) (by omega) (by omega)).toCoxeterSystem.wordProd ω = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨π, hπ⟩ := Tiling.exists_map (by omega) (by omega)
    (triM (orderOf (a * c)) (orderOf (b * c)) (by omega) (by omega)).toCoxeterSystem I.a2 I.b2 I.c2 h3
    (pow_orderOf_eq_one (b * c)) (pow_orderOf_eq_one (a * c))
  have hG : NoShort a b (Subgroup.closure {b, c}) := noShort_of hπ hl (R := 28) (by omega) (by
    rintro _ ⟨ω, h1, rfl⟩ h2
    exact hrel ω h1 (by rw [← Tiling.map_word hπ]; exact h2))
  exact cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hG (by omega) (by omega) (by omega) fun _ => by
    simpa only [hm, ite_true] using hrel

#print axioms hamilton_cycle_of_noShort
#print axioms hamilton_cycle_of_six
#print axioms hamilton_cycle_of_five

end SmallM
