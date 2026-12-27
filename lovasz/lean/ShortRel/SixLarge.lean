import ShortRel.Six
import ShortRel.Few

/-! The forest for the six points of the quotient, if a point has at least 14 neighbours
(`lovasz/SIX_POINTS.md`, section 4). The two inner triples save three pairs of points. -/

namespace ShortRel

open Finset HardCase
open HardCase.Pts (cod cod_smul)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section Count
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- The flags whose triple lies in `Z`. -/
noncomputable def inside (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => ((tri a b D g).filter fun p => p ∈ Z).card = 3).card

/-- Flags in `Z` counted by pairs of points. -/
lemma blocked_inside (H : Pts a b c D) (Z : Finset (G ⧸ D)) :
    2 * FaceSmall.blocked a b D Z + 6 * inside a b D Z =
      ∑ pq ∈ Z.offDiag, cod a b D pq.1 pq.2 := by
  simp only [FaceSmall.blocked, inside, cod, card_filter _ (univ : Finset G)]
  rw [sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  trans (Z.offDiag.filter fun pq => pq.1 ∈ tri a b D g ∧ pq.2 ∈ tri a b D g).card
  swap
  · rw [card_filter]; exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  have e : (Z.offDiag.filter fun pq => pq.1 ∈ tri a b D g ∧ pq.2 ∈ tri a b D g) =
      ((tri a b D g).filter fun p => p ∈ Z).offDiag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag]; tauto
  rw [e, offDiag_card]
  have h : ((tri a b D g).filter fun p => p ∈ Z).card ≤ 3 := by
    rw [← H.tri_card g]; exact card_filter_le _ _
  generalize ((tri a b D g).filter fun p => p ∈ Z).card = k at h
  interval_cases k <;> simp

/-- The rotations that fix the points `D` and `aD`. They fix `baD` too. -/
noncomputable def fixers (a b c : G) (χ : G →* ℤˣ) : Finset G :=
  univ.filter fun x => x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c} ∧ χ x = 1

/-- Half of the flags at a pair of neighbours. -/
lemma unit_le {χ : G →* ℤˣ} (P : Par a b c χ) (H : Pts a b c (Subgroup.closure {b, c})) :
    FaceSmall.unit a (Subgroup.closure {b, c}) ≤ 12 * (fixers a b c χ).card := by
  set D := Subgroup.closure {b, c} with hD
  have h1 := FaceSmall.unit_mul (a := a) (D := D)
  have hpos := FaceSmall.pos_nbrs (a := a) (D := D)
  -- the elements of `D` that fix `aD`
  let O := univ.filter fun x : G => x ∈ D ∧ a * x * a ∈ D
  have h2 : Nat.card D ≤ (nbrs a D).ncard * O.card := by
    have hc : Nat.card D = (univ.filter fun x : G => x ∈ D).card := by
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _
    rw [hc, Set.ncard_eq_toFinset_card', mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := fun x : G => ((x * a : G) : G ⧸ D)) ?_ _ ?_
    · intro x hx
      have hx' : x ∈ D := by simpa using hx
      rw [Set.mem_toFinset]
      exact ⟨x, hx', rfl⟩
    · intro p hp
      rw [Set.mem_toFinset] at hp
      obtain ⟨y, hy, rfl⟩ := hp
      refine card_le_card_of_injOn (fun x => y⁻¹ * x) ?_ (fun _ _ _ _ h => mul_left_cancel h)
      intro x hx
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simp only [O, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      refine ⟨D.mul_mem (D.inv_mem hy) hx.1, ?_⟩
      have := QuotientGroup.eq.1 hx.2.symm
      rwa [mul_inv_rev, P.ia, show a * y⁻¹ * (x * a) = a * (y⁻¹ * x) * a by group] at this
  have h3 : O.card ≤ 2 * (fixers a b c χ).card := by
    by_cases hr : ∃ r ∈ O, χ r = -1
    · obtain ⟨r, hr, hχ⟩ := hr
      have hr' := (mem_filter.1 hr).2
      have hsub : O ⊆ fixers a b c χ ∪ (fixers a b c χ).image fun x => r * x := by
        intro x hx
        have hx' := (mem_filter.1 hx).2
        rcases Int.units_eq_one_or (χ x) with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hx'.1, hx'.2, h⟩)
        · refine mem_union_right _ (mem_image.2 ⟨r⁻¹ * x, mem_filter.2 ⟨mem_univ _,
            D.mul_mem (D.inv_mem hr'.1) hx'.1, ?_, by rw [map_mul, map_inv, hχ, h]; decide⟩,
            mul_inv_cancel_left _ _⟩)
          have := D.mul_mem (D.inv_mem hr'.2) hx'.2
          simpa only [mul_inv_rev, P.ia, mul_assoc, P.aa] using this
      have := card_le_card hsub
      have h5 := card_union_le (fixers a b c χ) ((fixers a b c χ).image fun x => r * x)
      have h6 := card_image_le (s := fixers a b c χ) (f := fun x => r * x)
      omega
    · have hsub : O ⊆ fixers a b c χ := by
        intro x hx
        have hx' := (mem_filter.1 hx).2
        exact mem_filter.2 ⟨mem_univ _, hx'.1, hx'.2,
          (Int.units_eq_one_or (χ x)).resolve_right fun h => hr ⟨x, hx, h⟩⟩
      have := card_le_card hsub
      omega
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [← h1]
  have := Nat.mul_le_mul_left (nbrs a D).ncard h3
  calc 2 * (3 * Nat.card D) = 6 * Nat.card D := by ring
    _ ≤ 6 * ((nbrs a D).ncard * (2 * (fixers a b c χ).card)) :=
        Nat.mul_le_mul_left _ (h2.trans this)
    _ = _ := by ring

/-- The flags of the triple `{D, aD, baD}`. -/
lemma flags_ge {χ : G →* ℤˣ} (P : Par a b c χ) (H : Pts a b c (Subgroup.closure {b, c})) (g : G) :
    6 * (fixers a b c χ).card ≤
      (univ.filter fun h => tri a b (Subgroup.closure {b, c}) h =
        tri a b (Subgroup.closure {b, c}) g).card := by
  set D := Subgroup.closure {b, c} with hD
  have haD := H.a_notMem
  have hbD := H.b_mem
  have hcD := H.c_mem
  set V := Subgroup.closure {a, b} with hV
  have aV : a ∈ V := Subgroup.subset_closure (by simp)
  have bV : b ∈ V := Subgroup.subset_closure (by simp)
  have u3 : (a * b) ^ 3 = 1 := by
    calc (a * b) ^ 3 = a * b * a * (b * a * b) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := by rw [← P.braid]; simp only [mul_assoc, P.aa, P.bb, P.I.a2]
  have u1 : a * b ≠ 1 := fun h => P.I.ab (by rw [← P.ib]; exact eq_inv_of_mul_eq_one_left h)
  -- the group `⟨a, b⟩` has at least six elements
  have hVc : 6 ≤ Nat.card V := by
    have o3 : orderOf (⟨a * b, V.mul_mem aV bV⟩ : V) = 3 := by
      rw [Subgroup.orderOf_mk]; exact orderOf_eq_prime u3 u1
    have o2 : orderOf (⟨a, aV⟩ : V) = 2 := by
      rw [Subgroup.orderOf_mk]
      exact orderOf_eq_prime (by rw [pow_two, P.I.a2]) P.I.a1
    have h3 := orderOf_dvd_natCard (⟨a * b, V.mul_mem aV bV⟩ : V)
    have h2 := orderOf_dvd_natCard (⟨a, aV⟩ : V)
    rw [o3] at h3
    rw [o2] at h2
    have := Nat.card_pos (α := V)
    omega
  have hW : ∀ w ∈ V, w ∈ D → χ w = 1 → w = 1 := by
    intro w hw hD' hχ
    have h1 : w ∈ Subgroup.zpowers (a * b) := by
      rw [← even_dihedral P.I.a2 P.I.b2 P.xa P.xb]; exact ⟨hw, hχ⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h1
    have h2 : (a * b) ^ n = (a * b) ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul]
      rw [show (a * b) ^ (3 : ℤ) = 1 by exact_mod_cast u3, one_zpow, mul_one]
    rw [h2] at hD' ⊢
    have := Int.emod_nonneg n (show (3 : ℤ) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos n (show (0 : ℤ) < 3 by norm_num)
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h <;> rw [h] at hD' ⊢
    · simp
    · rw [zpow_one] at hD'
      exact absurd ((D.mul_mem_cancel_right hbD).1 hD') haD
    · exfalso
      have e : (a * b) ^ (2 : ℤ) = b * a := by
        rw [zpow_ofNat, pow_two, ← mul_assoc, P.braid]; simp only [mul_assoc, P.I.b2, mul_one]
      rw [e] at hD'
      exact haD ((D.mul_mem_cancel_left hbD).1 hD')
  have htW : ∀ w ∈ V, ∀ h : G, tri a b D (h * w) = tri a b D h := by
    intro w hw
    have hs : ∀ y ∈ ({a, b} : Set G), y⁻¹ = y ∧ ∀ h : G, tri a b D (h * y) = tri a b D h := by
      rintro y (rfl | rfl)
      exacts [⟨P.ia, H.tri_a⟩, ⟨P.ib, H.tri_b⟩]
    induction hw using Subgroup.closure_induction_right with
    | one => intro h; rw [mul_one]
    | mul_right x _ y hy ih => intro h; rw [← mul_assoc, (hs y hy).2, ih]
    | mul_inv_cancel x _ y hy ih => intro h; rw [(hs y hy).1, ← mul_assoc, (hs y hy).2, ih]
  have htE : ∀ x ∈ fixers a b c χ, tri a b D (g * x) = tri a b D g := by
    intro x hx
    obtain ⟨-, x1, x2, x3⟩ := mem_filter.1 hx
    have x4 : b * x * b = x⁻¹ := by
      have : x ∈ Subgroup.zpowers (b * c) := by
        rw [← even_dihedral P.I.b2 P.I.c2 P.xb P.xc]; exact ⟨x1, x3⟩
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 this
      have e : b * (b * c) ^ n * b⁻¹ = (b * (b * c) * b⁻¹) ^ n := (conj_zpow).symm
      rw [P.ib] at e
      rw [e, ← inv_zpow, mul_inv_rev, P.ib, P.ic, P.bb]
    simp only [tri]
    congr 1
    · exact QuotientGroup.mk_mul_of_mem _ x1
    have e1 : ((g * x * a : G) : G ⧸ D) = (g * a : G) := by
      rw [eq_comm, QuotientGroup.eq]
      convert x2 using 1
      rw [mul_inv_rev, P.ia]; group
    have e2 : ((g * x * b * a : G) : G ⧸ D) = (g * b * a : G) := by
      rw [eq_comm, QuotientGroup.eq]
      convert D.inv_mem x2 using 1
      rw [mul_inv_rev, mul_inv_rev, P.ia, P.ib, mul_inv_rev, mul_inv_rev, P.ia, ← x4]; group
    rw [e1, e2]
  let W : Finset G := univ.filter fun w => w ∈ V
  have hWc : W.card = Nat.card V := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_subtype _).symm
  calc 6 * (fixers a b c χ).card ≤ (W ×ˢ fixers a b c χ).card := by
        rw [card_product, hWc]; exact Nat.mul_le_mul_right _ hVc
    _ ≤ _ := by
      refine card_le_card_of_injOn (fun q => g * q.2 * q.1) ?_ ?_
      · rintro ⟨w, x⟩ hq
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [htW w (mem_filter.1 h1).2, htE x h2]
      · rintro ⟨w, x⟩ hq ⟨w', x'⟩ hq' h
        obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
        obtain ⟨h1', h2'⟩ := mem_product.1 (mem_coe.1 hq')
        have w1 := (mem_filter.1 h1).2
        have w2 := (mem_filter.1 h1').2
        obtain ⟨-, x1, -, x3⟩ := mem_filter.1 h2
        obtain ⟨-, y1, -, y3⟩ := mem_filter.1 h2'
        have e : x * w = x' * w' := by
          have h : g * x * w = g * x' * w' := h
          rwa [mul_assoc, mul_assoc, mul_right_inj] at h
        have e1 : w' * w⁻¹ = x'⁻¹ * x := by
          rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e, mul_inv_cancel_right]
        have e2 := hW (w' * w⁻¹) (V.mul_mem w2 (V.inv_mem w1))
          (by rw [e1]; exact D.mul_mem (D.inv_mem y1) x1)
          (by rw [e1, map_mul, map_inv, x3, y3]; simp)
        have e3 : w' = w := by rwa [mul_inv_eq_one] at e2
        subst e3
        exact Prod.ext rfl (mul_right_cancel e)

/-- Two different triples in `Z` save one unit. -/
lemma inside_ge {χ : G →* ℤˣ} (P : Par a b c χ) (H : Pts a b c (Subgroup.closure {b, c}))
    {Z : Finset (G ⧸ Subgroup.closure {b, c})} {g g' : G}
    (h : tri a b (Subgroup.closure {b, c}) g ⊆ Z) (h' : tri a b (Subgroup.closure {b, c}) g' ⊆ Z)
    (hne : tri a b (Subgroup.closure {b, c}) g ≠ tri a b (Subgroup.closure {b, c}) g') :
    FaceSmall.unit a (Subgroup.closure {b, c}) ≤ inside a b (Subgroup.closure {b, c}) Z := by
  have h1 := unit_le P H
  have h2 := flags_ge P H g
  have h3 := flags_ge P H g'
  have hdis : Disjoint (univ.filter fun h => tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g)
      (univ.filter fun h => tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g') := by
    rw [disjoint_left]
    intro x hx hx'
    exact hne ((mem_filter.1 hx).2.symm.trans (mem_filter.1 hx').2)
  have h4 : (univ.filter fun h => tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g) ∪
      (univ.filter fun h => tri a b (Subgroup.closure {b, c}) h = tri a b (Subgroup.closure {b, c}) g') ⊆
      univ.filter fun h => ((tri a b (Subgroup.closure {b, c}) h).filter fun p => p ∈ Z).card = 3 := by
    intro x hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have : tri a b (Subgroup.closure {b, c}) x ⊆ Z := by
      rcases mem_union.1 hx with hx | hx <;> rw [(mem_filter.1 hx).2] <;> assumption
    rw [filter_eq_self.2 fun p hp => this hp, H.tri_card]
  have h5 := card_le_card h4
  rw [card_union_of_disjoint hdis] at h5
  unfold inside
  omega

/-- **A forest for six points** with two inner triples, if a point has at least 14 neighbours. -/
theorem forest_six {χ : G →* ℤˣ} (P : Par a b c χ) (H : Pts a b c (Subgroup.closure {b, c}))
    {Z : Finset (G ⧸ Subgroup.closure {b, c})} {g g' : G} (hZ : Z.card = 6)
    (h : tri a b (Subgroup.closure {b, c}) g ⊆ Z) (h' : tri a b (Subgroup.closure {b, c}) g' ⊆ Z)
    (hne : tri a b (Subgroup.closure {b, c}) g ≠ tri a b (Subgroup.closure {b, c}) g')
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 14 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
  refine FaceSmall.forest H (by omega) hv (by rw [hZ]; decide) (by omega) (by omega) ?_
  have h1 := inside_ge P H h h' hne
  have h2 := blocked_inside H Z
  have h3 : ∑ pq ∈ Z.offDiag, cod a b (Subgroup.closure {b, c}) pq.1 pq.2 ≤ Z.offDiag.card • FaceSmall.unit a (Subgroup.closure {b, c}) := by
    refine sum_le_card_nsmul _ _ _ fun pq hpq => ?_
    have h := H.codeg_le pq.1 pq.2 (mem_offDiag.1 hpq).2.2
    have h3 := FaceSmall.unit_mul (a := a) (D := Subgroup.closure {b, c})
    exact Nat.le_of_mul_le_mul_left (by rw [← h3]; exact h) (by omega)
  rw [offDiag_card, smul_eq_mul, hZ] at h3
  have hu : 0 < FaceSmall.unit a (Subgroup.closure {b, c}) := by
    have := FaceSmall.unit_mul (a := a) (D := Subgroup.closure {b, c})
    have h1 : 0 < Nat.card (Subgroup.closure {b, c}) := Nat.card_pos
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at this; omega
  have h4 := Nat.mul_le_mul_right (FaceSmall.unit a (Subgroup.closure {b, c})) hd
  omega

end Count
end ShortRel
