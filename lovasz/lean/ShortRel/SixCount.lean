import ShortRel.SixEight

/-! The forest for the six points by one short count, for every number `d ≥ 9` of neighbours, and for
`d = 8` if there are at most five units of blocked triples (`lovasz/SIX_POINTS.md`, section 4). -/

namespace ShortRel

open Finset HardCase
open HardCase.Pts (cod)
open Face (nZ FF zz n1)
open FaceSmall (inc nZ_eq inc_sum zz_inc split3 cross zeta n1_all zz_all rest rest_Z meet_le FF_le_meet
  meet Sys toSys no_normal_of blocked lemmaC)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section Abstract
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {M d w p : ℕ} {Z : Finset V} {s : V}

/-- Each point of `Z` is on `M` triples: incidences of the other points, and pairs in `Z`. -/
lemma total_pairs (h3 : ∀ t, (τ t).card = 3) (hdeg : ∀ x, (univ.filter fun t => x ∈ τ t).card = M) :
    n1 τ Z Zᶜ + 2 * zz τ Z Zᶜ + ∑ t, nZ τ Z t * (nZ τ Z t - 1) = 2 * (Z.card * M) := by
  have hB : ∀ z ∈ Z, z ∉ Zᶜ := fun z hz h => (mem_compl.1 h) hz
  have h1 : ∑ t, nZ τ Z t = Z.card * M := by
    rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun z _ => hdeg z]
    simp only [nZ_eq, inc_sum, card_filter]
    exact sum_comm
  rw [zz_inc h3 _ hB, n1, ← h1, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have h := split3 h3 _ hB t
  have h2 : ((τ t).filter fun x => x ∉ Zᶜ ∧ x ∉ Z).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => h.1 (mem_compl.2 h.2))
  change (if nZ τ Z t = 1 then inc τ Zᶜ t else 0) + _ + _ = _
  rw [h2, add_zero] at h
  generalize inc τ Zᶜ t = i at *
  generalize nZ τ Z t = k at *
  have : k ≤ 3 := by omega
  interval_cases k <;> simp <;> omega

/-- **The count.** There are no sets of the two kinds. -/
theorem no_bad_six (H : Sys τ s M d w 6 Z) (hp : zz τ Z Zᶜ ≤ p * w)
    (hpd : p ≤ 6 ∧ 9 ≤ d ∨ p ≤ 5 ∧ 8 ≤ d) (hpairs : 16 * w ≤ ∑ t, nZ τ Z t * (nZ τ Z t - 1))
    (conn : ∀ A B : Finset V, Disjoint A B → (∀ z ∈ Z, z ∉ A) → (∀ z ∈ Z, z ∉ B) →
      ∀ k, k ≤ A.card → k ≤ B.card →
        k + 6 + (univ.filter fun x => x ∉ Z ∧ x ∉ A ∧ x ∉ B).card ≤ d → k * w ≤ meet τ A B)
    {ι : Type*} (I₀ I₁ : Finset ι) (A : ι → Finset V) (hI : Disjoint I₀ I₁)
    (hA : ∀ i ∈ I₀ ∪ I₁, ∀ z ∈ Z, z ∉ A i)
    (hdis : ∀ i ∈ I₀ ∪ I₁, ∀ j ∈ I₀ ∪ I₁, i ≠ j → Disjoint (A i) (A j))
    (h0 : ∀ i ∈ I₀, 3 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < M)
    (h1 : ∀ i ∈ I₁, 4 ≤ (A i).card ∧ FF τ Z (A i) + zz τ Z (A i) < 2 * w)
    (hs : 2 * M + (∑ i ∈ I₀, (FF τ Z (A i) + zz τ Z (A i)) +
        ∑ i ∈ I₁, (FF τ Z (A i) + zz τ Z (A i))) ≤
      zz τ Z Zᶜ + I₀.card * M + I₁.card * (2 * w)) : False := by
  rw [← sum_union hI] at hs
  have hw := H.wpos
  have hM := H.hM
  set R := rest (I₀ ∪ I₁) A Z with hR
  have hRZ : ∀ z ∈ Z, z ∉ R := rest_Z _ A
  have hz := zz_all (τ := τ) _ A hA hdis H.card3
  have hn := n1_all (τ := τ) _ A hA hdis
  have ht := total_pairs (Z := Z) H.card3 H.deg
  rw [H.cardZ] at ht
  rw [← hR] at hz hn
  rw [sum_add_distrib] at hs
  have hc : (I₀ ∪ I₁).card = I₀.card + I₁.card := card_union_of_disjoint hI
  have h3 : ∀ i ∈ I₀ ∪ I₁, 3 ≤ (A i).card := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact (h0 i h).1
    · have := (h1 i h).1; omega
  have hdw : 8 * w ≤ d * w := Nat.mul_le_mul_right w (by omega)
  have hp6 : p * w ≤ 6 * w := Nat.mul_le_mul_right w (by omega)
  rcases (by omega : I₀.card = 0 ∧ I₁.card = 0 ∨ I₀.card = 0 ∧ I₁.card = 1 ∨
    I₀.card = 1 ∧ I₁.card = 0 ∨ 2 ≤ I₀.card + I₁.card) with
    ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | h2
  · rw [e0, e1] at hs; omega
  · -- one set of the second kind
    rw [e0, e1] at hs
    rcases hpd with ⟨-, hd⟩ | ⟨hp5, -⟩
    · have := Nat.mul_le_mul_right w hd; omega
    · have := Nat.mul_le_mul_right w hp5; omega
  · -- one set of the first kind
    obtain ⟨i, hi⟩ := card_eq_one.1 (show (I₀ ∪ I₁).card = 1 by omega)
    have him : i ∈ I₀ ∪ I₁ := by rw [hi]; exact mem_singleton_self i
    rw [e0, e1, hi, sum_singleton, sum_singleton] at hs
    rw [hi, sum_singleton] at hz
    have hcov : ∀ x, x ∉ Z → x ∈ A i ∨ x ∈ R := fun x hx => by
      simp only [hR, rest, hi, mem_filter, mem_univ, true_and, mem_singleton, forall_eq]; tauto
    have hRA : Disjoint (A i) R := disjoint_right.2 fun x hx => (mem_filter.1 hx).2.2 i him
    have hze := zeta H.card3 H.cod H.cardZ R hRZ
    have hR2 : 2 ≤ R.card := by
      by_contra h
      have : R.card * 6 * w ≤ 1 * 6 * w := Nat.mul_le_mul_right w (Nat.mul_le_mul_right 6 (by omega))
      omega
    have h4 := conn (A i) R hRA (hA i him) hRZ 2 (by have := h3 i him; omega) hR2 (by
      rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => ?_)]
      · omega
      · exact (hcov x h.1).elim h.2.1 h.2.2)
    have h5 := meet_le H.card3 (A i) R (hA i him) hRZ hRA
    rcases hpd with ⟨-, hd⟩ | ⟨hp5, -⟩
    · have := Nat.mul_le_mul_right w hd; omega
    · have := Nat.mul_le_mul_right w hp5; omega
  · -- at least two sets
    have hcut : ∀ i ∈ I₀ ∪ I₁, 6 * M ≤ 2 * FF τ Z (A i) + 2 * zz τ Z (A i) + n1 τ Z (A i) + 6 * w := by
      intro i hi
      have := H.cut3 (A i) (hA i hi) (h3 i hi)
      have h6 := cross H.card3 (A i) (hA i hi)
      unfold Face.cr at h6
      omega
    have h4 := card_nsmul_le_sum _ _ _ hcut
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, smul_eq_mul, hc,
      sum_const, smul_eq_mul, hc] at h4
    have h5 : 4 * w ≤ M := by omega
    generalize ∑ i ∈ I₀ ∪ I₁, FF τ Z (A i) = f at *
    generalize ∑ i ∈ I₀ ∪ I₁, zz τ Z (A i) = z at *
    generalize ∑ i ∈ I₀ ∪ I₁, n1 τ Z (A i) = n at *
    generalize I₀.card = x at *
    generalize I₁.card = y at *
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    have e : (x + y) * (6 * M) + 4 * M + 16 * w ≤ 12 * M + 2 * (x * M) + 4 * (y * w) + (x + y) * (6 * w) := by
      have : y * (2 * w) = 2 * (y * w) := by ring
      omega
    have e2 : y * w * 4 ≤ y * M := by rw [mul_assoc, mul_comm w 4]; exact Nat.mul_le_mul_left _ h5
    have e3 : (x + y) * w * 4 ≤ (x + y) * M := by
      rw [mul_assoc, mul_comm w 4]; exact Nat.mul_le_mul_left _ h5
    have e4 : 2 * M ≤ (x + y) * M := Nat.mul_le_mul_right _ h2
    have e5 : (x + y) * (6 * M) = 6 * ((x + y) * M) := by ring
    have e6 : (x + y) * (6 * w) = 6 * ((x + y) * w) := by ring
    have e7 : (x + y) * M = x * M + y * M := add_mul _ _ _
    have e8 : 2 * w ≤ (x + y) * w := Nat.mul_le_mul_right _ h2
    nlinarith

end Abstract

section Group
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {χ : G →* ℤˣ}

/-- The steps between neighbours on the walk: `k` and `k + 1`, `0` and `2`, `3` and `5`. -/
def near : Finset (ℕ × ℕ) :=
  {(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 2), (3, 5),
    (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (0, 5), (2, 0), (5, 3)}

lemma near_card : near.card = 16 := by decide

lemma near_lt : ∀ kl ∈ near, kl.1 < 6 ∧ kl.2 < 6 ∧ kl.1 ≠ kl.2 := by decide

/-- Eight pairs of points of the walk are neighbours. -/
lemma pairs_ge (P : Par a b c χ) (R : Rel a b c) (haD : a ∉ Subgroup.closure {b, c})
    (X : SixPts a b c) {Z : Finset (G ⧸ Subgroup.closure {b, c})}
    (hZ : ∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G)) :
    16 * FaceSmall.unit a (Subgroup.closure {b, c}) ≤
      ∑ g, nZ (tri a b (Subgroup.closure {b, c})) Z g * (nZ (tri a b (Subgroup.closure {b, c})) Z g - 1) := by
  have H := pts_of P haD
  obtain ⟨U, hU⟩ : ∃ U, U = FaceSmall.unit a (Subgroup.closure {b, c}) := ⟨_, rfl⟩
  let pt : ℕ → G ⧸ Subgroup.closure {b, c} := fun k => (start a (six b c) k : G)
  have inj : ∀ k < 6, ∀ l < 6, pt k = pt l → k = l := fun k hk l hl h =>
    X.dist k hk l hl (QuotientGroup.eq.1 h)
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have step : ∀ k < 6, cod a b (Subgroup.closure {b, c}) (pt k) (pt (k + 1)) = U := by
    intro k hk
    have h := FaceSmall.cod_eq H (start a (six b c) k * six b c k)
    rw [QuotientGroup.mk_mul_of_mem _ (show six b c k ∈ Subgroup.closure {b, c} by
      unfold six; split_ifs <;> assumption)] at h
    exact h.trans hU.symm
  have skip : ∀ k, k = 0 ∨ k = 3 → cod a b (Subgroup.closure {b, c}) (pt k) (pt (k + 2)) = U := by
    intro k hk
    have h := FaceSmall.cod_eq H (start a (six b c) k * c * b)
    rw [QuotientGroup.mk_mul_of_mem _ hbD, QuotientGroup.mk_mul_of_mem _ hcD] at h
    have e : ((start a (six b c) k * c * b * a : G) : G ⧸ Subgroup.closure {b, c}) = pt (k + 2) := by
      have s0 : six b c k = c := by rcases hk with rfl | rfl <;> simp [six]
      have s1 : six b c (k + 1) = b := by rcases hk with rfl | rfl <;> simp [six]
      have e2 : start a (six b c) (k + 2) = start a (six b c) k * c * b * a * b := by
        rw [show k + 2 = k + 1 + 1 from rfl, start, s1, start, s0]
        simp only [mul_assoc]
        rw [show a * (b * a) = b * (a * b) by simpa only [mul_assoc] using R.braid]
      change _ = ((start a (six b c) (k + 2) : G) : G ⧸ Subgroup.closure {b, c})
      rw [e2, QuotientGroup.mk_mul_of_mem _ hbD]
    rw [e] at h
    exact h.trans hU.symm
  have cod_comm : ∀ x y, cod a b (Subgroup.closure {b, c}) x y =
      cod a b (Subgroup.closure {b, c}) y x := fun x y => by
    unfold cod; congr 1; ext g; simp only [mem_filter]; tauto
  have last : cod a b (Subgroup.closure {b, c}) (pt 5) (pt 0) = U := by
    have := step 5 (by omega)
    have e : pt (5 + 1) = pt 0 := by
      change ((start a (six b c) 6 : G) : G ⧸ Subgroup.closure {b, c}) = _
      rw [start_six R]; rfl
    rwa [e] at this
  have hE : ∀ kl ∈ near, cod a b (Subgroup.closure {b, c}) (pt kl.1) (pt kl.2) = U := by
    intro kl h
    simp only [near, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · exact step 0 (by omega)
    · exact step 1 (by omega)
    · exact step 2 (by omega)
    · exact step 3 (by omega)
    · exact step 4 (by omega)
    · exact last
    · exact skip 0 (Or.inl rfl)
    · exact skip 3 (Or.inr rfl)
    · exact (cod_comm _ _).trans (step 0 (by omega))
    · exact (cod_comm _ _).trans (step 1 (by omega))
    · exact (cod_comm _ _).trans (step 2 (by omega))
    · exact (cod_comm _ _).trans (step 3 (by omega))
    · exact (cod_comm _ _).trans (step 4 (by omega))
    · exact (cod_comm _ _).trans last
    · exact (cod_comm _ _).trans (skip 0 (Or.inl rfl))
    · exact (cod_comm _ _).trans (skip 3 (Or.inr rfl))
  have h1 : ∑ g, nZ (tri a b (Subgroup.closure {b, c})) Z g *
      (nZ (tri a b (Subgroup.closure {b, c})) Z g - 1) =
      ∑ pq ∈ Z.offDiag, cod a b (Subgroup.closure {b, c}) pq.1 pq.2 := by
    rw [← blocked_inside H Z]
    simp only [FaceSmall.blocked, inside, card_filter _ (univ : Finset G)]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    have h : nZ (tri a b (Subgroup.closure {b, c})) Z g ≤ 3 := by
      rw [← H.tri_card g]; exact card_filter_le _ _
    change _ = 2 * (if nZ (tri a b (Subgroup.closure {b, c})) Z g = 2 then 1 else 0) +
      6 * (if nZ (tri a b (Subgroup.closure {b, c})) Z g = 3 then 1 else 0)
    generalize nZ (tri a b (Subgroup.closure {b, c})) Z g = k at h
    interval_cases k <;> simp
  have hsub : (near.image fun kl => (pt kl.1, pt kl.2)) ⊆ Z.offDiag := by
    intro pq h
    obtain ⟨kl, hkl, rfl⟩ := mem_image.1 h
    have a1 := (near_lt kl hkl).1
    have a2 := (near_lt kl hkl).2.1
    have a3 := (near_lt kl hkl).2.2
    rw [mem_offDiag]
    exact ⟨(hZ (pt kl.1)).2 ⟨kl.1, a1, rfl⟩, (hZ (pt kl.2)).2 ⟨kl.2, a2, rfl⟩,
      fun h' => a3 (inj kl.1 a1 kl.2 a2 h')⟩
  have h2 := sum_le_sum_of_subset (f := fun pq : (G ⧸ Subgroup.closure {b, c}) ×
    (G ⧸ Subgroup.closure {b, c}) => cod a b (Subgroup.closure {b, c}) pq.1 pq.2) hsub
  rw [h1, ← hU]
  refine le_trans (le_of_eq ?_) h2
  calc 16 * U = ∑ kl ∈ near, cod a b (Subgroup.closure {b, c}) (pt kl.1) (pt kl.2) := by
        rw [sum_congr rfl hE, sum_const, smul_eq_mul, near_card]
    _ = ∑ pq ∈ near.image (fun kl => (pt kl.1, pt kl.2)),
        cod a b (Subgroup.closure {b, c}) pq.1 pq.2 := by
      rw [sum_image]
      intro kl h kl' h' e
      obtain ⟨a1, a2, -⟩ := near_lt _ h
      obtain ⟨b1, b2, -⟩ := near_lt _ h'
      exact Prod.ext (inj _ a1 _ b1 (Prod.ext_iff.1 e).1) (inj _ a2 _ b2 (Prod.ext_iff.1 e).2)

/-- **The forest.** At least nine neighbours, or eight and few blocked triples. -/
theorem six_forest (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 9 ≤ (nbrs a (Subgroup.closure {b, c})).ncard ∨ 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard ∧
      ∀ Z : Finset (G ⧸ Subgroup.closure {b, c}),
        (∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G)) →
        blocked a b (Subgroup.closure {b, c}) Z ≤ 5 * FaceSmall.unit a (Subgroup.closure {b, c})) :
    HasForest a b c := by
  have X := six_pts P R haD (by omega)
  have H := pts_of P haD
  have hn := ncard_six X
  let Z := (Set.toFinite (sixPoints a b c (Subgroup.closure {b, c}))).toFinset
  have hZ : (Z : Set _) = sixPoints a b c (Subgroup.closure {b, c}) := by
    simp only [Z, Set.Finite.coe_toFinset]
  have hZm : ∀ x, x ∈ Z ↔ ∃ k < 6, x = (start a (six b c) k : G) := fun x => by
    rw [← Finset.mem_coe, hZ]; rfl
  have hZc : Z.card = 6 := by rw [← hn, ← Set.ncard_coe_finset, hZ]
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  have main : ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ Subgroup.closure {b, c})) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ Subgroup.closure {b, c}) := by
    rcases Order4.forest_or_part H hv (by rw [hZc]; decide) hs with h | ⟨N, hN⟩
    · exact h
    exfalso
    have hS := toSys H hs (by omega) (by omega)
    have hb : zz (tri a b (Subgroup.closure {b, c})) Z Zᶜ ≤ blocked a b (Subgroup.closure {b, c}) Z := by
      refine card_le_card fun g hg => ?_
      obtain ⟨-, h1, x, hx, hxZ⟩ := mem_filter.1 hg
      refine mem_filter.2 ⟨mem_univ _, le_antisymm ?_ h1⟩
      have h2 : (tri a b (Subgroup.closure {b, c}) g).filter (fun p => p ∈ Z) ⊂
          tri a b (Subgroup.closure {b, c}) g := filter_ssubset.2 ⟨x, hx, mem_compl.1 hxZ⟩
      have := card_lt_card h2
      rw [H.tri_card] at this
      omega
    have hpairs := pairs_ge P R haD X hZm
    rw [hZc] at hS
    obtain ⟨p, hp, hpd⟩ : ∃ p, zz (tri a b (Subgroup.closure {b, c})) Z Zᶜ ≤
        p * FaceSmall.unit a (Subgroup.closure {b, c}) ∧
        (p ≤ 6 ∧ 9 ≤ (nbrs a (Subgroup.closure {b, c})).ncard ∨
          p ≤ 5 ∧ 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) := by
      rcases hd with hd | ⟨hd, h5⟩
      · exact ⟨6, hb.trans (blocked_six P R haD X hZm), Or.inl ⟨le_rfl, hd⟩⟩
      · exact ⟨5, hb.trans (h5 Z hZm), Or.inr ⟨le_rfl, hd⟩⟩
    have conn : ∀ A B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint A B → (∀ z ∈ Z, z ∉ A) →
        (∀ z ∈ Z, z ∉ B) → ∀ k, k ≤ A.card → k ≤ B.card →
        k + 6 + (univ.filter fun x => x ∉ Z ∧ x ∉ A ∧ x ∉ B).card ≤
          (nbrs a (Subgroup.closure {b, c})).ncard →
        k * FaceSmall.unit a (Subgroup.closure {b, c}) ≤ meet (tri a b (Subgroup.closure {b, c})) A B :=
      fun A B hAB _ hB k hk hk' h => lemmaC H A B hAB hB k hk hk' (by rw [hZc]; exact h)
    refine no_normal_of hS N hN (fun I₀ I₁ A h1 h2 h3 h4 h5 h6 =>
      no_bad_six hS hp hpd hpairs conn I₀ I₁ A h1
        (fun i hi => h2 i ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hi))
        (fun i hi j hj => h3 i ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hi) j
          ((@mem_union _ (fun _ _ => propDecidable _) _ _ _).1 hj)) h4 h5 h6) ?_
    have e : ∀ n, 2 * n + 6 = 2 * n + Z.card := fun n => by rw [hZc]
    rw [e]
    have := N.count
    convert this
  obtain ⟨S, hS, hSc⟩ := main
  exact ⟨S, hZ ▸ hS, by rw [← hSc, hZc]⟩

/-- **The forest from eight neighbours on.** -/
theorem forest_eight (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 8 ≤ (nbrs a (Subgroup.closure {b, c})).ncard) : HasForest a b c := by
  rcases hd.lt_or_eq with h | h
  · exact six_forest P R haD hv (Or.inl h)
  · refine forest_of_quot P R haD hv h.symm (by omega) fun H _ _ a b c χ P R haD hv hn h8 => ?_
    exact six_forest P R haD hv (Or.inr ⟨by omega, fun Z hZ =>
      blocked_eight P R haD (six_pts P R haD (by omega)) (by omega) h8 hZ⟩)

end Group
end ShortRel
