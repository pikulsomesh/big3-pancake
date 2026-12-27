import FaceCycles.Two
import FaceSmall.Main

/-! The system `M₂` for the points of a group (`lovasz/FACE_CYCLES.md`, Theorem A for `g = 2`). -/

namespace FaceCycles

universe u

open Finset HardCase FaceAny
open Face (nZ)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ} {Z : Finset V}

/-- a point of `Z` has at most as much weight of blocked triples as neighbours in `Z` -/
lemma bl_le_nbrs (H : Sys τ s w n Z) (z : V) :
    bl τ w Z z ≤ (Z.filter fun y => y ≠ z ∧ ∃ t, z ∈ τ t ∧ y ∈ τ t).card := by
  set S := Z.filter fun y => y ≠ z ∧ ∃ t, z ∈ τ t ∧ y ∈ τ t with hS
  have h1 : bl τ w Z z ≤ ∑ y ∈ S, μ w fun t => if z ∈ τ t ∧ y ∈ τ t then 1 else 0 := by
    rw [bl, ← μ_sum]
    refine μ_le H.wpos fun t => ?_
    split_ifs with h
    swap
    · exact Nat.zero_le _
    obtain ⟨y, hy, hyz⟩ := exists_mem_ne (show 1 < ((τ t).filter fun x => x ∈ Z).card from h.1) z
    obtain ⟨h2, h3⟩ := mem_filter.1 hy
    refine le_trans ?_ (single_le_sum (f := fun y => if z ∈ τ t ∧ y ∈ τ t then 1 else 0) (fun _ _ => Nat.zero_le _)
      (mem_filter.2 ⟨h3, hyz, t, h.2, h2⟩ : y ∈ S))
    simp [h.2, h2]
  refine h1.trans ?_
  rw [← nsmul_one S.card, ← sum_const]
  refine sum_le_sum fun y hy => ?_
  rw [μ_card]
  exact H.cod z y (mem_filter.1 hy).2.1.symm

/-- the weight of the triples at a point of `Z` with no other point in `Z` -/
lemma free_pt (H : Sys τ s w n Z) {z : V} (hz : z ∈ Z) :
    μ w (fun t => if nZ τ Z t = 1 ∧ z ∈ τ t then 1 else 0) = n - bl τ w Z z := by
  rw [bl, eq_sub_iff_add_eq, ← μ_add, ← H.deg z, ← μ_card]
  refine μ_congr fun t => ?_
  by_cases h : z ∈ τ t
  · have : 0 < nZ τ Z t := np_pos.2 ⟨z, h, hz⟩
    simp only [h, and_true]
    split_ifs <;> omega
  · simp [h]

/-- **Theorem A for two cycles, the forest.** `4 ≤ |Z| ≤ d/2`, `d ≥ 18`, and a point of `Z` has at most `J` units of
blocked triples, `J < 8(n - 1)/15`. If `Z` is replaced by two points and `|V| + |Z|` is odd, unblocked triples that
form a forest join all points. -/
theorem forest_two_of_blocked (H : Sys τ s w n Z) (hn : 9 ≤ n) (h4 : 4 ≤ Z.card) {J : ℚ}
    (hJ : 15 * J < 8 * (n - 1)) (hb : ∀ z ∈ Z, bl τ w Z z ≤ J) (hv : Odd (Fintype.card V + Z.card)) :
    ∃ S : Finset ({t // nZ τ Z t ≤ 1} × Bool), (∀ x y, joinS (tr2 τ Z) (S : Set _) x y) ∧
      2 * S.card + Z.card = Fintype.card V + 1 := by
  have hJ0 : 0 ≤ J := (bl_nonneg H s).trans (hb s H.mem)
  have h4' : (4 : ℚ) ≤ Z.card := by exact_mod_cast h4
  refine forest_two H hn hJ ?_ ?_ ?_ hv
  · have h1 : 2 * pp τ w Z ≤ ∑ z ∈ Z, bl τ w Z z := by
      rw [pp, sum_bl H, sum_bl H, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
      refine μ_le H.wpos fun t => ?_
      have := Zc H t
      have := np_Z (τ := τ) (Z := Z) t
      split_ifs <;> omega
    have h2 := sum_le_card_nsmul Z _ _ hb
    rw [nsmul_eq_mul] at h2
    nlinarith [H.hl]
  · have h1 : μ w (fun t => 2 * if nZ τ Z t = 1 ∧ s ∈ τ t then 1 else 0) ≤
        ∑ x ∈ good τ Z, μ w fun t => if s ∈ τ t ∧ x ∈ τ t then 1 else 0 := by
      rw [← μ_sum]
      refine μ_le H.wpos fun t => ?_
      split_ifs with h
      swap
      · simp
      have h2 := Zc H t
      have h3 : np τ Zᶜ t ≤ np τ (good τ Z) t := card_le_card fun x hx => by
        obtain ⟨hx, hxZ⟩ := mem_filter.1 hx
        exact mem_filter.2 ⟨hx, mem_filter.2 ⟨mem_univ _, mem_compl.1 hxZ, t, h.1, hx⟩⟩
      simp only [h.2, true_and, ← np_sum]
      omega
    rw [μ_mul, free_pt H H.mem] at h1
    have h2 := sum_le_card_nsmul (good τ Z) (fun x => μ w fun t => if s ∈ τ t ∧ x ∈ τ t then 1 else 0) 1 fun x hx => by
      rw [μ_card]
      exact H.cod s x fun h => (mem_filter.1 hx).2.1 (h ▸ H.mem)
    rw [nsmul_one] at h2
    have := hb s H.mem
    push_cast at h1
    linarith
  · have h1 : ∑ z ∈ Z, μ w (fun t => if nZ τ Z t = 1 ∧ z ∈ τ t then 1 else 0) ≤
        w * (univ.filter fun t => nZ τ Z t = 1).card := by
      rw [← inc, ← μ_card]
      refine μ_le H.wpos fun t => ?_
      have := np_Z (τ := τ) (Z := Z) t
      split_ifs <;> omega
    have h2 := card_nsmul_le_sum Z (fun z => μ w fun t => if nZ τ Z t = 1 ∧ z ∈ τ t then 1 else 0) (n - J) fun z hz => by
      rw [free_pt H hz]; linarith [hb z hz]
    rw [nsmul_eq_mul] at h2
    nlinarith

end

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- **Theorem A for two cycles, the forest in a group.** `Z` is the set of points of the face `⟨a, c⟩`,
`4 ≤ |Z| ≤ d/2`, `d ≥ 18`, and `J` is the number of neighbours of the point `D` on the face, `15J < 4(d - 2)`. -/
theorem face_forest_two (H : Pts a b c D) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p)
    (hv : Odd (Nat.card (G ⧸ D) + Z.card)) (h4 : 4 ≤ Z.card) (hZd : 2 * Z.card ≤ (nbrs a D).ncard)
    (hd : 18 ≤ (nbrs a D).ncard) (hJ : 15 * (FaceSmall.faceNbrs a c D).ncard + 8 < 4 * (nbrs a D).ncard) :
    ∃ S : Finset ({g // nZ (tri a b D) Z g ≤ 1} × Bool), (∀ x y, joinS (tr2 (tri a b D) Z) (S : Set _) x y) ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) + 1 := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  have hdq : (18 : ℚ) ≤ (nbrs a D).ncard := by exact_mod_cast hd
  have hJq : (15 : ℚ) * (FaceSmall.faceNbrs a c D).ncard + 8 < 4 * (nbrs a D).ncard := by exact_mod_cast hJ
  have HS := toSys H hs (by omega) (by omega) (Or.inl h4) hZd
  rw [Nat.card_eq_fintype_card] at hv ⊢
  refine forest_two_of_blocked HS (by linarith) h4 (J := (FaceSmall.faceNbrs a c D).ncard) (by linarith)
    (fun z hz => (bl_le_nbrs HS z).trans ?_) hv
  rw [← FaceSmall.card_face_nbrs hZ hz]
  exact_mod_cast card_le_card fun y hy => by
    obtain ⟨h1, h2, g, h3, h5⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨h1, FaceSmall.arc_of_tri H h3 h5 (Ne.symm h2)⟩

end FaceCycles
