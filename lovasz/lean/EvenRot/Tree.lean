import EvenRot.Count
import FewOuter.Main

/-! The tree of hexagons away from the exploded point when there are two cycles over each pair of
neighbours: `D ∩ aDa` is a group of rotations of even order, or contains a central reflection. -/

namespace EvenRot

universe u

open Finset HardCase TheoremD Explode
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

omit hK in
include hd in
/-- The cut bound. -/
lemma cr_ninth (hn : 22 ≤ n) (B : Finset (G ⧸ D)) (h1 : 2 * n ≤ 3 * B.card)
    (h2 : 2 * n ≤ 3 * Bᶜ.card) : 4 * (n * (n * un)) ≤ 9 * cr a b D B := by
  have h5 := H.cut_ninth (by omega) B (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  rw [hd, deg_un H hd] at h5
  have h6 : 2 * (2 * n) * (n * un) = 4 * (n * (n * un)) := by ring
  omega

include hd in
/-- The conditions of the abstract theorem. -/
lemma toSysB (hn : 22 ≤ n) (hv : 2 * n + 4 ≤ Nat.card (G ⧸ D)) : SysB (tv (a := a) (b := b) (D := D)) ww n un := by
  have hu : 0 < un := by
    have h1 := deg_un H hd
    have : 0 < Nat.card D := Nat.card_pos
    exact Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  refine ⟨tv_card H hK, hu, by omega, fun A => (V_cases H hK A).imp (·.1) (·.1), ?_, ?_, ?_, ?_, ?_⟩
  · -- degrees
    intro A
    simp only [hmem]
    rw [cardT (P := fun g => ∃ p ∈ tri a b D g, p ∈ A.1) _ inferInstance]
    have h1 : (univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
        ∃ p ∈ tri a b D g, p ∈ A.1).card = ∑ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card := by
      rw [← card_biUnion]
      · congr 1; ext g
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h2, h, h1⟩, fun ⟨p, h2, h, h1⟩ => ⟨h, p, h1, h2⟩⟩
      · intro p hp q hq hpq
        refine disjoint_left.2 fun g h1 h2 => hpq ?_
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        exact V_inj H hK h3 h4 (mem_filter.1 h2).2.2 hp hq
    rw [h1]
    rcases V_cases H hK A with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card = n * un := fun q hq => by
        have := deg_out H hK hd (mem_V H hK hq).1
        rwa [ite_eq_right (h3 q hq), add_zero] at this
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; ring
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : G =>
          ((1 : G) : G ⧸ D) ∉ tri a b D g ∧ q ∈ tri a b D g).card = n * un - un := fun q hq => by
        have := deg_out H hK hd (mem_V H hK hq).1
        rw [ite_eq_left (h3 q hq)] at this
        omega
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]
      have : 1 * un ≤ n * un := Nat.mul_le_mul_right _ (by omega)
      have h5 : un * (n * 2) = 2 * (n * un) := by ring
      rw [h5]; omega
  · -- two vertices
    intro A B hAB
    simp only [hmem]
    rw [cardT (P := fun g => (∃ p ∈ tri a b D g, p ∈ A.1) ∧ ∃ p ∈ tri a b D g, p ∈ B.1) _ inferInstance]
    calc _ ≤ ∑ p ∈ A.1, ∑ q ∈ B.1, cod a b D p q := by
          simp only [cod_def]
          refine le_trans (card_le_card (t := A.1.biUnion fun p => B.1.biUnion fun q =>
            univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g) fun g hg => ?_)
            (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
          obtain ⟨-, -, ⟨p, hp, hpA⟩, q, hq, hqB⟩ := mem_filter.1 hg
          exact mem_biUnion.2 ⟨p, hpA, mem_biUnion.2 ⟨q, hqB, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩⟩
      _ ≤ A.1.card * (B.1.card * un) := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun p hp => ?_
          rw [← smul_eq_mul (B.1.card)]
          refine sum_le_card_nsmul _ _ _ fun q hq => ?_
          rw [cod_def]
          exact FaceSmall.cod_le H p q fun h => hAB (V_eq H hK hp (h ▸ hq))
      _ = _ := by unfold ww; ring
  · have := sum_two H hK hd; omega
  · -- the points with one vertex
    have h4 := card_V H hK hd
    have h5 := sum_two H hK hd
    have h6 := card_filter_add_card_filter_not (s := (univ : Finset (VV a b D))) (fun A => ww A = 1)
    have h7 : (univ.filter fun A : VV a b D => ¬ ww A = 1) =
        univ.filter fun A : VV a b D => ww A = 2 := by
      ext A; simp only [mem_filter, mem_univ, true_and]
      rcases V_cases H hK A with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    rw [h7, card_univ] at h6
    omega
  · -- cuts
    intro A h1 h2
    rw [← card_union_V H hK] at h1 h2
    have h3 := cr_ninth H hd hn _ h1 (h2.trans (Nat.mul_le_mul_left _ (card_le_card fun p hp => by
      obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
      rw [mem_compl, mem_biUnion]
      rintro ⟨y, hy, hpy⟩
      exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy))))
    simp only [hmem]
    rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
      ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
    set F := univ.filter fun g : G => ((1 : G) : G ⧸ D) ∉ tri a b D g ∧
      ((∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
      ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A)
    have h4 : cr a b D (A.biUnion VV.pts) ≤
        (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card + F.card := by
      rw [cr_def]
      refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
      obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hg
      by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
        have hq1 : q ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hq)
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
          vt hq1, ⟨q, hq, mem_vt _⟩, fun h' => hqA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)
    have h5 : (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
      rw [← deg_un H hd, ← H.deg_eq ((1 : G) : G ⧸ D)]; congr!
    rw [h5] at h4
    have h6 : un * (4 * n * n) = 4 * (n * (n * un)) := by ring
    have h7 : un * n = n * un := by ring
    rw [h6, h7]
    change _ ≤ 9 * F.card + _
    omega

include hd in
/-- The tree on a double cover of the vertices. -/
theorem exists_tree_dbl {π : Cy a b c D → VV a b D} {κ : Cy a b c D → Cy a b c D}
    {kT : TT a b D → TT a b D}
    (E : Dbl (tv (a := a) (b := b) (D := D)) ww (tcy (c := c)) π κ kT) (hn : 22 ≤ n)
    (hv : Even (Nat.card (G ⧸ D))) (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have S := toSysB H hK hd hn hv'
  refine exists_forest E S ?_
  have h1 := sum_ww H hK
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
include H I xb xc

/-- **The tree**, for `D ∩ aDa` a group of rotations of even order. -/
theorem exists_tree_rot {k : ℕ} (R : Rots a b c D k) (he : Even (orderOf ((c * b) ^ k))) {n : ℕ}
    (hd : (nbrs a D).ncard = 2 * n) (hn : 22 ≤ n) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (bnorm H R) hd (Explode.dbl H I xb xc R he) hn hv hv'

/-- **The tree**, for a central reflection in `D ∩ aDa`. -/
theorem exists_tree_ref {k : ℤ} (R : EvenOverlap.Ref a b c D k) {n : ℕ}
    (hd : (nbrs a D).ncard = 2 * n) (hn : 22 ≤ n) (hv : Even (Nat.card (G ⧸ D)))
    (hv' : 2 * n + 4 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) :=
  exists_tree_dbl H (R.bnorm H) hd (EvenOverlap.dbl H I R xb xc) hn hv hv'

end

end EvenRot
