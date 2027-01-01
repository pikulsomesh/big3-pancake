import ReflCellsSmall.Lin
import ReflCells.GInst

/-! The points and hexagons for `|bc| = 3m` and `r = (cb)ⁿ b` with `m ∣ n`: every point is in `m` tetrahedra. -/

namespace ReflCellsSmall

set_option linter.unusedSectionVars false

open ReflCells
open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open ReflMap hiding crs exists_forest
open ReflFine hiding Sy toSy exists_forest crs
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open HardCase.Pts (cr)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open ReflCubic (crs nbs mem_nbs mem_nbs_iff pt pt_add pt_b pt_inj pt_congr pt_zero zp cut_two nb_pt)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G]
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The cut bound for six points.** -/
lemma cut_four (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) {m : ℕ} (hm5 : 4 ≤ m) (h9 : orderOf (c * b) = 3 * m)
    (A : Finset (G ⧸ D)) (h2 : 6 ≤ A.card) (h3 : 6 ≤ Aᶜ.card) :
    18 * m ≤ (crs (trh a b D) A).card + 24 := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 108 * m - 144 ≤ cr a b D A := by
    refine H.cut_general (k := 6) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD, h9]; omega
    · intro B b1 _ b3
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 * (nbs (trh a b D) p ∩ B).card := by
        intro p hp
        have e : ∑ q ∈ nbs (trh a b D) p ∩ B, Pts.cod a b D p q = ∑ q ∈ B.erase p, Pts.cod a b D p q := by
          refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
          · obtain ⟨h5, h6⟩ := mem_inter.1 hq
            exact mem_erase.2 ⟨(mem_nbs.1 h5).1, h6⟩
          · obtain ⟨h5, h6⟩ := mem_erase.1 hq
            by_contra h0
            obtain ⟨x, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
            obtain ⟨h7, h8⟩ : p ∈ tri a b D x ∧ q ∈ tri a b D x := by simpa using hy
            refine hq' (mem_inter.2 ⟨mem_nbs.2 ⟨h5, hx a b x, ?_, ?_⟩, h6⟩) <;> rw [trh_hx H] <;> assumption
        rw [← e, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq => ?_
        have h4 := H.codeg_le p q (mem_nbs.1 (mem_inter.1 hq).1).1.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_sum h4
      rw [← mul_sum] at h5
      have h6 := few_pairs (nbs (trh a b D)) (fun p q h => nbs_symm h) B (com_two H I xa xb xc E hL)
      rw [hD, h9] at h1
      generalize B.card = x at *
      have b4 : x ≤ 10 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

/-- The lines without cuts. -/
theorem toLng0 (hL : ColCommon a D 2) {m : ℕ} (h9 : orderOf (c * b) = 3 * m) (h3 : m ∣ n) : Lng m (trh a b D) := by
  refine ⟨(ReflDense.geoL H xb xc E).card3, fun p => ?_, fun p q t h h1 h2 => ?_, com_two H I xa xb xc E hL,
    fun t p hp => tets H I xa xb xc E ?_ t p hp⟩
  · rw [At, ← h9, ← deg_hx H xb xc p]
  · exact le_antisymm (ReflDense.two_lines H E h)
      (line_two H xb xc E h (nb_of_on H h (mem_trh.1 h1) (mem_trh.1 h2)))
  · rw [h9]; obtain ⟨k, rfl⟩ := h3; exact (Nat.modEq_zero_iff_dvd.2 ⟨k, by ring⟩)

/-- **The cut bound for five points**, two cells at each point. -/
lemma cut_five2 (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 3 * 2) (hn : 2 ∣ n)
    (A : Finset (G ⧸ D)) (h2 : 5 ≤ A.card) (h3 : 5 ≤ Aᶜ.card) : 13 ≤ (crs (trh a b D) A).card := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have L := toLng0 H I xa xb xc E hL h9 hn
  have key : 78 ≤ cr a b D A := by
    refine H.cut_general (k := 5) (by norm_num) ?_ ?_ A h2 (h3.trans (le_of_eq (by congr!)))
    · rw [hD, h9]; norm_num
    · intro B b1 _ b3
      have h1 : 2 * cr a b D B + ∑ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q =
          2 * (B.card * (3 * Nat.card D)) := by convert H.cr_pairs B
      have h4 : ∀ p ∈ B, ∑ q ∈ B.erase p, Pts.cod a b D p q ≤ 12 * (nbs (trh a b D) p ∩ B).card := by
        intro p hp
        have e : ∑ q ∈ nbs (trh a b D) p ∩ B, Pts.cod a b D p q = ∑ q ∈ B.erase p, Pts.cod a b D p q := by
          refine sum_subset (fun q hq => ?_) fun q hq hq' => ?_
          · obtain ⟨h5, h6⟩ := mem_inter.1 hq
            exact mem_erase.2 ⟨(mem_nbs.1 h5).1, h6⟩
          · obtain ⟨h5, h6⟩ := mem_erase.1 hq
            by_contra h0
            obtain ⟨x, hy⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
            obtain ⟨h7, h8⟩ : p ∈ tri a b D x ∧ q ∈ tri a b D x := by simpa using hy
            refine hq' (mem_inter.2 ⟨mem_nbs.2 ⟨h5, hx a b x, ?_, ?_⟩, h6⟩) <;> rw [trh_hx H] <;> assumption
        rw [← e, mul_comm, ← smul_eq_mul]
        refine sum_le_card_nsmul _ _ _ fun q hq => ?_
        have h4 := H.codeg_le p q (mem_nbs.1 (mem_inter.1 hq).1).1.symm
        rw [nbrs_eq H E hD, hD] at h4
        refine Nat.le_of_mul_le_mul_left ?_ hm
        calc _ ≤ 2 * (3 * (2 * orderOf (c * b))) := h4
          _ = _ := by ring
      have h5 := sum_le_sum h4
      rw [← mul_sum] at h5
      have h6 := L.nbs_cut B
      have h7 := L.toTw.cut_small B b1 (by omega)
      rw [hD, h9] at h1
      omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

/-- The lines for `m = 4`. -/
theorem lng4 (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 3 * 4) (h3 : 4 ∣ n) :
    ReflCells.Lng 4 (trh a b D) := by
  have L := toLng0 H I xa xb xc E hL h9 h3
  exact ⟨L.card3, L.deg, L.two, L.com, L.tet, cut_four H I xa xb xc E hL hD le_rfl h9⟩

/-- The lines for `m = 2`. -/
theorem lng2 (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 3 * 2) (h3 : 2 ∣ n) :
    ReflCells.Lng 2 (trh a b D) := by
  have L := toLng0 H I xa xb xc E hL h9 h3
  exact ⟨L.card3, L.deg, L.two, L.com, L.tet, fun A h1 h2 => by
    have := cut_five2 H I xa xb xc E hL hD h9 h3 A (by omega) (by omega); omega⟩

/-- The cells for `m = 2`. -/
theorem tet2 (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 3 * 2) (h3 : 2 ∣ n) :
    Tet (cells (trh a b D)) := by
  have L := lng2 H I xa xb xc E hL hD h9 h3
  refine ⟨(toLng0 H I xa xb xc E hL h9 h3).toTw, fun A h1 h2 => ?_, fun A h1 h2 => ?_⟩
  · have h4 := cut_two H I xa xb xc E hD A h1 h2
    have := L.crs_le A
    omega
  · exact (cut_five2 H I xa xb xc E hL hD h9 h3 A h1 h2).trans (L.crs_le A)

variable (R : Ring a b c D χ g i neg)
include R

/-- **The tree** for `|bc| = 12` and `4 ∣ n`. -/
theorem tree_four (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b))
    (h9 : orderOf (c * b) = 3 * 4) (h3 : 4 ∣ n) (hi : i 0 + 1 = 4) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := lng4 H I xa xb xc E hL hD h9 h3
  have K := ReflCells.toBh H I xa xb xc E R hL hi L
  have T := L.toTg
  have K' : Q.Bh 4 (cells (trh a b D)) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mp a b c D g i neg) :=
    ⟨K.surj, K.C2, K.C4, K.Cb, K.pr, K.le2, K.mt, K.few, K.tr3, K.adj⟩
  obtain ⟨S, hS, hc⟩ := Q.exists_forest_e le_rfl L.card3 (⟨T.c4, T.dg, T.one, T.tri, T.cut6⟩ : Q.Tg 4 (cells (trh a b D)))
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    K' hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

/-- **The tree** for `|bc| = 6` and `2 ∣ n`. -/
theorem tree_two (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b))
    (h9 : orderOf (c * b) = 3 * 2) (h3 : 2 ∣ n) (hi : i 0 + 1 = 2) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := lng2 H I xa xb xc E hL hD h9 h3
  have K := ReflCells.toBh H I xa xb xc E R hL hi L
  have K' : Bg (cells (trh a b D)) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mp a b c D g i neg) :=
    ⟨K.surj, K.C2, K.C4, K.Cb, K.pr, K.le2, K.mt, by have := K.few; omega⟩
  obtain ⟨S, hS, hc⟩ := exists_forest L.card3 (tet2 H I xa xb xc E hL hD h9 h3)
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    K' hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCellsSmall
