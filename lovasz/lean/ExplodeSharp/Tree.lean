import ExplodeSharp.Eight
import Explode.Tree

/-! The tree of hexagons away from the exploded point, for degree `2n ≥ 12`
(`EXPLODE_SHARP.md`). -/

namespace ExplodeSharp

universe u

open Finset HardCase Explode
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (hK : BNorm a b D) {n : ℕ} (hd : (nbrs a D).ncard = 2 * n)
include H hK

local notation "un" => FaceSmall.unit a D

include hd in
/-- The cut bound. -/
lemma cr_ninth (hn : 6 ≤ n) (B : Finset (G ⧸ D)) (h1 : 2 * n ≤ 3 * B.card)
    (h2 : 2 * n ≤ 3 * Bᶜ.card) : 4 * (n * (n * un)) ≤ 9 * cr a b D B := by
  have h5 := H.cut_ninth (by omega) B (by omega) (le_trans (by omega : _ ≤ 3 * Bᶜ.card) (le_of_eq (by congr!)))
  rw [hd, deg_un H hd] at h5
  have h6 : 2 * (2 * n) * (n * un) = 4 * (n * (n * un)) := by ring
  omega

/-- The weight outside a set of vertices. -/
lemma compl_V (A : Finset (VV a b D)) : ∑ x ∈ Aᶜ, ww x ≤ (A.biUnion VV.pts)ᶜ.card := by
  rw [← card_union_V H hK]
  refine card_le_card fun p hp => ?_
  obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
  rw [mem_compl, mem_biUnion]
  rintro ⟨y, hy, hpy⟩
  exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy)

include hd in
/-- A cut of points and the cut of vertices differ by at most the hexagons at `D`. -/
lemma cut_V (A : Finset (VV a b D)) : cr a b D (A.biUnion VV.pts) ≤ n * un +
    (univ.filter fun t => (∃ x ∈ tv (a := a) (b := b) (D := D) t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A).card := by
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  simp only [hmem]
  rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
  have h5 : (univ.filter fun g => ((1 : G) : G ⧸ D) ∈ tri a b D g).card = n * un := by
    rw [← deg_un H hd, ← H.deg_eq ((1 : G) : G ⧸ D)]; congr!
  rw [← h5, cr_def]
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  obtain ⟨-, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 hg
  by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
    have hq1 : q ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hq)
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
      vt hq1, ⟨q, hq, mem_vt _⟩, fun h' => hqA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)

include hd in
/-- The conditions of the abstract theorem. -/
lemma toSysS (hn : 6 ≤ n) : SysS (tv (a := a) (b := b) (D := D)) ww n un := by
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
  · -- the total
    have h1 := sum_two H hK hd
    calc 2 * n = ∑ A ∈ univ.filter fun A : VV a b D => ww A = 2, ww A := by
          rw [sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul]; omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  · -- cuts
    intro A h1 h2
    have h3 := cr_ninth H hK hd hn _ ((card_union_V H hK A).symm ▸ h1)
      (h2.trans (Nat.mul_le_mul_left _ (compl_V H hK A)))
    have h4 := cut_V H hK hd A
    have h6 : un * (4 * n * n) = 4 * (n * (n * un)) := by ring
    have h7 : un * n = n * un := by ring
    rw [h6, h7]
    omega

include hd in
/-- The exact minimum of the cuts for degree 24. -/
lemma cr_twelve (hn : n = 12) (A : Finset (G ⧸ D)) (h1 : 8 ≤ A.card) (h2 : 8 ≤ Aᶜ.card) :
    68 * un ≤ cr a b D A := by
  have hu := FaceSmall.unit_mul (a := a) (D := D)
  have hge := fun A => H.cr_ge (A := A)
  rw [hn] at hd
  rw [hd] at hu hge
  refine H.cut_general (k := 8) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1
    (h2.trans (le_of_eq (by congr!)))
  have h4 := hge B
  generalize cr a b D B = C at *
  generalize B.card = i at *
  have h3 : 8 ≤ i ∧ i ≤ 14 := by omega
  obtain ⟨h5, h6⟩ := h3
  interval_cases i <;> omega

include hd in
/-- The conditions of the abstract theorem for degree 24. -/
lemma toSys12 (hn : n = 12) (hv : Even (Nat.card (G ⧸ D))) :
    Sys12 (tv (a := a) (b := b) (D := D)) ww un := by
  have h0 := toSysS H hK hd (by omega)
  rw [hn] at h0
  have hu := h0.upos
  refine ⟨h0, ?_, ?_⟩
  · have h1 := card_union_V H hK (univ : Finset (VV a b D))
    have h2 := h0.tot
    have h3 : (univ : Finset (VV a b D)).biUnion VV.pts = univ.erase ((1 : G) : G ⧸ D) := by
      ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_erase, and_true]
      exact ⟨fun ⟨x, hx⟩ => (mem_V H hK hx).1, fun h => ⟨vt h, mem_vt _⟩⟩
    rw [h3, card_erase_of_mem (mem_univ _), card_univ, ← Nat.card_eq_fintype_card] at h1
    obtain ⟨j, hj⟩ := hv
    omega
  · intro A h1 h2
    have h3 := cr_twelve H hK hd hn _ ((card_union_V H hK A).symm ▸ h1) (h2.trans (compl_V H hK A))
    have h4 := cut_V H hK hd A
    rw [hn] at h4
    omega

include hd in
/-- A cut of points and the cut of vertices: every vertex of weight two in the set is on `un`
hexagons at `D`, and the other vertices are on none. -/
lemma cut_V' (A : Finset (VV a b D)) : cr a b D (A.biUnion VV.pts) ≤ un * pw ww A +
    (univ.filter fun t => (∃ x ∈ tv (a := a) (b := b) (D := D) t, x ∈ A) ∧ ∃ x ∈ tv t, x ∉ A).card := by
  have hmem : ∀ (A : VV a b D) (t : TT a b D), A ∈ tv t ↔ ∃ p ∈ tri a b D t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  simp only [hmem]
  rw [cardT (P := fun g => (∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV a b D, (∃ p ∈ tri a b D g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
  choose q hq using V_nonempty (a := a) (b := b) H hK
  have h5 : ((A.filter fun x => ww x = 2).biUnion fun x => univ.filter fun g =>
      ((1 : G) : G ⧸ D) ∈ tri a b D g ∧ q x ∈ tri a b D g).card ≤ un * pw ww A := by
    refine card_biUnion_le.trans ?_
    have h7 : pw ww A = (A.filter fun x => ww x = 2).card := by unfold pw; congr!
    rw [h7, mul_comm un, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ => ?_
    have h6 := FaceSmall.cod_le H _ _ (mem_V H hK (hq x)).1.symm
    refine le_trans (le_of_eq ?_) h6
    congr!
  refine le_trans ?_ (Nat.add_le_add_right h5 _)
  rw [cr_def]
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  obtain ⟨-, ⟨p, hp, hpA⟩, r, hr, hrA⟩ := mem_filter.1 hg
  obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
  by_cases h : ((1 : G) : G ⧸ D) ∈ tri a b D g
  · refine mem_union_left _ (mem_biUnion.2 ⟨x, ?_, mem_filter.2 ⟨mem_univ _, h, ?_⟩⟩)
    all_goals
      obtain ⟨e, he, he', ht⟩ := flag2 H h hp (mem_V H hK hpx).1.symm
      have heD : e ∈ D := by have := QuotientGroup.eq.1 he.symm; simpa using this
      have hP : Pr a b D p (e * b * a : G) := ⟨e, heD, he'.symm, rfl⟩
    · refine mem_filter.2 ⟨hx, ?_⟩
      rcases V_cases H hK x with h1 | h1
      · exact absurd ⟨_, hP⟩ (h1.2 p hpx)
      · exact h1.1
    · have h1 := hq x
      rw [(mem_V H hK hpx).2, mem_cls] at h1
      rcases h1 with h1 | h1
      · rw [h1]; exact hp
      · rw [h1.unique H hK hP, ← ht]; simp [tri]
  · have hq1 : r ≠ ((1 : G) : G ⧸ D) := fun h' => h (h' ▸ hr)
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
      vt hq1, ⟨r, hr, mem_vt _⟩, fun h' => hrA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)

/-- The weight outside a set of vertices, and the point `D`. -/
lemma compl_V' (A : Finset (VV a b D)) : ∑ x ∈ Aᶜ, ww x + 1 ≤ (A.biUnion VV.pts)ᶜ.card := by
  rw [← card_union_V H hK, ← card_insert_of_notMem (a := ((1 : G) : G ⧸ D))
    (s := Aᶜ.biUnion VV.pts) fun h => by
      obtain ⟨x, -, hx⟩ := mem_biUnion.1 h
      exact (mem_V H hK hx).1 rfl]
  refine card_le_card fun p hp => ?_
  rw [mem_compl, mem_biUnion]
  rintro ⟨y, hy, hpy⟩
  rcases mem_insert.1 hp with rfl | hp
  · exact (mem_V H hK hpy).1 rfl
  · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    exact mem_compl.1 hx (V_eq H hK hpx hpy ▸ hy)

include hd in
/-- The exact minimum of the cuts for degree 12, 16 and 20. -/
lemma cr_eight {k C : ℕ}
    (hn : n = 8 ∧ k = 6 ∧ C = 33 ∨ n = 10 ∧ k = 7 ∧ C = 49 ∨ n = 6 ∧ k = 5 ∧ C = 20)
    (A : Finset (G ⧸ D)) (h1 : k ≤ A.card) (h2 : k ≤ Aᶜ.card) : C * un ≤ cr a b D A := by
  have hu := FaceSmall.unit_mul (a := a) (D := D)
  have hge := fun A => H.cr_ge (A := A)
  rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rw [hd] at hu hge
  · refine H.cut_general (k := 6) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1
      (h2.trans (le_of_eq (by congr!)))
    have h4 := hge B
    generalize cr a b D B = C at *
    generalize B.card = i at *
    have h3 : 6 ≤ i ∧ i ≤ 10 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega
  · refine H.cut_general (k := 7) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1
      (h2.trans (le_of_eq (by congr!)))
    have h4 := hge B
    generalize cr a b D B = C at *
    generalize B.card = i at *
    have h3 : 7 ≤ i ∧ i ≤ 12 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega
  · refine H.cut_general (k := 5) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1
      (h2.trans (le_of_eq (by congr!)))
    have h4 := hge B
    generalize cr a b D B = C at *
    generalize B.card = i at *
    have h3 : 5 ≤ i ∧ i ≤ 8 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega

include hd in
/-- The conditions of the abstract theorem for degree 12, 16 and 20. -/
lemma toSys8 {k C : ℕ}
    (hn : n = 8 ∧ k = 6 ∧ C = 33 ∨ n = 10 ∧ k = 7 ∧ C = 49 ∨ n = 6 ∧ k = 5 ∧ C = 20) :
    Sys8 (tv (a := a) (b := b) (D := D)) ww n k C un := by
  refine ⟨toSysS H hK hd (by omega), hn, ?_, fun A h1 h2 => ?_⟩
  · have := sum_two H hK hd
    rw [pw]; omega
  · have h3 := cr_eight H hK hd hn _ ((card_union_V H hK A).symm ▸ h1) (h2.trans (compl_V' H hK A))
    have h4 := cut_V' H hK hd A
    omega

include hd in
/-- **The tree**, for the points `D` and `D ∩ aDa` normalised by `b`. The neighbours of `D` are `2n`
points. If the number `v` of points and `n` are even and `n ≥ 6`, then hexagons that do not meet
`D` form a tree on the `v - 1 - n` vertices. -/
theorem exists_treeS (hn : 6 ≤ n) (hne : Even n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest tv S ∧ 2 * S.card + 1 = Fintype.card (VV a b D) := by
  have hodd : Odd (Fintype.card (VV a b D)) := by
    have := card_V H hK hd
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - i - 1, by omega⟩
  rcases (by obtain ⟨i, hi⟩ := hne; omega : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ 14 ≤ n) with
    h | h | h | h | h
  · exact (toSys8 H hK hd (Or.inr (Or.inr ⟨h, rfl, rfl⟩))).exists_forest hodd
  · exact (toSys8 H hK hd (Or.inl ⟨h, rfl, rfl⟩)).exists_forest hodd
  · exact (toSys8 H hK hd (Or.inr (Or.inl ⟨h, rfl, rfl⟩))).exists_forest hodd
  · exact (toSys12 H hK hd h hv).exists_forest hodd
  · exact SysS.exists_forest_all (toSysS H hK hd (by omega)) h hodd

end

end ExplodeSharp
