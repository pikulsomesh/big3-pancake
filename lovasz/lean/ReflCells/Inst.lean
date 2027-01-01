import ReflCells.Lines
import ReflCubic.Inst4

/-! The points and hexagons for `|bc| = 9` and `r = (cb)ⁿ b` with `3 ∣ n`: every point is in three tetrahedra. -/

namespace ReflCells

set_option linter.unusedSectionVars false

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

lemma com_two (hL : ColCommon a D 2) (p q : G ⧸ D) (h : q ∈ nbs (trh a b D) p) :
    (nbs (trh a b D) p ∩ nbs (trh a b D) q).card ≤ 2 := by
  have h1 := hL p q ((mem_nbs_iff H I xa xb xc E).1 h)
  have e : ({r | Nb a D p r ∧ Nb a D q r} : Set (G ⧸ D)) = ((nbs (trh a b D) p ∩ nbs (trh a b D) q : Finset (G ⧸ D)) : Set (G ⧸ D)) := by
    ext r
    rw [Set.mem_ofPred_eq, mem_coe, mem_inter, mem_nbs_iff H I xa xb xc E, mem_nbs_iff H I xa xb xc E]
  rwa [e, Set.ncard_coe_finset] at h1

/-- **The cut bound for five points.** -/
lemma cut_five (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 9)
    (A : Finset (G ⧸ D)) (h2 : 5 ≤ A.card) (h3 : 5 ≤ Aᶜ.card) : 28 ≤ (crs (trh a b D) A).card := by
  have hm : 0 < orderOf (c * b) := orderOf_pos _
  have key : 168 ≤ cr a b D A := by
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
      have h6 := few_pairs (nbs (trh a b D)) (fun p q h => nbs_symm h) B (com_two H I xa xb xc E hL)
      rw [hD, h9] at h1
      generalize B.card = x at *
      have b4 : x ≤ 8 := by omega
      interval_cases x <;> omega
  have h4 := cr_le_lines H E A
  change _ ≤ (crs (trh a b D) A).card * 6 at h4
  omega

lemma trh_pt (u : G) (l : ℤ) : trh a b D (hx a b (u * (c * b) ^ l)) = {(u : G ⧸ D), pt a b c D u l, pt a b c D u (l - n)} := by
  have e : ((u * (c * b) ^ l : G) : G ⧸ D) = u :=
    QuotientGroup.mk_mul_of_mem _ (Subgroup.zpow_mem _ (mul_mem H.c_mem H.b_mem) _)
  ext q
  rw [trh_hx H]
  simp only [tri, mem_insert, mem_singleton]
  rw [pt_b H xa xb xc E, pt_add H xa xb xc E, ← pt_zero H xa xb xc E, pt_add H xa xb xc E, add_zero, ← sub_eq_add_neg, e]

/-- **The next lines** at a point close after three steps. -/
lemma tets (h3 : 3 * n ≡ 0 [MOD orderOf (c * b)]) (t : Hx a b) (p : G ⧸ D) (hp : p ∈ trh a b D t) :
    ∃ s, s ∉ trh a b D t ∧ ∀ q ∈ trh a b D t, q ≠ p → ∃ t', p ∈ trh a b D t' ∧ q ∈ trh a b D t' ∧ s ∈ trh a b D t' := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨j, -, rfl⟩ := ReflDense.hx_at H xb xc (mem_trh.1 hp)
  rw [← zpow_natCast] at *
  have h4 : (orderOf (c * b) : ℤ) ∣ 3 * n := by
    have := (Nat.modEq_zero_iff_dvd.1 h3); exact_mod_cast this
  have n0 := E.n0
  have n1 := E.nm
  have n2 := E.n2
  have e0 : pt a b c D u (j + 2 * n) = pt a b c D u (j - n) :=
    pt_congr H xa xb xc E ((zp H xa xb xc E).2 (by convert h4 using 1; ring))
  refine ⟨pt a b c D u (j + n), ?_, fun q hq hqp => ?_⟩
  · rw [trh_pt H I xa xb xc E]
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := nb_pt H xa xb xc E u (j + n)
      rw [h] at this
      obtain ⟨y, y1, y2⟩ := this
      exact H.ne1 y (y1.trans y2.symm)
    · have := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h)
      rw [add_sub_cancel_left] at this
      have := Int.le_of_dvd (by omega) this
      omega
    · have := (zp H xa xb xc E).1 (pt_inj H xa xb xc E h)
      rw [show (j : ℤ) + n - (j - n) = 2 * n by ring] at this
      obtain ⟨k, hk⟩ := this
      have h5 : k < 2 := by by_contra h; nlinarith
      have h6 : 0 < k := by by_contra h; nlinarith
      obtain rfl : k = 1 := by omega
      omega
  · rw [trh_pt H I xa xb xc E] at hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with h | rfl | rfl
    · exact absurd h hqp
    · refine ⟨hx a b (u * (c * b) ^ ((j : ℤ) + n)), ?_, ?_, ?_⟩ <;> rw [trh_pt H I xa xb xc E] <;> simp
    · refine ⟨hx a b (u * (c * b) ^ ((j : ℤ) + 2 * n)), ?_, ?_, ?_⟩ <;> rw [trh_pt H I xa xb xc E, e0] <;> simp
      right; right; congr 1; ring

/-- **The lines.** -/
theorem toLns (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 9) (h3 : 3 ∣ n) :
    Lns (trh a b D) := by
  refine ⟨(ReflDense.geoL H xb xc E).card3, fun p => ?_, fun p q t h h1 h2 => ?_, com_two H I xa xb xc E hL,
    fun t p hp => tets H I xa xb xc E ?_ t p hp, fun A h1 h2 => ?_, cut_five H I xa xb xc E hL hD h9⟩
  · rw [At, ← h9, ← deg_hx H xb xc p]
  · exact le_antisymm (ReflDense.two_lines H E h)
      (line_two H xb xc E h (nb_of_on H h (mem_trh.1 h1) (mem_trh.1 h2)))
  · rw [h9]; obtain ⟨k, rfl⟩ := h3; exact (Nat.modEq_zero_iff_dvd.2 ⟨k, by ring⟩)
  · have := cut_two H I xa xb xc E hD A h1 h2
    omega

variable (R : Ring a b c D χ g i neg)
include R

/-- the points in bags with two points -/
noncomputable def Mp (a b c : G) (D : Subgroup G) [Fintype (G ⧸ D)] (g : ZMod 2 → G) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) : Finset (G ⧸ D) :=
  univ.filter fun p => p ∉ Cf a b c D g i neg ∧ ∃ q, q ≠ p ∧ bagC a b c D g i neg q = bagC a b c D g i neg p

/-- **The bag of the curve** has two points or is a cell. -/
lemma curve_bag (L : Lns (trh a b D)) : 2 ≤ (Cf a b c D g i neg).card ∧
    ((Cf a b c D g i neg).card = 2 ∨ (Cf a b c D g i neg).card = 4 ∧ Cf a b c D g i neg ∈ cells (trh a b D)) := by
  have hne : (g 0 : G ⧸ D) ≠ g 1 := fun h => by
    have := pne (g := g) H R 0
    exact this (by rw [zero_add]; exact h.symm)
  have m0 : (g 0 : G ⧸ D) ∈ Cf a b c D g i neg := mem_Cf.2 (Or.inl ⟨0, rfl⟩)
  have m1 : (g 1 : G ⧸ D) ∈ Cf a b c D g i neg := mem_Cf.2 (Or.inl ⟨1, rfl⟩)
  have h2 : 2 ≤ (Cf a b c D g i neg).card := by
    rw [← card_pair hne]
    refine card_le_card fun p hp => ?_
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  refine ⟨h2, ?_⟩
  by_cases hn : neg 0
  swap
  · left
    refine le_antisymm ?_ h2
    have : Cf a b c D g i neg ⊆ {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
      intro p hp
      rcases mem_Cf.1 hp with ⟨k, rfl⟩ | ⟨k, hk, -⟩
      · rcases t2 0 k with rfl | rfl <;> simp
      · rcases t2 0 k with rfl | rfl
        exacts [absurd hk hn, absurd ((R.sn 0).1 hk) hn]
    exact (card_le_card this).trans card_le_two
  right
  have hk : ∀ k, neg k := fun k => by
    rcases t2 0 k with rfl | rfl
    exacts [hn, (R.sn 0).2 hn]
  -- the two hexagons
  have hl : ∀ k, trh a b D (hx a b (g k * (c * b) ^ (i k + 1))) = {(g k : G ⧸ D), (g (k + 1) : G ⧸ D), ((nxt a b c g i k : G) : G ⧸ D)} := by
    intro k
    ext q
    rw [trh_hx H, ← next_n H R (hk k)]
    simp only [tri, mem_insert, mem_singleton]
    rw [p_pow H]
    rfl
  have hq : ((nxt a b c g i 0 : G) : G ⧸ D) ≠ (nxt a b c g i 1 : G) := by
    intro h
    have h1 := (prev_n H R (hk 0)).2
    rw [zero_add, ← h, nxt_nb] at h1
    rcases R.far 0 0 (i 0 + 1) (by omega) le_rfl h1 with h3 | h3
    · omega
    · exact h3.1 hn
  have n0 : ((nxt a b c g i 0 : G) : G ⧸ D) ≠ g 0 ∧ ((nxt a b c g i 0 : G) : G ⧸ D) ≠ g 1 := by
    have h1 := L.card3 (hx a b (g 0 * (c * b) ^ (i 0 + 1)))
    rw [hl, zero_add] at h1
    constructor <;> intro h <;> rw [h] at h1
    · have := card_le_two (a := (g 0 : G ⧸ D)) (b := (g 1 : G ⧸ D))
      have e : ({(g 0 : G ⧸ D), (g 1 : G ⧸ D), (g 0 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        ext; simp; tauto
      rw [e] at h1; omega
    · have := card_le_two (a := (g 0 : G ⧸ D)) (b := (g 1 : G ⧸ D))
      have e : ({(g 0 : G ⧸ D), (g 1 : G ⧸ D), (g 1 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 0 : G ⧸ D), (g 1 : G ⧸ D)} := by
        ext; simp
      rw [e] at h1; omega
  have n1 : ((nxt a b c g i 1 : G) : G ⧸ D) ≠ g 0 ∧ ((nxt a b c g i 1 : G) : G ⧸ D) ≠ g 1 := by
    have h1 := L.card3 (hx a b (g 1 * (c * b) ^ (i 1 + 1)))
    have e1 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [hl, e1] at h1
    constructor <;> intro h <;> rw [h] at h1
    · have := card_le_two (a := (g 1 : G ⧸ D)) (b := (g 0 : G ⧸ D))
      have e : ({(g 1 : G ⧸ D), (g 0 : G ⧸ D), (g 0 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 1 : G ⧸ D), (g 0 : G ⧸ D)} := by
        ext; simp
      rw [e] at h1; omega
    · have := card_le_two (a := (g 1 : G ⧸ D)) (b := (g 0 : G ⧸ D))
      have e : ({(g 1 : G ⧸ D), (g 0 : G ⧸ D), (g 1 : G ⧸ D)} : Finset (G ⧸ D)) = {(g 1 : G ⧸ D), (g 0 : G ⧸ D)} := by
        ext; simp; tauto
      rw [e] at h1; omega
  have eC : Cf a b c D g i neg = {(g 0 : G ⧸ D), (g 1 : G ⧸ D), ((nxt a b c g i 0 : G) : G ⧸ D), ((nxt a b c g i 1 : G) : G ⧸ D)} := by
    ext p
    rw [mem_Cf]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, -, rfl⟩) <;> rcases t2 0 k with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨0, hk 0, rfl⟩, Or.inr ⟨1, hk 1, rfl⟩]
  have c4 : (Cf a b c D g i neg).card = 4 := by
    rw [eC, card_insert_of_notMem, card_insert_of_notMem, card_pair hq]
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n0.2.symm, n1.2.symm⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne, n0.1.symm, n1.1.symm⟩
  refine ⟨c4, ?_⟩
  obtain ⟨κ, h3, h4⟩ := L.ex_cell (hx a b (g 0 * (c * b) ^ (i 0 + 1)))
  rw [hl, zero_add] at h4
  have h5 : (g 0 : G ⧸ D) ∈ κ := h4 (by simp)
  have h6 : (g 1 : G ⧸ D) ∈ κ := h4 (by simp)
  have h7 : ((nxt a b c g i 0 : G) : G ⧸ D) ∈ κ := h4 (by simp)
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  have h8 : ((nxt a b c g i 1 : G) : G ⧸ D) ∈ κ := by
    refine L.tri h3 h5 h6 hne (mem_nbs.2 ⟨n1.1, hx a b (g 1 * (c * b) ^ (i 1 + 1)), ?_, ?_⟩)
      (mem_nbs.2 ⟨n1.2, hx a b (g 1 * (c * b) ^ (i 1 + 1)), ?_, ?_⟩) <;> rw [hl, e1] <;> simp
  have h9 : Cf a b c D g i neg = κ := by
    refine eq_of_subset_of_card_le ?_ (by rw [c4, (mem_cells.1 h3).1])
    rw [eC]
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> assumption
  rw [h9]; exact h3

/-- **The bags.** -/
theorem toBg (hL : ColCommon a D 2) (hi : i 0 = 2) (L : Lns (trh a b D)) :
    Bg (cells (trh a b D)) (bagC a b c D g i neg) (Cf a b c D g i neg) (Mp a b c D g i neg) := by
  have cM : ∀ k, (Mf a b c D g i k).card = 2 * i k := card_Mf H xa xb xc E R
  have c0 := cM 0
  have c1 := cM 1
  have si : i 1 = i 0 := by have := R.si 0; rwa [zero_add] at this
  have noC : ∀ p, ¬ Cm a b c D g i p := by
    intro p hp
    have h1 := card_J2 H I xa xb xc E R hL
    have h2 : p ∈ Mf a b c D g i 0 ∩ Mf a b c D g i 1 := mem_J.2 hp
    have := card_pos.2 ⟨p, h2⟩
    omega
  have bag_ne : ∀ {p q}, p ∉ Cf a b c D g i neg → bagC a b c D g i neg q = bagC a b c D g i neg p →
      q = p ∨ Bd a b c D g i p q := by
    intro p q hp h
    rcases (ch_iff H I xa xb xc E R fun h' => hp (mem_Cf.2 h')).1 h with h | h | ⟨s, hs, -⟩
    exacts [Or.inl h, Or.inr h, absurd hs (noC s)]
  have mM : ∀ {p}, p ∈ Mp a b c D g i neg ↔ p ∉ Cf a b c D g i neg ∧ ∃ q, q ≠ p ∧
      bagC a b c D g i neg q = bagC a b c D g i neg p := fun {p} => by simp [Mp]
  have mB : ∀ {p}, p ∈ Mp a b c D g i neg → ∃ k, p ∈ Mf a b c D g i k := by
    intro p hp
    obtain ⟨h1, q, h2, h3⟩ := mM.1 hp
    obtain ⟨k, h4⟩ := (bag_ne h1 h3).resolve_left h2
    exact ⟨k, mem_Mf.2 ⟨q, h4⟩⟩
  have mP : ∀ k, (g k : G ⧸ D) ∈ Cf a b c D g i neg := fun k => mem_Cf.2 (Or.inl ⟨k, rfl⟩)
  obtain ⟨d2, d4⟩ := curve_bag H I xa xb xc E R L
  refine ⟨bagC_surj H I xa xb xc E R, d2, d4, fun p hp q => ?_, fun p q hpq h hp => ?_, fun p hp q q' h1 h2 h3 h4 => ?_,
    fun p hp => mM.1 hp, ?_, ?_⟩
  · rw [bagC_on H I xa xb xc E R (mem_Cf.1 hp), mem_Cf]
  · refine ⟨mM.2 ⟨hp, q, hpq.symm, h.symm⟩, ?_⟩
    obtain ⟨k, j, s, h0, hj, e1, e2⟩ := (bag_ne hp h.symm).resolve_left hpq.symm
    obtain ⟨κ, k1, k2⟩ := L.ex_cell (hx a b (g k * (c * b) ^ j))
    rw [trh_hx H] at k2
    have f1 : ((g k * (c * b) ^ j * a : G) : G ⧸ D) ∈ κ := k2 (by simp [tri])
    have f2 : ((g k * (c * b) ^ j * b * a : G) : G ⧸ D) ∈ κ := k2 (by simp [tri])
    have f3 : ((g k * (c * b) ^ j : G) : G ⧸ D) ∈ κ := k2 (by simp [tri])
    rw [p_pow H] at f3
    refine ⟨κ, k1, ?_, ?_, _, mP k, f3⟩
    · rw [e1]; cases s
      exacts [f1, f2]
    · rw [e2]; cases s
      exacts [f2, f1]
  · by_contra hne
    exact noC p (cm_of H xb xc E R ((bag_ne hp h3).resolve_left h1) ((bag_ne hp h4).resolve_left h2) (Ne.symm hne))
  · have h1 : Mp a b c D g i neg ⊆ Mf a b c D g i 0 ∪ Mf a b c D g i 1 := by
      intro p hp
      obtain ⟨k, hk⟩ := mB hp
      rcases t2 0 k with rfl | rfl
      exacts [mem_union_left _ hk, mem_union_right _ hk]
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    omega
  · intro κ hκ x hx y hy z hz hxy hxz hyz mx my mz
    have key : ∀ p ∈ κ, ∀ q ∈ κ, p ≠ q → ∀ k, p ∈ Mf a b c D g i k → q ∈ Mf a b c D g i k →
        ∃ c' ∈ Cf a b c D g i neg, c' ∈ κ := by
      intro p hp q hq hpq k h1 h2
      obtain ⟨p', h1⟩ := mem_Mf.1 h1
      obtain ⟨q', h2⟩ := mem_Mf.1 h2
      refine ⟨_, mP k, L.tri hκ hp hq hpq ?_ ?_⟩
      · exact nbs_symm ((mem_nbs_iff H I xa xb xc E).2 (h1.nbr H xb xc E R))
      · exact nbs_symm ((mem_nbs_iff H I xa xb xc E).2 (h2.nbr H xb xc E R))
    obtain ⟨k, hk⟩ := mB mx
    obtain ⟨k', hk'⟩ := mB my
    obtain ⟨k'', hk''⟩ := mB mz
    by_cases e1 : k' = k
    · exact key x hx y hy hxy k hk (e1 ▸ hk')
    by_cases e2 : k'' = k
    · exact key x hx z hz hxz k hk (e2 ▸ hk'')
    have e3 : k'' = k' := by
      rcases t2 k k' with h | h <;> rcases t2 k k'' with h' | h'
      exacts [absurd h e1, absurd h e1, absurd h' e2, h'.trans h.symm]
    exact key y hy z hz hyz k' hk' (e3 ▸ hk'')

/-- **The tree** for `|bc| = 9` and `3 ∣ n`. -/
theorem tree9 (hL : ColCommon a D 2) (hD : Nat.card D = 2 * orderOf (c * b)) (h9 : orderOf (c * b) = 9) (h3 : 3 ∣ n)
    (hi : i 0 = 2) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) ∧
      ∀ e ∈ S, ∀ e' ∈ S, hx a b e = hx a b e' → e = e' := by
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  have L := toLns H I xa xb xc E hL hD h9 h3
  obtain ⟨S, hS, hc⟩ := exists_forest L.card3 L.toTet
    (fun κ hκ p hp q hq r hr h1 h2 h3 => (mem_cells.1 hκ).2 p hp q hq r hr h1 h2 h3)
    (toBg H I xa xb xc E R hL hi L) hodd
  exact ReflChain.tree_of H I xa xb xc E R (ReflChain.all_of_forest hS hc) hc.le

end

end ReflCells
