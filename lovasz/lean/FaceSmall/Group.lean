import FaceSmall.Count
import FaceSmall.Matching
import FaceAny.Group

/-! Theorem 1 of `lovasz/FACE_SMALL.md` for a group: `d ≥ 8` and few triples with exactly two points
in the merged set. -/

namespace FaceSmall

universe u

open Finset HardCase
open HardCase.Pts (cod cod_smul)
open Face (nZ FF zz cr)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- the number of flags on a pair of neighbours: a unit -/
noncomputable def unit (a : G) (D : Subgroup G) : ℕ := 2 * (3 * Nat.card D) / (nbrs a D).ncard

omit [Fintype G] in
/-- The number of neighbours divides `|D|`. -/
lemma nbrs_dvd : (nbrs a D).ncard ∣ Nat.card D := by
  have h1 : nbrs a D = MulAction.orbit D ((a : G) : G ⧸ D) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [h1, ← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D _)]
  exact Subgroup.card_quotient_dvd_card _

omit [Fintype G] in
lemma unit_mul : 2 * (3 * Nat.card D) = (nbrs a D).ncard * unit a D :=
  (Nat.mul_div_cancel' (((nbrs_dvd (a := a) (D := D)).mul_left 3).mul_left 2)).symm

lemma pos_nbrs : 0 < (nbrs a D).ncard := by
  rcases Nat.eq_zero_or_pos (nbrs a D).ncard with h | h
  · have := unit_mul (a := a) (D := D)
    have h1 : 0 < Nat.card D := Nat.card_pos
    rw [h, zero_mul] at this; omega
  · exact h

variable (H : Pts a b c D)
include H

/-- Two neighbours have exactly one unit of common flags. -/
lemma cod_eq (g : G) : cod a b D (g : G ⧸ D) (g * a : G) = unit a D := by
  let o : G ⧸ D := ((1 : G) : G ⧸ D)
  have ho : ∀ x ∈ D, x • o = o := fun x hx => by
    change ((x * 1 : G) : G ⧸ D) = _
    rw [mul_one]
    exact (QuotientGroup.eq.2 (by simpa using hx)).symm
  have hnb : ∀ q ∈ nbrs a D, cod a b D o q = cod a b D o (a : G) := by
    rintro q ⟨x, hx, rfl⟩
    have := cod_smul (a := a) (b := b) (D := D) x o (a : G)
    rwa [ho x hx] at this
  have hon : o ∉ nbrs a D := by
    rintro ⟨x, hx, h⟩
    have h1 := QuotientGroup.eq.1 h
    rw [inv_one, one_mul] at h1
    exact H.a_notMem ((D.mul_mem_cancel_left hx).1 h1)
  have hsum : ∑ q ∈ (nbrs a D).toFinset, cod a b D o q = 2 * (3 * Nat.card D) := by
    calc ∑ q ∈ (nbrs a D).toFinset, cod a b D o q
        = ∑ g : G, ∑ q ∈ (nbrs a D).toFinset,
            if o ∈ tri a b D g ∧ q ∈ tri a b D g then 1 else 0 := by
          rw [Finset.sum_comm]
          exact sum_congr rfl fun q _ => by
            rw [cod, card_filter]; congr!
      _ = ∑ g : G, if o ∈ tri a b D g then 2 else 0 := by
          refine sum_congr rfl fun g _ => ?_
          rw [← card_filter]
          split_ifs with h
          · have : ((nbrs a D).toFinset.filter fun q => o ∈ tri a b D g ∧ q ∈ tri a b D g) =
                (tri a b D g).erase o := by
              ext q
              rw [mem_filter, Set.mem_toFinset, mem_erase]
              refine ⟨fun hq => ⟨fun h' => hon (h' ▸ hq.1), hq.2.2⟩, fun hq => ⟨?_, h, hq.2⟩⟩
              obtain ⟨x, hx, ht⟩ := H.exists_flag h
              have hxD : x ∈ D := by
                have := QuotientGroup.eq.1 hx.symm; rwa [inv_one, one_mul] at this
              have h1 := hq.2
              rw [← ht] at h1
              simp only [tri, mem_insert, mem_singleton] at h1
              rcases h1 with h1 | h1 | h1
              · exact absurd (h1.trans hx) hq.1
              · exact ⟨x, hxD, h1⟩
              · exact ⟨x * b, D.mul_mem hxD H.b_mem, h1⟩
            rw [this, card_erase_of_mem h, H.tri_card]
          · simp [h]
      _ = 2 * (3 * Nat.card D) := by
          rw [← H.deg_eq o, card_filter, mul_sum]
          exact sum_congr rfl fun g _ => by split_ifs <;> rfl
  rw [sum_congr rfl (fun q hq => hnb q (Set.mem_toFinset.1 hq)), sum_const, smul_eq_mul,
    ← Set.ncard_eq_toFinset_card', unit_mul (a := a)] at hsum
  have h1 := cod_smul (a := a) (b := b) (D := D) g o ((a : G) : G ⧸ D)
  rw [Pts.smul_mk, mul_one] at h1
  exact h1.trans (Nat.eq_of_mul_eq_mul_left (pos_nbrs) hsum)

lemma cod_le (x y : G ⧸ D) (h : x ≠ y) :
    (univ.filter fun g => x ∈ tri a b D g ∧ y ∈ tri a b D g).card ≤ unit a D := by
  have := H.codeg_le x y h
  rw [unit_mul (a := a)] at this
  have := Nat.le_of_mul_le_mul_left this (pos_nbrs)
  unfold cod at this
  convert this

/-- **Lemma C** of `FACE_SMALL.md`. -/
lemma lemmaC {Z : Finset (G ⧸ D)} (A B : Finset (G ⧸ D)) (hAB : Disjoint A B)
    (hB : ∀ z ∈ Z, z ∉ B) (k : ℕ) (hk : k ≤ A.card) (hk' : k ≤ B.card)
    (h : k + Z.card + (univ.filter fun x => x ∉ Z ∧ x ∉ A ∧ x ∉ B).card ≤ (nbrs a D).ncard) :
    k * unit a D ≤ meet (tri a b D) A B := by
  refine meet_ge H.tri_card A B hAB (FaceAny.Arc a D) (fun x y hxy => ?_) hk fun S hS => ?_
  · obtain ⟨g, rfl, rfl⟩ := hxy
    have := cod_eq H g
    unfold cod at this
    refine le_of_eq (this.symm.trans ?_)
    congr!
  by_contra hcon
  push Not at hcon
  set N := B.filter fun y => ∃ x ∈ S, FaceAny.Arc a D x y with hN
  set R := univ.filter fun x => x ∉ Z ∧ x ∉ A ∧ x ∉ B with hR
  have hNB : N ⊆ B := filter_subset _ _
  have hSc := card_sdiff_add_card_eq_card hS
  have hNc := card_sdiff_add_card_eq_card hNB
  -- the points that separate `S` from the rest of `B`
  have hW : (Z ∪ R ∪ (A \ S) ∪ N).card < (nbrs a D).ncard := by
    have h1 := card_union_le (Z ∪ R ∪ (A \ S)) N
    have h2 := card_union_le (Z ∪ R) (A \ S)
    have h3 := card_union_le Z R
    omega
  have hSne : S.Nonempty := by
    rw [← card_pos]; have := card_le_card hS; omega
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < (B \ N).card by omega)
  obtain ⟨hyB, hyN⟩ := mem_sdiff.1 hy
  obtain ⟨g, h1, h2, h3⟩ := FaceAny.not_separated H hW hSne ⟨y,
    fun h => disjoint_left.1 hAB (hS h) hyB, fun h => by
      simp only [mem_union, mem_sdiff, hR, mem_filter, mem_univ, true_and] at h
      rcases h with ((h | h) | h) | h
      · exact hB y h hyB
      · exact h.2.2 hyB
      · exact disjoint_left.1 hAB h.1 hyB
      · exact hyN h⟩
  simp only [mem_union, mem_sdiff, hR, mem_filter, mem_univ, true_and, not_or] at h3
  obtain ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩ := h3
  have hB' : ((g * a : G) : G ⧸ D) ∈ B := by
    by_contra h8
    exact h5 ⟨h4, fun h => h6 ⟨h, h2⟩, h8⟩
  exact h7 (mem_filter.2 ⟨hB', _, h1, g, rfl, rfl⟩)

/-- The number `φ` of edges that leave a large set. -/
def phi (d : ℕ) : ℕ := max 16 ((2 * d * d + 8) / 9)

omit [Fintype G] H [Group G] in
lemma phi_le {d i : ℕ} (hd : 8 ≤ d) (h1 : d ≤ 3 * i) (h2 : 3 * i + 2 ≤ 2 * d) :
    phi d ≤ i * (d + 1 - i) := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i ≤ d + 1 by omega)
  rw [hj, Nat.add_sub_cancel_left]
  refine max_le ?_ ?_
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ i by omega)
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have : 1 ≤ x := by omega
      nlinarith
    · rcases Nat.eq_zero_or_pos x with rfl | hx
      · omega
      · nlinarith
  · suffices 2 * d * d + 8 ≤ 9 * (i * j) by omega
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    obtain rfl : j = e + 2 - i := by omega
    zify [show i ≤ e + 2 by omega]
    have a1 : (0 : ℤ) ≤ 3 * i - (e + 1) := by omega
    have a2 : (0 : ℤ) ≤ 2 * (e + 1) - 2 - 3 * i := by omega
    nlinarith [mul_nonneg a1 a2]

/-- large cuts -/
lemma cut_large (hd : 8 ≤ (nbrs a D).ncard) (A : Finset (G ⧸ D)) (h1 : (nbrs a D).ncard ≤ 3 * A.card)
    (h2 : (nbrs a D).ncard ≤ 3 * Aᶜ.card) :
    phi (nbrs a D).ncard * unit a D ≤ 2 * Pts.cr a b D A := by
  have hu := unit_mul (a := a) (D := D)
  have hge := fun A => H.cr_ge (A := A)
  set d := (nbrs a D).ncard with hdd
  set w := unit a D with hw
  suffices (phi d * w + 1) / 2 ≤ Pts.cr a b D A by omega
  refine H.cut_general (k := (d + 2) / 3) (by omega) ?_ (fun B hB _ hB2 => ?_) A (by omega) (by
    have h : (d + 2) / 3 ≤ Aᶜ.card := by omega
    convert h)
  · have h3 : phi d ≤ (d + 2) / 3 * d := by
      refine max_le ?_ ?_
      · exact (by norm_num : 16 ≤ 3 * 8).trans (Nat.mul_le_mul (by omega) hd)
      · have h4 : d * d ≤ 3 * ((d + 2) / 3) * d := Nat.mul_le_mul_right d (by omega)
        have h5 : 8 * d ≤ d * d := Nat.mul_le_mul_right d hd
        have h6 : 3 * ((d + 2) / 3) * d = 3 * ((d + 2) / 3 * d) := mul_assoc _ _ _
        have h7 : 2 * d * d = 2 * (d * d) := mul_assoc _ _ _
        omega
    have h4 := Nat.mul_le_mul_right w h3
    rw [mul_assoc, ← hu] at h4
    have h5 : (d + 2) / 3 * (2 * (3 * Nat.card D)) = 2 * ((d + 2) / 3 * (3 * Nat.card D)) := by ring
    omega
  · have h3 := phi_le hd (show d ≤ 3 * B.card by omega) (by omega)
    have h4 := hge B
    have h5 := Nat.mul_le_mul_right w h3
    suffices phi d * w ≤ 2 * Pts.cr a b D B by omega
    refine h5.trans ?_
    generalize Pts.cr a b D B = C at *
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show B.card ≤ d + 1 by omega)
    rw [hj, Nat.add_sub_cancel_left]
    have h6 : 0 < B.card := by omega
    generalize B.card = i at *
    refine Nat.le_of_mul_le_mul_right (c := d) ?_ (by omega)
    obtain ⟨i, rfl⟩ : ∃ x, i = x + 1 := ⟨i - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h4
    have h7 : (i + 1) * (2 * (3 * Nat.card D)) * d ≤
        2 * C * d + (i + 1) * i * (2 * (3 * Nat.card D)) := by nlinarith
    rw [hu] at h7
    have h8 : d = i + j := by omega
    have h9 : (i + 1) * (d * w) * d = (i + 1) * j * w * d + (i + 1) * i * (d * w) := by
      nth_rewrite 2 [h8]; ring
    omega

/-- The number of flags of triples with exactly two points in `Z`. -/
noncomputable def blocked (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : ℕ :=
  (univ.filter fun g => ((tri a b D g).filter fun p => p ∈ Z).card = 2).card

lemma toSys {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z) (hd : 8 ≤ (nbrs a D).ncard)
    (h4 : 4 ≤ Z.card) :
    Sys (tri a b D) s (3 * Nat.card D) (nbrs a D).ncard (unit a D) Z.card Z where
  card3 := H.tri_card
  wpos := by
    have := unit_mul (a := a) (D := D)
    have h1 : 0 < Nat.card D := Nat.card_pos
    rcases Nat.eq_zero_or_pos (unit a D) with h | h
    · rw [h, mul_zero] at this; omega
    · exact h
  hd := hd
  hM := unit_mul
  deg x := by convert H.deg_eq x
  cod := cod_le H
  cut3 A hA h3 := by
    have h5 : Z ⊆ Aᶜ := fun z hz => mem_compl.2 (hA z hz)
    have h6 := card_le_card h5
    have h7 := H.cut_edges (by omega) A h3 (by
      have h8 : 3 ≤ Aᶜ.card := by omega
      convert h8)
    have hu := unit_mul (a := a) (D := D)
    unfold Pts.cr at h7
    have h8 : (3 * (nbrs a D).ncard - 6) * (3 * Nat.card D) + 3 * unit a D * (nbrs a D).ncard =
        3 * (3 * Nat.card D) * (nbrs a D).ncard := by
      rw [Nat.sub_mul]
      have e1 : 3 * unit a D * (nbrs a D).ncard = 6 * (3 * Nat.card D) := by nlinarith
      have e2 : 3 * (nbrs a D).ncard * (3 * Nat.card D) = 3 * (3 * Nat.card D) * (nbrs a D).ncard := by
        ring
      have e3 : 6 * (3 * Nat.card D) ≤ 3 * (nbrs a D).ncard * (3 * Nat.card D) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    refine Nat.le_of_mul_le_mul_right (c := (nbrs a D).ncard) ?_ (pos_nbrs)
    rw [← h8, add_mul]
    refine Nat.add_le_add_right ?_ _
    convert h7
  mem := hs
  cardZ := rfl

lemma toBig {Z : Finset (G ⧸ D)} {s : G ⧸ D} (hs : s ∈ Z) (hd : 8 ≤ (nbrs a D).ncard)
    (h4 : 4 ≤ Z.card) (hZ : 2 * Z.card ≤ (nbrs a D).ncard) (hZe : Even Z.card)
    (hp : blocked a b D Z + unit a D < (nbrs a D).ncard * unit a D) :
    Big (tri a b D) (3 * Nat.card D) (nbrs a D).ncard (unit a D) Z.card (phi (nbrs a D).ncard) Z where
  card3 := H.tri_card
  wpos := (toSys H hs hd h4).wpos
  hd := hd
  hM := unit_mul
  deg := (toSys H hs hd h4).deg
  cod := cod_le H
  cardZ := rfl
  hl4 := h4
  hl := hZ
  even := hZe
  few := by
    refine lt_of_le_of_lt (Nat.add_le_add_right (card_le_card fun g hg => ?_) _) hp
    obtain ⟨-, h1, x, hx, hxZ⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, le_antisymm ?_ h1⟩
    have h2 : (tri a b D g).filter (fun p => p ∈ Z) ⊂ tri a b D g :=
      filter_ssubset.2 ⟨x, hx, mem_compl.1 hxZ⟩
    have := card_lt_card h2
    rw [H.tri_card] at this
    omega
  cut B h1 h2 := by
    have := cut_large H hd B h1 (by convert h2)
    unfold Pts.cr at this
    unfold cr
    convert this
  hφ := by unfold phi; have := le_max_right 16 ((2 * (nbrs a D).ncard * (nbrs a D).ncard + 8) / 9); omega
  hφ8 := le_max_left _ _
  conn A B hAB _ hB k hk hk' h := lemmaC H A B hAB hB k hk hk' h

/-- **Theorem 1** of `lovasz/FACE_SMALL.md`. Let `d ≥ 8` be the number of neighbours of a point, let the
number of points be even, and let `Z` be an even set of points with `4 ≤ |Z| ≤ d/2`. Let fewer than
`d - 1` units of flags have triples with exactly two points in `Z`. Then there is a forest of triples
that joins all points to `Z`, when `Z` is merged. -/
theorem forest {Z : Finset (G ⧸ D)} (hd : 8 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D)))
    (hZe : Even Z.card) (h4 : 4 ≤ Z.card) (hZ : 2 * Z.card ≤ (nbrs a D).ncard)
    (hp : blocked a b D Z + unit a D < (nbrs a D).ncard * unit a D) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  rcases Order4.forest_or_part H hv hZe hs with h | ⟨N, hN⟩
  · exact h
  · refine (no_normal (toSys H hs hd h4) N hN (toBig H hs hd h4 hZ hZe hp) ?_).elim
    have := N.count
    convert this

end FaceSmall
