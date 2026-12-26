import Face.Count
import Order4.Forest
import PathTheorem.CyclesA

/-! The face `⟨a, c⟩` of a group: the conditions (P1) and (P2) of `lovasz/FACE.md` give the abstract
system of `Face/Count.lean`. -/

namespace Face

universe u

set_option linter.unusedSectionVars false

open Finset HardCase PathTheorem Pts
open TheoremD (Invs)
open Classical

-- use the classical instance for cosets everywhere, as in `Face/Count.lean`
attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {m : ℕ}

/-- The subgroup of the face. -/
abbrev EE (a c : G) : Subgroup G := Subgroup.closure ({a, c} : Set G)

/-- **The conditions (P1) and (P2).** `Free2` contains (P1): `D ∩ aDa = 1`, that is, two different
points lie on at most one common triple. `Z` is the set of points of the face `⟨a, c⟩`. -/
structure FaceSys [Fintype G] (a b c : G) (D : Subgroup G) (m : ℕ) (Z : Finset (G ⧸ D)) : Prop
    extends Free2 a b c D m where
  I : Invs a b c
  even : Even (orderOf (a * c))
  mem : ∀ p, p ∈ Z ↔ ∃ e ∈ EE a c, ((e : G) : G ⧸ D) = p
  side : ∀ g, 2 ≤ nZ (tri a b D) Z g → ∃ e ∈ EE a c, tri a b D g = tri a b D e
  out : ∀ p, p ∉ Z → ∀ g h, p ∈ tri a b D g → p ∈ tri a b D h → 1 ≤ nZ (tri a b D) Z g →
    1 ≤ nZ (tri a b D) Z h → tri a b D g = tri a b D h

lemma tri_mk (g : G) : ((g : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
lemma tri_mk_a (g : G) : ((g * a : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]
lemma tri_mk_ba (g : G) : ((g * b * a : G) : G ⧸ D) ∈ tri a b D g := by simp [tri]

section Free
variable [Fintype G] (H : Free2 a b c D m)
include H

/-- Two flags at the same point with the same triple. -/
lemma tri_inj {g h : G} (h1 : (g : G ⧸ D) = h) (h2 : tri a b D g = tri a b D h) :
    h = g ∨ h = g * b := by
  have hx : g⁻¹ * h ∈ D := QuotientGroup.eq.1 h1
  have h3 : ((h * a : G) : G ⧸ D) ∈ tri a b D g := h2 ▸ tri_mk_a h
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  simp only [tri, mem_insert, mem_singleton] at h3
  rcases h3 with h3 | h3 | h3
  · exact absurd (h1.symm.trans h3.symm) (H.ne1 h)
  · left
    have h4 := QuotientGroup.eq.1 h3.symm
    rw [mul_inv_rev, ia] at h4
    have := H.free _ hx (by simpa only [mul_assoc] using h4)
    exact (inv_mul_eq_one.1 this).symm
  · right
    have h4 := QuotientGroup.eq.1 h3.symm
    rw [mul_inv_rev, mul_inv_rev, ia, ib] at h4
    have := H.free (b * (g⁻¹ * h)) (D.mul_mem H.b_mem hx) (by simpa only [mul_assoc] using h4)
    rw [← mul_assoc, mul_eq_one_iff_inv_eq, mul_inv_rev, inv_inv, ib] at this
    exact this.symm

/-- Six flags have the same triple. -/
lemma six_flags (g : G) : 6 ≤ (univ.filter fun h => tri a b D h = tri a b D g).card := by
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact H.ne3 1 (by simp)
  have h1 : ∀ p ∈ tri a b D g,
      2 ≤ ((univ.filter fun h => tri a b D h = tri a b D g).filter fun h : G =>
        (h : G ⧸ D) = p).card := by
    intro p hp
    obtain ⟨h, rfl, hh⟩ := H.exists_flag hp
    refine one_lt_card.2 ⟨h, by simp [hh], h * b, ?_, fun e => hb1 (by simpa using e)⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨(H.tri_b h).trans hh, H.pb h⟩
  rw [card_eq_sum_card_fiberwise (f := fun h : G => (h : G ⧸ D)) (t := tri a b D g)
    fun h hh => ?_]
  · have := sum_le_sum h1
    rw [sum_const, H.tri_card] at this
    exact this
  · have := (mem_filter.1 (mem_coe.1 hh)).2
    rw [mem_coe, ← this]
    exact tri_mk h

lemma six_le_cod {x y : G ⧸ D} {g : G} (hx : x ∈ tri a b D g) (hy : y ∈ tri a b D g) :
    6 ≤ (univ.filter fun h => x ∈ tri a b D h ∧ y ∈ tri a b D h).card :=
  (six_flags H g).trans (card_le_card fun h hh => by
    have := (mem_filter.1 hh).2
    exact mem_filter.2 ⟨mem_univ _, by rwa [this], by rwa [this]⟩)

lemma cod_le' {x y : G ⧸ D} (h : x ≠ y) :
    (univ.filter fun h => x ∈ tri a b D h ∧ y ∈ tri a b D h).card ≤ 6 := by
  have := H.cod_le h
  unfold cod at this
  convert this

/-- Two different points lie on at most one triple. -/
lemma two_pts {x y : G ⧸ D} (hxy : x ≠ y) {g h : G} (hx : x ∈ tri a b D g) (hy : y ∈ tri a b D g)
    (hx' : x ∈ tri a b D h) (hy' : y ∈ tri a b D h) : tri a b D h = tri a b D g := by
  have h1 : (univ.filter fun h => tri a b D h = tri a b D g) =
      univ.filter fun h => x ∈ tri a b D h ∧ y ∈ tri a b D h := by
    refine eq_of_subset_of_card_le (fun h hh => ?_) ((cod_le' H hxy).trans (six_flags H g))
    have := (mem_filter.1 hh).2
    exact mem_filter.2 ⟨mem_univ _, by rwa [this], by rwa [this]⟩
  have h2 : h ∈ univ.filter fun h => x ∈ tri a b D h ∧ y ∈ tri a b D h :=
    mem_filter.2 ⟨mem_univ _, hx', hy'⟩
  rw [← h1] at h2
  exact (mem_filter.1 h2).2

end Free

namespace FaceSys
variable [Fintype G] {Z : Finset (G ⧸ D)} (H : FaceSys a b c D m Z)
include H

lemma cD : c ∈ D := by rw [H.D_eq]; exact Subgroup.subset_closure (by simp)

lemma I' : Invs b a c := ⟨H.I.b2, H.I.a2, H.I.c2, H.I.b1, H.I.a1, H.I.c1, H.I.ab.symm, H.I.bc, H.I.ac⟩

omit H in
lemma aE : a ∈ EE a c := Subgroup.subset_closure (by simp)
omit H in
lemma cE : c ∈ EE a c := Subgroup.subset_closure (by simp)

lemma memZ {e : G} (he : e ∈ EE a c) : ((e : G) : G ⧸ D) ∈ Z := (H.mem _).2 ⟨e, he, rfl⟩

/-- The third point of a side triple is not on the face, as `|ac|` is even. -/
lemma third {e : G} (he : e ∈ EE a c) : ((e * b * a : G) : G ⧸ D) ∉ Z := by
  intro h
  obtain ⟨f, hf, h1⟩ := (H.mem _).1 h
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  set g := e⁻¹ * f with hg
  have hgE : g ∈ EE a c := Subgroup.mul_mem _ (Subgroup.inv_mem _ he) hf
  have h2 : ((g : G) : G ⧸ D) = (b * a : G) := by
    have := congrArg (fun p => e⁻¹ • p) h1
    simpa only [smul_mk, mul_assoc, inv_mul_cancel_left] using this
  -- the reflection `a` fixes the point `baD`
  have h3 : ((a * g : G) : G ⧸ D) = (g : G) := by
    have h4 := congrArg (fun p => a • p) h2
    simp only [smul_mk] at h4
    rw [h4, h2, ← mul_assoc]
    have h5 := H.paba 1
    simpa only [one_mul] using h5
  have h4 : g⁻¹ * (a * g) ∈ D := QuotientGroup.eq.1 h3.symm
  have h5 : g⁻¹ * (a * g) ∈ EE a c :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ hgE) (Subgroup.mul_mem _ aE hgE)
  have hdih := dihedral H.I'
  have key : ∀ r ∈ Subgroup.zpowers (a * c), a * r = r * c → False := by
    rintro _ ⟨k, rfl⟩ h6
    simp only at h6
    have h7 : a * (a * c) ^ k * a = ((a * c) ^ k)⁻¹ := by
      have h8 : a * (a * c) * a⁻¹ = (a * c)⁻¹ := by
        rw [ia, mul_inv_rev, ia, ic, ← mul_assoc a a, H.a2, one_mul]
      have h9 : a * (a * c) ^ k * a⁻¹ = (a * (a * c) * a⁻¹) ^ k := (conj_zpow).symm
      rw [ia] at h9
      rw [h9]
      rw [ia] at h8
      rw [h8, inv_zpow]
    have h8 : (a * c) ^ k * (a * c) ^ k = a * c := by
      have h9 : (a * c) ^ k * c * a = ((a * c) ^ k)⁻¹ := by rw [← h6, h7]
      have h10 : (a * c) ^ k * ((a * c) ^ k * c * a) = 1 := by rw [h9, mul_inv_cancel]
      have h11 : (a * c) ^ k * (a * c) ^ k * (c * a) = 1 := by
        simpa only [mul_assoc] using h10
      rw [eq_inv_of_mul_eq_one_left h11, mul_inv_rev, ia, ic]
    have h9 : (a * c) ^ (k + k - 1) = 1 := by
      rw [zpow_sub, zpow_add, h8, zpow_one, mul_inv_cancel]
    have h10 := orderOf_dvd_iff_zpow_eq_one.2 h9
    obtain ⟨n, hn⟩ := H.even
    rw [hn] at h10
    obtain ⟨j, hj⟩ := h10
    push_cast at hj
    have : 2 * (n * j) = 2 * k - 1 := by linarith
    omega
  rcases (inter_two H.I H.cD H.free).2 _ h5 h4 with h6 | h6
  · exact H.I.a1 (by
      rw [inv_mul_eq_one] at h6
      exact mul_eq_right.1 h6.symm)
  · have h7 : a * g = g * c := by rw [← h6, mul_inv_cancel_left]
    rcases (hdih.2.2 g).1 hgE with h8 | h8
    · exact key g h8 h7
    · refine key _ h8 ?_
      rw [← mul_assoc, H.a2, one_mul, h7, mul_assoc, H.c2, mul_one]

lemma nZ_le (g : G) : nZ (tri a b D) Z g ≤ 2 := by
  by_contra h
  have h1 := card_filter_le (tri a b D g) (fun p => p ∈ Z)
  rw [H.tri_card] at h1
  unfold nZ at h
  have h2 : (tri a b D g).filter (fun p => p ∈ Z) = tri a b D g :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [H.tri_card]; omega)
  obtain ⟨e, he, h3⟩ := H.side g (by unfold nZ; omega)
  have h4 : ((e * b * a : G) : G ⧸ D) ∈ tri a b D g := h3 ▸ tri_mk_ba e
  rw [← h2] at h4
  exact H.third he (mem_filter.1 h4).2

/-- The flags of the face. -/
lemma memE {g : G} (h1 : (g : G ⧸ D) ∈ Z) (h2 : ((g * a : G) : G ⧸ D) ∈ Z) : g ∈ EE a c := by
  obtain ⟨e, he, h3⟩ := H.side g (one_lt_card.2 ⟨_, mem_filter.2 ⟨tri_mk g, h1⟩, _,
    mem_filter.2 ⟨tri_mk_a g, h2⟩, H.ne1 g⟩)
  have key : ∀ e ∈ EE a c, tri a b D g = tri a b D e → (e : G ⧸ D) = g → g ∈ EE a c := by
    intro e he h3 h4
    rcases tri_inj H.toFree2 h4 h3.symm with h | h
    · rwa [h]
    · exact absurd (h ▸ h2) (H.third he)
  have h4 : (g : G ⧸ D) ∈ tri a b D e := h3 ▸ tri_mk g
  simp only [tri, mem_insert, mem_singleton] at h4
  rcases h4 with h4 | h4 | h4
  · exact key e he h3 h4.symm
  · exact key (e * a) (Subgroup.mul_mem _ he aE) (h3.trans (H.tri_a e).symm) h4.symm
  · exact absurd (h4 ▸ h1) (H.third he)

lemma mem_iff (g : G) : g ∈ EE a c ↔ (g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Z :=
  ⟨fun h => ⟨H.memZ h, H.memZ (Subgroup.mul_mem _ h aE)⟩, fun h => H.memE h.1 h.2⟩

/-- There are `|ac|` side triples. -/
lemma card_side : (univ.filter fun g => 2 ≤ nZ (tri a b D) Z g).card = orderOf (a * c) * 6 := by
  have hE : (univ.filter fun g => g ∈ EE a c).card = 2 * orderOf (a * c) := by
    rw [← card_dihedral H.I', Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h1 : ∀ g, (if 2 ≤ nZ (tri a b D) Z g then 1 else 0) =
      (if g ∈ EE a c then 1 else 0) + (if g * b ∈ EE a c then 1 else 0) +
        if g * (a * b) ∈ EE a c then 1 else 0 := by
    intro g
    have h2 := H.nZ_le g
    have h3 : nZ (tri a b D) Z g = (if (g : G ⧸ D) ∈ Z then 1 else 0) +
        ((if ((g * a : G) : G ⧸ D) ∈ Z then 1 else 0) +
          if ((g * b * a : G) : G ⧸ D) ∈ Z then 1 else 0) := by
      have h0 : tri a b D g = {(g : G ⧸ D), ((g * a : G) : G ⧸ D), ((g * b * a : G) : G ⧸ D)} := by
        ext p; simp [tri]
      rw [nZ, card_filter, h0, sum_insert (by simp [H.ne1 g, H.ne2 g]), sum_pair (H.ne3 g)]
    have h4 : ((g * (a * b) : G) : G ⧸ D) = (g * a : G) := by rw [← mul_assoc, H.pb]
    have h5 : ((g * (a * b) * a : G) : G ⧸ D) = (g * b * a : G) := by
      rw [← mul_assoc g, H.paba]
    simp only [H.mem_iff, H.pb, h4, h5]
    rw [h3] at h2 ⊢
    by_cases x1 : (g : G ⧸ D) ∈ Z <;> by_cases x2 : ((g * a : G) : G ⧸ D) ∈ Z <;>
      by_cases x3 : ((g * b * a : G) : G ⧸ D) ∈ Z <;> simp [x1, x2, x3] at h2 ⊢
  have h6 : ∀ x : G, ∑ g, (if g * x ∈ EE a c then 1 else 0) =
      (univ.filter fun g => g ∈ EE a c).card := fun x => by
    rw [card_filter]
    exact Fintype.sum_equiv (Equiv.mulRight x) _ _ fun _ => rfl
  rw [card_filter, sum_congr rfl fun g _ => h1 g, sum_add_distrib, sum_add_distrib, h6, h6,
    ← card_filter, hE]
  ring

/-- **The abstract system.** -/
theorem toSys (hm : 4 ≤ m) (hl4 : 4 ≤ orderOf (a * c)) (hl : orderOf (a * c) ≤ m) :
    Sys (tri a b D) ((1 : G) : G ⧸ D) m (orderOf (a * c)) 6 Z where
  card3 := H.tri_card
  mpos := by omega
  six := by omega
  deg x _ := by
    have := H.deg_eq x
    rw [H.cardD] at this
    rw [show m * 6 = 3 * (2 * m) by ring]; convert this
  codeg x y _ _ h := by
    have := Nat.mul_le_mul_left (2 * m) (cod_le' H.toFree2 h)
    rwa [mul_assoc 2 m 6] at this
  cut A hA h3 := by
    have h4 : Z ⊆ Aᶜ := fun z hz => mem_compl.2 (hA z hz)
    have h5 := card_le_card h4
    have h6 := card_visited H.I H.cD H.free H.mem
    have h7 := H.toPts.cut_bound (by rw [H.deg_two_m]; omega) A h3 (by
      have h8 : 3 ≤ Aᶜ.card := by omega
      convert h8)
    rw [H.cardD] at h7
    unfold Pts.cr at h7
    rw [show m * 6 = 3 * (2 * m) by ring]; convert h7
  wpos := by norm_num
  mem := H.memZ (Subgroup.one_mem _)
  deg' x := by
    have := H.deg_eq x
    rw [H.cardD] at this
    rw [show m * 6 = 3 * (2 * m) by ring]; convert this
  cod x y h := cod_le' H.toFree2 h
  cod' x y _ t hx hy := six_le_cod H.toFree2 hx hy
  cardZ := card_visited H.I H.cD H.free H.mem
  le2 := H.nZ_le
  side := H.card_side
  out x hx := by
    by_cases h : ∃ g, x ∈ tri a b D g ∧ 1 ≤ nZ (tri a b D) Z g
    · obtain ⟨g, h1, h2⟩ := h
      obtain ⟨y, hy⟩ := card_pos.1 h2
      obtain ⟨hy, hyZ⟩ := mem_filter.1 hy
      refine (card_le_card fun h hh => ?_).trans (cod_le' H.toFree2 fun e : x = y => hx (e ▸ hyZ))
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hh
      have := H.out x hx g h h1 h3 h2 h4
      exact mem_filter.2 ⟨mem_univ _, h3, this ▸ hy⟩
    · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => h ⟨g, hg⟩)]
      omega
  hm := hm
  hl := hl

end FaceSys

end Face
