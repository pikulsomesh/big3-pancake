import OrderSix.Large
import FaceSmall.Main

/-! The ring of points of the face `⟨a, c⟩` in a group (`lovasz/order6/ORDER6.md`, section 5). -/

namespace OrderSix

universe u

open Finset HardCase PathTheorem
open HardCase.Pts (cod cod_smul)
open TheoremD (Invs)
open Face (nZ FF zz n1 cr)
open FaceAny (Arc arcTr)
open FaceSmall (unit blocked)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {n l : ℕ}

/-- `D` has order `2n` and meets `aDa` in 1. The face `⟨a, c⟩` has `l` points, only consecutive ones are
neighbours, and no point outside the face is on two blocked triples. -/
structure FaceG (a b c : G) (D : Subgroup G) (n l : ℕ) : Prop extends Free2 a b c D n where
  I : Invs a b c
  order : orderOf (a * c) = l
  hn : 5 ≤ n
  hl : 6 ≤ l
  hln : l + 2 ≤ 2 * n
  even : Even l
  nbr : ∀ y ∈ D, ∀ e ∈ Subgroup.closure ({a, c} : Set G), ((y * a : G) : G ⧸ D) = (e : G) → y = 1 ∨ y = c
  third : ∀ r ∈ Subgroup.zpowers (a * c), a * b * r * b * a ∈ D → r = 1

variable [Fintype G]

/-- the points of the face -/
noncomputable def ring (a c : G) (D : Subgroup G) : Finset (G ⧸ D) :=
  univ.filter fun p => ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p

lemma mem_ring {p : G ⧸ D} :
    p ∈ ring a c D ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p := by simp [ring]

variable (H : FaceG a b c D n l)
include H

omit [Fintype G] in
lemma FaceG.swap : Invs b a c :=
  ⟨H.I.b2, H.I.a2, H.I.c2, H.I.b1, H.I.a1, H.I.c1, H.I.ab.symm, H.I.bc, H.I.ac⟩

lemma FaceG.card_ring : (ring a c D).card = l := by
  rw [← H.order]
  exact FaceAny.card_visited H.I H.c_mem (inter_two H.I H.c_mem H.free).1 fun p => mem_ring

lemma FaceG.unit_eq : unit a D = 6 := by
  have h := FaceSmall.unit_mul (a := a) (D := D)
  have := H.hn
  rw [H.deg_two_m, H.cardD] at h
  exact (Nat.eq_of_mul_eq_mul_left (show 0 < 2 * n by omega) (by linarith)).symm

lemma FaceG.deg (p : G ⧸ D) : (univ.filter fun g => p ∈ tri a b D g).card = n * 6 := by
  have h := H.deg_eq p
  rw [H.cardD, show 3 * (2 * n) = n * 6 by ring] at h
  rw [← h]; congr!

/-- common flags of two points -/
noncomputable def cd (a b : G) (D : Subgroup G) (p q : G ⧸ D) : ℕ :=
  (univ.filter fun g => p ∈ tri a b D g ∧ q ∈ tri a b D g).card

omit H in
lemma cd_eq (p q : G ⧸ D) : cd a b D p q = cod a b D p q := by unfold cd cod; congr!

lemma FaceG.cod_arc {p q : G ⧸ D} (h : Arc a D p q) : cd a b D p q = 6 := by
  rw [cd_eq]
  obtain ⟨g, rfl, rfl⟩ := h
  rw [FaceSmall.cod_eq H.toPts, H.unit_eq]

lemma FaceG.cod_not {p q : G ⧸ D} (hne : p ≠ q) (h : ¬ Arc a D p q) : cd a b D p q = 0 := by
  rw [cd, card_eq_zero, filter_eq_empty_iff]
  rintro g - ⟨h1, h2⟩
  exact h (FaceSmall.arc_of_tri H.toPts h1 h2 hne)

omit [Fintype G] in
/-- the neighbours of a point of the face on the face -/
lemma FaceG.ends {e : G} (he : e ∈ Subgroup.closure ({a, c} : Set G)) {g : G}
    (h : (g : G ⧸ D) = (e : G)) (h' : ∃ f ∈ Subgroup.closure ({a, c} : Set G), ((f : G) : G ⧸ D) = (g * a : G)) :
    g = e ∨ g = e * c := by
  obtain ⟨f, hf, h'⟩ := h'
  have h1 := H.nbr (e⁻¹ * g) (QuotientGroup.eq.1 h.symm) (e⁻¹ * f)
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ he) hf) (by
      have := congrArg (fun p => e⁻¹ • p) h'
      simpa only [Pts.smul_mk, mul_assoc] using this.symm)
  rcases h1 with h1 | h1
  · left; exact (inv_mul_eq_one.1 h1).symm
  · right; rw [← h1, mul_inv_cancel_left]

omit [Fintype G] H in
lemma a_mem_E : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
omit [Fintype G] H in
lemma c_mem_E : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)

/-- the two neighbours of a point of the ring -/
lemma FaceG.two {e : G} (he : e ∈ Subgroup.closure ({a, c} : Set G)) :
    ((ring a c D).filter fun q => Arc a D (e : G) q) = {((e * a : G) : G ⧸ D), ((e * c * a : G) : G ⧸ D)} := by
  ext q
  rw [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, g, h2, rfl⟩
    rcases H.ends he h2 (mem_ring.1 h1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mem_ring.2 ⟨_, Subgroup.mul_mem _ he a_mem_E, rfl⟩, e, rfl, rfl⟩
    · exact ⟨mem_ring.2 ⟨_, Subgroup.mul_mem _ (Subgroup.mul_mem _ he c_mem_E) a_mem_E, rfl⟩, e * c,
        QuotientGroup.mk_mul_of_mem e H.c_mem, rfl⟩

lemma FaceG.two_card {p : G ⧸ D} (hp : p ∈ ring a c D) :
    ((ring a c D).filter fun q => Arc a D p q).card = 2 := by
  obtain ⟨e, he, rfl⟩ := mem_ring.1 hp
  rw [H.two he, card_pair]
  intro h
  have h1 := QuotientGroup.eq.1 h
  have h2 : (e * a)⁻¹ * (e * c * a) = a * c * a := by
    have := H.I.a2
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left this]; group
  rw [h2] at h1
  exact H.I.c1 (H.free c H.c_mem h1)

/-- The number of blocked triples. -/
lemma FaceG.few : zz (tri a b D) (ring a c D) (ring a c D)ᶜ ≤ l * 6 := by
  have h1 := FaceSmall.blocked_le H.toPts (Z := ring a c D) fun p => mem_ring
  have h0 : ((1 : G) : G ⧸ D) ∈ ring a c D := mem_ring.2 ⟨1, Subgroup.one_mem _, rfl⟩
  rw [← FaceSmall.card_face_nbrs (Z := ring a c D) (fun p => mem_ring) h0, H.two_card h0, H.card_ring,
    H.unit_eq] at h1
  refine le_trans (card_le_card fun g hg => ?_) (show blocked a b D (ring a c D) ≤ l * 6 by omega)
  obtain ⟨-, h1, x, hx, hxZ⟩ := mem_filter.1 hg
  refine mem_filter.2 ⟨mem_univ _, le_antisymm ?_ h1⟩
  have h2 : (tri a b D g).filter (fun p => p ∈ ring a c D) ⊂ tri a b D g :=
    filter_ssubset.2 ⟨x, hx, mem_compl.1 hxZ⟩
  have := card_lt_card h2
  rw [H.tri_card] at this
  omega

/-- The edges between the ring and the other points. -/
lemma FaceG.zeta : n1 (tri a b D) (ring a c D) (ring a c D)ᶜ + 2 * zz (tri a b D) (ring a c D) (ring a c D)ᶜ +
    2 * (l * 6) ≤ 2 * (l * (n * 6)) := by
  have hB : ∀ z ∈ ring a c D, z ∉ (ring a c D)ᶜ := fun z hz h => (mem_compl.1 h) hz
  have h1 : ∑ t, nZ (tri a b D) (ring a c D) t = l * (n * 6) := by
    rw [← H.card_ring, ← smul_eq_mul, ← sum_const, sum_congr rfl fun z _ =>
      (H.deg z).symm]
    simp only [FaceSmall.nZ_eq, FaceSmall.inc_sum, card_filter]
    exact sum_comm
  have h2 : 2 * (l * 6) ≤ ∑ t, nZ (tri a b D) (ring a c D) t * (nZ (tri a b D) (ring a c D) t - 1) := by
    have h3 : ∑ z ∈ ring a c D, ∑ y ∈ (ring a c D).filter (fun y => Arc a D z y), cd a b D z y =
        2 * (l * 6) := by
      rw [sum_congr rfl fun z hz => (sum_congr rfl fun y hy => H.cod_arc (mem_filter.1 hy).2).trans
        (by rw [sum_const, H.two_card hz]), sum_const, H.card_ring]
      simp only [smul_eq_mul]; ring
    rw [← h3]
    simp only [cd, card_filter]
    rw [sum_congr rfl fun z _ => sum_comm, sum_comm]
    refine sum_le_sum fun t _ => ?_
    have h4 : ∀ z ∈ ring a c D, ∑ y ∈ (ring a c D).filter (fun y => Arc a D z y),
        (if z ∈ tri a b D t ∧ y ∈ tri a b D t then 1 else 0) ≤
        if z ∈ tri a b D t then nZ (tri a b D) (ring a c D) t - 1 else 0 := by
      intro z hz
      split_ifs with h
      swap
      · simp [h]
      simp only [h, true_and]
      rw [← card_filter, nZ, ← card_erase_of_mem (mem_filter.2 ⟨h, hz⟩ :
        z ∈ (tri a b D t).filter fun x => x ∈ ring a c D)]
      refine card_le_card fun y hy => ?_
      obtain ⟨h5, h6⟩ := mem_filter.1 hy
      obtain ⟨h5, h7⟩ := mem_filter.1 h5
      exact mem_erase.2 ⟨fun h => (arcTr H.toPts).irr _ (h ▸ h7), mem_filter.2 ⟨h6, h5⟩⟩
    refine (sum_le_sum h4).trans (le_of_eq ?_)
    rw [← sum_filter, sum_const, smul_eq_mul]
    congr 1
    rw [FaceSmall.nZ_eq, FaceSmall.inc_sum, card_filter]
  rw [FaceSmall.zz_inc H.tri_card _ hB, n1, ← h1, mul_sum, mul_sum, ← sum_add_distrib]
  refine (Nat.add_le_add_left h2 _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  have h := FaceSmall.split3 H.tri_card _ hB t
  have h2 : ((tri a b D t).filter fun x => x ∉ (ring a c D)ᶜ ∧ x ∉ ring a c D).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ h => h.1 (mem_compl.2 h.2))
  change (if nZ (tri a b D) (ring a c D) t = 1 then FaceSmall.inc (tri a b D) (ring a c D)ᶜ t else 0) + _ + _ ≤ _
  generalize nZ (tri a b D) (ring a c D) t = q at *
  have : q ≤ 3 := by omega
  interval_cases q <;> simp <;> omega

/-- A point outside the ring is on at most one blocked triple. -/
lemma FaceG.one {x : G ⧸ D} (hx : x ∉ ring a c D) :
    (univ.filter fun g => x ∈ tri a b D g ∧ 2 ≤ nZ (tri a b D) (ring a c D) g).card ≤ 6 := by
  set Z := ring a c D with hZ
  let P : Finset G := univ.filter fun g =>
    ((g * b * a : G) : G ⧸ D) = x ∧ (g : G ⧸ D) ∈ Z ∧ ((g * a : G) : G ⧸ D) ∈ Z
  have hbad : ∀ g, x ∈ tri a b D g → 2 ≤ nZ (tri a b D) Z g → ∀ q ∈ tri a b D g, q ≠ x → q ∈ Z := by
    intro g h1 h2 q hq hne
    by_contra hqZ
    have h3 : (tri a b D g).filter (fun p => p ∈ Z) ⊆ ((tri a b D g).erase x).erase q := by
      intro y hy
      obtain ⟨h4, h5⟩ := mem_filter.1 hy
      exact mem_erase.2 ⟨fun h => hqZ (h ▸ h5), mem_erase.2 ⟨fun h => hx (h ▸ h5), h4⟩⟩
    have h4 := card_le_card h3
    rw [card_erase_of_mem (mem_erase.2 ⟨hne, hq⟩), card_erase_of_mem h1, H.tri_card] at h4
    unfold nZ at h2
    omega
  have hP : ∀ g, x = ((g * b * a : G) : G ⧸ D) → 2 ≤ nZ (tri a b D) Z g → g ∈ P := by
    intro g h1 h2
    have h3 : x ∈ tri a b D g := by rw [h1]; simp [tri]
    refine mem_filter.2 ⟨mem_univ _, h1.symm, ?_, ?_⟩
    · exact hbad g h3 h2 _ (by simp [tri]) (by rw [h1]; exact H.ne2 g)
    · exact hbad g h3 h2 _ (by simp [tri]) (by rw [h1]; exact H.ne3 g)
  have hnZ : ∀ g h, tri a b D g = tri a b D h → nZ (tri a b D) Z g = nZ (tri a b D) Z h :=
    fun g h e => by unfold nZ; rw [e]
  have hsub : (univ.filter fun g => x ∈ tri a b D g ∧ 2 ≤ nZ (tri a b D) Z g) ⊆
      P ∪ P.image (fun g => g * (a * b)⁻¹) ∪ P.image (fun g => g * b⁻¹) := by
    intro g hg
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    have h3 := h1
    simp only [tri, mem_insert, mem_singleton] at h3
    simp only [mem_union, mem_image]
    rcases h3 with h3 | h3 | h3
    · refine Or.inl (Or.inr ⟨g * a * b, hP _ ?_ ?_, by group⟩)
      · rw [H.bb, H.aa]; exact h3
      · rwa [hnZ _ g (by rw [H.tri_b, H.tri_a])]
    · refine Or.inr ⟨g * b, hP _ ?_ ?_, by group⟩
      · rw [H.bb]; exact h3
      · rwa [hnZ _ g (H.tri_b g)]
    · exact Or.inl (Or.inl (hP g h3 h2))
  have hPE : ∀ g ∈ P, g ∈ Subgroup.closure ({a, c} : Set G) := by
    intro g hg
    obtain ⟨-, -, h1, h2⟩ := mem_filter.1 hg
    obtain ⟨e, he, h1⟩ := mem_ring.1 h1
    rcases H.ends he h1.symm (mem_ring.1 h2) with rfl | rfl
    · exact he
    · exact Subgroup.mul_mem _ he c_mem_E
  have hP2 : P.card ≤ 2 := by
    rcases P.eq_empty_or_nonempty with h | ⟨g, hg⟩
    · rw [h]; simp
    refine (card_le_card (t := {g, g * a}) fun g' hg' => ?_).trans (card_insert_le _ _)
    have h1 : g⁻¹ * g' ∈ Subgroup.closure ({a, c} : Set G) :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (hPE g hg)) (hPE g' hg')
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
    have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
    have h2 : a * b * (g⁻¹ * g') * b * a ∈ D := by
      have := QuotientGroup.eq.1 ((mem_filter.1 hg).2.1.trans (mem_filter.1 hg').2.1.symm)
      rw [mul_inv_rev, mul_inv_rev, ia, ib] at this
      simpa only [mul_assoc] using this
    rw [mem_insert, mem_singleton]
    rcases ((dihedral H.swap).2.2 _).1 h1 with h3 | h3
    · left; exact (inv_mul_eq_one.1 (H.third _ h3 h2)).symm
    · right
      -- `r a` with a rotation `r`
      set h := g⁻¹ * g' with hh
      have h4 : h * a ∈ Subgroup.zpowers (a * c) := by
        have := (dihedral H.swap).2.1 _ h3
        rwa [← mul_assoc a a, H.a2, one_mul] at this
      have h5 : a * b * (h * a) * b * a ∈ D := by
        have h6 : a * b * (h * a) * b * a = a * b * h * b * a * b := by
          have := H.braid
          calc a * b * (h * a) * b * a = a * b * h * (a * b * a) := by group
            _ = _ := by rw [this]; group
        rw [h6]; exact D.mul_mem h2 H.b_mem
      have h7 := H.third _ h4 h5
      have h8 : h = a := by rw [← ia]; exact eq_inv_of_mul_eq_one_left h7
      rw [← h8, hh, mul_inv_cancel_left]
  have h1 := card_le_card hsub
  have h2 := card_union_le (P ∪ P.image (fun g => g * (a * b)⁻¹)) (P.image (fun g => g * b⁻¹))
  have h3 := card_union_le P (P.image (fun g => g * (a * b)⁻¹))
  have h4 := card_image_le (s := P) (f := fun g => g * (a * b)⁻¹)
  have h5 := card_image_le (s := P) (f := fun g => g * b⁻¹)
  omega

end OrderSix
