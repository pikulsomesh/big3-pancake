import EvenSparse.Pull
import ReflDense.Main

/-! The hexagons modulo `K₀` as lines on the points of `G`, with a good lift of each. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open OddOverlap (Ker)
open Reflection (BK Bd Cm Dirty Fl t2 u1 mem_of_map)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open ReflDense (geoL cut_hx two_lines two_hx)
open Dense (ColCommon)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- Common neighbours as a finite set. -/
lemma common_card {L : ℕ} (hL : ColCommon a D L) {p q : G ⧸ D} (h : Nb a D p q) :
    (univ.filter fun r => Nb a D p r ∧ Nb a D q r).card ≤ L := by
  have := hL p q h
  rwa [Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at this

/-- The number of special points. -/
lemma dirty_card (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (R : Wk a b c D χ g i neg) {L : ℕ}
    (hL : ColCommon a D L) : (univ.filter fun p => Dirty a b c D g i neg p).card ≤ 4 + 3 * L := by
  let C : Finset (G ⧸ D) := univ.filter fun r => Nb a D (g 0 : G ⧸ D) r ∧ Nb a D (g (0 + 1) : G ⧸ D) r
  have cC : C.card ≤ L := by
    obtain ⟨z, z1, z2⟩ := adj_P H R 0
    exact common_card hL ⟨z, z1, z2⟩
  have hC : ∀ p, Cm a b c D g i p → p ∈ C := fun p hp => mem_filter.2 ⟨mem_univ _,
    (hp 0).elim fun q hq => bk_nbr H xb xc R hq, (hp _).elim fun q hq => bk_nbr H xb xc R hq⟩
  have hF : ∀ x : ZMod 2 × (G ⧸ D), ∃ p, ∀ q, BK a b c D g i x.1 x.2 q → q = p := fun x => by
    by_cases h : ∃ p, BK a b c D g i x.1 x.2 p
    · obtain ⟨p, hp⟩ := h; exact ⟨p, fun q hq => bk_uniq H xb xc R hq hp⟩
    · exact ⟨x.2, fun q hq => absurd ⟨q, hq⟩ h⟩
  choose F hF using hF
  have h : (univ.filter fun p => Dirty a b c D g i neg p) ⊆
      (((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D)) ∪
        (univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D)) ∪
      (C ∪ ((univ : Finset (ZMod 2)) ×ˢ C).image F) := by
    intro p hp
    rcases (mem_filter.1 hp).2 with (⟨k, hk⟩ | ⟨k, -, hk⟩) | h1 | ⟨q, ⟨k, hk⟩, h1⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨k, mem_univ _, hk.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k, mem_univ _, hk.symm⟩))
    · exact mem_union_right _ (mem_union_left _ (hC p h1))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(k, q), mem_product.2 ⟨mem_univ _, hC q h1⟩,
        (hF (k, q) p hk.symm).symm⟩))
  have c2 : (univ : Finset (ZMod 2)).card = 2 := by simp [ZMod.card]
  have h1 := (card_le_card h).trans (card_union_le _ _)
  have h2 := card_union_le ((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D))
    ((univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D))
  have h3 := card_union_le C (((univ : Finset (ZMod 2)) ×ˢ C).image F)
  have h4 : ((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D)).card ≤ 2 := card_image_le.trans c2.le
  have h5 : ((univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D)).card ≤ 2 :=
    card_image_le.trans c2.le
  have h6 : (((univ : Finset (ZMod 2)) ×ˢ C).image F).card ≤ 2 * C.card := by
    refine card_image_le.trans ?_; rw [card_product, c2]
  omega

end

section
variable {G Q₀ : Type u} [Group G] [Group Q₀] [Fintype G] [Fintype Q₀] {a b c : G} {D : Subgroup G}
  {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ}

/-- The second quotient `Q₀ = G/K₀`. -/
structure Quo (a b c : G) (D : Subgroup G) (π₀ : G →* Q₀) (χ₀ : Q₀ →* ℤˣ) (ρ : G) (n : ℕ) : Prop where
  hπ : Function.Surjective π₀
  hK : π₀.ker ≤ D
  H : Pts (π₀ a) (π₀ b) (π₀ c) (D.map π₀)
  xb : χ₀ (π₀ b) = -1
  xc : χ₀ (π₀ c) = -1
  E : Fl (π₀ a) (π₀ b) (π₀ c) (D.map π₀) χ₀ (π₀ ρ) n
  hD : Nat.card (D.map π₀) = 2 * orderOf (π₀ c * π₀ b)

/-- The points of `G` on a hexagon of `Q₀`. -/
noncomputable def ptl (a b : G) (D : Subgroup G) (π₀ : G →* Q₀) (t : Hx (π₀ a) (π₀ b)) : Finset (G ⧸ D) :=
  univ.filter fun p => ∃ x : G, hx (π₀ a) (π₀ b) (π₀ x) = t ∧ (x : G ⧸ D) = p

variable (B : Quo a b c D π₀ χ₀ ρ n)
include B

lemma Quo.pt_iff {x y : G} : (x : G ⧸ D) = y ↔ (π₀ x : Q₀ ⧸ D.map π₀) = π₀ y := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  exact ⟨Subgroup.mem_map_of_mem π₀, mem_of_map B.hK⟩

lemma Quo.mem_ptl {x : G} {t : Hx (π₀ a) (π₀ b)} :
    (x : G ⧸ D) ∈ ptl a b D π₀ t ↔ (π₀ x : Q₀ ⧸ D.map π₀) ∈ trh (π₀ a) (π₀ b) (D.map π₀) t := by
  unfold ptl
  rw [mem_filter, mem_trh]
  constructor
  · rintro ⟨-, y, h1, h2⟩; exact ⟨π₀ y, h1, B.pt_iff.1 h2⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨y, rfl⟩ := B.hπ y
    exact ⟨mem_univ _, y, h1, B.pt_iff.2 h2⟩

lemma Quo.legs (e : G) (p : G ⧸ D) :
    p ∈ ptl a b D π₀ (hx (π₀ a) (π₀ b) (π₀ e)) ↔ ∃ u, Leg a b e u ∧ (u : G ⧸ D) = p := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  rw [B.mem_ptl, trh_hx B.H]
  simp only [tri, Finset.mem_insert, Finset.mem_singleton]
  rw [← map_mul, ← map_mul, ← map_mul, ← B.pt_iff, ← B.pt_iff, ← B.pt_iff]
  constructor
  · rintro (h | h | h)
    exacts [⟨_, Or.inl rfl, h.symm⟩, ⟨_, Or.inr (Or.inl rfl), h.symm⟩, ⟨_, Or.inr (Or.inr rfl), h.symm⟩]
  · rintro ⟨u, rfl | rfl | rfl, h⟩
    exacts [Or.inl h.symm, Or.inr (Or.inl h.symm), Or.inr (Or.inr h.symm)]

lemma Quo.deg (p : G ⧸ D) : (univ.filter fun t => p ∈ ptl a b D π₀ t).card = orderOf (π₀ c * π₀ b) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  rw [← deg_hx B.H B.xb B.xc (π₀ x : Q₀ ⧸ D.map π₀)]
  congr 1; ext t
  rw [mem_filter, mem_filter]
  exact and_congr_right fun _ => B.mem_ptl

lemma Quo.two (p q : G ⧸ D) (h : p ≠ q) :
    (univ.filter fun t => p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t).card ≤ 2 := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  refine le_trans (card_le_card fun t ht => ?_) (two_lines B.H B.E (p := (π₀ x : Q₀ ⧸ D.map π₀))
    (q := (π₀ y : Q₀ ⧸ D.map π₀)) fun h1 => h (B.pt_iff.2 h1))
  obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨mem_univ _, B.mem_ptl.1 h1, B.mem_ptl.1 h2⟩

lemma Quo.card3 (t : Hx (π₀ a) (π₀ b)) : (ptl a b D π₀ t).card = 3 := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) B.hπ B.hK
  rw [← (geoL B.H B.xb B.xc B.E).card3 t, ← card_image_of_injective _ φ.injective]
  congr 1; ext q
  obtain ⟨p, rfl⟩ := φ.surjective q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  rw [mem_image]
  constructor
  · rintro ⟨p, h1, h2⟩
    rw [φ.injective h2] at h1
    rw [show φ (Quotient.mk'' x) = _ from hφ x]; exact B.mem_ptl.1 h1
  · intro h; exact ⟨_, B.mem_ptl.2 (by rwa [← hφ]), rfl⟩

lemma Quo.cut (C : Finset (G ⧸ D)) (h1 : orderOf (π₀ c * π₀ b) ≤ 100 * C.card)
    (h2 : orderOf (π₀ c * π₀ b) ≤ 100 * Cᶜ.card) : orderOf (π₀ c * π₀ b) * orderOf (π₀ c * π₀ b) ≤
      200 * (univ.filter fun t => (∃ p ∈ ptl a b D π₀ t, p ∈ C) ∧ ∃ p ∈ ptl a b D π₀ t, p ∉ C).card := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) B.hπ B.hK
  have hc : (C.image φ)ᶜ = Cᶜ.image φ := by
    ext q
    obtain ⟨p, rfl⟩ := φ.surjective q
    simp only [mem_compl, mem_image, φ.apply_eq_iff_eq, exists_eq_right]
  have := cut_hx B.H B.E B.hD (C.image φ) (by rwa [card_image_of_injective _ φ.injective])
    (by rw [hc]; rwa [card_image_of_injective _ φ.injective])
  refine this.trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
  obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 ht
  obtain ⟨p, rfl⟩ := φ.surjective p
  obtain ⟨q, rfl⟩ := φ.surjective q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  refine mem_filter.2 ⟨mem_univ _, ⟨_, B.mem_ptl.2 (by rw [← hφ]; exact p1), ?_⟩, _,
    B.mem_ptl.2 (by rw [← hφ]; exact q1), fun h => q2 (mem_image_of_mem _ h)⟩
  obtain ⟨z, z1, z2⟩ := mem_image.1 p2
  exact φ.injective z2 ▸ z1

lemma Quo.nb_iff {p q : G ⧸ D} : Nb a D p q ↔ p ≠ q ∧ ∃ t, p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t := by
  constructor
  · rintro ⟨x, rfl, rfl⟩
    refine ⟨fun h => ?_, hx (π₀ a) (π₀ b) (π₀ x), (B.legs x _).2 ⟨_, Or.inl rfl, rfl⟩,
      (B.legs x _).2 ⟨_, Or.inr (Or.inl rfl), rfl⟩⟩
    rw [B.pt_iff, map_mul] at h
    exact B.H.ne1 _ h
  · rintro ⟨h, t, h1, h2⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨z, z1, z2⟩ := nb_of_on B.H (fun h3 => h (B.pt_iff.2 h3)) (mem_trh.1 (B.mem_ptl.1 h1))
      (mem_trh.1 (B.mem_ptl.1 h2))
    obtain ⟨z, rfl⟩ := B.hπ z
    exact ⟨z, B.pt_iff.2 z1, B.pt_iff.2 (by rw [map_mul]; exact z2)⟩

/-- The number of neighbours. -/
lemma Quo.nbrs (p : G ⧸ D) : orderOf (π₀ c * π₀ b) ≤ (univ.filter fun q => Nb a D p q).card ∧
    (univ.filter fun q => Nb a D p q).card ≤ 3 * orderOf (π₀ c * π₀ b) := by
  constructor
  · have := card_mul_le_card_mul (s := univ.filter fun t => p ∈ ptl a b D π₀ t)
      (t := univ.filter fun q => Nb a D p q) (fun t q => q ∈ ptl a b D π₀ t) (m := 2) (n := 2)
      (fun t ht => by
        have h1 := (mem_filter.1 ht).2
        have h2 := card_erase_of_mem h1
        rw [B.card3] at h2
        rw [show 2 = 3 - 1 from rfl, ← h2]
        refine card_le_card fun q hq => ?_
        obtain ⟨h3, h4⟩ := mem_erase.1 hq
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, B.nb_iff.2 ⟨h3.symm, t, h1, h4⟩⟩, h4⟩)
      (fun q hq => by
        have h1 := (B.nb_iff.1 (mem_filter.1 hq).2).1
        refine le_trans (card_le_card fun t ht => ?_) (B.two p q h1)
        obtain ⟨h2, h3⟩ := mem_filter.1 ht
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h2).2, h3⟩)
    rw [B.deg] at this
    omega
  · have h : (univ.filter fun q => Nb a D p q) ⊆
        (univ.filter fun t => p ∈ ptl a b D π₀ t).biUnion fun t => ptl a b D π₀ t := fun q hq => by
      obtain ⟨-, t, h1, h2⟩ := B.nb_iff.1 (mem_filter.1 hq).2
      exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
    refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ 3 fun t _ =>
      (B.card3 t).le).trans ?_))
    rw [B.deg, smul_eq_mul, mul_comm]

/-- There are many points. -/
lemma Quo.big {L : ℕ} (hL : ColCommon a D L) :
    3 * orderOf (π₀ c * π₀ b) ≤ Fintype.card (G ⧸ D) + 3 * L := by
  set N : G ⧸ D → Finset (G ⧸ D) := fun p => univ.filter fun q => Nb a D p q with hN
  have h1 : Nb a D ((1 : G) : G ⧸ D) ((1 * a : G) : G ⧸ D) := ⟨1, rfl, rfl⟩
  have h2 : Nb a D ((1 : G) : G ⧸ D) ((1 * b * a : G) : G ⧸ D) := by
    refine B.nb_iff.2 ⟨fun h => ?_, hx (π₀ a) (π₀ b) (π₀ 1), (B.legs _ _).2 ⟨_, Or.inl rfl, rfl⟩,
      (B.legs _ _).2 ⟨_, Or.inr (Or.inr rfl), rfl⟩⟩
    rw [B.pt_iff, map_mul, map_mul] at h; exact B.H.ne2 _ h
  have h3 : Nb a D ((1 * a : G) : G ⧸ D) ((1 * b * a : G) : G ⧸ D) := by
    refine B.nb_iff.2 ⟨fun h => ?_, hx (π₀ a) (π₀ b) (π₀ 1), (B.legs _ _).2 ⟨_, Or.inr (Or.inl rfl), rfl⟩,
      (B.legs _ _).2 ⟨_, Or.inr (Or.inr rfl), rfl⟩⟩
    rw [B.pt_iff, map_mul, map_mul, map_mul] at h; exact B.H.ne3 _ h
  have key : ∀ {p q}, Nb a D p q → (N p ∩ N q).card ≤ L := fun {p q} h => by
    rw [hN]; simp only
    rw [← filter_and]; exact common_card hL h
  have k1 := key h1
  have k2 := key h2
  have k3 := key h3
  have n1 := (B.nbrs ((1 : G) : G ⧸ D)).1
  have n2 := (B.nbrs ((1 * a : G) : G ⧸ D)).1
  have n3 := (B.nbrs ((1 * b * a : G) : G ⧸ D)).1
  have u1 := card_union_add_card_inter (N ((1 : G) : G ⧸ D)) (N ((1 * a : G) : G ⧸ D))
  have u2 := card_union_add_card_inter (N ((1 : G) : G ⧸ D) ∪ N ((1 * a : G) : G ⧸ D)) (N ((1 * b * a : G) : G ⧸ D))
  have u3 : ((N ((1 : G) : G ⧸ D) ∪ N ((1 * a : G) : G ⧸ D)) ∩ N ((1 * b * a : G) : G ⧸ D)).card ≤ L + L := by
    rw [union_inter_distrib_right]
    exact (card_union_le _ _).trans (Nat.add_le_add k2 k3)
  have u4 := card_le_univ (N ((1 : G) : G ⧸ D) ∪ N ((1 * a : G) : G ⧸ D) ∪ N ((1 * b * a : G) : G ⧸ D))
  simp only [hN] at *
  omega

/-- Lines with all points next to `P_0` or `P_1`. -/
lemma Quo.few {L : ℕ} (hL : ColCommon a D L) (P : ZMod 2 → G ⧸ D) :
    (univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, Nb a D (P k) q).card ≤
      12 * L * orderOf (π₀ c * π₀ b) := by
  set M := orderOf (π₀ c * π₀ b)
  have h : (univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, Nb a D (P k) q) ⊆
      (univ : Finset (ZMod 2)).biUnion fun k => (univ.filter fun p => Nb a D (P k) p).biUnion fun p =>
        (univ.filter fun q => Nb a D (P k) q ∧ Nb a D p q).biUnion fun q =>
          univ.filter fun t => p ≠ q ∧ p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t := by
    intro t ht
    have ht := (mem_filter.1 ht).2
    obtain ⟨x, y, z, h1, h2, h3, e⟩ := card_eq_three.1 (B.card3 t)
    have mx : x ∈ ptl a b D π₀ t := by rw [e]; simp
    have my : y ∈ ptl a b D π₀ t := by rw [e]; simp
    have mz : z ∈ ptl a b D π₀ t := by rw [e]; simp
    obtain ⟨k, hk⟩ := ht x mx
    obtain ⟨l, hl⟩ := ht y my
    obtain ⟨o, ho⟩ := ht z mz
    have key : ∀ k p q, p ≠ q → p ∈ ptl a b D π₀ t → q ∈ ptl a b D π₀ t → Nb a D (P k) p → Nb a D (P k) q →
        t ∈ (univ : Finset (ZMod 2)).biUnion fun k => (univ.filter fun p => Nb a D (P k) p).biUnion fun p =>
          (univ.filter fun q => Nb a D (P k) q ∧ Nb a D p q).biUnion fun q =>
            univ.filter fun t => p ≠ q ∧ p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t := fun k p q hne hp hq h4 h5 =>
      mem_biUnion.2 ⟨k, mem_univ _, mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h4⟩, mem_biUnion.2 ⟨q,
        mem_filter.2 ⟨mem_univ _, h5, B.nb_iff.2 ⟨hne, t, hp, hq⟩⟩, mem_filter.2 ⟨mem_univ _, hne, hp, hq⟩⟩⟩⟩
    have pig : k = l ∨ k = o ∨ l = o := (by decide : ∀ k l o : ZMod 2, k = l ∨ k = o ∨ l = o) k l o
    rcases pig with rfl | rfl | rfl
    exacts [key _ x y h1 mx my hk hl, key _ x z h2 mx mz hk ho, key _ y z h3 my mz hl ho]
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (6 * L * M) fun k _ => ?_).trans ?_))
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2 * L) fun p hp => ?_).trans ?_)
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq => ?_).trans ?_)
      · by_cases hne : p = q
        · simp [hne]
        · exact (card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩).trans (B.two p q hne)
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (common_card hL (mem_filter.1 hp).2)
    · rw [smul_eq_mul]
      refine (Nat.mul_le_mul_right _ (B.nbrs (P k)).2).trans (le_of_eq (by ring))
  · rw [card_univ, ZMod.card, smul_eq_mul]; exact le_of_eq (by ring)

end

end EvenSparse
