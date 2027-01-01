import Straight.Cut
import ExplodeSharp.Eight
import ExplodeSharp.Small
import ExplodeSharp.Twelve

/-! The circles that are left when the links of one point `P₀` are left out (`STRAIGHT.md`, sections 1
and 3): the points that are not on a hexagon with `P₀`, and for each hexagon of `P₀` its two other
points together. The free hexagons are triples of these vertices. The counts are those of
`Explode/Tree.lean` and `ExplodeSharp/Tree.lean`. -/

namespace Straight

universe u

open Finset HardCase ExplodeSharp
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q]

/-- `p, q` are the two other points of a hexagon at `P₀`. -/
def Pr (Z : Hexes E) (pt : E → Q) (P₀ p q : Q) : Prop :=
  ∃ x, pt x = P₀ ∧ p = pt (Z.α x) ∧ q = pt (Z.β x)

/-- The points of the vertex of `p`. -/
noncomputable def cls (Z : Hexes E) (pt : E → Q) (P₀ p : Q) : Finset Q :=
  univ.filter fun q => q = p ∨ Pr Z pt P₀ p q

/-- The vertices: the points other than `P₀`, with pairs merged. -/
@[ext] structure VV (Z : Hexes E) (pt : E → Q) (P₀ : Q) : Type u where
  /-- the points of the vertex -/
  pts : Finset Q
  ex : ∃ p, p ≠ P₀ ∧ pts = cls Z pt P₀ p

/-- The vertices of free hexagons. -/
@[ext] structure TT (Z : Hexes E) (pt : E → Q) (P₀ : Q) : Type u where
  /-- the vertex of the hexagon -/
  fl : E
  out : P₀ ∉ tri Z pt fl

variable {Z : Hexes E} {pt : E → Q} {P₀ : Q}

noncomputable instance : Fintype (VV Z pt P₀) :=
  @Fintype.ofFinite _ (Finite.of_injective VV.pts fun _ _ h => VV.ext h)

noncomputable instance : Fintype (TT Z pt P₀) :=
  @Fintype.ofFinite _ (Finite.of_injective TT.fl fun _ _ h => TT.ext h)

/-- The vertices of a free hexagon. -/
noncomputable def tv (t : TT Z pt P₀) : Finset (VV Z pt P₀) :=
  univ.filter fun A => ∃ p ∈ tri Z pt t.1, p ∈ A.1

/-- the number of points of a vertex -/
def ww (A : VV Z pt P₀) : ℕ := A.1.card

lemma mem_cls {p q : Q} : q ∈ cls Z pt P₀ p ↔ q = p ∨ Pr Z pt P₀ p q := by simp [cls]

lemma mem_cls_self (p : Q) : p ∈ cls Z pt P₀ p := mem_cls.2 (Or.inl rfl)

lemma cardT (P : E → Prop) (i : DecidablePred fun t : TT Z pt P₀ => P t.1)
    (j : DecidablePred fun g : E => P₀ ∉ tri Z pt g ∧ P g) :
    (@filter _ _ i univ).card = (@filter _ _ j univ).card :=
  card_bij (fun t _ => t.1) (fun t ht => mem_filter.2 ⟨mem_univ _, t.2, (mem_filter.1 ht).2⟩)
    (fun _ _ _ _ h => TT.ext h)
    fun g hg => ⟨⟨g, (mem_filter.1 hg).2.1⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hg).2.2⟩, rfl⟩

section
variable {n : ℕ} (H : PS Z pt n)
include H

lemma Pr.symm {p q : Q} (h : Pr Z pt P₀ p q) : Pr Z pt P₀ q p := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  exact ⟨Z.o x, (H.po x).trans hx, (H.pαo x).symm, (H.pβo x).symm⟩

lemma Pr.ne {p q : Q} (h : Pr Z pt P₀ p q) : p ≠ q ∧ p ≠ P₀ := by
  obtain ⟨x, rfl, rfl, rfl⟩ := h
  exact ⟨H.pαβ x, H.pα x⟩

omit H in
lemma Pr.exTri {p q : Q} (h : Pr Z pt P₀ p q) : ∃ g, tri Z pt g = {P₀, p, q} := by
  obtain ⟨x, rfl, rfl, rfl⟩ := h
  exact ⟨x, rfl⟩

lemma Pr.unique {p q q' : Q} (h : Pr Z pt P₀ p q) (h' : Pr Z pt P₀ p q') : q = q' := by
  obtain ⟨x, hx, rfl, rfl⟩ := h
  obtain ⟨y, hy, h1, rfl⟩ := h'
  rw [H.one x y (hx.trans hy.symm) h1]

/-- A hexagon with both points of a pair contains `P₀`. -/
lemma Pr.one_mem {p q : Q} (h : Pr Z pt P₀ p q) {g : E} (hp : p ∈ tri Z pt g)
    (hq : q ∈ tri Z pt g) : P₀ ∈ tri Z pt g := by
  obtain ⟨g', hg'⟩ := h.exTri
  rw [H.tri_unique (y := g') (h.ne H).1 hp hq (by simp [hg']) (by simp [hg']), hg']; simp

lemma cls_eq {p q : Q} (h : q ∈ cls Z pt P₀ p) : cls Z pt P₀ q = cls Z pt P₀ p := by
  rcases mem_cls.1 h with rfl | h
  · rfl
  ext r
  rw [mem_cls, mem_cls]
  constructor
  · rintro (rfl | h')
    · exact Or.inr h
    · exact Or.inl (h'.unique H (h.symm H))
  · rintro (rfl | h')
    · exact Or.inr (h.symm H)
    · exact Or.inl (h'.unique H h)

lemma mem_V {A : VV Z pt P₀} {q : Q} (h : q ∈ A.1) : q ≠ P₀ ∧ A.1 = cls Z pt P₀ q := by
  obtain ⟨A, p, hp, rfl⟩ := A
  refine ⟨?_, (cls_eq H h).symm⟩
  rcases mem_cls.1 h with rfl | h
  · exact hp
  · exact ((h.symm H).ne H).2

lemma V_eq {A B : VV Z pt P₀} {q : Q} (h : q ∈ A.1) (h' : q ∈ B.1) : A = B :=
  VV.ext ((mem_V H h).2.trans (mem_V H h').2.symm)

omit H in
lemma V_nonempty (A : VV Z pt P₀) : ∃ p, p ∈ A.1 := by
  obtain ⟨A, p, hp, rfl⟩ := A
  exact ⟨p, mem_cls_self p⟩

/-- A vertex is one point that is not a neighbour of `P₀`, or a pair of neighbours. -/
lemma V_cases (A : VV Z pt P₀) : (ww A = 1 ∧ ∀ p ∈ A.1, ¬ ∃ q, Pr Z pt P₀ p q) ∨
    (ww A = 2 ∧ ∀ p ∈ A.1, ∃ q, Pr Z pt P₀ p q) := by
  obtain ⟨p, hp⟩ := V_nonempty A
  have hA := (mem_V H hp).2
  unfold ww
  by_cases h : ∃ q, Pr Z pt P₀ p q
  · obtain ⟨q, hq⟩ := h
    have h1 : A.1 = {p, q} := by
      rw [hA]; ext r
      rw [mem_cls, mem_insert, mem_singleton]
      exact or_congr_right ⟨fun h => h.unique H hq, fun h => h ▸ hq⟩
    refine Or.inr ⟨by rw [h1, card_pair (hq.ne H).1], fun r hr => ?_⟩
    rw [h1, mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl
    exacts [⟨_, hq⟩, ⟨_, hq.symm H⟩]
  · have h1 : A.1 = {p} := by
      rw [hA]; ext r
      rw [mem_cls, mem_singleton]
      exact ⟨fun h' => h'.resolve_right fun h' => h ⟨r, h'⟩, Or.inl⟩
    refine Or.inl ⟨by rw [h1, card_singleton], fun r hr => ?_⟩
    rw [h1, mem_singleton] at hr
    rwa [hr]

/-- A free hexagon has at most one point on a vertex. -/
lemma V_inj {A : VV Z pt P₀} {g : E} (hg : P₀ ∉ tri Z pt g) {p q : Q}
    (hp : p ∈ tri Z pt g) (hq : q ∈ tri Z pt g) (hpA : p ∈ A.1) (hqA : q ∈ A.1) : p = q := by
  rw [(mem_V H hpA).2, mem_cls] at hqA
  rcases hqA with h | h
  · exact h.symm
  · exact absurd (h.one_mem H hp hq) hg

/-- the vertex of a point -/
noncomputable def vt {p : Q} (hp : p ≠ P₀) : VV Z pt P₀ := ⟨cls Z pt P₀ p, p, hp, rfl⟩

omit H in
lemma mem_vt {p : Q} (hp : p ≠ P₀) : p ∈ (vt (Z := Z) (pt := pt) hp).1 := mem_cls_self p

/-- Points of a hexagon in a union of vertices, and vertices of the hexagon. -/
lemma card_tv (t : TT Z pt P₀) (A : Finset (VV Z pt P₀)) :
    ((tri Z pt t.1).filter fun p => p ∈ A.biUnion VV.pts).card =
      ((tv t).filter fun x => x ∈ A).card := by
  have hne : ∀ p ∈ tri Z pt t.1, p ≠ P₀ := fun p hp h => t.2 (h ▸ hp)
  refine card_bij (fun p hp => vt (hne p (mem_filter.1 hp).1)) (fun p hp => ?_)
    (fun p hp q hq h => ?_) fun x hx => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨B, hB, hpB⟩ := mem_biUnion.1 h2
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, p, h1, mem_vt _⟩, ?_⟩
    rwa [V_eq H (mem_vt _) hpB]
  · exact V_inj H t.2 (mem_filter.1 hp).1 (mem_filter.1 hq).1 (mem_vt _)
      (by have h' : (vt (hne q (mem_filter.1 hq).1)).1 = _ := congrArg VV.pts h.symm
          rw [← h']; exact mem_vt _)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨-, p, hp, hpx⟩ := mem_filter.1 h1
    exact ⟨p, mem_filter.2 ⟨hp, mem_biUnion.2 ⟨x, h2, hpx⟩⟩, V_eq H (mem_vt _) hpx⟩

lemma union_univ : (univ : Finset (VV Z pt P₀)).biUnion VV.pts = univ.erase P₀ := by
  ext p
  rw [mem_biUnion, mem_erase]
  exact ⟨fun ⟨A, _, h⟩ => ⟨(mem_V H h).1, mem_univ _⟩, fun h => ⟨vt h.1, mem_univ _, mem_vt _⟩⟩

lemma tv_card (t : TT Z pt P₀) : (tv t).card = 3 := by
  have h1 := card_tv H t univ
  have h2 : (tv t).filter (fun x => x ∈ univ) = tv t := filter_true_of_mem fun _ _ => mem_univ _
  have h3 : (tri Z pt t.1).filter (fun p => p ∈ (univ : Finset (VV Z pt P₀)).biUnion VV.pts) =
      tri Z pt t.1 := filter_true_of_mem fun p hp => by
    rw [union_univ H]
    exact mem_erase.2 ⟨fun h => t.2 (h ▸ hp), mem_univ _⟩
  rw [h2, h3, H.tri_card] at h1
  exact h1.symm

lemma card_union_V (A : Finset (VV Z pt P₀)) : (A.biUnion VV.pts).card = ∑ x ∈ A, ww x :=
  card_biUnion fun _ _ _ _ h => disjoint_left.2 fun _ h1 h2 => h (V_eq H h1 h2)

/-- The free hexagons at a point. -/
lemma deg_out {q : Q} (hq : q ≠ P₀) :
    (univ.filter fun g : E => P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card +
      (if ∃ r, Pr Z pt P₀ q r then 6 else 0) = 6 * n := by
  have h1 := H.deg_eq q
  rw [← card_filter_add_card_filter_not (fun g => P₀ ∈ tri Z pt g), filter_filter,
    filter_filter] at h1
  have h2 : (univ.filter fun g => q ∈ tri Z pt g ∧ P₀ ∈ tri Z pt g).card =
      if ∃ r, Pr Z pt P₀ q r then 6 else 0 := by
    change cod Z pt q P₀ = _
    split_ifs with h
    · obtain ⟨r, hr⟩ := h
      obtain ⟨g, hg⟩ := hr.exTri
      exact H.cod_eq hq (x := g) (by simp [hg]) (by simp [hg])
    · rw [cod, card_eq_zero, filter_eq_empty_iff]
      rintro g - ⟨hg, h1⟩
      obtain ⟨e, -, he, he', -⟩ := H.flag2 h1 hg hq.symm
      exact h ⟨_, e, he, he'.symm, rfl⟩
  have h3 : (univ.filter fun g => q ∈ tri Z pt g ∧ ¬ P₀ ∈ tri Z pt g) =
      univ.filter fun g : E => P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g := by
    ext g; simp [and_comm]
  rw [h2, h3] at h1; omega

/-- The neighbours of `P₀`. -/
lemma card_nbr : (univ.filter fun p => ∃ q, Pr Z pt P₀ p q).card = 2 * n := by
  rw [← H.fib P₀]
  refine (card_bij (fun x _ => pt (Z.α x)) (fun x hx => ?_) (fun x hx y hy h => ?_)
    fun p hp => ?_).symm
  · exact mem_filter.2 ⟨mem_univ _, _, x, (mem_filter.1 hx).2, rfl, rfl⟩
  · exact H.one x y ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm) h
  · obtain ⟨-, q, x, hx, rfl, -⟩ := mem_filter.1 hp
    exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩

lemma sum_two : (univ.filter fun A : VV Z pt P₀ => ww A = 2).card = n := by
  have h1 : ((univ.filter fun A : VV Z pt P₀ => ww A = 2).biUnion VV.pts).card = 2 * n := by
    rw [← card_nbr H (P₀ := P₀)]
    congr 1; ext p
    rw [mem_biUnion, mem_filter]
    constructor
    · rintro ⟨A, hA, hp⟩
      have hA := (mem_filter.1 hA).2
      rcases V_cases H A with h | h
      · omega
      · exact ⟨mem_univ _, h.2 p hp⟩
    · rintro ⟨-, q, h1⟩
      refine ⟨vt (h1.ne H).2, mem_filter.2 ⟨mem_univ _, ?_⟩, mem_vt _⟩
      rcases V_cases H (vt (h1.ne H).2) with h | h
      · exact absurd ⟨_, h1⟩ (h.2 _ (mem_vt _))
      · exact h.1
  rw [card_union_V H, sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul] at h1
  omega

lemma sum_ww : ∑ A : VV Z pt P₀, ww A + 1 = Fintype.card Q := by
  rw [← card_union_V H, union_univ H, card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card Q := Fintype.card_pos_iff.2 ⟨P₀⟩
  omega

/-- The number of vertices. -/
lemma card_V : Fintype.card (VV Z pt P₀) + n + 1 = Fintype.card Q := by
  rw [← sum_ww H (P₀ := P₀)]
  have h1 := sum_two H (P₀ := P₀)
  have h2 : Fintype.card (VV Z pt P₀) + (univ.filter fun A : VV Z pt P₀ => ww A = 2).card =
      ∑ A : VV Z pt P₀, ww A := by
    rw [← card_univ, card_eq_sum_ones, card_filter, ← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    rcases V_cases H A with h | h <;> simp [h.1]
  omega

/-- The weight outside a set of vertices, and the point `P₀`. -/
lemma compl_V (A : Finset (VV Z pt P₀)) : ∑ x ∈ Aᶜ, ww x + 1 ≤ (A.biUnion VV.pts)ᶜ.card := by
  rw [← card_union_V H, ← card_insert_of_notMem (a := P₀) (s := Aᶜ.biUnion VV.pts) fun h => by
      obtain ⟨x, -, hx⟩ := mem_biUnion.1 h
      exact (mem_V H hx).1 rfl]
  refine card_le_card fun p hp => ?_
  rw [mem_compl, mem_biUnion]
  rintro ⟨y, hy, hpy⟩
  rcases mem_insert.1 hp with rfl | hp
  · exact (mem_V H hpy).1 rfl
  · obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hp
    exact mem_compl.1 hx (V_eq H hpx hpy ▸ hy)

/-- A cut of points and the cut of vertices: every vertex of weight two in the set is on one
hexagon at `P₀`, and the other vertices are on none. -/
lemma cut_V (A : Finset (VV Z pt P₀)) : cut Z pt (A.biUnion VV.pts) ≤ 6 * pw ww A +
    (univ.filter fun t => (∃ x ∈ tv (Z := Z) (pt := pt) (P₀ := P₀) t, x ∈ A) ∧
      ∃ x ∈ tv t, x ∉ A).card := by
  have hmem : ∀ (A : VV Z pt P₀) (t : TT Z pt P₀), A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  simp only [hmem]
  rw [cardT (P := fun g => (∃ x : VV Z pt P₀, (∃ p ∈ tri Z pt g, p ∈ x.1) ∧ x ∈ A) ∧
    ∃ x : VV Z pt P₀, (∃ p ∈ tri Z pt g, p ∈ x.1) ∧ x ∉ A) _ inferInstance]
  choose q hq using V_nonempty (Z := Z) (pt := pt) (P₀ := P₀)
  have h5 : ((A.filter fun x => ww x = 2).biUnion fun x => univ.filter fun g =>
      P₀ ∈ tri Z pt g ∧ q x ∈ tri Z pt g).card ≤ 6 * pw ww A := by
    refine card_biUnion_le.trans ?_
    have h7 : pw ww A = (A.filter fun x => ww x = 2).card := by unfold pw; congr!
    rw [h7, mul_comm 6, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x _ => H.cod_le (mem_V H (hq x)).1.symm
  refine le_trans ?_ (Nat.add_le_add_right h5 _)
  rw [cut]
  refine (card_le_card fun g hg => ?_).trans (card_union_le _ _)
  obtain ⟨-, ⟨p, hp, hpA⟩, r, hr, hrA⟩ := mem_filter.1 hg
  obtain ⟨x, hx, hpx⟩ := mem_biUnion.1 hpA
  by_cases h : P₀ ∈ tri Z pt g
  · refine mem_union_left _ (mem_biUnion.2 ⟨x, ?_, mem_filter.2 ⟨mem_univ _, h, ?_⟩⟩)
    all_goals
      obtain ⟨e, -, he, he', ht⟩ := H.flag2 h hp (mem_V H hpx).1.symm
      have hP : Pr Z pt P₀ p (pt (Z.β e)) := ⟨e, he, he'.symm, rfl⟩
    · refine mem_filter.2 ⟨hx, ?_⟩
      rcases V_cases H x with h1 | h1
      · exact absurd ⟨_, hP⟩ (h1.2 p hpx)
      · exact h1.1
    · have h1 := hq x
      rw [(mem_V H hpx).2, mem_cls] at h1
      rcases h1 with h1 | h1
      · rw [h1]; exact hp
      · rw [h1.unique H hP, ← ht]; simp [tri]
  · have hq1 : r ≠ P₀ := fun h' => h (h' ▸ hr)
    exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h, ⟨x, ⟨p, hp, hpx⟩, hx⟩,
      vt hq1, ⟨r, hr, mem_vt _⟩, fun h' => hrA (mem_biUnion.2 ⟨_, h', mem_vt _⟩)⟩)

lemma pw_le (A : Finset (VV Z pt P₀)) : pw ww A ≤ n := by
  rw [← sum_two H (P₀ := P₀), pw]
  exact card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩

variable {cr : E → Prop} {Γ : Type*} [Group Γ] [MulAction Γ Q] (S : Symm Z pt cr n Γ)

include S in
/-- The conditions of the abstract theorem. -/
lemma toSysS (hn : 6 ≤ n) : SysS (tv (Z := Z) (pt := pt) (P₀ := P₀)) ww n 6 := by
  have hmem : ∀ (A : VV Z pt P₀) (t : TT Z pt P₀), A ∈ tv t ↔ ∃ p ∈ tri Z pt t.1, p ∈ A.1 :=
    fun A t => by simp [tv]
  refine ⟨tv_card H, by omega, by omega, fun A => (V_cases H A).imp (·.1) (·.1), ?_, ?_, ?_, ?_, ?_⟩
  · -- degrees
    intro A
    simp only [hmem]
    rw [cardT (P := fun g => ∃ p ∈ tri Z pt g, p ∈ A.1) _ inferInstance]
    have h1 : (univ.filter fun g : E => P₀ ∉ tri Z pt g ∧
        ∃ p ∈ tri Z pt g, p ∈ A.1).card = ∑ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card := by
      rw [← card_biUnion]
      · congr 1; ext g
        simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h2, h, h1⟩, fun ⟨p, h2, h, h1⟩ => ⟨h, p, h1, h2⟩⟩
      · intro p hp q hq hpq
        refine disjoint_left.2 fun g h1 h2 => hpq ?_
        obtain ⟨-, h3, h4⟩ := mem_filter.1 h1
        exact V_inj H h3 h4 (mem_filter.1 h2).2.2 hp hq
    rw [h1]
    rcases V_cases H A with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card = 6 * n := fun q hq => by
        have := deg_out H (mem_V H hq).1
        rwa [ite_eq_right (h3 q hq), add_zero] at this
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; ring
    · have h4 : ∀ q ∈ A.1, (univ.filter fun g : E =>
          P₀ ∉ tri Z pt g ∧ q ∈ tri Z pt g).card = 6 * n - 6 := fun q hq => by
        have := deg_out H (mem_V H hq).1
        rw [ite_eq_left (h3 q hq)] at this
        omega
      rw [sum_congr rfl h4, sum_const, smul_eq_mul]
      change ww A * _ + _ = _
      rw [h2]; omega
  · -- two vertices
    intro A B hAB
    simp only [hmem]
    rw [cardT (P := fun g => (∃ p ∈ tri Z pt g, p ∈ A.1) ∧ ∃ p ∈ tri Z pt g, p ∈ B.1) _ inferInstance]
    calc _ ≤ ∑ p ∈ A.1, ∑ q ∈ B.1, cod Z pt p q := by
          simp only [cod]
          refine le_trans (card_le_card (t := A.1.biUnion fun p => B.1.biUnion fun q =>
            univ.filter fun g => p ∈ tri Z pt g ∧ q ∈ tri Z pt g) fun g hg => ?_)
            (card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le))
          obtain ⟨-, -, ⟨p, hp, hpA⟩, q, hq, hqB⟩ := mem_filter.1 hg
          exact mem_biUnion.2 ⟨p, hpA, mem_biUnion.2 ⟨q, hqB, mem_filter.2 ⟨mem_univ _, hp, hq⟩⟩⟩
      _ ≤ A.1.card * (B.1.card * 6) := by
          rw [← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun p hp => ?_
          rw [← smul_eq_mul (B.1.card)]
          exact sum_le_card_nsmul _ _ _ fun q hq => H.cod_le fun h => hAB (V_eq H hp (h ▸ hq))
      _ = _ := by unfold ww; ring
  · exact (sum_two H).le
  · -- the total
    have h1 := sum_two H (P₀ := P₀)
    calc 2 * n = ∑ A ∈ univ.filter fun A : VV Z pt P₀ => ww A = 2, ww A := by
          rw [sum_congr rfl fun A hA => (mem_filter.1 hA).2, sum_const, smul_eq_mul]; omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  · -- cuts
    intro A h1 h2
    have h3 := H.cut_ninth S (by omega) _ ((card_union_V H A).symm ▸ h1)
      (h2.trans (Nat.mul_le_mul_left _ (by have := compl_V H A; omega)))
    have h4 := cut_V H A
    have h5 := pw_le H A
    omega

include S in
/-- The exact minimum of the cuts for `n = 12`. -/
lemma cut_twelve (hn : n = 12) (A : Finset Q) (h1 : 8 ≤ A.card) (h2 : 8 ≤ Aᶜ.card) :
    68 * 6 ≤ cut Z pt A := by
  subst hn
  refine H.cut_general S (k := 8) (by omega) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1 h2
  have h4 := H.cut_ge B
  generalize cut Z pt B = C at *
  generalize B.card = i at *
  have h3 : 8 ≤ i ∧ i ≤ 14 := by omega
  obtain ⟨h5, h6⟩ := h3
  interval_cases i <;> omega

include S in
/-- The conditions of the abstract theorem for `n = 12`. -/
lemma toSys12 (hn : n = 12) (hv : Even (Fintype.card Q)) :
    Sys12 (tv (Z := Z) (pt := pt) (P₀ := P₀)) ww 6 := by
  have h0 := toSysS H S (P₀ := P₀) (by omega)
  have hpw := fun A => pw_le H (P₀ := P₀) A
  rw [hn] at h0 hpw
  refine ⟨h0, ?_, ?_⟩
  · have h1 := sum_ww H (P₀ := P₀)
    have h2 := h0.tot
    obtain ⟨j, hj⟩ := hv
    omega
  · intro A h1 h2
    have h3 := cut_twelve H S hn _ ((card_union_V H A).symm ▸ h1)
      (h2.trans (by have := compl_V H A; omega))
    have h4 := cut_V H A
    have h5 := hpw A
    omega

include S in
/-- The exact minimum of the cuts for `n = 6, 8, 10`. -/
lemma cut_eight {k C : ℕ}
    (hn : n = 8 ∧ k = 6 ∧ C = 33 ∨ n = 10 ∧ k = 7 ∧ C = 49 ∨ n = 6 ∧ k = 5 ∧ C = 20)
    (A : Finset Q) (h1 : k ≤ A.card) (h2 : k ≤ Aᶜ.card) : C * 6 ≤ cut Z pt A := by
  have hge := fun A => H.cut_ge A
  rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine H.cut_general S (k := 6) (by omega) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1 h2
    have h4 := hge B
    generalize cut Z pt B = C at *
    generalize B.card = i at *
    have h3 : 6 ≤ i ∧ i ≤ 10 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega
  · refine H.cut_general S (k := 7) (by omega) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1 h2
    have h4 := hge B
    generalize cut Z pt B = C at *
    generalize B.card = i at *
    have h3 : 7 ≤ i ∧ i ≤ 12 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega
  · refine H.cut_general S (k := 5) (by omega) (by omega) (by omega) (fun B hB _ hB2 => ?_) A h1 h2
    have h4 := hge B
    generalize cut Z pt B = C at *
    generalize B.card = i at *
    have h3 : 5 ≤ i ∧ i ≤ 8 := by omega
    obtain ⟨h5, h6⟩ := h3
    interval_cases i <;> omega

include S in
/-- The conditions of the abstract theorem for `n = 6, 8, 10`. -/
lemma toSys8 {k C : ℕ}
    (hn : n = 8 ∧ k = 6 ∧ C = 33 ∨ n = 10 ∧ k = 7 ∧ C = 49 ∨ n = 6 ∧ k = 5 ∧ C = 20) :
    Sys8 (tv (Z := Z) (pt := pt) (P₀ := P₀)) ww n k C 6 := by
  refine ⟨toSysS H S (by omega), hn, ?_, fun A h1 h2 => ?_⟩
  · rw [pw]; exact (sum_two H).ge
  · have h3 := cut_eight H S hn _ ((card_union_V H A).symm ▸ h1) (h2.trans (compl_V H A))
    have h4 := cut_V H A
    omega

include S in
/-- **The tree.** If the number of points and `n` are even and `n ≥ 6`, free hexagons form a tree on
the vertices. -/
theorem exists_treeS (hn : 6 ≤ n) (hne : Even n) (hv : Even (Fintype.card Q)) :
    ∃ S : Finset (TT Z pt P₀), IsForest tv S ∧ 2 * S.card + 1 = Fintype.card (VV Z pt P₀) := by
  have hodd : Odd (Fintype.card (VV Z pt P₀)) := by
    have := card_V H (P₀ := P₀)
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - i - 1, by omega⟩
  rcases (by obtain ⟨i, hi⟩ := hne; omega : n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 ∨ 14 ≤ n) with
    h | h | h | h | h
  · exact (toSys8 H S (Or.inr (Or.inr ⟨h, rfl, rfl⟩))).exists_forest hodd
  · exact (toSys8 H S (Or.inl ⟨h, rfl, rfl⟩)).exists_forest hodd
  · exact (toSys8 H S (Or.inr (Or.inl ⟨h, rfl, rfl⟩))).exists_forest hodd
  · exact (toSys12 H S h hv).exists_forest hodd
  · exact SysS.exists_forest_all (toSysS H S (by omega)) h hodd

end

end Straight
