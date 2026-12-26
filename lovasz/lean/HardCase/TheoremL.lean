import HardCase.Triples
import HardCase.Criterion
import HardCase.TheoremJ

/-! Theorems L and L⁺ of `lovasz/LOOP.md` and the Corollary of section 2.

They rest on Lovász's formula for graphs, `GraphicParity`, which is a hypothesis here. -/

namespace HardCase

universe u

open Finset
open Classical

variable {G : Type u} [Group G]

/-- The points outside `Z`, two of them joined when a common triple contains them. -/
def outGraph (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : SimpleGraph {p // p ∉ Z} where
  Adj p q := p ≠ q ∧ ∃ g, p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ => And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **(Z1)**: no triple has exactly two points in `Z`. -/
def Z1 (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop :=
  ∀ g, ((tri a b D g).filter fun p => p ∈ Z).card ≠ 2

/-- **(Z2)** for one set `B` of points outside `Z`: at least `m = |bc|` triples meet both `B` and
the rest of the points outside `Z`. A triple is counted once for each of the six elements of its
hexagon, and `6m = 3|D|`. -/
def Z2 [Fintype G] (a b : G) (D : Subgroup G) (Z B : Finset (G ⧸ D)) : Prop :=
  3 * Nat.card D ≤ (univ.filter fun g => (∃ p ∈ tri a b D g, p ∈ B) ∧
    ∃ p ∈ tri a b D g, p ∉ B ∧ p ∉ Z).card

/-- contract `Z` to one point -/
noncomputable def proj {α : Type u} (Z : Finset α) (p : α) : Option {p // p ∉ Z} :=
  if h : p ∈ Z then none else some ⟨p, h⟩

lemma mf {α : Type*} {p : α → Prop} {i : DecidablePred p} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p i s ↔ x ∈ s ∧ p x := by
  let _ := i; exact Finset.mem_filter
lemma mi {α β : Type*} {i : DecidableEq β} {f : α → β} {s : Finset α} {y : β} :
    y ∈ @Finset.image α β i f s ↔ ∃ x ∈ s, f x = y := by
  let _ := i; exact Finset.mem_image

section Proj
variable {α : Type u} {Z : Finset α}

lemma proj_none {p : α} : proj Z p = none ↔ p ∈ Z := by
  unfold proj; split_ifs with h <;> simp [h]

lemma proj_some {p : α} {q : {p // p ∉ Z}} : proj Z p = some q ↔ p = q.1 := by
  unfold proj
  split_ifs with h
  · simp only [false_iff]; rintro rfl; exact q.2 h
  · simp [Subtype.ext_iff]

lemma proj_surj (hZ : Z.Nonempty) (x : Option {p // p ∉ Z}) : ∃ p, proj Z p = x := by
  cases x with
  | none => exact ⟨_, proj_none.2 hZ.choose_spec⟩
  | some q => exact ⟨q.1, proj_some.2 rfl⟩

lemma proj_inj {p q : α} (h : proj Z p = proj Z q) : p = q ∨ (p ∈ Z ∧ q ∈ Z) := by
  cases h' : proj Z q with
  | none => rw [h'] at h; exact Or.inr ⟨proj_none.1 h, proj_none.1 h'⟩
  | some x => rw [h'] at h; exact Or.inl ((proj_some.1 h).trans (proj_some.1 h').symm)

end Proj

variable [Fintype G] {a b c : G} {D : Subgroup G}

namespace Pts
variable (H : Pts a b c D) {Z : Finset (G ⧸ D)}

/-- a triple that is not lost when `Z` is contracted -/
def Kept (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (g : G) : Prop :=
  ((tri a b D g).filter fun p => p ∈ Z).card ≤ 1

include H in
omit [Fintype G] in
lemma kept (h1 : Z1 a b D Z) {g : G} {p : G ⧸ D} (hp : p ∈ tri a b D g) (hpZ : p ∉ Z) :
    Kept a b D Z g := by
  have h2 := h1 g
  have h3 : ((tri a b D g).filter fun p => p ∈ Z).card < (tri a b D g).card :=
    card_lt_card (filter_ssubset.2 ⟨p, hp, hpZ⟩)
  rw [H.tri_card] at h3
  unfold Kept; omega

/-- the contracted triples -/
noncomputable def ctri (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D))
    (t : {g : G // Kept a b D Z g}) : Finset (Option {p // p ∉ Z}) :=
  (tri a b D t.1).image (proj Z)

omit [Fintype G] in
lemma mem_ctri {t : {g : G // Kept a b D Z g}} {q : {p // p ∉ Z}} :
    some q ∈ ctri a b D Z t ↔ q.1 ∈ tri a b D t.1 := by
  simp only [ctri, mem_image, proj_some]
  exact ⟨fun ⟨p, h, e⟩ => e ▸ h, fun h => ⟨_, h, rfl⟩⟩

omit [Fintype G] in
lemma ex_ctri {t : {g : G // Kept a b D Z g}} {Q : Option {p // p ∉ Z} → Prop} :
    (∃ x ∈ ctri a b D Z t, Q x) ↔ ∃ p ∈ tri a b D t.1, Q (proj Z p) := by
  simp only [ctri, mem_image, exists_exists_and_eq_and]

lemma card_kept {Q : G → Prop} [DecidablePred Q]
    [DecidablePred fun t : {g : G // Kept a b D Z g} => Q t.1] (h : ∀ g, Q g → Kept a b D Z g) :
    (univ.filter fun t : {g : G // Kept a b D Z g} => Q t.1).card = (univ.filter Q).card := by
  refine card_bij (fun t _ => t.1) (fun t ht => by simpa using ht)
    (fun _ _ _ _ h => Subtype.ext h) (fun g hg => ?_)
  have := (mem_filter.1 hg).2
  exact ⟨⟨g, h g this⟩, by simpa using this, rfl⟩

/-- the component of a point, by a representative -/
noncomputable def rep (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) :
    Option {p // p ∉ Z} → Option {p // p ∉ Z} :=
  Option.map fun p => ((outGraph a b D Z).connectedComponentMk p).out

omit [Fintype G] in
lemma rep_eq {p q : {p // p ∉ Z}} :
    rep a b D Z (some p) = rep a b D Z (some q) ↔ (outGraph a b D Z).Reachable p q := by
  simp only [rep, Option.map_some, Option.some.injEq]
  rw [← SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro h
    have := congrArg (outGraph a b D Z).connectedComponentMk h
    exact (Quot.out_eq _).symm.trans (this.trans (Quot.out_eq _))
  · intro h; rw [h]

include H in
/-- The contracted system satisfies the assumptions of the abstract criterion. -/
lemma sys (hd : 6 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D))) (hZ : Even Z.card)
    (hZ4 : 4 ≤ Z.card) (h1 : Z1 a b D Z)
    (hfew : Nat.card (outGraph a b D Z).ConnectedComponent < (nbrs a D).ncard)
    (heven : ∀ C : (outGraph a b D Z).ConnectedComponent, Even C.supp.ncard)
    (h2 : ∀ B : Finset (G ⧸ D), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b D Z).Reachable x y) →
      Z2 a b D Z B) :
    Sys (ctri a b D Z) none (3 * Nat.card D) (nbrs a D).ncard (rep a b D Z) where
  card3 t := by
    rw [ctri, card_image_of_injOn, H.tri_card]
    intro p hp q hq h
    by_contra hne
    refine hne ((proj_inj h).resolve_right fun ⟨hp', hq'⟩ => ?_)
    have : 1 < ((tri a b D t.1).filter fun p => p ∈ Z).card :=
      one_lt_card.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩, q, mem_filter.2 ⟨hq, hq'⟩, hne⟩
    exact absurd t.2 (by unfold Kept; omega)
  mpos := by have : 0 < Nat.card D := Nat.card_pos; omega
  six := hd
  odd := by
    have e : Fintype.card {p // p ∉ Z} = Fintype.card (G ⧸ D) - Z.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have := card_le_univ Z
    rw [Nat.card_eq_fintype_card] at hv
    rw [Fintype.card_option, e]
    exact ((Nat.even_sub this).2 (iff_of_true hv hZ)).add_one
  deg x hx := by
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctri]
    rw [← H.deg_eq q.1, ← card_kept (Z := Z) fun g hg => H.kept h1 hg q.2]
  codeg x y hx hy hxy := by
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [mem_ctri]
    rw [card_kept (Q := fun g => p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g)
      fun g hg => H.kept h1 hg.1 p.2]
    exact H.codeg_le p.1 q.1 fun h => hxy (by rw [Subtype.ext h])
  cut A hA h3 := by
    let A' : Finset (G ⧸ D) := univ.filter fun p => proj Z p ∈ A
    have hA' : ∀ p, p ∈ A' ↔ proj Z p ∈ A := fun p => by simp [A']
    have hdis : ∀ p ∈ A', p ∉ Z := fun p hp hpZ => hA (by
      rw [← proj_none.2 hpZ]; exact (hA' p).1 hp)
    have e1 : A.card ≤ A'.card := by
      refine (card_le_card (t := A'.image (proj Z)) fun x hx => ?_).trans card_image_le
      obtain ⟨p, rfl⟩ := proj_surj (card_pos.1 (by omega)) x
      exact mem_image_of_mem _ ((hA' p).2 hx)
    have e2 : Z.card ≤ A'ᶜ.card :=
      card_le_card fun p hp => mem_compl.2 fun h => hdis p h hp
    refine (H.cut_bound hd A' (h3.trans e1) (by omega)).trans (le_of_eq ?_)
    simp only [ex_ctri, ← hA']
    rw [card_kept (Q := fun g => (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A')
      fun g ⟨⟨p, hp, hpA⟩, _⟩ => H.kept h1 hp (hdis p hpA)]
    rfl
  cut' A hA h3 := by
    let A' : Finset (G ⧸ D) := univ.filter fun p => proj Z p ∈ A
    have hA' : ∀ p, p ∈ A' ↔ proj Z p ∈ A := fun p => by simp [A']
    have hdis : ∀ p ∈ A', p ∉ Z := fun p hp hpZ => hA (by
      rw [← proj_none.2 hpZ]; exact (hA' p).1 hp)
    obtain ⟨x, hx, y, hy, hys, hxy⟩ := h3
    have hxs : x ≠ none := fun h => hA (h ▸ hx)
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hxs
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hys
    have := h2 A' (disjoint_left.2 hdis) ⟨p, q, (hA' _).2 (by rwa [proj_some.2 rfl]),
      fun h => hy (by rwa [hA', proj_some.2 rfl] at h), rep_eq.1 hxy⟩
    refine this.trans (le_of_eq ?_)
    simp only [ex_ctri, ← hA', ne_eq, proj_none]
    rw [card_kept (Q := fun g => (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A' ∧ p ∉ Z)
      fun g ⟨⟨p, hp, hpA⟩, _⟩ => H.kept h1 hp (hdis p hpA)]
  comp_even i := by
    by_cases hi : ∃ p : {p // p ∉ Z}, rep a b D Z (some p) = i
    · obtain ⟨p, rfl⟩ := hi
      convert heven ((outGraph a b D Z).connectedComponentMk p) using 1
      rw [Set.ncard_eq_toFinset_card']
      symm
      refine card_bij (fun q _ => some q) (fun q hq => ?_) (fun _ _ _ _ h => Option.some.inj h)
        (fun x hx => ?_)
      · rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq] at hq
        exact mf.2 ⟨mem_univ _, by simp, rep_eq.2 hq⟩
      · obtain ⟨-, hx1, hx2⟩ := mf.1 hx
        obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx1
        refine ⟨q, ?_, rfl⟩
        rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq]
        exact rep_eq.1 hx2
    · refine (congrArg Even (card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_))).mpr
        Even.zero
      obtain ⟨-, hx1, hx2⟩ := mf.1 hx
      obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx1
      exact hi ⟨q, hx2⟩
  comp_few := by
    refine lt_of_le_of_lt ?_ hfew
    rw [Nat.card_eq_fintype_card, ← card_univ]
    refine (card_le_card (t := univ.image fun C : (outGraph a b D Z).ConnectedComponent =>
      some C.out) fun i hi => ?_).trans card_image_le
    obtain ⟨x, hx, rfl⟩ := mi.1 hi
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 (mf.1 hx).2
    exact mi.2 ⟨(outGraph a b D Z).connectedComponentMk q, mem_univ _, rfl⟩

omit [Fintype G] in
/-- A spanning forest of the contracted system joins everything. -/
lemma joinsAll (hZ : Z.Nonempty) {S : Finset {g : G // Kept a b D Z g}}
    (hS : ∀ x y, joinS (ctri a b D Z) (S : Set _) x y) :
    JoinsAll a b (Z : Set (G ⧸ D)) (S.image Subtype.val) := by
  intro R ⟨hRZ, hRS⟩
  have hlift : ∀ p q, proj Z p = proj Z q → R p q := by
    intro p q h
    rcases proj_inj h with rfl | ⟨h1, h2⟩
    · exact R.refl _
    · exact hRZ p h1 q h2
  let R' : Setoid (Option {p // p ∉ Z}) :=
    { r := fun x y => ∀ p q, proj Z p = x → proj Z q = y → R p q
      iseqv := ⟨fun x p q h1 h2 => hlift p q (h1.trans h2.symm),
        fun h p q h1 h2 => R.symm (h q p h2 h1), fun {x y z} h h' p q h1 h2 => by
          obtain ⟨r, hr⟩ := proj_surj hZ y
          exact R.trans (h p r h1 hr) (h' r q hr h2)⟩ }
  have hle : joinS (ctri a b D Z) (S : Set _) ≤ R' := by
    refine Setoid.eqvGen_le fun x y ⟨t, ht, hx, hy⟩ p q h1 h2 => ?_
    have h3 := hRS t.1 (mem_image_of_mem _ ht)
    have h4 : ∀ r ∈ tri a b D t.1, R (t.1 : G ⧸ D) r := by
      intro r hr
      simp only [tri, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      exacts [R.refl _, h3.1, h3.2]
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hx
    obtain ⟨q', hq', rfl⟩ := mem_image.1 hy
    exact R.trans (hlift _ _ h1) (R.trans (R.symm (h4 p' hp'))
      (R.trans (h4 q' hq') (hlift _ _ h2.symm)))
  exact fun p q => hle (hS _ _) p q rfl rfl

end Pts

/-- **Theorem L⁺** of `LOOP.md`, for a group: `Z` is an even set of at least four points, no triple
has exactly two points in it, the points outside `Z` form fewer than `d` components, all even, and
(Z2) holds for every `B` that is not a union of components. Then `(v - |Z|)/2` triples join
everything after `Z` is contracted. -/
theorem theoremLplus (hP : GraphicParity.{u}) (H : Pts a b c D) (hd : 6 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D))) {Z : Finset (G ⧸ D)} (hZ : Even Z.card) (hZ4 : 4 ≤ Z.card)
    (h1 : Z1 a b D Z)
    (hfew : Nat.card (outGraph a b D Z).ConnectedComponent < (nbrs a D).ncard)
    (heven : ∀ C : (outGraph a b D Z).ConnectedComponent, Even C.supp.ncard)
    (h2 : ∀ B : Finset (G ⧸ D), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧ (outGraph a b D Z).Reachable x y) →
      Z2 a b D Z B) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  obtain ⟨S, hS, hcard⟩ := (H.sys hd hv hZ hZ4 h1 hfew heven h2).exists_forest hP
  have hZ0 : Z.Nonempty := card_pos.1 (by omega)
  refine ⟨S.image Subtype.val, Pts.joinsAll hZ0 ?_, ?_⟩
  · rw [IsForest, Nat.card_eq_fintype_card] at hS
    have h3 : classes (joinS (Pts.ctri a b D Z) (S : Set _)) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.1 h3).1
    exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
  · rw [card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card]
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe] at hcard
    have := card_le_univ Z
    omega

/-- **Theorem L** of `LOOP.md`, for a group. -/
theorem theoremL (hP : GraphicParity.{u}) (H : Pts a b c D) (hd : 6 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D))) {Z : Finset (G ⧸ D)} (hZ : Even Z.card) (hZ4 : 4 ≤ Z.card)
    (h1 : Z1 a b D Z)
    (h2 : ∀ B : Finset (G ⧸ D), Disjoint B Z → B.Nonempty → (∃ p, p ∉ B ∧ p ∉ Z) → Z2 a b D Z B) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have hcon : (outGraph a b D Z).Preconnected := by
    intro x y
    by_contra hxy
    let B : Finset (G ⧸ D) := univ.filter fun p =>
      ∃ h : p ∉ Z, (outGraph a b D Z).Reachable x ⟨p, h⟩
    have hB : ∀ p, p ∈ B ↔ ∃ h : p ∉ Z, (outGraph a b D Z).Reachable x ⟨p, h⟩ := fun p => by
      simp [B]
    have h3 := h2 B (disjoint_left.2 fun p hp => ((hB p).1 hp).1)
      ⟨x.1, (hB _).2 ⟨x.2, .refl _⟩⟩ ⟨y.1, fun h => hxy ((hB _).1 h).2, y.2⟩
    have h4 : 0 < Nat.card D := Nat.card_pos
    obtain ⟨g, hg⟩ := card_pos.1 (lt_of_lt_of_le (by omega) h3)
    obtain ⟨-, ⟨p, hp, hpB⟩, q, hq, hqB, hqZ⟩ := mem_filter.1 hg
    obtain ⟨hpZ, hr⟩ := (hB p).1 hpB
    refine hqB ((hB q).2 ⟨hqZ, hr.trans (SimpleGraph.Adj.reachable ⟨?_, g, hp, hq⟩)⟩)
    intro h
    have h' : p = q := congrArg Subtype.val h
    exact hqB (h' ▸ hpB)
  refine theoremLplus hP H hd hv hZ hZ4 h1 ?_ ?_ ?_
  · have := hcon.subsingleton_connectedComponent
    have : Nat.card (outGraph a b D Z).ConnectedComponent ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.2 this
    omega
  · intro C
    have h3 : C.supp = Set.univ := by
      ext p
      simp only [Set.mem_univ, iff_true]
      exact hcon.subsingleton_connectedComponent.elim _ _
    rw [h3, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
    exact (Nat.even_sub ((card_le_univ Z).trans (Nat.card_eq_fintype_card (α := G ⧸ D)).ge)).2
      (iff_of_true hv hZ)
  · rintro B hB ⟨x, y, hx, hy, -⟩
    exact h2 B hB ⟨_, hx⟩ ⟨_, hy, y.2⟩

end HardCase
