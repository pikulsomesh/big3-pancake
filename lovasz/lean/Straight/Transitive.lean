import Straight.Odd
import Straight.Cosets
import Girth6.Graph

/-! Cubic vertex-transitive graphs in which every vertex is on exactly one 6-cycle (`STRAIGHT.md`,
Theorem 9). They need not be Cayley graphs. -/

namespace Straight

universe u

open Finset SimpleGraph Girth6
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] Quotient.decidableEq

/-- The two kinds of steps along a point: `x` and `y` are joined by an edge that is on no 6-cycle, or
they are opposite vertices of a 6-cycle. -/
def Step {V : Type*} (X : SimpleGraph V) (x y : V) : Prop :=
  X.Adj x y ∧ s(x, y) ∉ sixEdges X ∨ ∃ w : X.Walk x x, w.IsCycle ∧ w.length = 6 ∧ w.getVert 3 = y

/-- The point of `x`: all vertices that can be reached by these steps. -/
def point {V : Type*} (X : SimpleGraph V) (x : V) : Set V := {y | Relation.EqvGen (Step X) x y}

/-- Two vertices on one 6-cycle. -/
def SameHexagon {V : Type*} (X : SimpleGraph V) (x y : V) : Prop :=
  ∃ w : X.Walk x x, w.IsCycle ∧ w.length = 6 ∧ y ∈ w.support

/-- The points as an equivalence relation. -/
def ptS {V : Type*} (X : SimpleGraph V) : Setoid V := Relation.EqvGen.setoid (Step X)

variable {V : Type u} {X : SimpleGraph V}

lemma Step.map {x y : V} (h : Step X x y) (φ : X ≃g X) : Step X (φ x) (φ y) := by
  rcases h with ⟨h1, h2⟩ | ⟨w, h1, h2, h3⟩
  · exact Or.inl ⟨φ.map_rel_iff.2 h1, fun h => h2 ((sixEdges_map φ x y).1 h)⟩
  · refine Or.inr ⟨w.map φ.toHom, h1.map φ.injective, by rw [Walk.length_map, h2], ?_⟩
    rw [Walk.getVert_map, h3]; rfl

lemma eqv_map {x y : V} (h : Relation.EqvGen (Step X) x y) (φ : X ≃g X) :
    Relation.EqvGen (Step X) (φ x) (φ y) := by
  induction h with
  | rel x y h => exact .rel _ _ (h.map φ)
  | refl x => exact .refl _
  | symm x y _ h => exact .symm _ _ h
  | trans x y z _ _ h h' => exact .trans _ _ _ h h'

/-- The automorphisms as a group of permutations. -/
def auts (X : SimpleGraph V) : Subgroup (Equiv.Perm V) where
  carrier := {σ | ∀ x y, X.Adj (σ x) (σ y) ↔ X.Adj x y}
  mul_mem' h h' x y := (h _ _).trans (h' x y)
  one_mem' _ _ := Iff.rfl
  inv_mem' {σ} h x y := by
    have h := h (σ⁻¹ x) (σ⁻¹ y)
    have e : ∀ z, σ (σ⁻¹ z) = z := fun z => σ.apply_symm_apply z
    rw [e, e] at h
    exact h.symm

/-- An element of this group as an automorphism. -/
def autI (σ : auts X) : X ≃g X := ⟨σ.1, fun {x y} => σ.2 x y⟩

/-- Automorphisms act on the points. -/
@[instance_reducible] def ptAct (X : SimpleGraph V) : MulAction (auts X) (Quotient (ptS X)) where
  smul σ := Quotient.map σ.1 fun _ _ h => eqv_map h (autI σ)
  one_smul q := by induction q using Quotient.inductionOn; rfl
  mul_smul φ ψ q := by induction q using Quotient.inductionOn; rfl

/-- The steps in terms of labels. -/
lemma step_iff {H : Type u} [Fintype H] [DecidableEq H] {ee : H × Fin 6 ≃ V}
    {τ : H × Fin 6 → H × Fin 6} (hhex : OneHexagon X)
    (hadj : ∀ x y, (X.comap ee).Adj x y ↔ y = τ x ∨ nb x y) (hn : ∀ x, ¬ nb x (τ x))
    (hnb : ∀ x y, nb x y ↔ s(ee x, ee y) ∈ sixEdges X) (x y : H × Fin 6) :
    Step X (ee x) (ee y) ↔ y = τ x ∨ y = mA (mB (mA x)) := by
  -- the third vertex of a 6-cycle
  have key : ∀ x, ∀ w : X.Walk (ee x) (ee x), w.IsCycle → w.length = 6 →
      w.getVert 3 = ee (mA (mB (mA x))) := by
    intro x w h1 h2
    let z : ℕ → H × Fin 6 := fun i => ee.symm (w.getVert i)
    have hz : ∀ i, ee (z i) = w.getVert i := fun i => ee.apply_symm_apply _
    have z0 : z 0 = x := by simp [z]
    have hs : ∀ i, i < 6 → nb (z i) (z (i + 1)) := fun i hi => by
      rw [hnb, hz, hz]
      refine ⟨_, w, h1, h2, ?_⟩
      rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
      exact Walk.toSubgraph_adj_getVert w (by omega)
    have hd : ∀ i, i < 4 → z (i + 2) ≠ z i := fun i hi h => by
      have h := congrArg ee h
      rw [hz, hz] at h
      have := h1.getVert_injOn' (x₁ := i + 2) (x₂ := i) (by simp only [Set.mem_ofPred_eq]; omega)
        (by simp only [Set.mem_ofPred_eq]; omega) h
      omega
    have s0 := (Girth6.nb_iff _ _).1 (hs 0 (by omega))
    have s1 := (Girth6.nb_iff _ _).1 (hs 1 (by omega))
    have s2 := (Girth6.nb_iff _ _).1 (hs 2 (by omega))
    have d0 := hd 0 (by omega)
    have d1 := hd 1 (by omega)
    norm_num at s0 s1 s2 d0 d1
    rw [z0] at s0 d0
    have hb : ∀ x : H × Fin 6, mB (mA (mB x)) = mA (mB (mA x)) := by
      have : ∀ i, mb (ma (mb i)) = ma (mb (ma i)) := by decide
      exact fun x => Prod.ext rfl (this x.2)
    rw [← hz 3]; congr 1
    rcases s0 with s0 | s0
    · rw [s0, mA_mA] at s1
      have s1 := s1.resolve_left d0
      rw [s1, mB_mB] at s2
      exact s2.resolve_right fun h => d1 (h.trans s0.symm)
    · rw [s0, mB_mB] at s1
      have s1 := s1.resolve_right d0
      rw [s1, mA_mA] at s2
      rw [s2.resolve_left fun h => d1 (h.trans s0.symm), hb]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨w, h1, h2, h3⟩)
    · exact Or.inl (((hadj x y).1 h1).resolve_right fun h => h2 ((hnb x y).1 h))
    · right; exact ee.injective (h3.symm.trans (key x w h1 h2))
  · rintro (rfl | rfl)
    · exact Or.inl ⟨(hadj x _).2 (Or.inl rfl), fun h => hn x ((hnb _ _).2 h)⟩
    · obtain ⟨w, h1, h2, -⟩ := hhex (ee x)
      exact Or.inr ⟨w, h1, h2, key x w h1 h2⟩

section
variable {H : Type u} [Fintype H] [DecidableEq H] {ee : H × Fin 6 ≃ V} {τ : H × Fin 6 → H × Fin 6}

/-- The hexagons of a graph with labels. -/
def hexesT (ττ : ∀ x, τ (τ x) = x) (τ_ne : ∀ x, τ x ≠ x) (hn : ∀ x, ¬ nb x (τ x)) :
    Hexes (H × Fin 6) where
  τ := τ
  α := mA
  β := mB
  ττ := ττ
  αα := mA_mA
  ββ := mB_mB
  braid x := by
    have : ∀ i, ma (mb (ma i)) = mb (ma (mb i)) := by decide
    exact Prod.ext rfl (this x.2)
  τ_ne := τ_ne
  α_ne x h := nb_ne ((Girth6.nb_iff x _).2 (Or.inl rfl)) h.symm
  β_ne x h := nb_ne ((Girth6.nb_iff x _).2 (Or.inr rfl)) h.symm
  αβ_ne := mA_ne_mB
  o_ne x h := by
    have : ∀ i, ma (mb (ma i)) ≠ i := by decide
    exact this _ (congrArg Prod.snd h)
  τα_ne x h := hn x ((Girth6.nb_iff _ _).2 (Or.inl h))
  τβ_ne x h := hn x ((Girth6.nb_iff _ _).2 (Or.inr h))

variable (ττ : ∀ x, τ (τ x) = x) (τ_ne : ∀ x, τ x ≠ x) (hn : ∀ x, ¬ nb x (τ x))
  (hhex : OneHexagon X) (hadj : ∀ x y, (X.comap ee).Adj x y ↔ y = τ x ∨ nb x y)
  (hnb : ∀ x y, nb x y ↔ s(ee x, ee y) ∈ sixEdges X)

/-- The point of a label. -/
def ptT (X : SimpleGraph V) (ee : H × Fin 6 ≃ V) (x : H × Fin 6) : Quotient (ptS X) :=
  Quotient.mk _ (ee x)

lemma ptT_eq {x y : H × Fin 6} : ptT X ee x = ptT X ee y ↔ ee y ∈ point X (ee x) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

include hhex hadj hnb in
/-- The points, if adjacent vertices of a hexagon are on different points. -/
lemma circlesT [Fintype V] (hconn : X.Connected) {n : ℕ}
    (h1 : ∀ x y, s(x, y) ∈ sixEdges X → y ∉ point X x) (hc : ∀ x, (point X x).ncard = 2 * n) :
    Circles (hexesT ττ τ_ne hn) (ptT X ee) n := by
  have hst := step_iff hhex hadj hn hnb
  have pτ : ∀ x, ptT X ee (τ x) = ptT X ee x := fun x =>
    Quotient.sound (.rel _ _ ((hst _ _).2 (Or.inl (ττ x).symm)))
  have po : ∀ x, ptT X ee ((hexesT ττ τ_ne hn).o x) = ptT X ee x := fun x =>
    (ptT_eq.2 (.rel _ _ ((hst _ _).2 (Or.inr rfl)))).symm
  have pα : ∀ x, ptT X ee (mA x) ≠ ptT X ee x := fun x h =>
    h1 _ _ ((hnb _ _).1 ((Girth6.nb_iff x _).2 (Or.inl rfl))) (ptT_eq.1 h.symm)
  have pβ : ∀ x, ptT X ee (mB x) ≠ ptT X ee x := fun x h =>
    h1 _ _ ((hnb _ _).1 ((Girth6.nb_iff x _).2 (Or.inr rfl))) (ptT_eq.1 h.symm)
  refine ⟨pτ, po, pα, pβ, fun x h => ?_, fun q => ?_, fun f q k1 k2 x y hx hy => ?_,
    con_of pτ po (fun q => ?_) fun R r1 r2 r3 x y hx => ?_⟩
  · have e : ptT X ee (mB x) = ptT X ee (mB (mA x)) := by
      rw [← po (mB x)]; exact congrArg _ ((hexesT ττ τ_ne hn).oβ x)
    exact pβ (mA x) (e.symm.trans h.symm)
  · induction q using Quotient.inductionOn with
    | h v =>
      rw [← hc v, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ ee.injective]
      congr 1; ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact Quotient.exact (mem_filter.1 (mem_coe.1 hx)).2.symm
      · intro hw
        refine ⟨ee.symm w, mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩), ee.apply_symm_apply w⟩
        exact (Quotient.sound (by rw [ee.apply_symm_apply]; exact hw) :
          (Quotient.mk (ptS X) v) = Quotient.mk _ (ee (ee.symm w))).symm
  · have key : ∀ v w : V, Relation.EqvGen (Step X) v w → (Quotient.mk (ptS X) v = q) →
        f (ee.symm v) = f (ee.symm w) := by
      intro v w h
      induction h with
      | rel v w h =>
        intro hv
        obtain ⟨v, rfl⟩ := ee.surjective v
        obtain ⟨w, rfl⟩ := ee.surjective w
        rw [ee.symm_apply_apply, ee.symm_apply_apply]
        rcases (hst v w).1 h with rfl | rfl
        exacts [(k1 v hv).symm, (k2 v hv).symm]
      | refl v => exact fun _ => rfl
      | symm v w h ih => exact fun hv => (ih ((Quotient.sound h).trans hv)).symm
      | trans u v w h h' ih ih' =>
        exact fun hv => (ih hv).trans (ih' ((Quotient.sound h).symm.trans hv))
    have := key (ee x) (ee y) (ptT_eq.1 (hx.trans hy.symm)) hx
    rwa [ee.symm_apply_apply, ee.symm_apply_apply] at this
  · induction q using Quotient.inductionOn with
    | h v => exact ⟨ee.symm v, congrArg _ (ee.apply_symm_apply v)⟩
  · obtain ⟨p⟩ := hconn.preconnected (ee x) (ee y)
    have key : ∀ v w : V, X.Walk v w → R (ee.symm v) → R (ee.symm w) := by
      intro v w p
      induction p with
      | nil => exact id
      | @cons u v w h _ ih =>
        intro hu
        refine ih ?_
        obtain ⟨u, rfl⟩ := ee.surjective u
        obtain ⟨v, rfl⟩ := ee.surjective v
        rw [ee.symm_apply_apply] at hu ⊢
        rcases (hadj u v).1 h with rfl | h
        · exact r1 _ hu
        · rcases (Girth6.nb_iff _ _).1 h with rfl | rfl
          exacts [r2 _ hu, r3 _ hu]
    have := key _ _ p (by rwa [ee.symm_apply_apply])
    rwa [ee.symm_apply_apply] at this

include hnb in
lemma same_fst {x y : H × Fin 6} (h : SameHexagon X (ee x) (ee y)) : x.1 = y.1 := by
  obtain ⟨w, h1, h2, h3⟩ := h
  obtain ⟨i, hi, hi'⟩ := Walk.mem_support_iff_exists_getVert.1 h3
  have key : ∀ i, i ≤ 6 → (ee.symm (w.getVert i)).1 = x.1 := by
    intro i
    induction i with
    | zero => intro _; rw [Walk.getVert_zero, ee.symm_apply_apply]
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      refine ((hnb (ee.symm (w.getVert i)) (ee.symm (w.getVert (i + 1)))).2 ?_).1.symm
      rw [ee.apply_symm_apply, ee.apply_symm_apply]
      refine ⟨_, w, h1, h2, ?_⟩
      rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet]
      exact Walk.toSubgraph_adj_getVert w (by omega)
  have := key i (by omega)
  rw [hi, ee.symm_apply_apply] at this
  exact this.symm

include hhex hadj hnb in
/-- The points, if two of them are on at most one hexagon. -/
lemma psT [Fintype V] (hconn : X.Connected) {n : ℕ}
    (h1 : ∀ x y, s(x, y) ∈ sixEdges X → y ∉ point X x) (hc : ∀ x, (point X x).ncard = 2 * n)
    (h2 : ∀ x y x' y', s(x, y) ∈ sixEdges X → s(x', y') ∈ sixEdges X → x' ∈ point X x →
      y' ∈ point X y → SameHexagon X x x') :
    PS (hexesT ττ τ_ne hn) (ptT X ee) n := by
  have C := circlesT ττ τ_ne hn hhex hadj hnb hconn h1 hc
  refine ⟨C, fun x y h h' => ?_⟩
  have e1 := same_fst hnb (h2 (ee x) (ee (mA x)) (ee y) (ee (mA y))
    ((hnb _ _).1 ((Girth6.nb_iff _ _).2 (Or.inl rfl))) ((hnb _ _).1 ((Girth6.nb_iff _ _).2 (Or.inl rfl)))
    (ptT_eq.1 h) (ptT_eq.1 h'))
  have key : ∀ i j : Fin 6, j = i ∨ j = ma i ∨ j = mb i ∨ j = ma (mb i) ∨ j = mb (ma i) ∨
      j = ma (mb (ma i)) := by decide
  have po := C.po
  rcases key x.2 y.2 with e | e | e | e | e | e
  · exact Prod.ext e1 e.symm
  · obtain rfl : y = mA x := Prod.ext e1.symm e
    exact absurd h.symm (C.pα x)
  · obtain rfl : y = mB x := Prod.ext e1.symm e
    exact absurd h.symm (C.pβ x)
  · obtain rfl : y = mA (mB x) := Prod.ext e1.symm e
    refine absurd ?_ (C.pα x)
    rw [← C.po, (hexesT ττ τ_ne hn).oα]; exact h.symm
  · obtain rfl : y = mB (mA x) := Prod.ext e1.symm e
    refine absurd ?_ (C.pβ x)
    rw [← C.po, (hexesT ττ τ_ne hn).oβ]; exact h.symm
  · obtain rfl : y = mA (mB (mA x)) := Prod.ext e1.symm e
    refine absurd ?_ (C.pβ (mA x))
    have : mA (mA (mB (mA x))) = mB (mA x) := mA_mA _
    exact (h'.trans (congrArg (ptT X ee) this)).symm

include hnb in
/-- Automorphisms as symmetries of the points. -/
lemma symmT (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (n : ℕ) :
    @Symm _ _ _ (hexesT ττ τ_ne hn) (ptT X ee) (fun _ => True) n (auts X) _ (ptAct X) := by
  let _ := ptAct X
  let L : auts X → Equiv.Perm (H × Fin 6) := fun σ => (ee.trans σ.1).trans ee.symm
  have hL : ∀ σ x, ee (L σ x) = σ.1 (ee x) := fun σ x => ee.apply_symm_apply _
  have hpt : ∀ σ x, σ • ptT X ee x = ptT X ee (L σ x) := fun σ x => by
    unfold ptT; rw [hL]; rfl
  have hnbL : ∀ σ x y, nb x y → nb (L σ x) (L σ y) := fun σ x y h => by
    rw [hnb, hL, hL]
    exact (sixEdges_map (autI σ) _ _).2 ((hnb _ _).1 h)
  have key : ∀ σ x, L σ (mA x) = mA (L σ x) ∧ L σ (mB x) = mB (L σ x) ∨
      L σ (mA x) = mB (L σ x) ∧ L σ (mB x) = mA (L σ x) := by
    intro σ x
    have a1 := (Girth6.nb_iff _ _).1 (hnbL σ x (mA x) ((Girth6.nb_iff _ _).2 (Or.inl rfl)))
    have a2 := (Girth6.nb_iff _ _).1 (hnbL σ x (mB x) ((Girth6.nb_iff _ _).2 (Or.inr rfl)))
    have a3 : L σ (mA x) ≠ L σ (mB x) := fun h => mA_ne_mB x ((L σ).injective h)
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exact absurd (a1.trans a2.symm) a3
    · exact Or.inl ⟨a1, a2⟩
    · exact Or.inr ⟨a1, a2⟩
    · exact absurd (a1.trans a2.symm) a3
  refine ⟨fun σ => ⟨L σ, fun x => ?_⟩, fun x y _ => ?_, fun _ => Iff.rfl, fun _ => Iff.rfl,
    Or.inl fun _ => trivial⟩
  · change ({ptT X ee (L σ x), ptT X ee (mA (L σ x)), ptT X ee (mB (L σ x))} : Finset _) =
      ({ptT X ee x, ptT X ee (mA x), ptT X ee (mB x)} : Finset _).image (σ • ·)
    simp only [image_insert, image_singleton, hpt]
    rcases key σ x with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, pair_comm (ptT X ee (mB (L σ x)))]
  · obtain ⟨φ, hφ⟩ := htrans (ee x) (ee y)
    let σ : auts X := ⟨φ.toEquiv, fun x y => φ.map_rel_iff⟩
    have hx : L σ x = y := ee.injective (by rw [hL]; exact hφ)
    refine ⟨σ, by rw [hpt, hx], ?_⟩
    change σ • ptT X ee (mA x) = ptT X ee (mA y) ∧ σ • ptT X ee (mB x) = ptT X ee (mB y) ∨
      σ • ptT X ee (mA x) = ptT X ee (mB y) ∧ σ • ptT X ee (mB x) = ptT X ee (mA y)
    rw [hpt, hpt, ← hx]
    rcases key σ x with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · left; rw [e1, e2]; exact ⟨rfl, rfl⟩
    · right; rw [e1, e2]; exact ⟨rfl, rfl⟩

end

/-- All points have the same number of vertices. -/
lemma card_point [Finite V] (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (u v : V) :
    (point X u).ncard = (point X v).ncard := by
  obtain ⟨φ, rfl⟩ := htrans u v
  rw [← Set.ncard_image_of_injective _ φ.injective]
  congr 1; ext w
  constructor
  · rintro ⟨y, hy, rfl⟩; exact eqv_map hy φ
  · intro hw
    refine ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
    have := eqv_map hw φ.symm
    rwa [φ.symm_apply_apply] at this

/-- The number of points. -/
lemma card_points [Finite V] : (Set.range (point X)).ncard = Nat.card (Quotient (ptS X)) := by
  have h : ∀ u v, Relation.EqvGen (Step X) u v → point X u = point X v := fun u v h => by
    ext w; exact ⟨fun h' => .trans _ _ _ (.symm _ _ h) h', fun h' => .trans _ _ _ h h'⟩
  let f : Quotient (ptS X) → Set V := Quotient.lift (point X) h
  have hf : Function.Injective f := by
    intro p q hpq
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    refine Quotient.sound ?_
    change point X _ = point X _ at hpq
    change _ ∈ point X _
    rw [hpq]; exact .refl _
  have e : Set.range (point X) = Set.range f := by
    ext s; constructor
    · rintro ⟨v, rfl⟩; exact ⟨Quotient.mk _ v, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn
      exact ⟨_, rfl⟩
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

section
variable {H : Type u} [Fintype H] [DecidableEq H] {ee : H × Fin 6 ≃ V} {τ : H × Fin 6 → H × Fin 6}

lemma adj_labels (hadj : ∀ x y, (X.comap ee).Adj x y ↔ y = τ x ∨ nb x y) :
    (∀ x, (X.comap ee).Adj x (τ x)) ∧ (∀ x, (X.comap ee).Adj x (mA x)) ∧
      ∀ x, (X.comap ee).Adj x (mB x) :=
  ⟨fun _ => (hadj _ _).2 (Or.inl rfl),
    fun _ => (hadj _ _).2 (Or.inr ((Girth6.nb_iff _ _).2 (Or.inl rfl))),
    fun _ => (hadj _ _).2 (Or.inr ((Girth6.nb_iff _ _).2 (Or.inr rfl)))⟩

lemma cycle_of_labels [Fintype V] [DecidableEq V] (ee : H × Fin 6 ≃ V) {v : H × Fin 6}
    (p : (X.comap ee).Walk v v) (hp : p.IsHamiltonianCycle) :
    ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle :=
  ⟨_, p.map (Hom.comap ee X), hp.map (f := Hom.comap ee X) ee.bijective⟩

/-- Links pair the vertices of a point. -/
lemma even_point [Finite V] (hhex : OneHexagon X)
    (hadj : ∀ x y, (X.comap ee).Adj x y ↔ y = τ x ∨ nb x y) (ττ : ∀ x, τ (τ x) = x)
    (τ_ne : ∀ x, τ x ≠ x) (hn : ∀ x, ¬ nb x (τ x))
    (hnb : ∀ x y, nb x y ↔ s(ee x, ee y) ∈ sixEdges X) (v : V) : ∃ n, (point X v).ncard = 2 * n := by
  have : Fintype V := Fintype.ofFinite _
  let s : Finset V := univ.filter fun w => w ∈ point X v
  have hs : (point X v).ncard = s.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [s]
  have h0 : ((s.card : ℕ) : ZMod 2) = 0 := by
    rw [card_eq_sum_ones, Nat.cast_sum]
    refine sum_involution (fun w _ => ee (τ (ee.symm w))) (fun w _ => by decide) (fun w _ _ h => ?_)
      (fun w hw => ?_) (fun w _ => ?_)
    · have := congrArg ee.symm h
      rw [ee.symm_apply_apply] at this
      exact τ_ne _ this
    · refine mem_filter.2 ⟨mem_univ _, .trans _ _ _ (mem_filter.1 hw).2 (.rel _ _ ?_)⟩
      have := (step_iff hhex hadj hn hnb (ee.symm w) (τ (ee.symm w))).2 (Or.inl rfl)
      rwa [ee.apply_symm_apply] at this
    · rw [ee.symm_apply_apply, ττ, ee.apply_symm_apply]
  rw [ZMod.natCast_eq_zero_iff] at h0
  exact ⟨_, hs.trans (Nat.mul_div_cancel' h0).symm⟩

end

/-- **Theorem 9 (a)** of `STRAIGHT.md`. A finite connected cubic graph is vertex-transitive, and every
vertex is on exactly one 6-cycle. Suppose that two vertices that are adjacent on a 6-cycle are on
different points, and that two points have at most one common 6-cycle. Each point has an even number
`2n` of vertices. If `n` is at least 27, or even and at least 6, the graph has a Hamilton cycle. -/
theorem hamilton_cycle_transitive [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X)
    (h1 : ∀ x y, s(x, y) ∈ sixEdges X → y ∉ point X x)
    (h2 : ∀ x y x' y', s(x, y) ∈ sixEdges X → s(x', y') ∈ sixEdges X → x' ∈ point X x →
      y' ∈ point X y → SameHexagon X x x') (n : ℕ) (v : V) (hc : (point X v).ncard = 2 * n)
    (hn : 27 ≤ n ∨ 6 ≤ n ∧ Even n) : ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨H, _, _, ee, τ, G, hadj, hn', hnb⟩ := OneHexagon.exists_good hconn hcubic htrans hhex
  have hc' : ∀ x, (point X x).ncard = 2 * n := fun x => (card_point htrans x v).trans hc
  let _ := ptAct X
  have : Fintype (Quotient (ptS X)) := Fintype.ofFinite _
  have P := psT G.inv G.ne hn' hhex hadj hnb hconn h1 hc' h2
  have S := symmT G.inv G.ne hn' hnb htrans n
  obtain ⟨eτ, eα, eβ⟩ := adj_labels hadj
  by_cases he : Even n
  · obtain ⟨p, hp⟩ := P.cycle S (by omega) he (X.comap ee) eτ eα eβ (ee.symm v)
    exact cycle_of_labels ee p (by convert hp)
  · by_cases hbip : X.IsBipartite
    · obtain ⟨χ, hχ⟩ := exists_chi hbip
      obtain ⟨p, hp⟩ := P.cycle_odd S (hn.resolve_right fun h => he h.2) (Nat.not_even_iff_odd.1 he)
        (χ := fun x => χ (ee x)) (fun x => hχ _ _ (eτ x)) (fun x => hχ _ _ (eα x))
        (fun x => hχ _ _ (eβ x)) (X.comap ee) eτ eα eβ (ee.symm v)
      exact cycle_of_labels ee p (by convert hp)
    · exact hamilton_cycle_of_oneHexagon X hconn hcubic htrans hhex hbip

/-- **Theorem 9 (b)** of `STRAIGHT.md`. A finite connected cubic graph is vertex-transitive, and every
vertex is on exactly one 6-cycle. Suppose that two vertices that are adjacent on a 6-cycle are on
different points. If the number of points is odd, the graph has a Hamilton cycle. Two points may have
several common 6-cycles. -/
theorem hamilton_cycle_transitive_odd [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    (hconn : X.Connected) (hcubic : ∀ v, (X.neighborSet v).ncard = 3)
    (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v) (hhex : OneHexagon X)
    (h1 : ∀ x y, s(x, y) ∈ sixEdges X → y ∉ point X x)
    (hodd : Odd (Set.range (point X)).ncard) : ∃ v, ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨H, _, _, ee, τ, G, hadj, hn', hnb⟩ := OneHexagon.exists_good hconn hcubic htrans hhex
  let _ := ptAct X
  have : Fintype (Quotient (ptS X)) := Fintype.ofFinite _
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨n, hc⟩ := even_point hhex hadj G.inv G.ne hn' hnb v
  have hc' : ∀ x, (point X x).ncard = 2 * n := fun x => (card_point htrans x v).trans hc
  have C := circlesT G.inv G.ne hn' hhex hadj hnb hconn h1 hc'
  have S := symmT G.inv G.ne hn' hnb htrans n
  obtain ⟨eτ, eα, eβ⟩ := adj_labels hadj
  have hv : Odd (Fintype.card (Quotient (ptS X))) := by
    rw [← Nat.card_eq_fintype_card, ← card_points]; exact hodd
  obtain ⟨p, hp⟩ := C.cycle S hv (X.comap ee) eτ eα eβ (ee.symm v)
  exact cycle_of_labels ee p (by convert hp)

end Straight
