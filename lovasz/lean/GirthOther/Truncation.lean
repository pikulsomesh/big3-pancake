import GirthOther.Paths
import GirthOther.Ladder
import Mathlib.Combinatorics.SimpleGraph.Dart

/-! Replacing every vertex of a cubic graph by a triangle changes neither the existence of a
Hamilton cycle nor that of a Hamilton path. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*} {Λ : SimpleGraph V}

lemma dart_ext {d d' : Λ.Dart} (h1 : d.fst = d'.fst) (h2 : d.snd = d'.snd) : d = d' :=
  Dart.ext _ _ (Prod.ext h1 h2)

/-- The truncation of `Λ`. Its vertices are the pairs (vertex, edge at it). Two of them are joined
when they have the same vertex, and when they are the two ends of the same edge. -/
def trunc (Λ : SimpleGraph V) : SimpleGraph Λ.Dart where
  Adj d d' := d' = d.symm ∨ (d ≠ d' ∧ d.fst = d'.fst)
  symm := ⟨by
    rintro d d' (rfl | ⟨h1, h2⟩)
    exacts [Or.inl (Dart.symm_symm d).symm, Or.inr ⟨h1.symm, h2.symm⟩]⟩
  loopless := ⟨by
    rintro d (h | h)
    exacts [Dart.symm_ne d h.symm, h.1 rfl]⟩

/-! ### From the graph to its truncation -/

/-- Lift a spanning subgraph: keep its edges, and at each vertex `v` drop the triangle side between
the edges to `o v` and `o' v`. -/
def lift (F : SimpleGraph V) (o o' : V → V) : SimpleGraph Λ.Dart where
  Adj d d' := (d' = d.symm ∧ F.Adj d.fst d.snd) ∨
    (d ≠ d' ∧ d.fst = d'.fst ∧ s(d.snd, d'.snd) ≠ s(o d.fst, o' d.fst))
  symm := ⟨by
    rintro d d' (⟨rfl, h⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨(Dart.symm_symm d).symm, h.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm, by rwa [← h2, Sym2.eq_swap]⟩⟩
  loopless := ⟨by
    rintro d (⟨h, -⟩ | h)
    exacts [Dart.symm_ne d h.symm, h.1 rfl]⟩

section
variable [Finite V] (hcub : ∀ v, (Λ.neighborSet v).ncard = 3)
include hcub

/-- The lifted subgraph is connected, has at most two edges at each vertex, and exactly two if `F`
has. -/
lemma lift_spec {F : SimpleGraph V} (hF : F ≤ Λ) (hc : F.Connected)
    (h2 : ∀ v, (F.neighborSet v).ncard ≤ 2) : ∃ A, A ≤ trunc Λ ∧ A.Connected ∧
      (∀ d, (A.neighborSet d).ncard ≤ 2) ∧ (TwoReg F → TwoReg A) := by
  classical
  have : Finite Λ.Dart := Finite.of_injective _ Dart.toProd_injective
  have : ∀ v, ∃ o o', Λ.Adj v o ∧ Λ.Adj v o' ∧ o ≠ o' ∧ ∀ w, F.Adj v w → w = o ∨ w = o' := by
    intro v
    obtain ⟨x, y, z, n1, n2, n3, N⟩ := nbs hcub v
    have ax := (N x).2 (by simp); have ay := (N y).2 (by simp); have az := (N z).2 (by simp)
    by_contra hcon
    push Not at hcon
    obtain ⟨p, p1, p2, p3⟩ := hcon x y ax ay n1
    obtain ⟨q, q1, q2, q3⟩ := hcon x z ax az n2
    obtain ⟨r, r1, r2, r3⟩ := hcon y z ay az n3
    have hp : p = z := by have := (N p).1 (hF p1); tauto
    have hq : q = y := by have := (N q).1 (hF q1); tauto
    have hr : r = x := by have := (N r).1 (hF r1); tauto
    subst hp hq hr
    have : (F.neighborSet v).ncard = 3 := by
      have e : F.neighborSet v = Λ.neighborSet v := by
        ext t
        refine ⟨fun h => hF h, fun h => ?_⟩
        rcases (N t).1 h with rfl | rfl | rfl <;> assumption
      rw [e, hcub]
    have := h2 v; omega
  choose o o' ho ho' hne hall using this
  choose m hm1 hm2 hm3 N using fun v => third hcub (ho v) (ho' v) (hne v)
  let A : SimpleGraph Λ.Dart := lift F o o'
  let M : V → Λ.Dart := fun v => ⟨(v, m v), hm1 v⟩
  have hAM : ∀ d : Λ.Dart, d ≠ M d.fst → A.Adj d (M d.fst) := by
    intro d hd
    refine Or.inr ⟨hd, rfl, ?_⟩
    show s(d.snd, m d.fst) ≠ _
    intro h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    exacts [hm3 _ h.symm, hm2 _ h.symm]
  have hrM : ∀ d : Λ.Dart, A.Reachable d (M d.fst) := by
    intro d
    by_cases h : d = M d.fst
    · conv_rhs => rw [← h]
    · exact (hAM d h).reachable
  have hlink : ∀ {u v}, F.Adj u v → A.Reachable (M u) (M v) := by
    intro u v h
    let d : Λ.Dart := ⟨(u, v), hF h⟩
    have h1 : A.Adj d d.symm := Or.inl ⟨rfl, h⟩
    exact ((hrM d).symm.trans h1.reachable).trans (hrM d.symm)
  -- the neighbours
  have hsub : ∀ d, A.neighborSet d ⊆ if d.snd = m d.fst then
      {d' | d'.fst = d.fst ∧ (d'.snd = o d.fst ∨ d'.snd = o' d.fst)} else {d.symm, M d.fst} := by
    rintro d d' (⟨rfl, h⟩ | ⟨h1, h2, h3⟩)
    · have hx := hall _ _ h
      have : d.snd ≠ m d.fst := by
        rcases hx with h | h <;> rw [h]
        exacts [hm2 _, hm3 _]
      rw [if_neg this]; exact Or.inl rfl
    · have k1 := (N d.fst d.snd).1 d.adj
      have k2 := (N d.fst d'.snd).1 (h2 ▸ d'.adj)
      have k3 : d.snd ≠ d'.snd := fun h => h1 (dart_ext h2 h)
      split_ifs with h
      · refine ⟨h2.symm, ?_⟩
        rcases k2 with k | k | k
        exacts [Or.inl k, Or.inr k, absurd (h.trans k.symm) k3]
      · right
        refine dart_ext h2.symm ?_
        show d'.snd = m d.fst
        rcases k2 with k | k | k
        · rcases k1 with k' | k' | k'
          · exact absurd (k'.trans k.symm) k3
          · exact absurd (by rw [k, k', Sym2.eq_swap]) h3
          · exact absurd k' h
        · rcases k1 with k' | k' | k'
          · exact absurd (by rw [k, k']) h3
          · exact absurd (k'.trans k.symm) k3
          · exact absurd k' h
        · exact k
  let O : V → Λ.Dart := fun v => ⟨(v, o v), ho v⟩
  let O' : V → Λ.Dart := fun v => ⟨(v, o' v), ho' v⟩
  have hOO : ∀ v, {d' : Λ.Dart | d'.fst = v ∧ (d'.snd = o v ∨ d'.snd = o' v)} = {O v, O' v} := by
    intro v; ext d
    constructor
    · rintro ⟨h1, h2 | h2⟩
      exacts [Or.inl (dart_ext h1 h2), Or.inr (dart_ext h1 h2)]
    · rintro (rfl | rfl)
      exacts [⟨rfl, Or.inl rfl⟩, ⟨rfl, Or.inr rfl⟩]
  have hle : ∀ d, (A.neighborSet d).ncard ≤ 2 := by
    intro d
    refine (Set.ncard_le_ncard (hsub d) (Set.toFinite _)).trans ?_
    split_ifs
    · rw [hOO]; exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    · exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  refine ⟨A, ?_, ?_, hle, fun hreg d => le_antisymm (hle d) ?_⟩
  · rintro d d' (⟨h, -⟩ | ⟨h1, h2, -⟩)
    exacts [Or.inl h, Or.inr ⟨h1, h2⟩]
  · obtain ⟨v⟩ := hc.nonempty
    have : Nonempty Λ.Dart := ⟨O v⟩
    refine SimpleGraph.Connected.mk fun d e => ?_
    refine ((hrM d).trans ?_).trans (hrM e).symm
    obtain ⟨q⟩ := hc.preconnected d.fst e.fst
    generalize d.fst = p at q
    generalize e.fst = r at q
    induction q with
    | nil => exact .refl _
    | cons h _ ih => exact (hlink h).trans ih
  · by_cases h : d.snd = m d.fst
    · have hd : d = M d.fst := dart_ext rfl h
      have h1 : O d.fst ≠ d := fun e => hm2 d.fst ((congrArg (fun d : Λ.Dart => d.snd) e).trans h)
      have h2 : O' d.fst ≠ d := fun e => hm3 d.fst ((congrArg (fun d : Λ.Dart => d.snd) e).trans h)
      have h3 : O d.fst ≠ O' d.fst := fun e => hne d.fst (congrArg (fun d : Λ.Dart => d.snd) e)
      rw [← Set.ncard_pair h3]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ (rfl | rfl)
      · have := hAM (O d.fst) (fun e => h1 (e.trans hd.symm))
        rw [show M (O d.fst).fst = d from hd.symm] at this; exact this.symm
      · have := hAM (O' d.fst) (fun e => h2 (e.trans hd.symm))
        rw [show M (O' d.fst).fst = d from hd.symm] at this; exact this.symm
    · have hd : d ≠ M d.fst := fun e => h (congrArg (fun d : Λ.Dart => d.snd) e)
      -- both kept edges at `v` belong to `F`
      have hFd : F.Adj d.fst d.snd := by
        have hs : F.neighborSet d.fst ⊆ {o d.fst, o' d.fst} := fun w hw => hall _ _ hw
        have := Set.eq_of_subset_of_ncard_le hs (by
          rw [hreg, Set.ncard_pair (hne _)]) (Set.toFinite _)
        show d.snd ∈ F.neighborSet d.fst
        rw [this]
        rcases (N d.fst d.snd).1 d.adj with k | k | k
        exacts [Or.inl k, Or.inr k, absurd k h]
      have h3 : d.symm ≠ M d.fst := fun e =>
        d.adj.ne (congrArg (fun d : Λ.Dart => d.fst) e).symm
      rw [← Set.ncard_pair h3]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      rintro _ (rfl | rfl)
      exacts [Or.inl ⟨rfl, hFd⟩, hAM d hd]

/-! ### From the truncation to the graph -/

/-- Contract the triangles: a connected spanning subgraph of the truncation, with at most two edges
at each vertex and exactly two except at two ends, gives one of the graph. -/
lemma contract_spec [Nonempty V] {P : SimpleGraph Λ.Dart} (hP : P ≤ trunc Λ) (hc : P.Connected)
    (h2 : ∀ d, (P.neighborSet d).ncard ≤ 2) (s e : Λ.Dart)
    (hse : ∀ d, d ≠ s → d ≠ e → (P.neighborSet d).ncard = 2) : ∃ F, F ≤ Λ ∧ F.Connected ∧
      (∀ v, (F.neighborSet v).ncard ≤ 2) ∧ (TwoReg P → TwoReg F) := by
  classical
  have : Finite Λ.Dart := Finite.of_injective _ Dart.toProd_injective
  -- `T`: vertices of the truncation whose only edge is the link
  let T : Λ.Dart → Prop := fun d => ∀ d', P.Adj d d' → d' = d.symm
  have hT1 : ∀ d, T d → (P.neighborSet d).ncard ≤ 1 := fun d h => by
    refine (Set.ncard_le_ncard (t := {d.symm}) (fun d' h' => h d' h') (Set.toFinite _)).trans ?_
    rw [Set.ncard_singleton]
  have hTse : ∀ d, T d → d = s ∨ d = e := fun d h => by
    by_contra hcon; push Not at hcon
    have := hse d hcon.1 hcon.2; have := hT1 d h; omega
  -- the three darts at a vertex
  have h3 : ∀ v, ∃ d₁ d₂ d₃ : Λ.Dart, d₁ ≠ d₂ ∧ d₁ ≠ d₃ ∧ d₂ ≠ d₃ ∧
      ∀ d : Λ.Dart, d.fst = v ↔ d = d₁ ∨ d = d₂ ∨ d = d₃ := by
    intro v
    obtain ⟨x, y, z, n1, n2, n3, N⟩ := nbs hcub v
    refine ⟨⟨(v, x), (N x).2 (by simp)⟩, ⟨(v, y), (N y).2 (by simp)⟩, ⟨(v, z), (N z).2 (by simp)⟩,
      fun e => n1 (congrArg (fun d : Λ.Dart => d.snd) e),
      fun e => n2 (congrArg (fun d : Λ.Dart => d.snd) e),
      fun e => n3 (congrArg (fun d : Λ.Dart => d.snd) e), fun d => ⟨fun h => ?_, ?_⟩⟩
    · rcases (N d.snd).1 (h ▸ d.adj) with k | k | k
      exacts [Or.inl (dart_ext h k), Or.inr (Or.inl (dart_ext h k)), Or.inr (Or.inr (dart_ext h k))]
    · rintro (rfl | rfl | rfl) <;> rfl
  have hnT : ∀ v, ∃ d : Λ.Dart, d.fst = v ∧ ¬ T d := by
    intro v
    obtain ⟨d₁, d₂, d₃, n1, n2, n3, N⟩ := h3 v
    by_contra hcon; push Not at hcon
    have a1 := hTse _ (hcon d₁ ((N _).2 (by simp)))
    have a2 := hTse _ (hcon d₂ ((N _).2 (by simp)))
    have a3 := hTse _ (hcon d₃ ((N _).2 (by simp)))
    rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;>
      simp_all
  have hclosed : ∀ (S : Set Λ.Dart) d, d ∈ S → (∀ u ∈ S, ∀ t, P.Adj u t → t ∈ S) → ∀ w, w ∈ S :=
    fun S d hd h w => all_of_closed hc S hd h w
  -- each dart has a partner at the same vertex
  have hpart : ∀ d : Λ.Dart, ∃ d' : Λ.Dart, d' ≠ d ∧ d'.fst = d.fst := by
    intro d
    obtain ⟨d₁, d₂, d₃, n1, n2, n3, N⟩ := h3 d.fst
    by_cases h : d = d₁
    · exact ⟨d₂, h ▸ n1.symm, (N _).2 (by simp)⟩
    · exact ⟨d₁, Ne.symm h, (N _).2 (by simp)⟩
  have hTT : ∀ d, T d → ¬ T d.symm := by
    intro d h h'
    obtain ⟨d', h1, h4⟩ := hpart d
    have := hclosed {d, d.symm} d (Or.inl rfl) (by
      rintro u (rfl | rfl) t ht
      · exact Or.inr (h t ht)
      · left; rw [h' t ht, Dart.symm_symm]) d'
    rcases this with h | h
    · exact h1 h
    · rw [h] at h4; exact d.adj.ne h4.symm
  have hTlink : ∀ {d d'}, P.Adj d d' → d.fst = d'.fst → ¬ T d := fun {d d'} h h1 h' => by
    rw [h' d' h] at h1; exact d.adj.ne h1
  let F : SimpleGraph V :=
    { Adj := fun u v => ∃ d : Λ.Dart, d.fst = u ∧ d.snd = v ∧ P.Adj d d.symm ∧ ¬ T d ∧ ¬ T d.symm
      symm := ⟨by
        rintro _ _ ⟨d, rfl, rfl, h, h1, h2⟩
        exact ⟨d.symm, rfl, rfl, by rw [Dart.symm_symm]; exact h.symm, h2,
          by rwa [Dart.symm_symm]⟩⟩
      loopless := ⟨by rintro _ ⟨d, rfl, h, -⟩; exact d.adj.ne h.symm⟩ }
  have hF : ∀ d : Λ.Dart, F.Adj d.fst d.snd ↔ P.Adj d d.symm ∧ ¬ T d ∧ ¬ T d.symm := by
    intro d
    constructor
    · rintro ⟨d', h1, h2, h⟩; rwa [dart_ext h1 h2] at h
    · exact fun h => ⟨d, rfl, rfl, h⟩
  -- a neighbour that is not the link is on the triangle
  have htri : ∀ {d d'}, P.Adj d d' → d' ≠ d.symm → d ≠ d' ∧ d.fst = d'.fst := fun h h' =>
    (hP h).resolve_left h'
  -- not all three links at a triangle are used by darts outside `T`
  have hthree : ∀ v, ¬ ∀ d : Λ.Dart, d.fst = v → P.Adj d d.symm ∧ ¬ T d := by
    intro v hall
    obtain ⟨d₁, d₂, d₃, n1, n2, n3, N⟩ := h3 v
    have f1 : d₁.fst = v := (N _).2 (by simp)
    have f2 : d₂.fst = v := (N _).2 (by simp)
    have f3 : d₃.fst = v := (N _).2 (by simp)
    -- each has a side
    have side : ∀ d : Λ.Dart, d.fst = v → ∃ d', d'.fst = v ∧ d ≠ d' ∧ P.Adj d d' := by
      intro d hd
      have := (hall d hd).2
      simp only [T] at this; push Not at this
      obtain ⟨d', h1, h2⟩ := this
      exact ⟨d', (htri h1 h2).2.symm.trans hd, (htri h1 h2).1, h1⟩
    -- and only one
    have one : ∀ d d' d'' : Λ.Dart, d.fst = v → d'.fst = v → d''.fst = v → P.Adj d d' → P.Adj d d'' →
        d' = d'' := by
      intro d d' d'' h h' h'' a1 a2
      by_contra hne
      have m1 : d.symm ≠ d' := fun e => d.adj.ne (h.trans (h'.symm.trans
        (congrArg (fun d : Λ.Dart => d.fst) e).symm))
      have m2 : d.symm ≠ d'' := fun e => d.adj.ne (h.trans (h''.symm.trans
        (congrArg (fun d : Λ.Dart => d.fst) e).symm))
      have hs : ({d.symm, d', d''} : Set Λ.Dart) ⊆ P.neighborSet d := by
        rintro _ (rfl | rfl | rfl); exacts [(hall d h).1, a1, a2]
      have := (Set.ncard_le_ncard hs (Set.toFinite _)).trans (h2 d)
      rw [Set.ncard_eq_three.2 ⟨_, _, _, m1, m2, hne, rfl⟩] at this
      omega
    obtain ⟨x, x1, x2, x3⟩ := side d₁ f1
    obtain ⟨y, y1, y2, y3⟩ := side d₂ f2
    obtain ⟨z, z1, z2, z3⟩ := side d₃ f3
    rcases (N x).1 x1 with rfl | rfl | rfl
    · exact x2 rfl
    · rcases (N z).1 z1 with rfl | rfl | rfl
      · exact n3 (one _ _ _ f1 f2 f3 x3 z3.symm)
      · exact n2 (one _ _ _ f2 f1 f3 x3.symm z3.symm)
      · exact z2 rfl
    · rcases (N y).1 y1 with rfl | rfl | rfl
      · exact n3.symm (one _ _ _ f1 f3 f2 x3 y3.symm)
      · exact y2 rfl
      · exact n1 (one _ _ _ f3 f1 f2 x3.symm y3.symm)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨d, rfl, rfl, -⟩; exact d.adj
  · -- connected
    let f : Λ.Dart → V := fun d => if T d then d.snd else d.fst
    have hstep : ∀ d d', P.Adj d d' → F.Reachable (f d) (f d') := by
      intro d d' h
      by_cases hl : d' = d.symm
      · subst hl
        by_cases t1 : T d
        · have t2 := hTT d t1
          have : f d = f d.symm := by simp only [f, if_pos t1, if_neg t2]; rfl
          rw [this]
        · by_cases t2 : T d.symm
          · have : f d = f d.symm := by simp only [f, if_neg t1, if_pos t2]; rfl
            rw [this]
          · have : F.Adj (f d) (f d.symm) := by
              simp only [f, if_neg t1, if_neg t2]
              exact (hF d).2 ⟨h, t1, t2⟩
            exact this.reachable
      · have hs := (htri h hl).2
        have : f d = f d' := by
          simp only [f, if_neg (hTlink h hs), if_neg (hTlink h.symm hs.symm), hs]
        rw [this]
    refine SimpleGraph.Connected.mk fun u v => ?_
    obtain ⟨d, rfl, hd⟩ := hnT u
    obtain ⟨d', rfl, hd'⟩ := hnT v
    have key : ∀ a b, P.Walk a b → F.Reachable (f a) (f b) := by
      intro a b q
      induction q with
      | nil => exact .refl _
      | cons h _ ih => exact (hstep _ _ h).trans ih
    obtain ⟨q⟩ := hc.preconnected d d'
    have := key d d' q
    simpa only [f, if_neg hd, if_neg hd'] using this
  · -- at most two edges
    intro v
    by_contra hcon
    have hsub : F.neighborSet v ⊆ Λ.neighborSet v := by
      rintro _ ⟨d, rfl, rfl, -⟩; exact d.adj
    have e := Set.eq_of_subset_of_ncard_le hsub (by rw [hcub]; omega) (Set.toFinite _)
    refine hthree v ?_
    rintro d rfl
    have : d.snd ∈ F.neighborSet d.fst := by rw [e]; exact d.adj
    have := (hF d).1 this
    exact ⟨this.1, this.2.1⟩
  · -- exactly two
    intro hreg v
    have nT : ∀ d, ¬ T d := fun d h => by have := hT1 d h; rw [hreg d] at this; omega
    have hF' : ∀ d : Λ.Dart, F.Adj d.fst d.snd ↔ P.Adj d d.symm := fun d => by
      rw [hF]; exact ⟨fun h => h.1, fun h => ⟨h, nT _, nT _⟩⟩
    obtain ⟨d₁, d₂, d₃, n1, n2, n3, N⟩ := h3 v
    -- two unused links are impossible
    have two : ∀ x y z : Λ.Dart, x ≠ y → x ≠ z → y ≠ z → (∀ d : Λ.Dart, d.fst = v ↔ d = x ∨ d = y ∨ d = z) →
        ¬ P.Adj x x.symm → ¬ P.Adj y y.symm → False := by
      intro x y z m1 m2 m3 M a1 a2
      have full : ∀ p q r : Λ.Dart, p ≠ q → p ≠ r → q ≠ r →
          (∀ d : Λ.Dart, d.fst = v ↔ d = p ∨ d = q ∨ d = r) → ¬ P.Adj p p.symm →
          P.neighborSet p = {q, r} := by
        intro p q r k1 k2 k3 K a
        refine Set.eq_of_subset_of_ncard_le (fun d hd => ?_) ?_ (Set.toFinite _)
        · have hd' : P.Adj p d := hd
          have := htri hd' (fun e => a (e ▸ hd'))
          rcases (K d).1 (this.2.symm.trans ((K p).2 (by simp))) with h | h | h
          exacts [absurd h.symm this.1, Or.inl h, Or.inr h]
        · rw [hreg, Set.ncard_pair k3]
      have e1 := full x y z m1 m2 m3 M a1
      have e2 := full y x z m1.symm m3 m2 (fun d => by rw [M]; tauto) a2
      have b1 : P.Adj x y := by show y ∈ P.neighborSet x; rw [e1]; exact Or.inl rfl
      have b2 : P.Adj x z := by show z ∈ P.neighborSet x; rw [e1]; exact Or.inr rfl
      have b3 : P.Adj y z := by show z ∈ P.neighborSet y; rw [e2]; exact Or.inr rfl
      have e3 : P.neighborSet z = {x, y} := by
        symm
        refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
        · rintro _ (rfl | rfl); exacts [b2.symm, b3.symm]
        · rw [hreg, Set.ncard_pair m1]
      have hx : x.fst = v := (M x).2 (by simp)
      have := hclosed {x, y, z} x (by simp) (by
        rintro u (rfl | rfl | rfl) t ht
        · have : t ∈ P.neighborSet u := ht
          rw [e1] at this; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
        · have : t ∈ P.neighborSet u := ht
          rw [e2] at this; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto
        · have : t ∈ P.neighborSet u := ht
          rw [e3] at this; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢; tauto) x.symm
      have h5 := (M x.symm).2 (by simpa using this)
      exact x.adj.ne (hx.trans h5.symm)
    have pair : ∀ x y z : Λ.Dart, x ≠ y → (∀ d : Λ.Dart, d.fst = v ↔ d = x ∨ d = y ∨ d = z) →
        P.Adj x x.symm → P.Adj y y.symm → ¬ P.Adj z z.symm → (F.neighborSet v).ncard = 2 := by
      intro x y z m1 M a1 a2 a3
      have hx : x.fst = v := (M x).2 (by simp)
      have hy : y.fst = v := (M y).2 (by simp)
      have : F.neighborSet v = {x.snd, y.snd} := by
        ext w
        constructor
        · rintro ⟨d, h, rfl, h', -⟩
          rcases (M d).1 h with rfl | rfl | rfl
          exacts [Or.inl rfl, Or.inr rfl, absurd h' a3]
        · rintro (rfl | rfl)
          · have := (hF' x).2 a1; rwa [hx] at this
          · have := (hF' y).2 a2; rwa [hy] at this
      rw [this, Set.ncard_pair fun h => m1 (dart_ext (hx.trans hy.symm) h)]
    by_cases b1 : P.Adj d₁ d₁.symm <;> by_cases b2 : P.Adj d₂ d₂.symm <;>
      by_cases b3 : P.Adj d₃ d₃.symm
    · exact absurd (fun d hd => ⟨by
        rcases (N d).1 hd with rfl | rfl | rfl <;> assumption, nT d⟩) (hthree v)
    · exact pair d₁ d₂ d₃ n1 N b1 b2 b3
    · exact pair d₁ d₃ d₂ n2 (fun d => by rw [N]; tauto) b1 b3 b2
    · exact (two d₂ d₃ d₁ n3 n1.symm n2.symm (fun d => by rw [N]; tauto) b2 b3).elim
    · exact pair d₂ d₃ d₁ n3 (fun d => by rw [N]; tauto) b2 b3 b1
    · exact (two d₁ d₃ d₂ n2 n1 n3.symm (fun d => by rw [N]; tauto) b1 b3).elim
    · exact (two d₁ d₂ d₃ n1 n2 n3 N b1 b2).elim
    · exact (two d₁ d₂ d₃ n1 n2 n3 N b1 b2).elim

end

section
variable [Fintype V] [DecidableEq V] [DecidableRel Λ.Adj]

/-- **Section 3 of `GIRTH_OTHER.md`, cycles.** The truncation of a cubic graph has a Hamilton cycle
exactly if the graph has one. -/
theorem trunc_hamiltonian_iff (hcub : ∀ v, (Λ.neighborSet v).ncard = 3) :
    (trunc Λ).IsHamiltonian ↔ Λ.IsHamiltonian := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty Λ.Dart := ⟨fun d => hV.elim d.fst⟩
    constructor <;> intro h _
    · obtain ⟨a, -⟩ := h (by simp); exact isEmptyElim a
    · obtain ⟨a, -⟩ := h (by simp); exact isEmptyElim a
  obtain ⟨v⟩ := id hV
  obtain ⟨x, y, z, n1, n2, n3, N⟩ := nbs hcub v
  have hc1 : Fintype.card V ≠ 1 := by
    intro h
    have := Fintype.card_le_one_iff_subsingleton.1 h.le
    exact n1 (Subsingleton.elim _ _)
  have hc2 : Fintype.card Λ.Dart ≠ 1 := by
    intro h
    have := Fintype.card_le_one_iff_subsingleton.1 h.le
    have := Subsingleton.elim (⟨(v, x), (N x).2 (by simp)⟩ : Λ.Dart) ⟨(v, y), (N y).2 (by simp)⟩
    exact n1 (congrArg (fun d : Λ.Dart => d.snd) this)
  constructor
  · intro h
    obtain ⟨P, h1, h2, h3⟩ := exists_twoReg h hc2
    obtain ⟨d⟩ := h3.nonempty
    obtain ⟨F, f1, f2, -, f4⟩ := contract_spec hcub h1 h3 (fun d => (h2 d).le) d d fun d _ _ => h2 d
    exact (f4 h2).hamiltonian f1 f2
  · intro h
    obtain ⟨F, h1, h2, h3⟩ := exists_twoReg h hc1
    obtain ⟨A, f1, f2, -, f4⟩ := lift_spec hcub h1 h3 fun d => (h2 d).le
    exact (f4 h2).hamiltonian f1 f2

/-- **Section 3 of `GIRTH_OTHER.md`, paths.** The truncation of a cubic graph has a Hamilton path
exactly if the graph has one. -/
theorem trunc_path_iff (hcub : ∀ v, (Λ.neighborSet v).ncard = 3) :
    HasHamPath (trunc Λ) ↔ HasHamPath Λ := by
  classical
  constructor
  · intro h
    obtain ⟨P, h1, h3, h2, s, e, hse⟩ := exists_twoEnds h
    have : Nonempty V := ⟨s.fst⟩
    obtain ⟨F, f1, f2, f3, -⟩ := contract_spec hcub h1 h3 h2 s e hse
    exact path_of_le_two f1 f2 f3
  · intro h
    obtain ⟨F, h1, h3, h2, -⟩ := exists_twoEnds h
    obtain ⟨A, f1, f2, f3, -⟩ := lift_spec hcub h1 h3 h2
    exact path_of_le_two f1 f2 f3

end

end GirthOther
