import TheoremD.Counting
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Cayley

/-! Switching triples (hexagons `g⟨a,b⟩`) in a 2-factor of the Cayley graph. -/

namespace TheoremD

universe u

/-- Edges that change the 2-factor locally do not disconnect anything, as long as each
old component loses at most one edge. -/
lemma reach_of_toggle {X L : Type*} [Finite X] {F F' : SimpleGraph X} (hF : F.IsCycles)
    (l : X → L) (hl : ∀ u v, F.Adj u v → l u = l v)
    (h : ∀ u v u' v', F.Adj u v → ¬ F'.Adj u v → F.Adj u' v' → ¬ F'.Adj u' v' → l u = l u' →
      s(u, v) = s(u', v')) {u v : X} (huv : F.Reachable u v) : F'.Reachable u v := by
  have hstep : ∀ u v, F.Adj u v → F'.Reachable u v := by
    intro u v huv
    by_cases h' : F'.Adj u v
    · exact h'.reachable
    obtain ⟨w⟩ := hF.reachable_deleteEdges huv
    have key : ∀ x y, (F.deleteEdges {s(u, v)}).Walk x y → l u = l x → F'.Reachable x y := by
      intro x y w
      induction w with
      | nil => exact fun _ => SimpleGraph.Reachable.refl _
      | @cons x z y hadj _ ih =>
        intro hx
        rw [SimpleGraph.deleteEdges_adj] at hadj
        have hxz : F'.Adj x z := by
          by_contra hn
          exact hadj.2 (h u v x z huv h' hadj.1 hn hx).symm
        exact hxz.reachable.trans (ih (hx.trans (hl _ _ hadj.1)))
    exact key u v w rfl
  obtain ⟨w⟩ := huv
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons hadj _ ih => exact (hstep _ _ hadj).trans ih

variable {G : Type u} [Group G] {a b c : G}

/-- The spanning subgraph that leaves out, at each `g`, the edge of colour `col g`. -/
def fac (a b c : G) (col : G → G) : SimpleGraph G where
  Adj g h := ∃ s, (s = a ∨ s = b ∨ s = c) ∧ h = g * s ∧ s ≠ col g ∧ g ≠ h ∧ s * s = 1 ∧ s ≠ col h
  symm := ⟨by
    rintro g h ⟨s, hs, rfl, h1, h2, h3, h4⟩
    exact ⟨s, hs, by rw [mul_assoc, h3, mul_one], h4, h2.symm, h3, h1⟩⟩
  loopless := ⟨fun g ⟨_, _, _, _, h, _⟩ => h rfl⟩

/-- `col` picks one of the three edges at each vertex, consistently. -/
def Valid (a b c : G) (col : G → G) : Prop :=
  ∀ g, (col g = a ∨ col g = b ∨ col g = c) ∧ col (g * col g) = col g

structure Invs (a b c : G) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  a1 : a ≠ 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Invs
variable (I : Invs a b c)
include I

lemma sq {s : G} (hs : s = a ∨ s = b ∨ s = c) : s * s = 1 ∧ s ≠ 1 := by
  rcases hs with rfl | rfl | rfl
  exacts [⟨I.a2, I.a1⟩, ⟨I.b2, I.b1⟩, ⟨I.c2, I.c1⟩]

lemma adj {col : G → G} (hc : Valid a b c col) {s : G} (hs : s = a ∨ s = b ∨ s = c) (g : G)
    (h : s ≠ col g) : (fac a b c col).Adj g (g * s) := by
  obtain ⟨h2, h1⟩ := I.sq hs
  refine ⟨s, hs, rfl, h, by simpa using h1, h2, fun h' => h ?_⟩
  have := (hc (g * s)).2
  rw [← h', mul_assoc, h2, mul_one] at this
  exact this.symm

omit I in
lemma adj_iff {col : G → G} {g h : G} (hadj : (fac a b c col).Adj g h) :
    ∃ s, (s = a ∨ s = b ∨ s = c) ∧ h = g * s ∧ s ≠ col g ∧ s ≠ col h := by
  obtain ⟨s, h1, h2, h3, -, -, h4⟩ := hadj
  exact ⟨s, h1, h2, h3, h4⟩

lemma isCycles {col : G → G} (hc : Valid a b c col) : (fac a b c col).IsCycles := by
  intro g _
  have key : ∀ s t, (s = a ∨ s = b ∨ s = c) → (t = a ∨ t = b ∨ t = c) → s ≠ t → s ≠ col g →
      t ≠ col g → (∀ x, (x = a ∨ x = b ∨ x = c) → x ≠ col g → x = s ∨ x = t) →
      ((fac a b c col).neighborSet g).ncard = 2 := by
    intro s t hs ht hst hs' ht' h
    have : (fac a b c col).neighborSet g = {g * s, g * t} := by
      ext x
      rw [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hx
        obtain ⟨x, hxs, rfl, h3, -⟩ := adj_iff hx
        rcases h x hxs h3 with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        exacts [I.adj hc hs g hs', I.adj hc ht g ht']
    rw [this, Set.ncard_pair (by simpa using hst)]
  have hab := I.ab
  have hac := I.ac
  have hbc := I.bc
  rcases (hc g).1 with h | h | h
  · exact key b c (by simp) (by simp) hbc (by rw [h]; exact hab.symm) (by rw [h]; exact hac.symm)
      (by rw [h]; tauto)
  · exact key a c (by simp) (by simp) hac (by rw [h]; exact hab) (by rw [h]; exact hbc.symm)
      (by rw [h]; tauto)
  · exact key a b (by simp) (by simp) hab (by rw [h]; exact hac) (by rw [h]; exact hbc)
      (by rw [h]; tauto)

/-- A connected 2-factor is a Hamilton cycle. -/
lemma hamiltonian [Fintype G] [DecidableEq G] {col : G → G} (hc : Valid a b c col)
    (hconn : ∀ g, (fac a b c col).Reachable 1 g) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hle : fac a b c col ≤ SimpleGraph.mulCayley ({a, b, c} : Set G) := by
    intro g h hadj
    have hne := hadj.ne
    obtain ⟨s, hs, rfl, -⟩ := adj_iff hadj
    exact (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, s, by simpa using hs, Or.inl rfl⟩
  have hne : ((fac a b c col).neighborSet 1).Nonempty := by
    by_cases h : a = col 1
    · exact ⟨_, I.adj hc (s := b) (by simp) 1 (h ▸ I.ab.symm)⟩
    · exact ⟨_, I.adj hc (s := a) (by simp) 1 h⟩
  obtain ⟨p, hp, hv⟩ := (I.isCycles hc).exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (fac a b c col).connectedComponentMk 1) rfl hne
  refine ⟨1, p.mapLe hle, ?_⟩
  have hall : ∀ g, g ∈ p.support := by
    intro g
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hv, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq]
    exact (hconn g).symm
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  have hcyc := hp.mapLe hle
  refine ⟨hcyc, fun g => ?_⟩
  have hs : (p.mapLe hle).support = p.support := by simp [SimpleGraph.Walk.mapLe]
  apply List.count_eq_one_of_mem hcyc.support_nodup
  rw [hs]
  have := hall g
  rw [SimpleGraph.Walk.mem_support_iff] at this
  rcases this with rfl | h
  · exact SimpleGraph.Walk.end_mem_tail_support hp.not_nil
  · exact h

end Invs

variable {D : Subgroup G} {r : G}

/-- `f` is constant on `Z` and on the triples of the flags in `T`. -/
def Const (a b : G) (Z : Finset (G ⧸ D)) (T : Finset G) (f : G ⧸ D → ℚ) : Prop :=
  (∀ x ∈ Z, ∀ y ∈ Z, f x = f y) ∧
    ∀ e ∈ T, f (e * a : G) = f (e : G) ∧ f (e * b * a : G) = f (e : G)

/-- What we know about the 2-factor after switching the triples of `T`. -/
structure Good (a b c : G) (Z : Finset (G ⧸ D)) (T : Finset G) (col : G → G) : Prop where
  valid : Valid a b c col
  rb : ∀ g, (fac a b c col).Reachable g (g * b)
  rc : ∀ g, (fac a b c col).Reachable g (g * c)
  rZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z → (fac a b c col).Reachable g g'
  rT : ∀ e ∈ T, (fac a b c col).Reachable e (e * a) ∧ (fac a b c col).Reachable e (e * b * a)
  free : ∀ g, col g = a ∨ ∀ f, Const a b Z T f → f (g : G ⧸ D) = f (g * a : G)

lemma Good.const {Z : Finset (G ⧸ D)} {T : Finset G} {col : G → G} (hG : Good a b c Z T col)
    (hb : b ∈ D) (hc : c ∈ D) {f : G ⧸ D → ℚ} (hf : Const a b Z T f) {u v : G}
    (h : (fac a b c col).Adj u v) : f (u : G ⧸ D) = f (v : G ⧸ D) := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
  rcases hs with rfl | rfl | rfl
  · exact ((hG.free u).resolve_left (Ne.symm h1)) f hf
  · rw [QuotientGroup.mk_mul_of_mem u hb]
  · rw [QuotientGroup.mk_mul_of_mem u hc]

open Classical in
/-- Switching one more triple whose three points lie in different components. -/
lemma Good.insert [Finite G] (I : Invs a b c) (H : Setting a b r D) (hcD : c ∈ D)
    {Z : Finset (G ⧸ D)} {T : Finset G} {col : G → G} (hG : Good a b c Z T col) (e : G)
    (f : G ⧸ D → ℚ) (hf : Const a b Z T f) (h1 : f (e * a : G) - f (e : G) = 1)
    (h2 : f (e * b * a : G) - f (e : G) = 2) :
    ∃ col', Good a b c Z (insert e T) col' := by
  -- the hexagon
  let O : Set G := {e, e * b, e * a, e * a * b, e * b * a, e * b * a * b}
  have hO : ∀ g, g ∈ O ↔ g = e ∨ g = e * b ∨ g = e * a ∨ g = e * a * b ∨ g = e * b * a ∨
      g = e * b * a * b := fun g => by simp [O]
  have hOb : ∀ g, g ∈ O → g * b ∈ O := by
    intro g hg
    rw [hO] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hOa : ∀ g, g ∈ O → g * a ∈ O := by
    intro g hg
    rw [hO] at hg ⊢
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [H.aa, H.aba, H.bb, true_or, or_true]
  have hfb : ∀ g : G, f (g * b : G) = f (g : G) := fun g => by rw [H.pb]
  have hfO : ∀ g ∈ O, f (g : G) ≠ f (g * a : G) := by
    intro g hg
    rw [hO] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [H.aa, H.aba, H.bb, hfb]) <;> intro h <;> linarith
  have hcolO : ∀ g ∈ O, col g = a := fun g hg =>
    (hG.free g).resolve_right fun h => hfO g hg (h f hf)
  let col' : G → G := fun g => if g ∈ O then b else col g
  have hin : ∀ g ∈ O, col' g = b := fun g hg => by simp [col', hg]
  have hout : ∀ g, g ∉ O → col' g = col g := fun g hg => by simp [col', hg]
  have hv : Valid a b c col' := by
    intro g
    by_cases hg : g ∈ O
    · rw [hin g hg]
      exact ⟨by simp, hin _ (hOb g hg)⟩
    · rw [hout g hg]
      refine ⟨(hG.valid g).1, ?_⟩
      by_cases hg' : g * col g ∈ O
      · exfalso
        have h3 := (hG.valid g).2
        rw [hcolO _ hg'] at h3
        apply hg
        have := hOa _ hg'
        rwa [← h3, H.aa] at this
      · rw [hout _ hg', (hG.valid g).2]
  -- lost edges are `b`-edges of the hexagon
  have hlost : ∀ u v, (fac a b c col).Adj u v → ¬ (fac a b c col').Adj u v →
      u ∈ O ∧ v = u * b := by
    intro u v huv hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
    have h4 : s = col' u := by
      by_contra h
      exact hn (I.adj hv hs u h)
    by_cases hu : u ∈ O
    · rw [hin u hu] at h4; exact ⟨hu, by rw [h4]⟩
    · rw [hout u hu] at h4; exact absurd h4 h3
  have hsame : ∀ u ∈ O, ∀ u' ∈ O, f (u : G) = f (u' : G) → u' = u ∨ u' = u * b := by
    intro u hu u' hu' h
    rw [hO] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [hfb] at h) <;>
      first
        | (exfalso; linarith)
        | simp [H.bb]
  have hkeep : ∀ u v, (fac a b c col).Reachable u v → (fac a b c col').Reachable u v := by
    intro u v huv
    refine reach_of_toggle (I.isCycles hG.valid) (fun g => f (g : G))
      (fun u v h => hG.const H.b_mem hcD hf h) ?_ huv
    intro u v u' v' h3 h4 h5 h6 h7
    obtain ⟨hu, rfl⟩ := hlost u v h3 h4
    obtain ⟨hu', rfl⟩ := hlost u' v' h5 h6
    rcases hsame u hu u' hu' h7 with rfl | rfl
    · rfl
    · rw [H.bb]; exact Sym2.eq_swap
  have hnew : ∀ g ∈ O, (fac a b c col').Reachable g (g * a) := fun g hg =>
    (I.adj hv (by simp) g (by rw [hin g hg]; exact I.ab)).reachable
  refine ⟨col', hv, fun g => hkeep _ _ (hG.rb g), fun g => hkeep _ _ (hG.rc g),
    fun g g' hg hg' => hkeep _ _ (hG.rZ g g' hg hg'), ?_, ?_⟩
  · intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · refine ⟨hnew _ ((hO _).2 (by simp)), ?_⟩
      exact (hkeep _ _ (hG.rb e')).trans (hnew _ ((hO _).2 (by simp)))
    · exact ⟨hkeep _ _ (hG.rT e' he').1, hkeep _ _ (hG.rT e' he').2⟩
  · intro g
    by_cases hg : g ∈ O
    · right
      intro f' hf'
      obtain ⟨e1, e2⟩ := hf'.2 e (Finset.mem_insert_self _ _)
      have hfb' : ∀ g : G, f' (g * b : G) = f' (g : G) := fun g => by rw [H.pb]
      rw [hO] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [H.aa, H.aba, H.bb, hfb', e1, e2]
    · rw [hout g hg]
      refine (hG.free g).imp id fun h f' hf' => h f' ⟨hf'.1, fun e' he' => ?_⟩
      exact hf'.2 e' (Finset.mem_insert_of_mem he')

open Classical in
/-- Switching a whole forest of triples. -/
lemma Good.forest [Finite G] (I : Invs a b c) (H : Setting a b r D) (hcD : c ∈ D)
    {Z : Finset (G ⧸ D)} {col : G → G} (hG : Good a b c Z ∅ col) (S : Finset G)
    (hS : ∀ x y : G → ℚ, ∃ f : G ⧸ D → ℚ, (∀ p ∈ Z, ∀ q ∈ Z, f p = f q) ∧
      ∀ e ∈ S, f (e * a : G) - f (e : G) = x e ∧ f (e * b * a : G) - f (e : G) = y e) :
    ∃ col', Good a b c Z S col' := by
  have key : ∀ T : Finset G, T ⊆ S → ∃ col', Good a b c Z T col' := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨col, hG⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨col', h'⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨f, hf1, hf2⟩ := hS (fun e' => if e' = e then 1 else 0)
        (fun e' => if e' = e then 2 else 0)
      have h3 := hf2 e (hT (Finset.mem_insert_self _ _))
      simp only [ite_true] at h3
      refine h'.insert I H hcD e f ⟨hf1, fun e' he' => ?_⟩ h3.1 h3.2
      have h4 := hf2 e' (hT (Finset.mem_insert_of_mem he'))
      have hne : e' ≠ e := fun h => he (h ▸ he')
      simp only [hne, ite_false] at h4
      exact ⟨sub_eq_zero.1 h4.1, sub_eq_zero.1 h4.2⟩
  exact key S subset_rfl

open Classical in
/-- If the switched triples and `Z` connect all points, the 2-factor is connected. -/
lemma Good.connected {Z : Finset (G ⧸ D)} {T : Finset G} {col : G → G}
    (hG : Good a b c Z T col) (hD : D = Subgroup.closure {b, c}) (I : Invs a b c)
    (hspan : ∀ f : G ⧸ D → ℚ, Const a b Z T f → ∀ x y, f x = f y) (g : G) :
    (fac a b c col).Reachable 1 g := by
  have hcoset : ∀ d ∈ D, ∀ g, (fac a b c col).Reachable g (g * d) := by
    intro d hd
    rw [hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ g, (fac a b c col).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left I.b2, hG.rb⟩, ⟨inv_eq_of_mul_eq_one_left I.c2, hG.rc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  have hmk : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c col).Reachable g g' := by
    intro g g' h
    have := hcoset _ (QuotientGroup.eq.1 h) g
    simpa using this
  let f : G ⧸ D → ℚ := fun x => if (fac a b c col).Reachable 1 x.out then 1 else 0
  have hf : ∀ g g' : G, (fac a b c col).Reachable g g' → f (g : G) = f (g' : G) := by
    intro g g' h
    have h3 : (fac a b c col).Reachable (g : G ⧸ D).out (g' : G ⧸ D).out :=
      ((hmk _ _ (QuotientGroup.out_eq' _)).trans h).trans (hmk _ _ (QuotientGroup.out_eq' _).symm)
    simp only [f]
    congr 1
    exact propext ⟨fun h' => h'.trans h3, fun h' => h'.trans h3.symm⟩
  have h1 := hspan f ⟨fun x hx y hy => ?_, fun e he =>
    ⟨(hf _ _ (hG.rT e he).1).symm, (hf _ _ (hG.rT e he).2).symm⟩⟩ ((1 : G) : G ⧸ D) (g : G ⧸ D)
  · have h2 : (fac a b c col).Reachable 1 ((1 : G) : G ⧸ D).out :=
      hmk _ _ (QuotientGroup.out_eq' _).symm
    simp only [f, h2, ite_true] at h1
    by_contra hn
    rw [ite_eq_right] at h1
    · exact one_ne_zero h1
    · exact fun h => hn (h.trans (hmk _ _ (QuotientGroup.out_eq' _)))
  · obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k', rfl⟩ := QuotientGroup.mk_surjective y
    exact hf _ _ (hG.rZ k k' hx hy)

lemma valid_const : Valid a b c (fun _ => a) := fun _ => ⟨by simp, rfl⟩

/-- Start for an odd number of points: all `b`- and `c`-edges. -/
lemma good_start (I : Invs a b c) (hD : D = Subgroup.closure {b, c}) (x : G ⧸ D) :
    Good a b c {x} ∅ (fun _ => a) := by
  have hv := valid_const (a := a) (b := b) (c := c)
  have hb : ∀ g, (fac a b c fun _ => a).Reachable g (g * b) := fun g =>
    (I.adj hv (by simp) g I.ab.symm).reachable
  have hc : ∀ g, (fac a b c fun _ => a).Reachable g (g * c) := fun g =>
    (I.adj hv (by simp) g I.ac.symm).reachable
  refine ⟨hv, hb, hc, ?_, by simp, fun _ => Or.inl rfl⟩
  intro g g' hg hg'
  rw [Finset.mem_singleton] at hg hg'
  have hd := QuotientGroup.eq.1 (hg.trans hg'.symm)
  have key : ∀ d ∈ D, ∀ g, (fac a b c fun _ => a).Reachable g (g * d) := by
    intro d hd
    rw [hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧
        ∀ g, (fac a b c fun _ => a).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left I.b2, hb⟩, ⟨inv_eq_of_mul_eq_one_left I.c2, hc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  simpa using key _ hd g

end TheoremD
