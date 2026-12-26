import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic
import Girth6.Factor

/-! Spanning subgraphs with two edges at each vertex. Exchanging two edges on different cycles for
two others joins the two cycles. -/

open SimpleGraph

namespace GirthOther

variable {V : Type*}

/-- `A` uses exactly two edges at every vertex. -/
def TwoReg (A : SimpleGraph V) : Prop := ∀ v, (A.neighborSet v).ncard = 2

lemma TwoReg.isCycles {A : SimpleGraph V} (h : TwoReg A) : A.IsCycles := fun v _ => h v

lemma TwoReg.nonempty {A : SimpleGraph V} (h : TwoReg A) (v : V) : (A.neighborSet v).Nonempty := by
  apply Set.nonempty_of_ncard_ne_zero; rw [h v]; norm_num

/-- A connected spanning subgraph with two edges at each vertex is a Hamilton cycle. -/
theorem TwoReg.hamiltonian [Fintype V] [DecidableEq V] {A X : SimpleGraph V} (h : TwoReg A)
    (hle : A ≤ X) (hc : A.Connected) : X.IsHamiltonian := by
  intro _
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨p, hp⟩ := Girth6.ham_cycle hle h.isCycles h.nonempty v fun w => hc.preconnected v w
  exact ⟨v, p, hp⟩

/-- Exchange the edges `xy`, `zw` for `xz`, `yw`. -/
def exch (A : SimpleGraph V) (x y z w : V) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v =>
    (A.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(z, w)) ∨ s(u, v) = s(x, z) ∨ s(u, v) = s(y, w)

variable {A : SimpleGraph V} {x y z w : V}

lemma exch_adj (hxz : x ≠ z) (hyw : y ≠ w) {u v : V} : (exch A x y z w).Adj u v ↔
    (A.Adj u v ∧ s(u, v) ≠ s(x, y) ∧ s(u, v) ≠ s(z, w)) ∨ s(u, v) = s(x, z) ∨ s(u, v) = s(y, w) := by
  unfold exch
  rw [SimpleGraph.fromRel_adj, A.adj_comm v u, Sym2.eq_swap (a := v) (b := u), or_self]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h | h
    · exact h.1.ne rfl
    · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hxz (h1.symm.trans h2)
      · exact hxz (h2.symm.trans h1)
    · rw [Sym2.eq_iff] at h; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hyw (h1.symm.trans h2)
      · exact hyw (h2.symm.trans h1)

/-- **Joining two cycles.** -/
theorem exch_spec [Finite V] (hA : TwoReg A) (h1 : A.Adj x y) (h2 : A.Adj z w)
    (hxz : ¬ A.Reachable x z) : TwoReg (exch A x y z w) ∧
      (∀ u v, A.Reachable u v → (exch A x y z w).Reachable u v) ∧
      (exch A x y z w).Reachable x z := by
  have rxy := h1.reachable
  have rzw := h2.reachable
  have hxz' : x ≠ z := by rintro rfl; exact hxz (.refl _)
  have hxw : ¬ A.Reachable x w := fun h => hxz (h.trans rzw.symm)
  have hyz : ¬ A.Reachable y z := fun h => hxz (rxy.trans h)
  have hyw : ¬ A.Reachable y w := fun h => hxw (rxy.trans h)
  have nxw : x ≠ w := by rintro rfl; exact hxw (.refl _)
  have nyz : y ≠ z := by rintro rfl; exact hyz (.refl _)
  have nyw : y ≠ w := by rintro rfl; exact hyw (.refl _)
  have nxy := h1.ne
  have nzw := h2.ne
  have adj := fun {u v : V} => exch_adj (A := A) hxz' nyw (u := u) (v := v)
  have exchg : ∀ {a b c : V}, A.Adj a b → ¬ A.Reachable a c →
      (∀ t, (exch A x y z w).Adj a t ↔ (t = c ∨ (A.Adj a t ∧ t ≠ b))) →
      ((exch A x y z w).neighborSet a).ncard = 2 := by
    intro a b c hab hac h
    have e : (exch A x y z w).neighborSet a = insert c (A.neighborSet a \ {b}) := by
      ext t; simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_diff, Set.mem_singleton_iff]
      exact h t
    have hc : c ∉ A.neighborSet a := fun h => hac (SimpleGraph.Adj.reachable h)
    rw [e, Set.ncard_exchange hc hab, hA a]
  have nb : ∀ {u v : V}, A.Reachable u v → ∀ t, A.Adj u t → A.Reachable v t :=
    fun h t ht => h.symm.trans ht.reachable
  refine ⟨?_, ?_⟩
  · intro v
    by_cases hx : v = x
    · subst hx
      refine exchg h1 hxz fun t => ?_
      rw [adj]; simp only [Ne, Sym2.eq_iff]; tauto
    by_cases hy : v = y
    · subst hy
      refine exchg h1.symm hyw fun t => ?_
      rw [adj]; simp only [Ne, Sym2.eq_iff]; tauto
    by_cases hz : v = z
    · subst hz
      refine exchg h2 (fun h => hxz h.symm) fun t => ?_
      rw [adj]; simp only [Ne, Sym2.eq_iff]; tauto
    by_cases hw : v = w
    · subst hw
      refine exchg h2.symm (fun h => hyw h.symm) fun t => ?_
      rw [adj]; simp only [Ne, Sym2.eq_iff]; tauto
    · rw [← hA v]; congr 1; ext t
      simp only [mem_neighborSet]
      rw [adj]; simp only [Ne, Sym2.eq_iff]; tauto
  · set B := exch A x y z w with hB
    -- one cycle without one of its edges is still connected
    have key : ∀ {a b a' b' : V}, A.Adj a b → ¬ A.Reachable a a' → A.Adj a' b' →
        (∀ u v, A.Adj u v → s(u, v) ≠ s(a, b) → s(u, v) ≠ s(a', b') → B.Adj u v) →
        B.Reachable a b := by
      intro a b a' b' hab ha ha' hB
      obtain ⟨q⟩ := hA.isCycles.reachable_deleteEdges hab
      have : ∀ u v, (A.deleteEdges {s(a, b)}).Walk u v → A.Reachable a u → B.Reachable u v := by
        intro u v q
        induction q with
        | nil => exact fun _ => .refl _
        | cons h _ ih =>
          intro hu
          rw [deleteEdges_adj] at h
          refine .trans (hB _ _ h.1 (by simpa using h.2) ?_).reachable (ih (hu.trans h.1.reachable))
          intro e
          rw [Sym2.eq_iff] at e
          rcases e with ⟨e1, -⟩ | ⟨e1, -⟩
          · exact ha (e1 ▸ hu)
          · exact ha (hu.trans (e1 ▸ ha'.symm.reachable))
      exact this a b q (.refl _)
    have k1 : B.Reachable x y := key h1 hxz h2 fun u v h h' h'' => adj.2 (Or.inl ⟨h, h', h''⟩)
    have k2 : B.Reachable z w := key h2 (fun h => hxz h.symm) h1
      fun u v h h' h'' => adj.2 (Or.inl ⟨h, h'', h'⟩)
    refine ⟨?_, (adj.2 (Or.inr (Or.inl rfl))).reachable⟩
    rintro u v ⟨q⟩
    induction q with
    | nil => exact .refl _
    | @cons u v _ h _ ih =>
      refine .trans ?_ ih
      by_cases e1 : s(u, v) = s(x, y)
      · rw [Sym2.eq_iff] at e1
        rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [k1, k1.symm]
      by_cases e2 : s(u, v) = s(z, w)
      · rw [Sym2.eq_iff] at e2
        rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [k2, k2.symm]
      exact (adj.2 (Or.inl ⟨h, e1, e2⟩)).reachable

/-- If cycles of a good subgraph can always be joined, there is a good connected subgraph. -/
theorem exists_connected [Finite V] [Nonempty V] (P : SimpleGraph V → Prop) (h0 : ∃ A, P A)
    (step : ∀ A, P A → ¬ A.Connected → ∃ B, P B ∧ (∀ u v, A.Reachable u v → B.Reachable u v) ∧
      ∃ u v, B.Reachable u v ∧ ¬ A.Reachable u v) : ∃ A, P A ∧ A.Connected := by
  classical
  obtain ⟨A, hA, hmax⟩ := (Set.toFinite {A | P A}).exists_maximalFor
    (fun A => {q : V × V | A.Reachable q.1 q.2}.ncard) _ h0
  refine ⟨A, hA, ?_⟩
  by_contra hc
  obtain ⟨B, hB, hle, u, v, h1, h2⟩ := step A hA hc
  have hlt : {q : V × V | A.Reachable q.1 q.2}.ncard < {q : V × V | B.Reachable q.1 q.2}.ncard := by
    refine Set.ncard_lt_ncard ⟨fun q hq => hle _ _ hq, fun h => h2 ?_⟩ (Set.toFinite _)
    exact h (show (u, v) ∈ _ from h1)
  exact absurd (hmax hB hlt.le) (not_le.2 hlt)

/-- In a connected graph, a subgraph that is not connected misses an edge between two parts. -/
lemma exists_edge {A X : SimpleGraph V} (hX : X.Connected) (hc : ¬ A.Connected) :
    ∃ u v, X.Adj u v ∧ ¬ A.Reachable u v := by
  by_contra h
  push Not at h
  have := hX.nonempty
  refine hc (SimpleGraph.Connected.mk fun u v => ?_)
  obtain ⟨q⟩ := hX.preconnected u v
  induction q with
  | nil => exact .refl _
  | cons h' _ ih => exact (h _ _ h').trans ih

end GirthOther
