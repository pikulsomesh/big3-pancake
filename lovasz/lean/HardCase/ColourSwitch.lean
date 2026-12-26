import HardCase.SymSystem
import PathTheorem.Main
import TheoremD.Switching
import Girth6.Factor
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic

/-! Cubic graphs whose edges are coloured `a, b, c` so that every `a`-`b` cycle is a hexagon.
Hexagons are switched in the 2-factor of the `b`- and `c`-edges, as in section 2 of
`lovasz/EDGE_TRANSITIVE.md`. The colours are involutions of the vertex set. -/

open Module Parity PathTheorem

namespace HardCase

universe u
variable {V : Type u}

/-- A proper colouring by three fixed-point-free involutions in which every `a`-`b` cycle is a
hexagon. -/
structure Coloured (a b c : Equiv.Perm V) : Prop where
  a2 : ∀ v, a (a v) = v
  b2 : ∀ v, b (b v) = v
  c2 : ∀ v, c (c v) = v
  a1 : ∀ v, a v ≠ v
  b1 : ∀ v, b v ≠ v
  c1 : ∀ v, c v ≠ v
  ab : ∀ v, a v ≠ b v
  ac : ∀ v, a v ≠ c v
  bc : ∀ v, b v ≠ c v
  hex : ∀ v, a (b (a (b (a (b v))))) = v

/-- The points: the cycles of `b`- and `c`-edges. -/
abbrev BC (b c : Equiv.Perm V) : Type u :=
  MulAction.orbitRel.Quotient (Subgroup.closure {b, c} : Subgroup (Equiv.Perm V)) V

/-- The `b`-`c` cycle of a vertex. -/
def pt (b c : Equiv.Perm V) (v : V) : BC b c := Quotient.mk'' v

lemma pt_ind {b c : Equiv.Perm V} (R : Setoid V) (hb : ∀ v, R v (b v)) (hc : ∀ v, R v (c v))
    {u v : V} (h : pt b c u = pt b c v) : R u v := by
  obtain ⟨⟨g, hg⟩, h⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
  have h : g v = u := h
  subst h
  refine R.symm ?_
  clear * - hg hb hc
  induction hg using Subgroup.closure_induction generalizing v with
  | mem x hx => rcases hx with rfl | rfl; exacts [hb _, hc _]
  | one => exact R.refl _
  | mul x y _ _ h1 h2 => exact R.trans h2 h1
  | inv x _ h1 =>
    have := h1 (v := x⁻¹ v)
    rw [show x (x⁻¹ v) = v from x.apply_symm_apply v] at this
    exact R.symm this

@[simp] lemma pt_b (b c : Equiv.Perm V) (v : V) : pt b c (b v) = pt b c v :=
  Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨b, Subgroup.subset_closure (by simp)⟩, rfl⟩)

@[simp] lemma pt_c (b c : Equiv.Perm V) (v : V) : pt b c (c v) = pt b c v :=
  Quotient.sound (MulAction.orbitRel_apply.2 ⟨⟨c, Subgroup.subset_closure (by simp)⟩, rfl⟩)

namespace Coloured
variable {a b c : Equiv.Perm V} (C : Coloured a b c)
include C

lemma aba (v : V) : a (b (a v)) = b (a (b v)) := by
  have h := C.hex (b (a (b v)))
  rwa [C.b2, C.a2, C.b2] at h

lemma pt_aba (v : V) : pt b c (a (b (a v))) = pt b c (a (b v)) := by rw [C.aba, pt_b]

omit C in
/-- The 2-factor of the `b`- and `c`-edges, with `a` in place of `b` on the set `O`. -/
def fac (a b c : Equiv.Perm V) (O : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (v = c u ∧ u = c v ∨ (u ∈ O ∧ v ∈ O ∧ v = a u ∧ u = a v) ∨
    (u ∉ O ∧ v ∉ O ∧ v = b u ∧ u = b v))
  symm := ⟨by rintro u v ⟨h, h'⟩; exact ⟨h.symm, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `O` is a union of hexagons. -/
def Closed (a b : Equiv.Perm V) (O : Set V) : Prop := ∀ u ∈ O, a u ∈ O ∧ b u ∈ O

section
variable {O : Set V} (hO : Closed a b O)
include hO

omit hO in
lemma adj_c (O : Set V) (u : V) : (fac a b c O).Adj u (c u) :=
  ⟨(C.c1 u).symm, Or.inl ⟨rfl, (C.c2 u).symm⟩⟩

lemma adj_a {u : V} (hu : u ∈ O) : (fac a b c O).Adj u (a u) :=
  ⟨(C.a1 u).symm, Or.inr (Or.inl ⟨hu, (hO u hu).1, rfl, (C.a2 u).symm⟩)⟩

lemma adj_b {u : V} (hu : u ∉ O) : (fac a b c O).Adj u (b u) :=
  ⟨(C.b1 u).symm, Or.inr (Or.inr ⟨hu, fun h => hu (by simpa [C.b2] using (hO _ h).2), rfl,
    (C.b2 u).symm⟩)⟩

lemma isCycles : (fac a b c O).IsCycles := by
  classical
  intro u _
  have : (fac a b c O).neighborSet u = {c u, if u ∈ O then a u else b u} := by
    ext v
    simp only [SimpleGraph.mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hu : u ∈ O
    · rw [ite_eq_left hu]
      constructor
      · rintro ⟨_, h | h | h⟩
        exacts [Or.inl h.1, Or.inr h.2.2.1, absurd hu h.1]
      · rintro (rfl | rfl)
        exacts [C.adj_c O u, C.adj_a hO hu]
    · rw [ite_eq_right hu]
      constructor
      · rintro ⟨_, h | h | h⟩
        exacts [Or.inl h.1, absurd h.1 hu, Or.inr h.2.2.1]
      · rintro (rfl | rfl)
        exacts [C.adj_c O u, C.adj_b hO hu]
  rw [this, Set.ncard_pair]
  split_ifs
  exacts [(C.ac u).symm, (C.bc u).symm]

end

omit C in
/-- `R` identifies the points of every triple in `T`. -/
def Joins (a b c : Equiv.Perm V) (T : Finset V) (R : Setoid (BC b c)) : Prop :=
  ∀ e ∈ T, R (pt b c e) (pt b c (a e)) ∧ R (pt b c e) (pt b c (a (b e)))

/-- What we know after switching the hexagons of `T`. -/
structure Good (a b c : Equiv.Perm V) (T : Finset V) (O : Set V) : Prop where
  closed : Closed a b O
  rb : ∀ u, (fac a b c O).Reachable u (b u)
  rT : ∀ e ∈ T, (fac a b c O).Reachable e (a e) ∧ (fac a b c O).Reachable e (a (b e))
  free : ∀ u ∈ O, ∀ R, Joins a b c T R → R (pt b c u) (pt b c (a u))

lemma good_start : Good a b c ∅ ∅ :=
  ⟨fun _ h => h.elim, fun u => (C.adj_b (fun _ h => h.elim) (Set.notMem_empty u)).reachable,
    by simp, fun _ h => h.elim⟩

open Classical in
/-- Switching one more hexagon whose three points lie in different components. -/
lemma insert [Finite V] {L : Type*} {T : Finset V} {O : Set V} (hG : Good a b c T O) (e : V)
    (f : BC b c → L) (hf : Joins a b c T (Setoid.ker f))
    (h1 : f (pt b c e) ≠ f (pt b c (a e))) (h2 : f (pt b c e) ≠ f (pt b c (a (b e))))
    (h3 : f (pt b c (a e)) ≠ f (pt b c (a (b e)))) : ∃ O', Good a b c (insert e T) O' := by
  let X : Set V := {e, b e, a e, b (a e), a (b e), b (a (b e))}
  have hX : ∀ u, u ∈ X ↔ u = e ∨ u = b e ∨ u = a e ∨ u = b (a e) ∨ u = a (b e) ∨
      u = b (a (b e)) := fun u => by simp [X]
  have hXc : Closed a b X := by
    intro u hu
    rw [hX, hX]
    rw [hX] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [C.a2, C.b2, C.aba, true_or, or_true, and_self]
  have hfX : ∀ u ∈ X, f (pt b c u) ≠ f (pt b c (a u)) := by
    intro u hu
    rw [hX] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [C.a2, C.aba, C.b2, pt_b]) <;>
      first | exact h1 | exact h2 | exact h3 | exact h1.symm | exact h2.symm | exact h3.symm
  have hdis : ∀ u ∈ X, u ∉ O := fun u hu hu' => hfX u hu (hG.free u hu' _ hf)
  let O' : Set V := O ∪ X
  have hO' : Closed a b O' := by
    rintro u (hu | hu)
    exacts [⟨Or.inl (hG.closed u hu).1, Or.inl (hG.closed u hu).2⟩,
      ⟨Or.inr (hXc u hu).1, Or.inr (hXc u hu).2⟩]
  have hlost : ∀ u v, (fac a b c O).Adj u v → ¬ (fac a b c O').Adj u v → u ∈ X ∧ v = b u := by
    rintro u v ⟨hne, h | h | h⟩ hn
    · exact absurd ⟨hne, Or.inl h⟩ hn
    · exact absurd ⟨hne, Or.inr (Or.inl ⟨Or.inl h.1, Or.inl h.2.1, h.2.2⟩)⟩ hn
    · by_cases hu : u ∈ X
      · exact ⟨hu, h.2.2.1⟩
      · refine absurd ?_ hn
        have := C.adj_b hO' (u := u) (by rintro (h' | h'); exacts [h.1 h', hu h'])
        rwa [← h.2.2.1] at this
  have hsame : ∀ u ∈ X, ∀ u' ∈ X, f (pt b c u) = f (pt b c u') → u' = u ∨ u' = b u := by
    intro u hu u' hu' h
    rw [hX] at hu hu'
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp only [pt_b] at h) <;>
      first
        | exact absurd h h1
        | exact absurd h h2
        | exact absurd h h3
        | exact absurd h.symm h1
        | exact absurd h.symm h2
        | exact absurd h.symm h3
        | simp [C.b2]
  have hlab : ∀ u v, (fac a b c O).Adj u v → f (pt b c u) = f (pt b c v) := by
    rintro u v ⟨_, h | h | h⟩
    · rw [h.1, pt_c]
    · rw [h.2.2.1]; exact hG.free u h.1 _ hf
    · rw [h.2.2.1, pt_b]
  have hkeep : ∀ u v, (fac a b c O).Reachable u v → (fac a b c O').Reachable u v := by
    intro u v huv
    refine TheoremD.reach_of_toggle (C.isCycles hG.closed) (fun u => f (pt b c u)) hlab ?_ huv
    intro u v u' v' h3 h4 h5 h6 h7
    obtain ⟨hu, rfl⟩ := hlost u v h3 h4
    obtain ⟨hu', rfl⟩ := hlost u' v' h5 h6
    rcases hsame u hu u' hu' h7 with rfl | rfl
    · rfl
    · rw [C.b2]; exact Sym2.eq_swap
  have hnew : ∀ u ∈ X, (fac a b c O').Reachable u (a u) := fun u hu =>
    (C.adj_a hO' (Or.inr hu)).reachable
  refine ⟨O', hO', fun u => hkeep _ _ (hG.rb u), ?_, ?_⟩
  · intro e' he'
    rcases Finset.mem_insert.1 he' with rfl | he'
    · exact ⟨hnew _ ((hX _).2 (by simp)),
        (hkeep _ _ (hG.rb e')).trans (hnew _ ((hX _).2 (by simp)))⟩
    · exact ⟨hkeep _ _ (hG.rT e' he').1, hkeep _ _ (hG.rT e' he').2⟩
  · rintro u (hu | hu) R hR
    · exact hG.free u hu R fun e' he' => hR e' (Finset.mem_insert_of_mem he')
    · obtain ⟨e1, e2⟩ := hR e (Finset.mem_insert_self _ _)
      have e3 := R.trans (R.symm e1) e2
      rw [hX] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp only [C.a2, C.aba, C.b2, pt_b]) <;>
        first | exact e1 | exact e2 | exact e3 | exact R.symm e1 | exact R.symm e2 | exact R.symm e3

lemma reach_pt {T : Finset V} {O : Set V} (hG : Good a b c T O) {u v : V}
    (h : pt b c u = pt b c v) : (fac a b c O).Reachable u v :=
  pt_ind (fac a b c O).reachableSetoid hG.rb (fun u => (C.adj_c O u).reachable) h

/-- Switching an independent set of triples leaves few cycles. -/
lemma exists_factor [Finite V] [Finite (BC b c)] (S : Finset V)
    (hS : finrank ℚ (pairSpan ℚ (dl (F := ℚ) (pt b c) fun v => pt b c (a v))
      (dl (pt b c) fun v => pt b c (a (b v))) S) = 2 * S.card) :
    ∃ O, Closed a b O ∧
      Nat.card (fac a b c O).ConnectedComponent + 2 * S.card ≤ Nat.card (BC b c) := by
  classical
  have : Fintype (BC b c) := Fintype.ofFinite _
  have key : ∀ T : Finset V, T ⊆ S → ∃ O, Good a b c T O := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨∅, C.good_start⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨O, hG⟩ := ih ((Finset.subset_insert _ _).trans hT)
      obtain ⟨f, h1, h2⟩ := prescribe_one hS (hT (Finset.mem_insert_self _ _)) 1 2
      simp only [dl_apply] at h1 h2
      refine C.insert hG e f (fun e' he' => ?_) (fun h => ?_) (fun h => ?_) fun h => ?_
      · have h3 := h2 e' (hT (Finset.mem_insert_of_mem he')) fun h => he (h ▸ he')
        exact ⟨(sub_eq_zero.1 h3.1).symm, (sub_eq_zero.1 h3.2).symm⟩
      · rw [h] at h1; norm_num at h1
      · rw [h] at h1; norm_num at h1
      · rw [h, h1.2] at h1; norm_num at h1
  obtain ⟨O, hG⟩ := key S subset_rfl
  refine ⟨O, hG.closed, ?_⟩
  let K := (pairSpan ℚ (dl (F := ℚ) (pt b c) fun v => pt b c (a v))
      (dl (pt b c) fun v => pt b c (a (b v))) (S : Set V)).dualCoannihilator
  let mk := (fac a b c O).connectedComponentMk
  have hmk : ∀ {u v}, (fac a b c O).Reachable u v → mk u = mk v := fun h =>
    SimpleGraph.ConnectedComponent.sound h
  have hout : ∀ v, mk (pt b c v).out = mk v := fun v => hmk (C.reach_pt hG (Quotient.out_eq _))
  let L : ((fac a b c O).ConnectedComponent → ℚ) →ₗ[ℚ] K :=
    { toFun := fun g => ⟨fun q => g (mk q.out), mem_common_zeros.2 fun e he => by
        simp only [dl_apply, hout]
        exact ⟨by rw [hmk (hG.rT e he).1, sub_self], by rw [hmk (hG.rT e he).2, sub_self]⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    intro g g' h
    funext k
    induction k using SimpleGraph.ConnectedComponent.ind with | _ v => ?_
    have := congrFun (congrArg Subtype.val h) (pt b c v)
    change g (mk _) = g' (mk _) at this
    rwa [hout] at this
  have h1 := LinearMap.finrank_le_finrank_of_injective hL
  have : Fintype (fac a b c O).ConnectedComponent := Fintype.ofFinite _
  have h2 := finrank_common_zeros (dl (F := ℚ) (pt b c) fun v => pt b c (a v))
    (dl (pt b c) fun v => pt b c (a (b v))) (S : Set V)
  rw [hS, finrank_fintype_fun_eq_card] at h2
  rw [finrank_fintype_fun_eq_card] at h1
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  change _ ≤ finrank ℚ K at h1
  change finrank ℚ K + _ = _ at h2
  omega

/-- A 2-factor with at most two cycles gives a Hamilton path, one with a single cycle a Hamilton
cycle. -/
lemma finish [Fintype V] [DecidableEq V] {X : SimpleGraph V}
    (hX : ∀ u v, X.Adj u v ↔ v = a u ∨ v = b u ∨ v = c u) (hconn : X.Connected) {O : Set V}
    (hO : Closed a b O) (h2 : Nat.card (fac a b c O).ConnectedComponent ≤ 2) :
    (∃ x y, ∃ p : X.Walk x y, p.IsHamiltonian) ∧
    (Nat.card (fac a b c O).ConnectedComponent ≤ 1 →
      ∃ x, ∃ p : X.Walk x x, p.IsHamiltonianCycle) := by
  classical
  have hle : fac a b c O ≤ X := by
    rintro u v ⟨_, h | h | h⟩
    · exact (hX _ _).2 (Or.inr (Or.inr h.1))
    · exact (hX _ _).2 (Or.inl h.2.2.1)
    · exact (hX _ _).2 (Or.inr (Or.inl h.2.2.1))
  have hne : ∀ u, ((fac a b c O).neighborSet u).Nonempty := fun u => ⟨_, C.adj_c O u⟩
  obtain ⟨o⟩ := hconn.nonempty
  have hcyc : (∀ w, (fac a b c O).Reachable o w) → ∃ x, ∃ p : X.Walk x x, p.IsHamiltonianCycle :=
    fun h => ⟨o, Girth6.ham_cycle hle (C.isCycles hO) hne o h⟩
  have : Fintype (fac a b c O).ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h2 ⊢
  constructor
  · by_cases hall : ∀ w, (fac a b c O).Reachable o w
    · obtain ⟨x, p, hp⟩ := hcyc hall
      exact ⟨_, _, _, hp.isHamiltonian_dropLast⟩
    · push Not at hall
      obtain ⟨w, hw⟩ := hall
      refine Girth6.ham_path hle (C.isCycles hO) hne hw (fun x => ?_) hconn
      by_contra hcon
      push Not at hcon
      let mk := (fac a b c O).connectedComponentMk
      have h3 := Finset.card_le_univ ({mk o, mk w, mk x} :
        Finset (fac a b c O).ConnectedComponent)
      rw [Finset.card_eq_three.2 ⟨mk o, mk w, mk x,
        fun h => hw (SimpleGraph.ConnectedComponent.exact h),
        fun h => hcon.1 (SimpleGraph.ConnectedComponent.exact h),
        fun h => hcon.2 (SimpleGraph.ConnectedComponent.exact h), rfl⟩] at h3
      omega
  · intro h1
    exact hcyc fun w => SimpleGraph.ConnectedComponent.exact (Fintype.card_le_one_iff.1 h1 _ _)

end Coloured
end HardCase
