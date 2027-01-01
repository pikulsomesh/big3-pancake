import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Group.Int.Even

/-! Balanced spanning trees of a graph with signs at the ends of its edges.

`X` is the set of darts (edges with a direction) of a graph on `V`: the dart `x` starts at `π x`, and `τ x` is
the same edge in the other direction. Every dart has a sign `s x = ±1`. A rooted tree is given by a dart `p v`
at each vertex `v ≠ r`, leading to the parent of `v`. There is one way to choose `ω v = ±1` with `ω r = 1` such
that the signs `ω * s` at the two ends of every edge of the tree agree, and `z` is the sum of these signs over
the edges. We show that there is a spanning tree with `z = ±1` or `z = ±2` if the graph has no cut vertex, a
symmetry turns `z` into `-z`, and either the number of vertices is even or every vertex has darts of both signs
that avoid any given neighbour.

Idea: if a leaf is attached somewhere else, `z` changes by 0 or 2. Any two spanning trees can be joined by such
steps, so on the way from a tree to its mirror image `z` passes through 1 or 2, unless `z = 0` for all trees. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace SquareNormal.Signed

variable {V X : Type*} [Fintype V] [DecidableEq V]

/-- A rooted tree on the vertices of `S`, with a rank that grows away from the root, and the signs `ω`. -/
structure On (π : X → V) (τ : X → X) (s : X → ℤ) (r : V) (S : Finset V) (p : V → X) (rk : V → ℕ)
    (ω : V → ℤ) : Prop where
  rS : r ∈ S
  one : ω r = 1
  pm : ∀ v, ω v = 1 ∨ ω v = -1
  st : ∀ v ∈ S, v ≠ r → π (p v) = v
  mem : ∀ v ∈ S, v ≠ r → π (τ (p v)) ∈ S
  lt : ∀ v ∈ S, v ≠ r → rk (π (τ (p v))) < rk v
  sg : ∀ v ∈ S, v ≠ r → ω v * s (p v) = ω (π (τ (p v))) * s (τ (p v))

/-- The sum of the signs of the edges. -/
def z (s : X → ℤ) (r : V) (S : Finset V) (p : V → X) (ω : V → ℤ) : ℤ := ∑ v ∈ S.erase r, ω v * s (p v)

/-- Every part of `W` that contains the root can be left along a dart inside `W`. -/
def Conn (π : X → V) (τ : X → X) (r : V) (W : Finset V) : Prop :=
  ∀ S ⊆ W, r ∈ S → S ≠ W → ∃ x, π x ∈ W ∧ π x ∉ S ∧ π (τ x) ∈ S

variable {π : X → V} {τ : X → X} {s : X → ℤ} {r : V}

lemma On.start (x : X) : On π τ s r {r} (fun _ => x) (fun _ => 0) (fun _ => 1) where
  rS := mem_singleton_self r
  one := rfl
  pm := fun _ => Or.inl rfl
  st := fun _ hv h => absurd (mem_singleton.1 hv) h
  mem := fun _ hv h => absurd (mem_singleton.1 hv) h
  lt := fun _ hv h => absurd (mem_singleton.1 hv) h
  sg := fun _ hv h => absurd (mem_singleton.1 hv) h

/-- Attach a vertex. -/
lemma On.add (hs : ∀ x, s x = 1 ∨ s x = -1) {S : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ}
    (T : On π τ s r S p rk ω) {x : X} (h1 : π x ∉ S) (h2 : π (τ x) ∈ S) :
    On π τ s r (insert (π x) S) (update p (π x) x) (update rk (π x) (rk (π (τ x)) + 1))
      (update ω (π x) (ω (π (τ x)) * s (τ x) * s x)) ∧
    z s r (insert (π x) S) (update p (π x) x) (update ω (π x) (ω (π (τ x)) * s (τ x) * s x)) =
      z s r S p ω + ω (π (τ x)) * s (τ x) := by
  have ne : ∀ v ∈ S, v ≠ π x := fun v hv h => h1 (h ▸ hv)
  have hr := ne r T.rS
  have sq : s x * s x = 1 := by rcases hs x with h | h <;> rw [h] <;> norm_num
  refine ⟨⟨mem_insert_of_mem T.rS, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [update_of_ne hr]; exact T.one
  · intro v
    by_cases hv : v = π x
    · rw [hv, update_self]
      rcases T.pm (π (τ x)) with h | h <;> rcases hs x with h' | h' <;> rcases hs (τ x) with h'' | h'' <;>
        rw [h, h', h''] <;> norm_num
    · rw [update_of_ne hv]; exact T.pm v
  · intro v hv hvr
    rcases mem_insert.1 hv with h | h
    · rw [h, update_self]
    · rw [update_of_ne (ne v h)]; exact T.st v h hvr
  · intro v hv hvr
    rcases mem_insert.1 hv with h | h
    · rw [h, update_self]; exact mem_insert_of_mem h2
    · rw [update_of_ne (ne v h)]; exact mem_insert_of_mem (T.mem v h hvr)
  · intro v hv hvr
    rcases mem_insert.1 hv with h | h
    · rw [h, update_self, update_self, update_of_ne (ne _ h2)]; exact Nat.lt_succ_self _
    · rw [update_of_ne (ne v h), update_of_ne (ne v h), update_of_ne (ne _ (T.mem v h hvr))]
      exact T.lt v h hvr
  · intro v hv hvr
    rcases mem_insert.1 hv with h | h
    · rw [h, update_self, update_self, update_of_ne (ne _ h2), mul_assoc, sq, mul_one]
    · rw [update_of_ne (ne v h), update_of_ne (ne v h), update_of_ne (ne _ (T.mem v h hvr))]
      exact T.sg v h hvr
  · unfold z
    rw [erase_insert_of_ne (Ne.symm hr), sum_insert (fun h => h1 (mem_of_mem_erase h)), update_self,
      update_self, mul_assoc, sq, mul_one, add_comm]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    have := ne v (mem_of_mem_erase hv)
    rw [update_of_ne this, update_of_ne this]

/-- A tree can be extended to every connected set. -/
lemma On.extend (hs : ∀ x, s x = 1 ∨ s x = -1) {W : Finset V} (hW : Conn π τ r W) :
    ∀ (n : ℕ) {S : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ}, (W \ S).card = n → S ⊆ W →
    On π τ s r S p rk ω → ∃ p' rk' ω', On π τ s r W p' rk' ω' ∧ (∀ v ∈ S, p' v = p v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S p rk ω hn hS T
    by_cases h : S = W
    · subst h; exact ⟨p, rk, ω, T, fun _ _ => rfl⟩
    · obtain ⟨x, h1, h2, h3⟩ := hW S hS T.rS h
      have T' := (T.add hs h2 h3).1
      have hS' : insert (π x) S ⊆ W := insert_subset h1 hS
      have hlt : (W \ insert (π x) S).card < n := by
        rw [← hn]
        refine card_lt_card ⟨sdiff_subset_sdiff subset_rfl (subset_insert _ _), fun h' => ?_⟩
        exact (mem_sdiff.1 (h' (mem_sdiff.2 ⟨h1, h2⟩))).2 (mem_insert_self _ _)
      obtain ⟨p', rk', ω', T'', hp⟩ := ih _ hlt rfl hS' T'
      refine ⟨p', rk', ω', T'', fun v hv => ?_⟩
      have hne : v ≠ π x := fun h => h2 (h ▸ hv)
      rw [hp v (mem_insert_of_mem hv), update_of_ne hne]

/-- The signs `ω` are determined by the tree. -/
lemma On.unique (hs : ∀ x, s x = 1 ∨ s x = -1) {S : Finset V} {p : V → X} {rk rk' : V → ℕ} {ω ω' : V → ℤ}
    (T : On π τ s r S p rk ω) (T' : On π τ s r S p rk' ω') : ∀ v ∈ S, ω v = ω' v := by
  have key : ∀ n, ∀ v ∈ S, rk v = n → ω v = ω' v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hn
      by_cases hr : v = r
      · rw [hr, T.one, T'.one]
      · have h1 := T.sg v hv hr
        rw [ih _ (hn ▸ T.lt v hv hr) _ (T.mem v hv hr) rfl, ← T'.sg v hv hr] at h1
        rcases hs (p v) with h | h <;> rw [h] at h1 <;> linarith
  exact fun v hv => key _ v hv rfl

/-- The root has the smallest rank. -/
lemma On.root_lt {S : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ} (T : On π τ s r S p rk ω) :
    ∀ v ∈ S, v ≠ r → rk r < rk v := by
  have key : ∀ n, ∀ v ∈ S, v ≠ r → rk v = n → rk r < rk v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv hr hn
      have h1 := T.lt v hv hr
      by_cases h : π (τ (p v)) = r
      · rwa [h] at h1
      · exact (ih _ (hn ▸ h1) _ (T.mem v hv hr) h rfl).trans h1
  exact fun v hv hr => key _ v hv hr rfl

/-- Restrict a tree to a part that is closed under parents. -/
lemma On.restrict {S W : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ} (T : On π τ s r W p rk ω)
    (hS : S ⊆ W) (hr : r ∈ S) (hc : ∀ v ∈ S, v ≠ r → π (τ (p v)) ∈ S) : On π τ s r S p rk ω where
  rS := hr
  one := T.one
  pm := T.pm
  st := fun v hv h => T.st v (hS hv) h
  mem := hc
  lt := fun v hv h => T.lt v (hS hv) h
  sg := fun v hv h => T.sg v (hS hv) h

/-- There is a vertex outside `S` whose parent is in `S`. -/
lemma On.next {S : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ} (T : On π τ s r univ p rk ω)
    (hr : r ∈ S) (hS : S ≠ univ) : ∃ v ∉ S, v ≠ r ∧ π (p v) = v ∧ π (τ (p v)) ∈ S := by
  have h1 : (Sᶜ).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, compl_eq_empty_iff]; exact hS
  obtain ⟨v, hv, hm⟩ := exists_min_image Sᶜ rk h1
  have hv' := mem_compl.1 hv
  have hvr : v ≠ r := fun h => hv' (h ▸ hr)
  refine ⟨v, hv', hvr, T.st v (mem_univ _) hvr, ?_⟩
  by_contra h
  exact absurd (T.lt v (mem_univ _) hvr) (not_lt.2 (hm _ (mem_compl.2 h)))

/-- A property of spanning trees that survives when a leaf is attached somewhere else holds for all spanning
trees or for none. Here the graph has no cut vertex apart from the root. -/
theorem exchange (hs : ∀ x, s x = 1 ∨ s x = -1) (hc : Conn π τ r univ)
    (hc2 : ∀ v, v ≠ r → Conn π τ r (univ.erase v)) (F : (V → X) → Prop)
    (h0 : ∀ p q, (∀ v, v ≠ r → p v = q v) → (F p ↔ F q))
    (hE : ∀ p v x rk ω, On π τ s r univ p rk ω → v ≠ r → (∀ w, w ≠ r → π (τ (p w)) ≠ v) → π x = v →
      π (τ x) ≠ v → (F p ↔ F (update p v x))) :
    ∀ (n : ℕ) (S : Finset V) (p q : V → X) (rk rk' : V → ℕ) (ω ω' : V → ℤ), (Sᶜ).card = n → r ∈ S →
      On π τ s r univ p rk ω → On π τ s r univ q rk' ω' → (∀ v ∈ S, v ≠ r → p v = q v) →
      (∀ v ∈ S, v ≠ r → π (τ (p v)) ∈ S) → (F p ↔ F q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S p q rk rk' ω ω' hn hr Tp Tq hpq hcl
    by_cases hS : S = univ
    · exact h0 p q fun v hv => hpq v (hS ▸ mem_univ v) hv
    have lt : ∀ v ∉ S, ((insert v S)ᶜ).card < n := by
      intro v hv
      rw [← hn]
      refine card_lt_card ⟨compl_subset_compl.2 (subset_insert _ _), fun h => ?_⟩
      exact (mem_compl.1 (h (mem_compl.2 hv))) (mem_insert_self _ _)
    obtain ⟨v, hv, hvr, v1, v2⟩ := Tp.next hr hS
    obtain ⟨w, hw, hwr, w1, w2⟩ := Tq.next hr hS
    have TS := Tp.restrict (subset_univ S) hr hcl
    have clq : ∀ u ∈ S, u ≠ r → π (τ (q u)) ∈ S := fun u hu hur => hpq u hu hur ▸ hcl u hu hur
    -- the step for a tree that agrees with `p` on `insert v S`, and the same for `q` on `insert w S`
    have stp : ∀ p' rk₁ ω₁, On π τ s r univ p' rk₁ ω₁ → (∀ u ∈ S, p' u = p u) → p' v = p v → (F p ↔ F p') := by
      intro p' rk₁ ω₁ T' e1 e2
      refine ih _ (lt v hv) (insert v S) p p' rk rk₁ ω ω₁ rfl (mem_insert_of_mem hr) Tp T' ?_ ?_
      · intro u hu _
        rcases mem_insert.1 hu with h | h
        · rw [h, e2]
        · rw [e1 u h]
      · intro u hu hur
        rcases mem_insert.1 hu with h | h
        · rw [h]; exact mem_insert_of_mem v2
        · exact mem_insert_of_mem (hcl u h hur)
    have stq : ∀ p' rk₁ ω₁, On π τ s r univ p' rk₁ ω₁ → (∀ u ∈ S, u ≠ r → p' u = q u) → p' w = q w →
        (F q ↔ F p') := by
      intro p' rk₁ ω₁ T' e1 e2
      refine ih _ (lt w hw) (insert w S) q p' rk' rk₁ ω' ω₁ rfl (mem_insert_of_mem hr) Tq T' ?_ ?_
      · intro u hu hur
        rcases mem_insert.1 hu with h | h
        · rw [h, e2]
        · rw [e1 u h hur]
      · intro u hu hur
        rcases mem_insert.1 hu with h | h
        · rw [h]; exact mem_insert_of_mem w2
        · exact mem_insert_of_mem (clq u h hur)
    by_cases hvw : v = w
    · subst hvw
      have hsub : S ⊆ univ.erase v := fun u hu => mem_erase.2 ⟨fun h => hv (h ▸ hu), mem_univ _⟩
      obtain ⟨p₃, rk₃, ω₃, T₃, e₃⟩ := TS.extend hs (hc2 v hvr) _ rfl hsub
      have hi : insert v (univ.erase v) = (univ : Finset V) := insert_erase (mem_univ v)
      have add : ∀ x, π x = v → π (τ x) ∈ S → ∃ rk₄ ω₄, On π τ s r univ (update p₃ v x) rk₄ ω₄ := by
        intro x h1 h2
        have := (T₃.add hs (x := x) (by rw [h1]; simp) (hsub h2)).1
        rw [h1, hi] at this
        exact ⟨_, _, this⟩
      obtain ⟨rk₄, ω₄, T₄⟩ := add (p v) v1 v2
      obtain ⟨rk₅, ω₅, T₅⟩ := add (q v) w1 w2
      have ne : ∀ u ∈ S, u ≠ v := fun u hu h => hv (h ▸ hu)
      have f1 := stp _ _ _ T₄ (fun u hu => by rw [update_of_ne (ne u hu), e₃ u hu]) (update_self _ _ _)
      have f2 := stq _ _ _ T₅ (fun u hu hur => by rw [update_of_ne (ne u hu), e₃ u hu, hpq u hu hur])
        (update_self _ _ _)
      have f3 := hE _ v (q v) _ _ T₄ hvr (fun u hur => by
        by_cases huv : u = v
        · rw [huv, update_self]; exact ne _ v2
        · rw [update_of_ne huv]
          exact (mem_erase.1 (T₃.mem u (mem_erase.2 ⟨huv, mem_univ _⟩) hur)).1) w1 (ne _ w2)
      rw [update_idem] at f3
      exact f1.trans (f3.trans f2.symm)
    · have T1 := (TS.add hs (x := p v) (by rwa [v1]) v2).1
      rw [v1] at T1
      have hw' : w ∉ insert v S := by
        rw [mem_insert, not_or]; exact ⟨fun h => hvw h.symm, hw⟩
      have T2 := (T1.add hs (x := q w) (by rwa [w1]) (mem_insert_of_mem w2)).1
      rw [w1] at T2
      obtain ⟨p₃, rk₃, ω₃, T₃, e₃⟩ := T2.extend hs hc _ rfl (subset_univ _)
      have nv : ∀ u ∈ S, u ≠ v := fun u hu h => hv (h ▸ hu)
      have nw : ∀ u ∈ S, u ≠ w := fun u hu h => hw (h ▸ hu)
      have e4 : ∀ u ∈ S, p₃ u = p u := fun u hu => by
        rw [e₃ u (mem_insert_of_mem (mem_insert_of_mem hu)), update_of_ne (nw u hu), update_of_ne (nv u hu)]
      have f1 := stp p₃ _ _ T₃ e4 (by
        rw [e₃ v (mem_insert_of_mem (mem_insert_self _ _)), update_of_ne hvw, update_self])
      have f2 := stq p₃ _ _ T₃ (fun u hu hur => by rw [e4 u hu, hpq u hu hur]) (by
        rw [e₃ w (mem_insert_self _ _), update_self])
      exact f1.trans f2.symm

lemma On.congr {S : Finset V} {p q : V → X} {rk : V → ℕ} {ω : V → ℤ} (T : On π τ s r S p rk ω)
    (h : ∀ v ∈ S, v ≠ r → p v = q v) : On π τ s r S q rk ω ∧ z s r S q ω = z s r S p ω := by
  refine ⟨⟨T.rS, T.one, T.pm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv hr; rw [← h v hv hr]; exact T.st v hv hr
  · intro v hv hr; rw [← h v hv hr]; exact T.mem v hv hr
  · intro v hv hr; rw [← h v hv hr]; exact T.lt v hv hr
  · intro v hv hr; rw [← h v hv hr]; exact T.sg v hv hr
  · unfold z
    refine sum_congr rfl fun v hv => ?_
    rw [h v (mem_of_mem_erase hv) (ne_of_mem_erase hv)]

lemma On.z_eq (hs : ∀ x, s x = 1 ∨ s x = -1) {S : Finset V} {p : V → X} {rk rk' : V → ℕ} {ω ω' : V → ℤ}
    (T : On π τ s r S p rk ω) (T' : On π τ s r S p rk' ω') : z s r S p ω = z s r S p ω' := by
  unfold z
  refine sum_congr rfl fun v hv => ?_
  rw [T.unique hs T' v (mem_of_mem_erase hv)]

/-- An involution of the graph that fixes the root and turns the signs around there. -/
structure Mirror (π : X → V) (τ : X → X) (s : X → ℤ) (r : V) (m : V → V) (μ : X → X) (η : V → ℤ) : Prop where
  mm : ∀ v, m (m v) = v
  pr : ∀ x, π (μ x) = m (π x)
  tr : ∀ x, τ (μ x) = μ (τ x)
  root : m r = r
  pm : ∀ v, η v = 1 ∨ η v = -1
  er : η r = -1
  sg : ∀ x, s (μ x) = η (π x) * s x

/-- The mirror image of a tree has the opposite sum. -/
lemma On.mirror {m : V → V} {μ : X → X} {η : V → ℤ} (M : Mirror π τ s r m μ η) {p : V → X} {rk : V → ℕ}
    {ω : V → ℤ} (T : On π τ s r univ p rk ω) :
    On π τ s r univ (fun v => μ (p (m v))) (fun v => rk (m v)) (fun v => -(ω (m v) * η (m v))) ∧
    z s r univ (fun v => μ (p (m v))) (fun v => -(ω (m v) * η (m v))) = - z s r univ p ω := by
  have hr : ∀ v, v ≠ r → m v ≠ r := fun v hv h => hv (by rw [← M.mm v, h, M.root])
  have sq : ∀ v, η v * η v = 1 := fun v => by rcases M.pm v with h | h <;> rw [h] <;> norm_num
  have e1 : ∀ v, v ≠ r → s (μ (p (m v))) = η (m v) * s (p (m v)) := fun v hv => by
    rw [M.sg, T.st _ (mem_univ _) (hr v hv)]
  have e2 : ∀ v, π (τ (μ (p (m v)))) = m (π (τ (p (m v)))) := fun v => by rw [M.tr, M.pr]
  refine ⟨⟨mem_univ _, ?_, ?_, ?_, fun _ _ _ => mem_univ _, ?_, ?_⟩, ?_⟩
  · rw [M.root, T.one, M.er]; norm_num
  · intro v
    rcases T.pm (m v) with h | h <;> rcases M.pm (m v) with h' | h' <;> rw [h, h'] <;> norm_num
  · intro v _ hv
    rw [M.pr, T.st _ (mem_univ _) (hr v hv), M.mm]
  · intro v _ hv
    rw [e2, M.mm]; exact T.lt _ (mem_univ _) (hr v hv)
  · intro v _ hv
    rw [e2, M.mm, e1 v hv, M.tr, M.sg]
    have := T.sg _ (mem_univ _) (hr v hv)
    linear_combination -ω (m v) * s (p (m v)) * sq (m v) +
      ω (π (τ (p (m v)))) * s (τ (p (m v))) * sq (π (τ (p (m v)))) - this
  · unfold z
    rw [← sum_neg_distrib]
    refine sum_nbij' m m ?_ ?_ (fun v _ => M.mm v) (fun v _ => M.mm v) ?_
    · intro v hv; exact mem_erase.2 ⟨hr v (ne_of_mem_erase hv), mem_univ _⟩
    · intro v hv; exact mem_erase.2 ⟨hr v (ne_of_mem_erase hv), mem_univ _⟩
    · intro v hv
      change -(ω (m v) * η (m v)) * s (μ (p (m v))) = -(ω (m v) * s (p (m v)))
      rw [e1 v (ne_of_mem_erase hv)]
      linear_combination -ω (m v) * s (p (m v)) * sq (m v)

/-- If no spanning tree has the sum 1, 2, -1 or -2, all of them have the sum 0. -/
theorem all_zero (hs : ∀ x, s x = 1 ∨ s x = -1) (hc : Conn π τ r univ)
    (hc2 : ∀ v, v ≠ r → Conn π τ r (univ.erase v)) {m : V → V} {μ : X → X} {η : V → ℤ}
    (M : Mirror π τ s r m μ η)
    (hno : ∀ p rk ω, On π τ s r univ p rk ω →
      z s r univ p ω ≠ 1 ∧ z s r univ p ω ≠ -1 ∧ z s r univ p ω ≠ 2 ∧ z s r univ p ω ≠ -2) :
    ∀ p rk ω, On π τ s r univ p rk ω → z s r univ p ω = 0 := by
  let F : (V → X) → Prop := fun p => ∃ rk ω, On π τ s r univ p rk ω ∧ 0 < z s r univ p ω
  have hF : ∀ {p rk ω}, On π τ s r univ p rk ω → (F p ↔ 0 < z s r univ p ω) := by
    intro p rk ω T
    refine ⟨?_, fun h => ⟨rk, ω, T, h⟩⟩
    rintro ⟨rk', ω', T', h⟩
    rwa [T.z_eq hs T']
  have h0 : ∀ p q, (∀ v, v ≠ r → p v = q v) → (F p ↔ F q) := by
    have : ∀ p q, (∀ v, v ≠ r → p v = q v) → F p → F q := by
      rintro p q h ⟨rk, ω, T, hz⟩
      obtain ⟨T', e⟩ := T.congr fun v _ hv => h v hv
      exact ⟨rk, ω, T', by rwa [e]⟩
    exact fun p q h => ⟨this p q h, this q p fun v hv => (h v hv).symm⟩
  have hE : ∀ p v x rk ω, On π τ s r univ p rk ω → v ≠ r → (∀ w, w ≠ r → π (τ (p w)) ≠ v) → π x = v →
      π (τ x) ≠ v → (F p ↔ F (update p v x)) := by
    intro p v x rk ω T hv hl h1 h2
    have TS := T.restrict (S := univ.erase v) (subset_univ _) (mem_erase.2 ⟨hv.symm, mem_univ _⟩)
      fun w _ hw => mem_erase.2 ⟨hl w hw, mem_univ _⟩
    have hi : insert v (univ.erase v) = (univ : Finset V) := insert_erase (mem_univ v)
    have h3 := T.st v (mem_univ _) hv
    obtain ⟨T1, z1⟩ := TS.add hs (x := p v) (by rw [h3]; simp) (mem_erase.2 ⟨hl v hv, mem_univ _⟩)
    obtain ⟨T2, z2⟩ := TS.add hs (x := x) (by rw [h1]; simp) (mem_erase.2 ⟨h2, mem_univ _⟩)
    rw [h3, hi, update_eq_self] at T1 z1
    rw [h1, hi] at T2 z2
    rw [hF T1, hF T2]
    have n1 := hno _ _ _ T1
    have n2 := hno _ _ _ T2
    have s1 : ∀ y, ω (π (τ y)) * s (τ y) = 1 ∨ ω (π (τ y)) * s (τ y) = -1 := by
      intro y
      rcases T.pm (π (τ y)) with h | h <;> rcases hs (τ y) with h' | h' <;> rw [h, h'] <;> norm_num
    rw [z1] at n1 ⊢
    rw [z2] at n2 ⊢
    rcases s1 (p v) with h | h <;> rcases s1 x with h' | h' <;> rw [h] at n1 ⊢ <;> rw [h'] at n2 ⊢ <;> omega
  intro p rk ω T
  obtain ⟨T', e⟩ := T.mirror M
  have key := exchange hs hc hc2 F h0 hE _ {r} p _ _ _ _ _ rfl (mem_singleton_self r) T T'
    (fun v hv h => absurd (mem_singleton.1 hv) h) (fun v hv h => absurd (mem_singleton.1 hv) h)
  rw [hF T, hF T', e] at key
  omega

/-- The sum has the parity of the number of edges. -/
lemma On.parity (hs : ∀ x, s x = 1 ∨ s x = -1) {S : Finset V} {p : V → X} {rk : V → ℕ} {ω : V → ℤ}
    (T : On π τ s r S p rk ω) : Even (z s r S p ω + (S.erase r).card) := by
  unfold z
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
  refine sum_induction _ Even (fun _ _ h h' => h.add h') Even.zero fun v _ => ?_
  rcases T.pm v with h | h <;> rcases hs (p v) with h' | h' <;> rw [h, h'] <;> decide

/-- There are neighbours `l` and `w`, both different from the root, such that the graph stays connected without
them. -/
lemma exists_pair (hs : ∀ x, s x = 1 ∨ s x = -1) (hτ : ∀ x, τ (τ x) = x) (hnl : ∀ x, π (τ x) ≠ π x)
    (hc2 : ∀ v, v ≠ r → Conn π τ r (univ.erase v)) (hV : ∃ v : V, v ≠ r)
    (hd : ∀ v w, v ≠ w → ∃ x, π x = v ∧ π (τ x) ≠ w) :
    ∃ x, π x ≠ r ∧ π (τ x) ≠ r ∧ Conn π τ r ((univ.erase (π x)).erase (π (τ x))) := by
  classical
  obtain ⟨l, hl⟩ := hV
  obtain ⟨x₀, h1, h2⟩ := hd l r hl
  have hlr : r ∈ univ.erase l := mem_erase.2 ⟨hl.symm, mem_univ _⟩
  obtain ⟨p, rk, ω, T, -⟩ := (On.start x₀ (π := π) (τ := τ) (s := s) (r := r)).extend hs (hc2 l hl) _ rfl
    (singleton_subset_iff.2 hlr)
  -- the neighbour of `l` of largest rank
  obtain ⟨w, hw, hm⟩ := exists_max_image (univ.filter fun w => ∃ x, π x = l ∧ π (τ x) = w) rk
    ⟨π (τ x₀), mem_filter.2 ⟨mem_univ _, x₀, h1, rfl⟩⟩
  obtain ⟨-, x, x1, x2⟩ := mem_filter.1 hw
  have hwl : w ≠ l := by rw [← x1, ← x2]; exact hnl x
  have hwr : w ≠ r := by
    intro h
    have h3 : π (τ x₀) ≠ l := by rw [← h1]; exact hnl x₀
    have h4 := T.root_lt _ (mem_erase.2 ⟨h3, mem_univ _⟩) h2
    have h5 := hm _ (mem_filter.2 ⟨mem_univ _, x₀, h1, rfl⟩)
    rw [h] at h5; omega
  refine ⟨x, by rwa [x1], by rwa [x2], ?_⟩
  rw [x1, x2]
  intro S hS hrS hSW
  by_contra hno
  have hwS : w ∉ S := fun h => absurd rfl (mem_erase.1 (hS h)).1
  have hlS : l ∉ S := fun h => absurd rfl (mem_erase.1 (mem_erase.1 (hS h)).2).1
  have hno' : ∀ y, π y ≠ l → π y ≠ w → π y ∉ S → π (τ y) ∉ S := fun y y1 y2 y3 y4 =>
    hno ⟨y, mem_erase.2 ⟨y2, mem_erase.2 ⟨y1, mem_univ _⟩⟩, y3, y4⟩
  -- some vertex outside is joined to `l`
  obtain ⟨y, y1, y2, y3⟩ := hc2 w hwr (insert l S) (insert_subset (mem_erase.2 ⟨hwl.symm, mem_univ _⟩)
    fun v hv => mem_erase.2 ⟨fun h => hwS (h ▸ hv), mem_univ _⟩) (mem_insert_of_mem hrS) (by
      intro h
      refine hSW (subset_antisymm hS fun v hv => ?_)
      obtain ⟨v1, v2⟩ := mem_erase.1 hv
      have : v ∈ insert l S := h ▸ mem_erase.2 ⟨v1, mem_univ _⟩
      exact (mem_insert.1 this).resolve_left (mem_erase.1 v2).1)
  have y4 : π y ≠ l ∧ π y ∉ S := by rwa [mem_insert, not_or] at y2
  have y5 := (mem_erase.1 y1).1
  have y6 : π (τ y) = l := (mem_insert.1 y3).resolve_right (hno' y y4.1 y5 y4.2)
  have y7 := hm (π y) (mem_filter.2 ⟨mem_univ _, τ y, y6, by rw [hτ]⟩)
  -- but `w` is on its way to the root
  have key : ∀ n, ∀ v, v ≠ l → v ≠ w → v ∉ S → rk v = n → rk w < rk v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v v1 v2 v3 hn
      have hv : v ∈ univ.erase l := mem_erase.2 ⟨v1, mem_univ _⟩
      have hvr : v ≠ r := fun h => v3 (h ▸ hrS)
      have h3 := T.lt v hv hvr
      have h4 := T.st v hv hvr
      have h5 := (mem_erase.1 (T.mem v hv hvr)).1
      have h6 := hno' (p v) (by rwa [h4]) (by rwa [h4]) (by rwa [h4])
      by_cases h7 : π (τ (p v)) = w
      · rwa [h7] at h3
      · exact (ih _ (hn ▸ h3) _ h5 h7 h6 rfl).trans h3
  exact absurd (key _ _ y4.1 y5 y4.2 rfl) (not_lt.2 y7)

/-- **A balanced tree.** -/
theorem balanced (hs : ∀ x, s x = 1 ∨ s x = -1) (hτ : ∀ x, τ (τ x) = x) (hnl : ∀ x, π (τ x) ≠ π x)
    (hc : Conn π τ r univ) (hc2 : ∀ v, v ≠ r → Conn π τ r (univ.erase v)) {m : V → V} {μ : X → X}
    {η : V → ℤ} (M : Mirror π τ s r m μ η) (hV : ∃ v : V, v ≠ r)
    (h : Even (Fintype.card V) ∨
      ∀ v w, ∀ ε : ℤ, v ≠ w → (ε = 1 ∨ ε = -1) → ∃ x, π x = v ∧ s x = ε ∧ π (τ x) ≠ w) :
    ∃ p rk ω, On π τ s r univ p rk ω ∧ (z s r univ p ω = 1 ∨ z s r univ p ω = -1 ∨ z s r univ p ω = 2 ∨
      z s r univ p ω = -2) := by
  by_contra hno
  have h0 := all_zero hs hc hc2 M fun p rk ω T => by
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact hno ⟨p, rk, ω, T, by tauto⟩
  have hr1 : ({r} : Finset V) ≠ univ := by
    intro h
    obtain ⟨v, hv⟩ := hV
    exact hv (mem_singleton.1 (h ▸ mem_univ v))
  obtain ⟨x₀, -, -, -⟩ := hc {r} (subset_univ _) (mem_singleton_self r) hr1
  rcases h with h | h
  · obtain ⟨p, rk, ω, T, -⟩ := (On.start x₀ (π := π) (τ := τ) (s := s) (r := r)).extend hs hc _ rfl
      (subset_univ _)
    have h1 := T.parity hs
    rw [h0 _ _ _ T, zero_add, card_erase_of_mem (mem_univ r), card_univ, Int.even_coe_nat] at h1
    have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨r⟩
    rcases h with ⟨a, ha⟩
    rcases h1 with ⟨b, hb⟩
    omega
  · obtain ⟨x, x1, x2, hW⟩ := exists_pair hs hτ hnl hc2 hV fun v w hvw => by
      obtain ⟨x, h1, -, h3⟩ := h v w 1 hvw (Or.inl rfl)
      exact ⟨x, h1, h3⟩
    set l := π x with hl
    set w := π (τ x) with hw
    have hwl : w ≠ l := hnl x
    set W := (univ.erase l).erase w with hWdef
    have hrW : r ∈ W := mem_erase.2 ⟨Ne.symm x2, mem_erase.2 ⟨Ne.symm x1, mem_univ _⟩⟩
    obtain ⟨p, rk, ω, T, -⟩ := (On.start x₀ (π := π) (τ := τ) (s := s) (r := r)).extend hs hW _ rfl
      (singleton_subset_iff.2 hrW)
    have hwW : w ∉ W := fun h => absurd rfl (mem_erase.1 h).1
    have hlW : l ∉ W := fun h => absurd rfl (mem_erase.1 (mem_erase.1 h).2).1
    have inW : ∀ v, v ≠ l → v ≠ w → v ∈ W := fun v h1 h2 => mem_erase.2 ⟨h2, mem_erase.2 ⟨h1, mem_univ _⟩⟩
    have hall : insert l (insert w W) = (univ : Finset V) := by
      rw [hWdef, insert_erase (mem_erase.2 ⟨hwl, mem_univ _⟩), insert_erase (mem_univ _)]
    have hlW' : l ∉ insert w W := by
      rw [mem_insert, not_or]; exact ⟨hwl.symm, hlW⟩
    -- attach `w` by a dart of each sign
    have att : ∀ y, π y = w → π (τ y) ∈ W → ∀ y', π y' = l → π (τ y') ∈ insert w W →
        z s r W p ω + ω (π (τ y)) * s (τ y) +
          update ω w (ω (π (τ y)) * s (τ y) * s y) (π (τ y')) * s (τ y') = 0 := by
      intro y h1 h2 y' h3 h4
      obtain ⟨T1, z1⟩ := T.add hs (x := y) (by rwa [h1]) h2
      rw [h1] at T1 z1
      obtain ⟨T2, z2⟩ := T1.add hs (x := y') (by rwa [h3]) h4
      rw [h3, hall] at T2 z2
      rw [← h0 _ _ _ T2, z2, z1]
    obtain ⟨y₁, a1, a2, a3⟩ := h w l 1 hwl (Or.inl rfl)
    obtain ⟨y₂, b1, b2, b3⟩ := h w l (-1) hwl (Or.inr rfl)
    have a4 : π (τ y₁) ∈ W := inW _ a3 (by rw [← a1]; exact hnl y₁)
    have b4 : π (τ y₂) ∈ W := inW _ b3 (by rw [← b1]; exact hnl y₂)
    obtain ⟨y₃, c1, -, c3⟩ := h l w 1 hwl.symm (Or.inl rfl)
    have c4 : π (τ y₃) ∈ W := inW _ (by rw [← c1]; exact hnl y₃) c3
    have d1 := att y₁ a1 a4 y₃ c1 (mem_insert_of_mem c4)
    have d2 := att y₂ b1 b4 y₃ c1 (mem_insert_of_mem c4)
    have d3 := att y₁ a1 a4 x rfl (mem_insert_self _ _)
    have d4 := att y₂ b1 b4 x rfl (mem_insert_self _ _)
    rw [update_of_ne c3] at d1 d2
    rw [← hw, update_self] at d3 d4
    rw [a2] at d3
    rw [b2] at d4
    have e1 : ω (π (τ y₁)) * s (τ y₁) = ω (π (τ y₂)) * s (τ y₂) := by linarith
    have e2 : ω (π (τ y₂)) * s (τ y₂) * s (τ x) = 0 := by rw [e1] at d3; linarith
    rcases T.pm (π (τ y₂)) with h | h <;> rcases hs (τ y₂) with h' | h' <;> rcases hs (τ x) with h'' | h'' <;>
      rw [h, h', h''] at e2 <;> norm_num at e2

/-- A connected graph with a transitive group of symmetries has no cut vertex. -/
lemma conn_erase (hs : ∀ x, s x = 1 ∨ s x = -1) (hτ : ∀ x, τ (τ x) = x) (hc : Conn π τ r univ)
    (ht : ∀ v w : V, ∃ (m : V → V) (μ : X → X), m v = w ∧ Bijective m ∧ (∀ x, π (μ x) = m (π x)) ∧
      ∀ x, τ (μ x) = μ (τ x)) : ∀ v, v ≠ r → Conn π τ r (univ.erase v) := by
  intro v hv S hS hr hne
  have hr1 : ({r} : Finset V) ≠ univ := fun h => hv (mem_singleton.1 (h ▸ mem_univ v))
  obtain ⟨x₀, -, -, -⟩ := hc {r} (subset_univ _) (mem_singleton_self r) hr1
  obtain ⟨p, rk, ω, T, -⟩ := (On.start x₀ (π := π) (τ := τ) (s := s) (r := r)).extend hs hc _ rfl
    (subset_univ _)
  -- a vertex of largest rank is not a cut vertex
  obtain ⟨v₀, -, hm⟩ := exists_max_image univ rk ⟨r, mem_univ r⟩
  have key : ∀ S : Finset V, S.Nonempty → v₀ ∉ S → (∃ y, y ∉ S ∧ y ≠ v₀) →
      ∃ x, π x ∉ S ∧ π x ≠ v₀ ∧ π (τ x) ∈ S := by
    rintro S ⟨q, hq⟩ hv₀ ⟨y, hy, hyv⟩
    by_contra hno
    have up : ∀ u, u ≠ r → π (τ (p u)) ≠ v₀ := fun u hu h => by
      have h1 := T.lt u (mem_univ _) hu
      rw [h] at h1
      exact absurd (hm u (mem_univ _)) (not_le.2 h1)
    by_cases hrS : r ∈ S
    · have : ∀ n, ∀ u, u ∉ S → u ≠ v₀ → rk u = n → False := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro u h1 h2 h3
          have hur : u ≠ r := fun h => h1 (h ▸ hrS)
          have h4 := T.st u (mem_univ _) hur
          refine ih _ (h3 ▸ T.lt u (mem_univ _) hur) _ (fun h5 => hno ⟨p u, ?_, ?_, h5⟩) (up u hur) rfl
          · rwa [h4]
          · rwa [h4]
      exact this _ y hy hyv rfl
    · have : ∀ n, ∀ u ∈ S, rk u = n → False := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro u h1 h3
          have hur : u ≠ r := fun h => hrS (h ▸ h1)
          have h4 := T.st u (mem_univ _) hur
          refine ih _ (h3 ▸ T.lt u (mem_univ _) hur) _ ?_ rfl
          by_contra h5
          exact hno ⟨τ (p u), h5, up u hur, by rwa [hτ, h4]⟩
      exact this _ q hq rfl
  obtain ⟨m, μ, m1, m2, m3, m4⟩ := ht v₀ v
  obtain ⟨y, hy1, hy2⟩ : ∃ y, y ∉ S ∧ y ≠ v := by
    by_contra h
    push Not at h
    exact hne (subset_antisymm hS fun y hy => by
      by_contra h'
      exact (mem_erase.1 hy).1 (h y h'))
  obtain ⟨r', hr'⟩ := m2.2 r
  obtain ⟨y', hy'⟩ := m2.2 y
  obtain ⟨x, x1, x2, x3⟩ := key (univ.filter fun u => m u ∈ S)
    ⟨r', mem_filter.2 ⟨mem_univ _, by rwa [hr']⟩⟩
    (fun h => by
      have := (mem_filter.1 h).2
      rw [m1] at this
      exact (mem_erase.1 (hS this)).1 rfl)
    ⟨y', fun h => by
      have := (mem_filter.1 h).2
      rw [hy'] at this
      exact hy1 this, fun h => hy2 (by rw [← hy', h, m1])⟩
  refine ⟨μ x, mem_erase.2 ⟨fun h => x2 (m2.1 ?_), mem_univ _⟩, fun h => x1 (mem_filter.2 ⟨mem_univ _, ?_⟩), ?_⟩
  · rw [← m3, h, m1]
  · rwa [← m3]
  · rw [m4, m3]; exact (mem_filter.1 x3).2

end SquareNormal.Signed
