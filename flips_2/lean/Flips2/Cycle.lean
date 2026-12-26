import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Two connected fixed-point-free involutions give a Hamilton cycle

The sections `Alt` and `Ham` are copied from `explicit_rule/lean/Big3.lean`.
-/

namespace Flips2
open List

/-! ## Two connected fixed-point-free involutions give one cycle -/

section Alt
variable {X : Type*} [Fintype X] [DecidableEq X] (a b : X → X)

/-- Apply `a`, `b`, `a`, `b`, … -/
def alt (x : X) : ℕ → X
  | 0 => x
  | i + 1 => if i % 2 = 0 then a (alt x i) else b (alt x i)

variable {a b} (ha : Function.Involutive a) (hb : Function.Involutive b)
  (fa : ∀ x, a x ≠ x) (fb : ∀ x, b x ≠ x)

omit [Fintype X] [DecidableEq X] in
theorem alt_even (x : X) (i : ℕ) : alt a b x (2 * i) = (b ∘ a)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega, Function.iterate_succ_apply', ← ih]
    simp [alt]

omit [Fintype X] [DecidableEq X] in
theorem alt_odd (x : X) (i : ℕ) : alt a b x (2 * i + 1) = a ((b ∘ a)^[i] x) := by
  rw [← alt_even]; simp [alt]

include ha hb fa fb in
omit [Fintype X] [DecidableEq X] in
theorem no_flip (k : ℕ) : ∀ z, (b ∘ a)^[k] z ≠ a z := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro z h
    match k with
    | 0 => exact fa z h.symm
    | 1 => exact fb (a z) h
    | k + 2 =>
      rw [Function.iterate_succ_apply'] at h
      apply ih k (by omega) (b (a z))
      have h1 : a (b ((b ∘ a) ((b ∘ a)^[k + 1] z))) = a (b (a z)) := by rw [h]
      simp only [Function.comp_apply, hb _, ha _] at h1
      rw [← h1, Function.iterate_succ_apply]; rfl

include ha hb fa fb in
omit [DecidableEq X] in
theorem alt_cycle (hc : ∀ x y : X, Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y) (x : X) :
    alt a b x (Fintype.card X) = x ∧ (∀ y, ∃! i, i < Fintype.card X ∧ alt a b x i = y) := by
  classical
  set T := b ∘ a with hT
  have hTi : Function.Injective T := hb.injective.comp ha.injective
  have hper : ∀ z, 0 < Function.minimalPeriod T z := fun z =>
    Function.minimalPeriod_pos_of_mem_periodicPts (hTi.mem_periodicPts z)
  set o := Function.minimalPeriod T x with ho
  have hback : ∀ z, ∃ k, T^[k] (T z) = z := fun z =>
    ⟨Function.minimalPeriod T z - 1, by
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel (hper z)]
      exact Function.iterate_minimalPeriod⟩
  -- the states reached
  let S : X → Prop := fun y => (∃ i, T^[i] x = y) ∨ (∃ i, T^[i] x = a y)
  have hSa : ∀ y, S y → S (a y) := by
    rintro y (h | h)
    · exact .inr (by simpa [ha y] using h)
    · exact .inl h
  have hSb : ∀ y, S y → S (b y) := by
    rintro y (⟨i, h⟩ | ⟨i, h⟩)
    · right
      obtain ⟨k, hk⟩ := hback (a (b y))
      have e : T (a (b y)) = y := by simp [hT, ha _, hb _]
      rw [e] at hk
      exact ⟨k + i, by rw [Function.iterate_add_apply, h, hk]⟩
    · left
      exact ⟨i + 1, by rw [Function.iterate_succ_apply', h]; simp [hT, ha _]⟩
  have hiff : ∀ y z, Relation.EqvGen (fun x y => y = a x ∨ y = b x) y z → (S y ↔ S z) := by
    intro y z h
    induction h with
    | rel y z h =>
      rcases h with rfl | rfl
      · exact ⟨hSa y, fun h => by simpa [ha y] using hSa _ h⟩
      · exact ⟨hSb y, fun h => by simpa [hb y] using hSb _ h⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
  have hall : ∀ y, S y := fun y => (hiff x y (hc x y)).1 (.inl ⟨0, rfl⟩)
  have hinj : ∀ i j, i < 2 * o → j < 2 * o → alt a b x i = alt a b x j → i = j := by
    have base : ∀ i j, i < o → j < o → T^[i] x = T^[j] x → i = j := fun i j hi hj h =>
      Function.iterate_injOn_Iio_minimalPeriod hi hj h
    have cross : ∀ i j, T^[i] x ≠ a (T^[j] x) := by
      intro i j h
      -- write `T^[i] x` as a forward iterate of `T^[j] x`
      have hp : T^[j * o] x = x := by
        have : Function.IsPeriodicPt T (j * o) x := (Function.isPeriodicPt_minimalPeriod T x).const_mul j
        exact this
      have hle : j ≤ j * o := Nat.le_mul_of_pos_right j (hper x)
      refine no_flip ha hb fa fb (i + (j * o - j)) (T^[j] x) ?_
      rw [← h, ← hT, ← Function.iterate_add_apply, show i + (j * o - j) + j = i + j * o by omega,
        Function.iterate_add_apply, hp]
    intro i j hi hj h
    rcases Nat.even_or_odd' i with ⟨i, rfl | rfl⟩ <;> rcases Nat.even_or_odd' j with ⟨j, rfl | rfl⟩
    · rw [alt_even, alt_even] at h; rw [base i j (by omega) (by omega) h]
    · rw [alt_even, alt_odd] at h; exact absurd h (cross i j)
    · rw [alt_even, alt_odd] at h; exact absurd h.symm (cross j i)
    · rw [alt_odd, alt_odd] at h; rw [base i j (by omega) (by omega) (ha.injective h)]
  have hsurj : ∀ y, ∃ i, i < 2 * o ∧ alt a b x i = y := by
    intro y
    rcases hall y with ⟨i, h⟩ | ⟨i, h⟩
    · refine ⟨2 * (i % o), by have : i % o < o := Nat.mod_lt i (hper x); omega, ?_⟩
      rw [alt_even, ← h]; exact Function.iterate_mod_minimalPeriod_eq
    · refine ⟨2 * (i % o) + 1, by have : i % o < o := Nat.mod_lt i (hper x); omega, ?_⟩
      have h1 : T^[i % o] x = T^[i] x := Function.iterate_mod_minimalPeriod_eq
      rw [alt_odd, ← hT, h1, h, ha y]
  have hcard : Fintype.card X = 2 * o := by
    have : Function.Bijective (fun i : Fin (2 * o) => alt a b x i) :=
      ⟨fun i j h => Fin.ext (hinj i j i.2 j.2 h), fun y => by
        obtain ⟨i, hi, h⟩ := hsurj y; exact ⟨⟨i, hi⟩, h⟩⟩
    simpa using (Fintype.card_of_bijective this).symm
  rw [hcard]
  refine ⟨by rw [alt_even]; exact Function.iterate_minimalPeriod, fun y => ?_⟩
  obtain ⟨i, hi, h⟩ := hsurj y
  exact ⟨i, ⟨hi, h⟩, fun j hj => hinj j i hj.1 hi (hj.2.trans h.symm)⟩
end Alt


section Ham
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The walk through `f k, f (k+1), …, f (k+i)`. -/
def seqWalk (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k : ℕ) : ∀ i, G.Walk (f k) (f (k + i))
  | 0 => .nil
  | i + 1 => (seqWalk f hf k i).concat (hf (k + i))

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_support (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).support = (range' k (i + 1)).map f := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.support_concat, ih, range'_1_concat (n := i + 1)]; simp

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_edges (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).edges = (range' k i).map fun j => s(f j, f (j + 1)) := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.edges_concat, ih, range'_1_concat]; simp [show k + (i + 1) = k + i + 1 by omega]

theorem ham_of_seq (f : ℕ → V) (N : ℕ) (hN : 3 ≤ N) (hcard : Fintype.card V = N)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hclose : f N = f 0)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j) :
    ∃ w : G.Walk (f 0) (f 0), w.IsHamiltonianCycle := by
  have hinj' : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → f i = f j → i = j := by
    intro i j h1 h2 h3 h4 h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2 <;> rcases Nat.eq_or_lt_of_le h4 with rfl | h4
    · rfl
    · rw [hclose] at h; have := hinj _ _ (by omega) h4 h; omega
    · rw [hclose] at h; have := hinj _ _ h2 (by omega) h; omega
    · exact hinj _ _ h2 h4 h
  have e : f (1 + (N - 1)) = f 0 := by rw [show 1 + (N - 1) = N by omega, hclose]
  let q : G.Walk (f 1) (f 0) := (seqWalk f hf 1 (N - 1)).copy rfl e
  have hqs : q.support = (range' 1 N).map f := by
    simp only [q, SimpleGraph.Walk.support_copy, seqWalk_support]
    rw [show N - 1 + 1 = N by omega]
  have hqe : q.edges = (range' 1 (N - 1)).map fun j => s(f j, f (j + 1)) := by
    simp only [q, SimpleGraph.Walk.edges_copy, seqWalk_edges]
  have hnd : q.support.Nodup := by
    rw [hqs]; refine Nodup.map_on ?_ nodup_range'
    intro i hi j hj h
    simp at hi hj
    exact hinj' i j (by omega) (by omega) (by omega) (by omega) h
  have hpath : q.IsPath := SimpleGraph.Walk.isPath_def _ |>.2 hnd
  refine ⟨.cons (hf 0) q, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hpath, ?_⟩
    rw [hqe]
    intro hc
    simp only [mem_map, mem_range'_1, Sym2.eq_iff] at hc
    obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hc
    · have := hinj _ _ (by omega) (by omega) h1; omega
    · have := hinj _ _ (by omega) (by omega) h1
      subst this
      have := hinj 2 0 (by omega) (by omega) h2; omega
  · rw [SimpleGraph.Walk.support_cons, tail_cons]
    refine count_eq_one_of_mem hnd ?_
    have : q.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [toFinset_card_of_nodup hnd, hqs, hcard]; simp
    have h := Finset.mem_univ v
    rw [← this] at h; simpa using h
end Ham

/-- If two involutions along edges of a graph connect all vertices, the graph has a Hamilton cycle. -/
theorem ham_of_involutions {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (a b : V → V)
    (ha : Function.Involutive a) (hb : Function.Involutive b) (ga : ∀ x, G.Adj x (a x)) (gb : ∀ x, G.Adj x (b x))
    (hc : ∀ x y : V, Relation.EqvGen (fun x y => y = a x ∨ y = b x) x y) (x : V) (h3 : 3 ≤ Fintype.card V) :
    ∃ p, ∃ w : G.Walk p p, w.IsHamiltonianCycle := by
  obtain ⟨h1, h2⟩ := alt_cycle ha hb (fun x h => (ga x).ne h.symm) (fun x h => (gb x).ne h.symm) hc x
  refine ⟨_, ham_of_seq (alt a b x) _ h3 rfl (fun i => ?_) h1 (fun i j hi hj h => ?_)⟩
  · show G.Adj _ (if i % 2 = 0 then a (alt a b x i) else b (alt a b x i))
    split
    · exact ga _
    · exact gb _
  · obtain ⟨k, _, hu⟩ := h2 (alt a b x i)
    exact (hu i ⟨hi, rfl⟩).trans (hu j ⟨hj, h.symm⟩).symm

end Flips2
