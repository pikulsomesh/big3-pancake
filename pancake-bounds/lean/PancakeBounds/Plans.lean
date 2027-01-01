import PancakeBounds.Copies

/-!
# A family of plans in which every row can be carried out

Towards upper bounds for `P n` near `4/3 n`. NO new bound is proved here. The family of plans and the
idea of the proof (Lemma R) are from the project's own written notes (`density/DENSITY.md`).

The letters of a line are numbered by integers. *Cut* `i` lies between the letters `i` and `i + 1`. It
has two *slots*: `(i, false)` on letter `i` (left) and `(i, true)` on letter `i + 1` (right). The line
is divided into intervals by *walls*; a wall is a place that is no cut and where nothing is joined.

A row is written as the list of its cuts in the order of the visits, each with its `out` slot. It
joins the `out` slot of every cut to the `in` slot of the next one. Performing a row removes its cuts
and makes these contacts. Two slots of a row are *linked* if they are the two ends of a piece without
another cut of this row in between. `plan_good`: at any time, the links of the next row allow it to be
carried out, and the row is `GoodRow` in the sense of the copies lemma.
-/

namespace Pancake.Plans
open Pancake.Rows

abbrev S := ℤ × Bool

/-- the other slot of the same cut -/
def flip (s : S) : S := (s.1, !s.2)
/-- the other end of the letter on which `s` lies -/
def opp (s : S) : S := if s.2 then (s.1 + 1, false) else (s.1 - 1, true)

@[simp] theorem flip_flip (s : S) : flip (flip s) = s := by simp [flip]
@[simp] theorem flip_fst (s : S) : (flip s).1 = s.1 := rfl
theorem flip_ne (s : S) : flip s ≠ s := by
  intro h; have := congrArg Prod.snd h; simp [flip] at this
@[simp] theorem opp_opp (s : S) : opp (opp s) = s := by
  obtain ⟨i, b⟩ := s; cases b <;> simp [opp]
theorem opp_ne (s : S) : opp s ≠ s := by
  obtain ⟨i, b⟩ := s; cases b <;> simp [opp]

/-- a row: the cuts in the order of the visits, each given by its `out` slot -/
abbrev PRow := List S

/-- the row joins the slots `s` and `t` -/
def Joins (r : PRow) (s t : S) : Prop :=
  ∃ A u v B, r = A ++ u :: v :: B ∧ ((s = u ∧ t = flip v) ∨ (t = u ∧ s = flip v))

/-- The allowed rows. `ll`: two left slots are joined, the cut further right is visited first.
`lr`: the right slot of `b` is joined to the left slot of a cut `d` further left. `three`: both. -/
inductive Allowed : PRow → Prop
  | one (c : ℤ) (o : Bool) : Allowed [(c, o)]
  | ll (x y : ℤ) (h : y < x) : Allowed [(x, false), (y, true)]
  | lr (b d : ℤ) (h : d < b) : Allowed [(b, true), (d, true)]
  | three (c b d : ℤ) (h : d < b) (g : b < c) : Allowed [(c, false), (b, true), (d, true)]

/-- a plan: the rows and the walls -/
structure Plan where
  rows : Set PRow
  wall : Set ℤ
  allowed : ∀ r ∈ rows, Allowed r
  /-- every cut is in at most one row -/
  apart : ∀ r ∈ rows, ∀ r' ∈ rows, ∀ s ∈ r, ∀ s' ∈ r', s.1 = s'.1 → r = r'
  /-- walls are not cut -/
  noWall : ∀ r ∈ rows, ∀ s ∈ r, s.1 ∉ wall

variable (p : Plan)

/-- `X` is a possible set of performed rows: rows that join a right slot to the left slot of a cut `d`
are performed from left to right as long as `d` stays in one interval. Everything else is free. -/
structure Plan.Stage (X : Set PRow) : Prop where
  sub : X ⊆ p.rows
  order : ∀ r ∈ p.rows, ∀ r' ∈ X, ∀ b d b' d' : ℤ, Joins r (b, true) (d, false) →
    Joins r' (b', true) (d', false) → d < d' → (∀ j, d ≤ j → j ≤ d' → j ∉ p.wall) → r ∈ X

def cutsOf (r : PRow) : Set ℤ := {i | ∃ s ∈ r, s.1 = i}
def Done (X : Set PRow) (i : ℤ) : Prop := ∃ r ∈ X, i ∈ cutsOf r

/-- One step of a walk when the rows `X` are performed and `W` are the cuts of the row considered. From
the slot `s` go to the other end of its letter, then across the place there: straight on if it is
neither cut nor a wall, along the contact if it is cut. -/
def Hop (X : Set PRow) (W : Set ℤ) (s s' : S) : Prop :=
  (opp s).1 ∉ W ∧ s'.1 ∉ W ∧
    ((¬ Done X (opp s).1 ∧ (opp s).1 ∉ p.wall ∧ s' = flip (opp s)) ∨ ∃ r ∈ X, Joins r (opp s) s')

inductive Walk (X : Set PRow) (W : Set ℤ) : ℕ → S → S → Prop
  | nil (s) : Walk X W 0 s s
  | cons {n s u t} (h : Hop p X W s u) (g : Walk X W n u t) : Walk X W (n + 1) s t

/-- `s` and `t` are the two ends of a piece without a cut of `W` in between -/
def Linked (X : Set PRow) (W : Set ℤ) (s t : S) : Prop :=
  t.1 ∈ W ∧ ∃ n x, Walk p X W n s x ∧ opp x = t

variable {p} {X : Set PRow} {W : Set ℤ}

theorem Joins.symm {r : PRow} {s t : S} (h : Joins r s t) : Joins r t s := by
  obtain ⟨A, u, v, B, h1, h2⟩ := h; exact ⟨A, u, v, B, h1, h2.symm⟩
theorem Joins.mem {r : PRow} {s t : S} (h : Joins r s t) : s.1 ∈ cutsOf r := by
  obtain ⟨A, u, v, B, rfl, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := h
  · exact ⟨s, by simp, rfl⟩
  · exact ⟨v, by simp, rfl⟩

theorem joins_nil (s t : S) : ¬ Joins [] s t := by
  rintro ⟨A, u, v, B, h, _⟩; simp at h
theorem joins_one (a s t : S) : ¬ Joins [a] s t := by
  rintro ⟨A, u, v, B, h, _⟩; have := congrArg List.length h; simp at this; omega
theorem joins_cons (a b : S) (r : PRow) (s t : S) : Joins (a :: b :: r) s t ↔
    ((s = a ∧ t = flip b) ∨ (t = a ∧ s = flip b)) ∨ Joins (b :: r) s t := by
  constructor
  · rintro ⟨A, u, v, B, h, g⟩
    cases A with
    | nil => simp at h; obtain ⟨rfl, rfl, _⟩ := h; exact Or.inl g
    | cons z A => simp at h; exact Or.inr ⟨A, u, v, B, h.2, g⟩
  · rintro (g | ⟨A, u, v, B, h, g⟩)
    · exact ⟨[], a, b, r, rfl, g⟩
    · exact ⟨a :: A, u, v, B, by simp [h], g⟩

/-- every slot is joined to at most one other slot, and never to itself -/
theorem Allowed.unique {r : PRow} (h : Allowed r) {s t t' : S} (h1 : Joins r s t)
    (h2 : Joins r s t') : t = t' := by
  obtain ⟨i, b⟩ := s; obtain ⟨j, c⟩ := t; obtain ⟨k, d⟩ := t'
  cases h <;> simp only [joins_cons, joins_one, flip, Prod.mk.injEq, or_false] at h1 h2 <;>
    cases b <;> cases c <;> cases d <;> simp at h1 h2 ⊢ <;> omega
theorem Allowed.ne {r : PRow} (h : Allowed r) {s t : S} (h1 : Joins r s t) : s ≠ t := by
  rintro rfl
  obtain ⟨i, b⟩ := s
  cases h <;> simp only [joins_cons, joins_one, flip, Prod.mk.injEq, or_false] at h1 <;>
    cases b <;> simp at h1 <;> omega
/-- a right slot is only joined to the left slot of a cut further left -/
theorem Allowed.right {r : PRow} (h : Allowed r) {i : ℤ} {t : S} (h1 : Joins r (i, true) t) :
    ∃ d < i, t = (d, false) := by
  obtain ⟨j, c⟩ := t
  cases h <;> simp only [joins_cons, joins_one, flip, Prod.mk.injEq, or_false] at h1 <;>
    cases c <;> simp at h1 ⊢ <;> omega

theorem done_eq (hX : p.Stage X) {r r' : PRow} (h : r ∈ X) (h' : r' ∈ X) {i : ℤ}
    (hi : i ∈ cutsOf r) (hi' : i ∈ cutsOf r') : r = r' := by
  obtain ⟨s, h1, h2⟩ := hi; obtain ⟨s', h1', h2'⟩ := hi'
  exact p.apart r (hX.sub h) r' (hX.sub h') s h1 s' h1' (h2.trans h2'.symm)

/-- the move across the place where the letter ends -/
theorem Hop.det (hX : p.Stage X) {s u u' : S} (h : Hop p X W s u) (h' : Hop p X W s u') : u = u' := by
  obtain ⟨_, _, ⟨h1, _, h2⟩ | ⟨r, h1, h2⟩⟩ := h <;>
    obtain ⟨_, _, ⟨h1', _, h2'⟩ | ⟨r', h1', h2'⟩⟩ := h'
  · rw [h2, h2']
  · exact absurd ⟨r', h1', h2'.mem⟩ h1
  · exact absurd ⟨r, h1, h2.mem⟩ h1'
  · obtain rfl := done_eq hX h1 h1' h2.mem h2'.mem
    exact (p.allowed r (hX.sub h1)).unique h2 h2'
theorem Hop.rev {s u : S} (h : Hop p X W s u) : Hop p X W (opp u) (opp s) := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨by simpa using b, a, ?_⟩
  rw [opp_opp]
  rcases h with ⟨h1, h2, rfl⟩ | ⟨r, h1, h2⟩
  · exact Or.inl ⟨h1, h2, by simp⟩
  · exact Or.inr ⟨r, h1, h2.symm⟩
theorem Hop.ne (hX : p.Stage X) {s u : S} (h : Hop p X W s u) : u ≠ opp s := by
  obtain ⟨_, _, ⟨_, _, rfl⟩ | ⟨r, h1, h2⟩⟩ := h
  · exact flip_ne _
  · exact ((p.allowed r (hX.sub h1)).ne h2).symm

theorem Walk.snoc {n : ℕ} {s t u : S} (h : Walk p X W n s t) (g : Hop p X W t u) :
    Walk p X W (n + 1) s u := by
  induction h with
  | nil s => exact .cons g (.nil _)
  | cons h _ ih => exact .cons h (ih g)
theorem Walk.rev {n : ℕ} {s t : S} (h : Walk p X W n s t) : Walk p X W n (opp t) (opp s) := by
  induction h with
  | nil s => exact .nil _
  | cons h _ ih => exact ih.snoc h.rev
theorem Walk.det (hX : p.Stage X) {n : ℕ} {s t t' : S} (h : Walk p X W n s t)
    (h' : Walk p X W n s t') : t = t' := by
  induction h with
  | nil s => cases h'; rfl
  | cons h _ ih => cases h' with
    | cons g g' => obtain rfl := h.det hX g; exact ih g'
theorem Walk.split {m n : ℕ} {s t : S} (h : Walk p X W (m + n) s t) :
    ∃ x, Walk p X W m s x ∧ Walk p X W n x t := by
  induction m generalizing s with
  | zero => exact ⟨s, .nil _, by simpa using h⟩
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega] at h
    cases h with
    | cons h g => obtain ⟨x, h1, h2⟩ := ih g; exact ⟨x, .cons h h1, h2⟩

theorem Linked.symm {s t : S} (hs : s.1 ∈ W) (h : Linked p X W s t) : Linked p X W t s := by
  obtain ⟨_, n, x, h, rfl⟩ := h
  exact ⟨hs, n, opp s, h.rev, opp_opp s⟩

/-- a piece ends at the first cut of `W`, so the other end is determined -/
theorem Linked.unique (hX : p.Stage X) {s t t' : S} (h : Linked p X W s t)
    (h' : Linked p X W s t') : t = t' := by
  obtain ⟨a, n, x, h, rfl⟩ := h
  obtain ⟨a', n', x', h', rfl⟩ := h'
  induction h generalizing n' with
  | nil s => cases h' with
    | nil => rfl
    | cons g _ => exact absurd a g.1
  | cons g _ ih => cases h' with
    | nil => exact absurd a' g.1
    | cons g' h' => obtain rfl := g.det hX g'; exact ih a _ h'

theorem Linked.ne (hX : p.Stage X) {s t : S} (h : Linked p X W s t) : s ≠ t := by
  rintro rfl
  obtain ⟨_, n, x, h, hx⟩ := h
  obtain rfl : x = opp s := by rw [← hx, opp_opp]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [two_mul] at h
    obtain ⟨y, h1, h2⟩ := h.split
    have h3 := h2.rev; rw [opp_opp] at h3
    exact opp_ne y (h1.det hX h3).symm
  · rw [show 2 * m + 1 = m + (m + 1) by omega] at h
    obtain ⟨y, h1, h2⟩ := h.split
    cases h2 with
    | cons h2 h4 =>
      have h3 := h4.rev; rw [opp_opp] at h3
      obtain rfl := h1.det hX h3
      exact h2.ne hX (opp_opp _).symm

/-- **Walking left.** A walk from a left slot stays on left slots and never goes right, so a left slot is
only linked to a right slot, of a cut further left. -/
theorem linked_left (hX : p.Stage X) {i : ℤ} {t : S} (h : Linked p X W (i, false) t) :
    ∃ e < i, t = (e, true) := by
  obtain ⟨h0, n, x, h, rfl⟩ := h
  suffices H : ∀ s, Walk p X W n s x → s.2 = false → ∃ j ≤ s.1, x = (j, false) by
    obtain ⟨j, h1, rfl⟩ := H _ h rfl
    exact ⟨j - 1, by simp at h1; omega, by simp [opp]⟩
  clear h h0
  intro s h
  induction h with
  | nil s => rintro hs; exact ⟨s.1, le_rfl, by rw [← hs]⟩
  | @cons n s u t h _ ih =>
    intro hs
    obtain ⟨i, b⟩ := s; obtain rfl : b = false := hs
    obtain ⟨_, _, ⟨_, _, rfl⟩ | ⟨r, h1, h2⟩⟩ := h
    · obtain ⟨j, h3, h4⟩ := ih rfl
      exact ⟨j, by simp [opp] at h3 ⊢; omega, h4⟩
    · obtain ⟨d, h5, rfl⟩ := (p.allowed r (hX.sub h1)).right (i := i - 1) h2
      obtain ⟨j, h3, h4⟩ := ih rfl
      exact ⟨j, by simp at h3 ⊢; omega, h4⟩

/-- **The place where the order of the rows is used.** A walk to the left that ends at the right slot of
`d` cannot have started beyond `b`. -/
theorem linked_order (hX : p.Stage X) {r : PRow} (hr : r ∈ p.rows) (hrX : r ∉ X) {b d i : ℤ}
    (hj : Joins r (b, true) (d, false)) (hb : b ∈ W) (hdb : d < b)
    (h : Linked p X W (i, false) (d, true)) : i ≤ b := by
  have hdw : d ∉ p.wall := by
    obtain ⟨s, h1, h2⟩ := hj.symm.mem
    have := p.noWall r hr s h1
    rwa [h2] at this
  obtain ⟨_, n, x, h, hx⟩ := h
  obtain rfl : x = (d + 1, false) := by rw [← opp_opp x, hx]; simp [opp]
  suffices H : ∀ s x, Walk p X W n s x → x = (d + 1, false) → s.2 = false →
      d < s.1 ∧ s.1 ≤ b ∧ ∀ j, d ≤ j → j < s.1 → j ∉ p.wall from (H _ _ h rfl rfl).2.1
  clear h hx
  intro s x h
  induction h with
  | nil s =>
    rintro rfl _
    exact ⟨by simp, by simp; omega, fun j h1 h2 => by
      obtain rfl : j = d := by simp at h2; omega
      exact hdw⟩
  | @cons n s u t h _ ih =>
    intro ht hs
    obtain ⟨i, c⟩ := s; obtain rfl : c = false := hs
    obtain ⟨h0, _, ⟨_, hw, rfl⟩ | ⟨r', h1, h2⟩⟩ := h
    · obtain ⟨g1, g2, g3⟩ := ih ht rfl
      simp only [opp, flip, Bool.false_eq_true, ite_false] at h0 hw g1 g2 g3 ⊢
      have : i - 1 ≠ b := fun e => h0 (e ▸ hb)
      refine ⟨by omega, by omega, fun j k1 k2 => ?_⟩
      rcases eq_or_ne j (i - 1) with rfl | hne
      · exact hw
      · exact g3 j k1 (by omega)
    · obtain ⟨D, _, rfl⟩ := (p.allowed r' (hX.sub h1)).right (i := i - 1) h2
      obtain ⟨g1, g2, g3⟩ := ih ht rfl
      refine absurd (hX.order r hr r' h1 b d (i - 1) D hj h2 g1 fun j k1 k2 => ?_) hrX
      rcases eq_or_ne j D with rfl | hne
      · obtain ⟨s, m1, m2⟩ := h2.symm.mem
        have := p.noWall r' (hX.sub h1) s m1
        rwa [m2] at this
      · exact g3 j k1 (by simp; omega)

/-! ### From links to an arrangement -/

/-- the pairs of slots facing each other inside a piece -/
def adj : List (Cut ℕ) → List (Slot ℕ × Slot ℕ)
  | [] => []
  | [_] => []
  | x :: y :: L => (lower x, upper y) :: adj (y :: L)

theorem facing_iff (s t : Slot ℕ) : ∀ L : List (Cut ℕ),
    Facing L s t ↔ (s, t) ∈ adj L ∨ (t, s) ∈ adj L
  | [] => by simp [Facing, adj]
  | [a] => by
    simp only [adj, List.not_mem_nil, or_self, iff_false]
    rintro ⟨A, x, y, B, h, _⟩; have := congrArg List.length h; simp at this; omega
  | a :: b :: L => by
    have ih := facing_iff s t (b :: L)
    have : Facing (a :: b :: L) s t ↔
        ((lower a = s ∧ upper b = t) ∨ (lower a = t ∧ upper b = s)) ∨ Facing (b :: L) s t := by
      constructor
      · rintro ⟨A, x, y, B, h, g⟩
        cases A with
        | nil => simp at h; obtain ⟨rfl, rfl, _⟩ := h; exact Or.inl g
        | cons z A => simp at h; exact Or.inr ⟨A, x, y, B, h.2, g⟩
      · rintro (g | ⟨A, x, y, B, h, g⟩)
        · exact ⟨[], a, b, L, rfl, g⟩
        · exact ⟨a :: A, x, y, B, by simp [h], g⟩
    rw [this, ih]
    simp only [adj, List.mem_cons, Prod.mk.injEq]
    rw [eq_comm (a := lower a), eq_comm (b := t), eq_comm (a := lower a), eq_comm (b := s)]
    tauto

/-- number of cuts, links, and pieces that realize exactly these links in a workable way -/
def table : List (ℕ × List (Slot ℕ × Slot ℕ) × List (List (Cut ℕ))) := [
  (1, [], [[(0, true)]]),
  (2, [], [[(0, true)], [(1, true)]]),
  (2, [((0, false), (1, true))], [[(0, true), (1, true)]]),
  (2, [((0, true), (1, true))], [[(1, false), (0, true)]]),
  (3, [], [[(0, true)], [(1, true)], [(2, true)]]),
  (3, [((0, false), (1, true))], [[(0, true), (1, true)], [(2, true)]]),
  (3, [((0, false), (2, true))], [[(1, false)], [(0, true), (2, true)]]),
  (3, [((1, true), (2, true))], [[(0, true)], [(2, false), (1, true)]]),
  (3, [((0, true), (1, true))], [[(1, false), (0, true)], [(2, true)]]),
  (3, [((1, false), (2, true))], [[(0, true)], [(1, true), (2, true)]]),
  (3, [((0, false), (1, true)), ((1, false), (2, true))], [[(0, true), (1, true), (2, true)]]),
  (3, [((0, false), (2, true)), ((0, true), (1, true))], [[(1, false), (0, true), (2, true)]]),
  (3, [((0, true), (1, true)), ((1, false), (2, true))], [[(2, false), (1, false), (0, true)]])]

def slots (k : ℕ) : List (Slot ℕ) := (List.range k).flatMap fun i => [(i, false), (i, true)]

/-- the links that can occur, by the numbers of the cuts in the row -/
def may : List (Slot ℕ × Slot ℕ) := [((0, false), (1, true)), ((0, false), (2, true)),
  ((1, true), (2, true)), ((0, true), (1, true)), ((1, false), (2, true))]

theorem table_ok : ∀ e ∈ table, (e.1 ≤ 3 ∧ [] ∉ e.2.2) ∧ e.2.1 ⊆ may ∧
    exec (List.range e.1) e.2.2.flatten = some [] := by decide
theorem table_adj : ∀ e ∈ table, ∀ s ∈ slots e.1, ∀ t ∈ slots e.1,
    ((s, t) ∈ e.2.1 ∨ (t, s) ∈ e.2.1) ↔ (s, t) ∈ e.2.2.flatMap adj ∨ (t, s) ∈ e.2.2.flatMap adj := by
  decide

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem table_has : ∀ k ∈ [1, 2, 3], ∀ v1 v2 v3 v4 v5 : Bool,
    (v1 → 2 ≤ k) → (v2 → 3 ≤ k) → (v3 → 3 ≤ k) → (v4 → 2 ≤ k) → (v5 → 3 ≤ k) →
    !(v1 && v2) → !(v1 && v3) → !(v1 && v4) → !(v2 && v3) → !(v2 && v5) → !(v3 && v4) → !(v3 && v5) →
    ∃ e ∈ table, e.1 = k ∧ (v1 = true ↔ ((0, false), (1, true)) ∈ e.2.1) ∧
      (v2 = true ↔ ((0, false), (2, true)) ∈ e.2.1) ∧ (v3 = true ↔ ((1, true), (2, true)) ∈ e.2.1) ∧
      (v4 = true ↔ ((0, true), (1, true)) ∈ e.2.1) ∧ (v5 = true ↔ ((1, false), (2, true)) ∈ e.2.1) := by
  intro k hk
  fin_cases hk <;> decide

theorem mem_slots {k : ℕ} {s : Slot ℕ} : s ∈ slots k ↔ s.1 < k := by
  obtain ⟨i, b⟩ := s; cases b <;> simp [slots]

theorem exists_entry (k : ℕ) (hk : 1 ≤ k ∧ k ≤ 3) (Q : Slot ℕ → Slot ℕ → Prop)
    (hr : ∀ s t, Q s t → s.1 < k ∧ t.1 < k)
    (hs : ∀ s t, Q s t → Q t s) (hu : ∀ s t t', Q s t → Q s t' → t = t')
    (hm : ∀ s t, Q s t → (s, t) ∈ may ∨ (t, s) ∈ may) :
    ∃ e ∈ table, e.1 = k ∧ ∀ s t, Q s t ↔ ((s, t) ∈ e.2.1 ∨ (t, s) ∈ e.2.1) := by
  classical
  have clash : ∀ s t t', t ≠ t' → !(decide (Q s t) && decide (Q s t')) := by
    intro s t t' h
    by_contra g
    simp at g
    exact h (hu s t t' g.1 g.2)
  have sy : ∀ s t, decide (Q s t) = decide (Q t s) := fun s t => by
    simp only [decide_eq_decide]; exact ⟨hs s t, hs t s⟩
  obtain ⟨e, h1, h2, a1, a2, a3, a4, a5⟩ := table_has k (by simp; omega)
    (decide (Q (0, false) (1, true))) (decide (Q (0, false) (2, true)))
    (decide (Q (1, true) (2, true))) (decide (Q (0, true) (1, true)))
    (decide (Q (1, false) (2, true)))
    (fun h => (hr _ _ (of_decide_eq_true h)).2) (fun h => (hr _ _ (of_decide_eq_true h)).2)
    (fun h => (hr _ _ (of_decide_eq_true h)).2) (fun h => (hr _ _ (of_decide_eq_true h)).2)
    (fun h => (hr _ _ (of_decide_eq_true h)).2)
    (clash _ _ _ (by decide)) (by rw [sy (0, false)]; exact clash _ _ _ (by decide))
    (by rw [sy (0, false), sy (0, true)]; exact clash _ _ _ (by decide))
    (by rw [sy (0, false), sy (1, true)]; exact clash _ _ _ (by decide))
    (by rw [sy (0, false), sy (1, false)]; exact clash _ _ _ (by decide))
    (by rw [sy (0, true)]; exact clash _ _ _ (by decide))
    (by rw [sy (1, true), sy (1, false)]; exact clash _ _ _ (by decide))
  simp only [decide_eq_true_eq] at a1 a2 a3 a4 a5
  have key : ∀ s t, (s, t) ∈ may → (Q s t ↔ (s, t) ∈ e.2.1) := by
    intro s t h
    simp only [may, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  refine ⟨e, h1, h2, fun s t => ⟨fun h => ?_, ?_⟩⟩
  · rcases hm s t h with g | g
    · exact Or.inl ((key s t g).1 h)
    · exact Or.inr ((key t s g).1 (hs s t h))
  · have sub := (table_ok e h1).2.1
    rintro (h | h)
    · exact (key s t (sub h)).2 h
    · exact hs t s ((key t s (sub h)).2 h)

/-- the slot of the line named by a slot of the row -/
def sl (r : PRow) (s : Slot ℕ) : S := if s.2 then r.getD s.1 (0, false) else flip (r.getD s.1 (0, false))

theorem sl_mem {r : PRow} {s : Slot ℕ} (h : s.1 < r.length) : (sl r s).1 ∈ cutsOf r := by
  refine ⟨r.getD s.1 (0, false), ?_, ?_⟩
  · simp [List.getD_eq_getElem?_getD, h]
  · unfold sl; split_ifs <;> rfl

theorem sl_inj {r : PRow} (hr : Allowed r) {s t : Slot ℕ} (hs : s.1 < r.length)
    (ht : t.1 < r.length) (h : sl r s = sl r t) : s = t := by
  obtain ⟨i, b⟩ := s; obtain ⟨j, c⟩ := t
  cases hr <;> simp only [List.length_cons, List.length_nil] at hs ht <;>
    interval_cases i <;> interval_cases j <;> cases b <;> cases c <;>
    simp [sl, flip] at h ⊢ <;> omega

theorem links_may {X : Set PRow} (hX : p.Stage X) {r : PRow} (hr : r ∈ p.rows) (hrX : r ∉ X)
    {s t : Slot ℕ} (hs : s.1 < r.length) (ht : t.1 < r.length)
    (h : Linked p X (cutsOf r) (sl r s) (sl r t)) : (s, t) ∈ may ∨ (t, s) ∈ may := by
  have hne := h.ne hX
  have h' := h.symm (sl_mem hs)
  have L1 : ∀ i, sl r s = (i, false) → ∃ e < i, sl r t = (e, true) := fun i e =>
    linked_left hX (e ▸ h)
  have L2 : ∀ i, sl r t = (i, false) → ∃ e < i, sl r s = (e, true) := fun i e =>
    linked_left hX (e ▸ h')
  have O1 : ∀ b d i, Joins r (b, true) (d, false) → d < b → sl r s = (i, false) →
      sl r t = (d, true) → i ≤ b := fun b d i hj hdb e1 e2 =>
    linked_order hX hr hrX hj hj.mem hdb (e1 ▸ e2 ▸ h)
  have O2 : ∀ b d i, Joins r (b, true) (d, false) → d < b → sl r t = (i, false) →
      sl r s = (d, true) → i ≤ b := fun b d i hj hdb e1 e2 =>
    linked_order hX hr hrX hj hj.mem hdb (e1 ▸ e2 ▸ h')
  clear h h'
  obtain ⟨i, b⟩ := s; obtain ⟨j, c⟩ := t
  have ha := p.allowed r hr
  cases ha with
  | one c' o =>
    simp only [List.length_cons, List.length_nil] at hs ht
    interval_cases i; interval_cases j
    cases b <;> cases c <;> cases o <;> simp [sl, flip] at hne L1 L2
  | ll x y hxy =>
    simp only [List.length_cons, List.length_nil] at hs ht
    interval_cases i <;> interval_cases j <;> cases b <;> cases c <;>
      simp [sl, flip, may] at hne L1 L2 ⊢ <;> omega
  | lr x y hxy =>
    simp only [List.length_cons, List.length_nil] at hs ht
    interval_cases i <;> interval_cases j <;> cases b <;> cases c <;>
      simp [sl, flip, may] at hne L1 L2 ⊢ <;> omega
  | three x y z hzy hyx =>
    have hj : Joins [(x, false), (y, true), (z, true)] (y, true) (z, false) :=
      ⟨[(x, false)], (y, true), (z, true), [], rfl, Or.inl ⟨rfl, rfl⟩⟩
    have O1 := O1 y z x hj hzy
    have O2 := O2 y z x hj hzy
    simp only [List.length_cons, List.length_nil] at hs ht
    interval_cases i <;> interval_cases j <;> cases b <;> cases c <;>
      simp [sl, flip, may] at hne L1 L2 O1 O2 ⊢ <;> omega

theorem Allowed.length {r : PRow} (h : Allowed r) : 1 ≤ r.length ∧ r.length ≤ 3 := by
  cases h <;> simp

/-- **Every next row can be carried out** (Lemma R of the notes). Take any plan with the allowed rows,
and any set `X` of performed rows that respects the order inside the intervals. Then for every
row `r` not yet performed the pieces of its cuts can be arranged so that `r` runs, with one flip per
cut and in the fixed direction. The pieces `Ws` have exactly the links that the stack has at that
time, and `(r.length, Ws)` is a row as in the copies lemma. -/
theorem plan_good (hX : p.Stage X) {r : PRow} (hr : r ∈ p.rows) (hrX : r ∉ X) :
    ∃ Ws : List (List (Cut ℕ)), GoodRow (r.length, Ws) ∧
      ∀ s t : Slot ℕ, s.1 < r.length → t.1 < r.length →
        (Linked p X (cutsOf r) (sl r s) (sl r t) ↔ ∃ q ∈ Ws, Facing q s t) := by
  have ha := p.allowed r hr
  obtain ⟨⟨k, l, Ws⟩, h1, h2, h3⟩ := exists_entry r.length ha.length
    (fun s t => s.1 < r.length ∧ t.1 < r.length ∧ Linked p X (cutsOf r) (sl r s) (sl r t))
    (fun s t h => ⟨h.1, h.2.1⟩) (fun s t h => ⟨h.2.1, h.1, h.2.2.symm (sl_mem h.1)⟩)
    (fun s t t' h h' => sl_inj ha h.2.1 h'.2.1 (h.2.2.unique hX h'.2.2))
    (fun s t h => links_may hX hr hrX h.1 h.2.1 h.2.2)
  simp only at h2 h3
  obtain ⟨⟨g1, g2⟩, _, g3⟩ := table_ok _ h1
  refine ⟨Ws, ⟨ha.length.2, g2, ?_⟩, fun s t hs ht => ?_⟩
  · have := (exec_steps g3).run Run.nil
    simpa [h2] using this
  · have e := (h3 s t)
    have f := table_adj _ h1 s (mem_slots.2 (h2 ▸ hs)) t (mem_slots.2 (h2 ▸ ht))
    simp only at f
    simp only [hs, ht, true_and] at e
    rw [e, f]
    simp only [facing_iff, List.mem_flatMap]
    constructor
    · rintro (⟨q, a, b⟩ | ⟨q, a, b⟩)
      · exact ⟨q, a, Or.inl b⟩
      · exact ⟨q, a, Or.inr b⟩
    · rintro ⟨q, a, b | b⟩
      · exact Or.inl ⟨q, a, b⟩
      · exact Or.inr ⟨q, a, b⟩

/-- none of the contacts that the row is to make is there already -/
theorem plan_contact (hX : p.Stage X) {r : PRow} (hr : r ∈ p.rows) (hrX : r ∉ X) (i : ℕ)
    (hi : i + 1 < r.length) : ¬ Linked p X (cutsOf r) (sl r (i, true)) (sl r (i + 1, false)) := by
  intro h
  have := links_may hX hr hrX (s := (i, true)) (t := (i + 1, false)) (by simp only; omega) hi h
  simp [may] at this
  omega

end Pancake.Plans
