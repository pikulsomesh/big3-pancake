import PancakeBounds.LayoutUnits
import PancakeBounds.Restart

/-!
# At most `4/3` flips for a pancake without a sign and `2` for one with a sign

`mixed_two : Mixed (4/3) 2`. The layout theorem is applied to `(P, Q)` and to `(rv P, Q)`; the second costs one flip more, and it changes
every sign. The two best layouts together keep `4 u / 3 - O(1)` links, where `u` is the number of pancakes without a sign.

This is a statement about words in three letters (no sign, same sign, opposite sign). It is proved by reading the word from its end. A *profile* says
how good the units can be for each of six ways in which the reading may stand; up to a shift only 48 pairs of profiles
occur (`table`). `table_ok` checks each step.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Lay
open Pancake.Rows Pancake.FT.Game
variable {α : Type}

/-! ### The value of a list of units -/

/-- the links that the units keep -/
noncomputable def val (S : Set α) (P : Stack α) (us : List (Unt α)) : ℤ :=
  us.countP (fun u => u.1.isSome) + us.countP (fun u => u.2.isPair) - ubad S P us

variable {S : Set α} {P Q : Stack α}

theorem val_cons (u : Unt α) (us : List (Unt α)) :
    (if u.1.isSome then 1 else 0) + (if u.2.isPair then 1 else 0) + val S P us - 1 ≤ val S P (u :: us) := by
  cases us with
  | nil => simp only [val, ubad, List.countP_cons, List.countP_nil]; split_ifs <;> simp
  | cons v r => simp only [val, ubad, List.countP_cons]; split_ifs <;> push_cast <;> omega

theorem val_cons' {u : Unt α} {us : List (Unt α)} (h : ∀ v r, us = v :: r → ¬ UBad S P u v) :
    (if u.1.isSome then 1 else 0) + (if u.2.isPair then 1 else 0) + val S P us ≤ val S P (u :: us) := by
  cases us with
  | nil => simp only [val, ubad, List.countP_cons, List.countP_nil]; split_ifs <;> simp
  | cons v r =>
    simp only [val, ubad, List.countP_cons, ite_eq_right (h v r rfl)]; split_ifs <;> push_cast <;> omega

/-! ### Reading a word from its end -/

/-- the units, for the pancakes read so far -/
def Units (S : Set α) (P Q : Stack α) (l : List α) (us : List (Unt α)) : Prop :=
  us.flatMap Unt.list = l ∧ ∀ u ∈ us, UOk S P Q u

/-- The six ways to stand after reading `l` (from its end), with value at least `v`:
* `0`, `1`: the first unit has no arrow; an arrow would bring one link, or nothing;
* `2`: any units;
* `3`, `4`, `5`: the first pancake is the second half of a pair; for `3` no arrow follows, for `4` this half has no sign. -/
def Good (S : Set α) (P Q : Stack α) (l : List α) (v : ℤ) : ℕ → Prop
  | 0 => ∃ w r, Units S P Q l ((none, w) :: r) ∧ v ≤ val S P ((none, w) :: r) ∧ ∀ x, v + 1 ≤ val S P ((some x, w) :: r)
  | 1 => ∃ w r, Units S P Q l ((none, w) :: r) ∧ v ≤ val S P ((none, w) :: r) ∧ ∀ x, v ≤ val S P ((some x, w) :: r)
  | 2 => ∃ us, Units S P Q l us ∧ v ≤ val S P us
  | 3 => ∃ b l' us, l = b :: l' ∧ Units S P Q l' us ∧ (b ∈ S → Opp P Q b) ∧ v ≤ val S P us ∧ ∀ u r, us = u :: r → u.1 = none
  | 4 => ∃ b l' us, l = b :: l' ∧ Units S P Q l' us ∧ b ∉ S ∧ v ≤ val S P us
  | 5 => ∃ b l' us, l = b :: l' ∧ Units S P Q l' us ∧ (b ∈ S → Opp P Q b) ∧ v ≤ val S P us
  | _ => False

theorem Good.mono {l : List α} {v w : ℤ} (hw : w ≤ v) : ∀ {s : ℕ}, Good S P Q l v s → Good S P Q l w s
  | 0, ⟨a, r, h1, h2, h3⟩ => ⟨a, r, h1, hw.trans h2, fun x => by linarith [h3 x]⟩
  | 1, ⟨a, r, h1, h2, h3⟩ => ⟨a, r, h1, hw.trans h2, fun x => by linarith [h3 x]⟩
  | 2, ⟨us, h1, h2⟩ => ⟨us, h1, hw.trans h2⟩
  | 3, ⟨b, l', us, h0, h1, h2, h3, h4⟩ => ⟨b, l', us, h0, h1, h2, hw.trans h3, h4⟩
  | 4, ⟨b, l', us, h0, h1, h2, h3⟩ => ⟨b, l', us, h0, h1, h2, hw.trans h3⟩
  | 5, ⟨b, l', us, h0, h1, h2, h3⟩ => ⟨b, l', us, h0, h1, h2, hw.trans h3⟩
  | _ + 6, h => h.elim

/-- the possible steps to `s` with a pancake of kind `x` (`0`: no sign, `1`: same sign, `2`: opposite sign): from where, and the gain -/
def tr (x s : ℕ) : List (ℕ × ℤ) := match s with
  | 0 => [(0, 0), (1, 0), (2, 0)] ++ (if x ≤ 1 then [(3, 1)] else []) ++ (if x = 0 then [(4, 1)] else [])
  | 1 => if x ≤ 1 then [(4, 1), (5, 1)] else []
  | 2 => if x = 0 then [(0, 1), (1, 0)] else []
  | 3 => if x = 1 then [] else [(0, 0), (1, 0)]
  | 4 => if x = 0 then [(2, 0)] else []
  | 5 => if x = 1 then [] else [(2, 0)]
  | _ => []

/-- the kind of a pancake -/
def IsKind (S : Set α) (P Q : Stack α) (a : α) (x : ℕ) : Prop :=
  (x = 0 → a ∉ S) ∧ (x = 1 → Same P Q a) ∧ (x = 2 → Opp P Q a)

theorem Units.cons {l : List α} {us : List (Unt α)} (h : Units S P Q l us) {u : Unt α} (hu : UOk S P Q u) :
    Units S P Q (u.list ++ l) (u :: us) :=
  ⟨by rw [List.flatMap_cons, h.1], fun v hv => (List.mem_cons.1 hv).elim (fun e => e ▸ hu) (h.2 v)⟩

theorem Units.arrow {l : List α} {w : Blk α} {r : List (Unt α)} (h : Units S P Q l ((none, w) :: r)) {a : α} (ha : a ∉ S) :
    Units S P Q (a :: l) ((some a, w) :: r) := by
  refine ⟨by rw [← h.1]; rfl, fun v hv => (List.mem_cons.1 hv).elim (fun e => ?_) fun h' => h.2 v (List.mem_cons_of_mem _ h')⟩
  subst e
  exact ⟨fun x hx => by simp at hx; exact hx ▸ ha, (h.2 _ List.mem_cons_self).2⟩

theorem step_good {l : List α} {v : ℤ} {a : α} {x : ℕ} (hx : x < 3) (ha : IsKind S P Q a x) {s s' : ℕ} {g : ℤ}
    (h : (s, g) ∈ tr x s') (hs : Good S P Q l v s) : Good S P Q (a :: l) (v + g) s' := by
  have idle : ∀ {us}, Units S P Q l us → v ≤ val S P us → Good S P Q (a :: l) (v + 0) 0 := by
    intro us h1 h2
    obtain ⟨w, w1, w2, w3⟩ : ∃ w : Blk α, w.list = [a] ∧ w.isPair = false ∧ UOk S P Q (none, w) := by
      by_cases h : x = 2
      · exact ⟨.om a, rfl, rfl, by simp [UOk, ha.2.2 h]⟩
      · refine ⟨.op a, rfl, rfl, by simp, fun h' => ha.2.1 ?_⟩
        have : x ≠ 0 := fun h => ha.1 h h'
        omega
    have nb : ∀ (y : Option α) u, ¬ UBad S P (y, w) u := by
      rintro y u ⟨x', a', b', y', e, -⟩
      rw [show w = _ from (Prod.ext_iff.1 e).2] at w2; simp [Blk.isPair] at w2
    refine ⟨w, us, by simpa [Unt.list, w1] using h1.cons w3, ?_, fun y => ?_⟩
    · have := val_cons' (S := S) (P := P) (u := (none, w)) (us := us) fun _ _ _ => nb _ _
      simp [w2] at this; omega
    · have := val_cons' (S := S) (P := P) (u := (some y, w)) (us := us) fun _ _ _ => nb _ _
      simp [w2] at this; omega
  have pair : ∀ {us b l'}, l = b :: l' → Units S P Q l' us → v ≤ val S P us → x ≤ 1 → (b ∈ S → Opp P Q b) →
      ((∀ u r, us = u :: r → u.1 = none) ∨ (x = 0 ∧ b ∉ S) → Good S P Q (a :: l) (v + 1) 0) ∧ Good S P Q (a :: l) (v + 1) 1 := by
    rintro us b l' rfl h1 h2 h3 h4
    have ho : UOk S P Q (none, .p a b) := ⟨by simp, fun h => ha.2.1 (by
      have : x ≠ 0 := fun h' => ha.1 h' h
      omega), h4⟩
    have n0 : v + 1 ≤ val S P ((none, .p a b) :: us) := by
      have := val_cons' (S := S) (P := P) (u := (none, .p a b)) (us := us) fun _ _ _ => by
        rintro ⟨x', a', b', y', e, -⟩; simp at e
      simp [Blk.isPair] at this; omega
    refine ⟨fun h5 => ⟨_, us, h1.cons ho, n0, fun y => ?_⟩, ⟨_, us, h1.cons ho, n0, fun y => ?_⟩⟩
    · have := val_cons' (S := S) (P := P) (u := (some y, .p a b)) (us := us) fun u r e => by
        rintro ⟨x', a', b', y', e1, e2, e3, -⟩
        simp only [Prod.mk.injEq, Blk.p.injEq] at e1
        obtain ⟨-, rfl, rfl⟩ := e1
        rcases h5 with h5 | ⟨h5, h6⟩
        · simp [h5 u r e] at e2
        · exact e3.elim (ha.1 h5) h6
      simp [Blk.isPair] at this; omega
    · have := val_cons (S := S) (P := P) (some y, .p a b) us
      simp [Blk.isPair] at this; omega
  have second : x ≠ 1 → a ∈ S → Opp P Q a := fun h1 h2 => ha.2.2 (by
    have : x ≠ 0 := fun h' => ha.1 h' h2
    omega)
  match s' with
  | 0 =>
    simp only [tr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h) | h
    · obtain ⟨w, r, h1, h2, -⟩ := hs; exact idle h1 h2
    · obtain ⟨w, r, h1, h2, -⟩ := hs; exact idle h1 h2
    · obtain ⟨us, h1, h2⟩ := hs; exact idle h1 h2
    · split_ifs at h with h0
      · obtain ⟨rfl, rfl⟩ : s = 3 ∧ g = 1 := by simpa using h
        obtain ⟨b, l', us, e, h1, h2, h3, h4⟩ := hs
        exact (pair e h1 h3 h0 h2).1 (.inl h4)
      · simp at h
    · split_ifs at h with h0
      · obtain ⟨rfl, rfl⟩ : s = 4 ∧ g = 1 := by simpa using h
        obtain ⟨b, l', us, e, h1, h2, h3⟩ := hs
        exact (pair e h1 h3 (by omega) fun h => absurd h h2).1 (.inr ⟨h0, h2⟩)
      · simp at h
  | 1 =>
    simp only [tr] at h
    split_ifs at h with h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨b, l', us, e, h1, h2, h3⟩ := hs
        exact (pair e h1 h3 h0 fun h => absurd h h2).2
      · obtain ⟨b, l', us, e, h1, h2, h3⟩ := hs
        exact (pair e h1 h3 h0 h2).2
    · simp at h
  | 2 =>
    simp only [tr] at h
    split_ifs at h with h0
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨w, r, h1, -, h2⟩ := hs; exact ⟨_, h1.arrow (ha.1 h0), h2 a⟩
      · obtain ⟨w, r, h1, -, h2⟩ := hs; exact ⟨_, h1.arrow (ha.1 h0), by rw [add_zero]; exact h2 a⟩
    · simp at h
  | 3 =>
    simp only [tr] at h
    split_ifs at h with h0
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> obtain ⟨w, r, h1, h2, -⟩ := hs <;>
        exact ⟨a, l, _, rfl, h1, second h0, by omega, fun u r' e => by rw [← (List.cons.inj e).1]⟩
  | 4 =>
    simp only [tr] at h
    split_ifs at h with h0
    · obtain ⟨rfl, rfl⟩ : s = 2 ∧ g = 0 := by simpa using h
      obtain ⟨us, h1, h2⟩ := hs
      exact ⟨a, l, us, rfl, h1, ha.1 h0, by omega⟩
    · simp at h
  | 5 =>
    simp only [tr] at h
    split_ifs at h with h0
    · simp at h
    · obtain ⟨rfl, rfl⟩ : s = 2 ∧ g = 0 := by simpa using h
      obtain ⟨us, h1, h2⟩ := hs
      exact ⟨a, l, us, rfl, h1, second h0, by omega⟩
  | _ + 6 => simp [tr] at h

/-! ### The profiles -/

/-- `-99` stands for impossible -/
def at' (p : List ℤ) (s : ℕ) : ℤ := p.getD s (-99)

/-- all that the profile `p`, shifted by `c`, promises -/
def Holds (S : Set α) (P Q : Stack α) (l : List α) (c : ℤ) (p : List ℤ) : Prop :=
  ∀ s < 6, -50 < at' p s → Good S P Q l (c + at' p s) s

/-- the profile `p'`, shifted by `d`, follows from `p` with a pancake of kind `x` -/
def follows (x : ℕ) (p p' : List ℤ) (d : ℤ) : Bool :=
  (List.range 6).all fun s' => decide (at' p' s' ≤ -50) ||
    (tr x s').any fun t => decide (-50 < at' p t.1) && decide (at' p' s' + d ≤ at' p t.1 + t.2) && decide (t.1 < 6)

theorem Holds.step {l : List α} {c d : ℤ} {p p' : List ℤ} {a : α} {x : ℕ} (hx : x < 3) (ha : IsKind S P Q a x)
    (h : Holds S P Q l c p) (hf : follows x p p' d = true) : Holds S P Q (a :: l) (c + d) p' := by
  intro s' hs' h'
  have h1 := List.all_eq_true.1 hf s' (List.mem_range.2 hs')
  rw [Bool.or_eq_true, decide_eq_true_eq] at h1
  rcases h1 with h1 | h1
  · omega
  obtain ⟨⟨s, g⟩, h2, h3⟩ := List.any_eq_true.1 h1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact (step_good hx ha h2 (h s h3.2 h3.1.1)).mono (by omega)

/-- two profiles, one for each view, what is saved up (times 3), and for each of the three kinds the next row with the two shifts -/
structure Entry where
  p : List ℤ
  q : List ℤ
  f : ℤ
  next : List (ℕ × ℤ × ℤ)

def table : List Entry := [
  ⟨[-99, -99, 0, -99, -99, -99], [-99, -99, 0, -99, -99, -99], 0, [(17, 0, 0), (12, 0, 0), (16, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -99, -99], [-1, 0, 0, -1, -99, -99], -2, [(37, 0, 0), (15, 0, 0), (19, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -99, -99], [0, -99, 0, -1, -99, -99], 0, [(34, 0, 1), (15, 0, 0), (19, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -99, -99], [0, 0, 0, -1, -99, -99], 0, [(34, 0, 1), (15, 0, 0), (19, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -1, -99], [-1, -99, 0, -1, -1, -99], 0, [(36, 0, 0), (43, 0, 0), (20, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -1, -99], [0, -99, 0, -1, -1, -99], 0, [(34, 0, 1), (45, 0, 0), (20, 0, 0)]⟩,
  ⟨[-1, -99, 0, -1, -1, -99], [0, -99, 0, -1, 0, -99], 1, [(35, 0, 1), (45, 0, 0), (18, 0, 1)]⟩,
  ⟨[-1, 0, -99, -99, -99, -99], [0, -99, -99, -1, -99, 0], -2, [(38, 0, 1), (14, 0, 0), (21, 0, 1)]⟩,
  ⟨[-1, 0, -99, -99, -99, -99], [0, -99, -99, 0, -99, -99], 1, [(39, 0, 1), (14, 0, 0), (22, 0, 1)]⟩,
  ⟨[-1, 0, -99, -99, -99, -99], [0, -99, -99, 0, -99, 0], 1, [(40, 0, 1), (14, 0, 0), (23, 0, 1)]⟩,
  ⟨[-1, 0, 0, -1, -99, -99], [-1, -99, 0, -1, -99, -99], -2, [(42, 0, 0), (13, 0, 0), (25, 0, 0)]⟩,
  ⟨[-1, 0, 0, -1, -99, -99], [0, -99, 0, 0, -99, -99], -1, [(41, 0, 1), (15, 0, 0), (25, 0, 1)]⟩,
  ⟨[0, -99, -99, -99, -99, -99], [0, -99, -99, -99, -99, 0], 0, [(1, 1, 1), (14, 0, 0), (21, 0, 1)]⟩,
  ⟨[0, -99, -99, -99, -99, -99], [0, -99, -99, -1, -99, 0], 0, [(1, 1, 1), (14, 0, 0), (21, 0, 1)]⟩,
  ⟨[0, -99, -99, -99, -99, -99], [0, -99, -99, 0, -99, -99], 2, [(2, 1, 1), (14, 0, 0), (22, 0, 1)]⟩,
  ⟨[0, -99, -99, -99, -99, -99], [0, -99, -99, 0, -99, 0], 2, [(3, 1, 1), (14, 0, 0), (23, 0, 1)]⟩,
  ⟨[0, -99, -99, -99, -99, 0], [0, -99, -99, -99, -99, -99], 0, [(10, 1, 1), (8, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, -99, 0, -99], [0, -99, -99, -99, 0, -99], 4, [(28, 1, 1), (8, 1, 0), (21, 0, 1)]⟩,
  ⟨[0, -99, -99, -1, -99, 0], [-1, 0, -99, -99, -99, -99], -2, [(11, 1, 0), (8, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, -1, -99, 0], [0, -99, -99, -99, -99, -99], 0, [(10, 1, 1), (8, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, -1, -99, 0], [0, 0, -99, -99, -99, -99], 0, [(10, 1, 1), (8, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, -99], [-1, 0, -99, -99, -99, -99], 1, [(29, 1, 0), (14, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, -99], [0, -99, -99, -99, -99, -99], 2, [(27, 1, 1), (14, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, -99], [0, 0, -99, -99, -99, -99], -1, [(27, 1, 1), (14, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, 0], [-1, 0, -99, -99, -99, -99], 1, [(47, 1, 0), (44, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, 0], [0, -99, -99, -99, -99, -99], 2, [(46, 1, 1), (44, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, -99, 0, -99, 0], [0, 0, -99, -99, -99, -99], 2, [(46, 1, 1), (44, 1, 0), (22, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, -99, -99], [-1, -99, 0, -1, -99, -99], 0, [(6, 1, 0), (13, 0, 0), (25, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, -99, -99], [0, -99, 0, -1, -99, -99], 2, [(4, 1, 1), (15, 0, 0), (25, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, -99, -99], [0, -99, 0, 0, -99, -99], 2, [(5, 1, 1), (15, 0, 0), (25, 0, 1)]⟩,
  ⟨[0, -99, 0, -1, -1, -99], [-1, -99, 0, -1, -1, -99], 0, [(6, 1, 0), (43, 0, 0), (26, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, -1, -99], [0, -99, 0, -1, -1, -99], 2, [(4, 1, 1), (45, 0, 0), (26, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, -1, -99], [0, -99, 0, -1, 0, -99], 2, [(5, 1, 1), (45, 0, 0), (24, 0, 1)]⟩,
  ⟨[0, -99, 0, -1, -1, -99], [0, -99, 0, 0, 0, -99], 0, [(5, 1, 1), (45, 0, 0), (26, 0, 1)]⟩,
  ⟨[0, -99, 0, -1, 0, -99], [-1, -99, 0, -1, -1, -99], 1, [(32, 1, 0), (7, 1, 0), (26, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, 0, -99], [0, -99, 0, -1, -1, -99], 2, [(30, 1, 1), (9, 1, 0), (26, 0, 0)]⟩,
  ⟨[0, -99, 0, -1, 0, -99], [0, -99, 0, -1, 0, -99], 4, [(31, 1, 1), (9, 1, 0), (24, 0, 1)]⟩,
  ⟨[0, -99, 0, -1, 0, -99], [0, -99, 0, 0, 0, -99], 2, [(31, 1, 1), (9, 1, 0), (26, 0, 1)]⟩,
  ⟨[0, -99, 0, 0, -99, -99], [-1, 0, 0, -1, -99, -99], -1, [(33, 1, 0), (15, 1, 0), (25, 0, 0)]⟩,
  ⟨[0, -99, 0, 0, -99, -99], [0, -99, 0, -1, -99, -99], 2, [(30, 1, 1), (15, 1, 0), (25, 0, 0)]⟩,
  ⟨[0, -99, 0, 0, -99, -99], [0, 0, 0, -1, -99, -99], 2, [(30, 1, 1), (15, 1, 0), (25, 0, 0)]⟩,
  ⟨[0, -99, 0, 0, 0, -99], [0, -99, 0, -1, -1, -99], 0, [(30, 1, 1), (45, 1, 0), (26, 0, 0)]⟩,
  ⟨[0, -99, 0, 0, 0, -99], [0, -99, 0, -1, 0, -99], 2, [(31, 1, 1), (45, 1, 0), (24, 0, 1)]⟩,
  ⟨[0, 0, -99, -99, -99, -99], [0, -99, -99, -1, -99, 0], 0, [(1, 1, 1), (14, 0, 0), (21, 0, 1)]⟩,
  ⟨[0, 0, -99, -99, -99, -99], [0, -99, -99, 0, -99, -99], -1, [(2, 1, 1), (14, 0, 0), (22, 0, 1)]⟩,
  ⟨[0, 0, -99, -99, -99, -99], [0, -99, -99, 0, -99, 0], 2, [(3, 1, 1), (14, 0, 0), (23, 0, 1)]⟩,
  ⟨[0, 0, 0, -1, -99, -99], [-1, -99, 0, -1, -99, -99], 0, [(6, 1, 0), (13, 0, 0), (25, 0, 0)]⟩,
  ⟨[0, 0, 0, -1, -99, -99], [0, -99, 0, 0, -99, -99], 2, [(5, 1, 1), (15, 0, 0), (25, 0, 1)]⟩]

def dflt : Entry := ⟨[], [], 0, []⟩
/-- the kind in the other view -/
def swp : ℕ → ℕ
  | 1 => 2
  | 2 => 1
  | x => x

def entryOk (e : Entry) : Bool :=
  decide (e.f ≤ 4) && (decide (-1 ≤ at' e.p 0) || decide (-1 ≤ at' e.p 2)) && (decide (-1 ≤ at' e.q 0) || decide (-1 ≤ at' e.q 2)) &&
  (List.range 3).all fun x =>
    let n := e.next.getD x (0, 0, 0)
    let e' := table.getD n.1 dflt
    decide (n.1 < 48) && follows x e.p e'.p n.2.1 && follows (swp x) e.q e'.q n.2.2 &&
      decide (e.f + (if x = 0 then 4 else 0) ≤ 3 * (n.2.1 + n.2.2) + e'.f)

theorem table_ok : ∀ i < 48, entryOk (table.getD i dflt) = true := by decide +kernel

/-- **The two views together.** -/
theorem two_views {P' : Stack α} (k : α → ℕ) (h1 : ∀ a, IsKind S P Q a (k a)) (h2 : ∀ a, IsKind S P' Q a (swp (k a)))
    (h3 : ∀ a, k a < 3) (l : List α) :
    ∃ us us', Units S P Q l us ∧ Units S P' Q l us' ∧ 4 * (l.countP fun a => k a == 0 : ℤ) - 10 ≤ 3 * (val S P us + val S P' us') := by
  have key : ∃ i < 48, ∃ c c' : ℤ, Holds S P Q l c (table.getD i dflt).p ∧ Holds S P' Q l c' (table.getD i dflt).q ∧
      4 * (l.countP fun a => k a == 0 : ℤ) ≤ 3 * (c + c') + (table.getD i dflt).f := by
    induction l with
    | nil =>
      have start : ∀ P : Stack α, Holds S P Q [] 0 [-99, -99, 0, -99, -99, -99] := by
        intro P s hs h
        interval_cases s <;> simp [at'] at h
        exact ⟨[], ⟨rfl, by simp⟩, by simp [val, ubad, at']⟩
      exact ⟨0, by omega, 0, 0, start P, start P', by simp [table]⟩
    | cons a l ih =>
      obtain ⟨i, hi, c, c', g1, g2, g3⟩ := ih
      have h := table_ok i hi
      simp only [entryOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h.2 (k a) (List.mem_range.2 (h3 a))
      refine ⟨_, e1, _, _, g1.step (h3 a) (h1 a) e2, g2.step (by have := h3 a; unfold swp; split <;> omega) (h2 a) e3, ?_⟩
      rw [List.countP_cons]
      by_cases h0 : k a = 0
      · simp only [h0, ite_true, beq_self_eq_true] at e4 ⊢; push_cast; linarith
      · simp only [h0, ite_false, beq_iff_eq] at e4 ⊢; push_cast; linarith
  obtain ⟨i, hi, c, c', g1, g2, g3⟩ := key
  have h := table_ok i hi
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  have get : ∀ {P : Stack α} {c p}, Holds S P Q l c p → (-1 ≤ at' p 0 ∨ -1 ≤ at' p 2) → ∃ us, Units S P Q l us ∧ c - 1 ≤ val S P us := by
    rintro P c p h (h' | h')
    · obtain ⟨w, r, e1, e2, -⟩ := h 0 (by omega) (by omega); exact ⟨_, e1, by omega⟩
    · obtain ⟨us, e1, e2⟩ := h 2 (by omega) (by omega); exact ⟨_, e1, by omega⟩
  obtain ⟨us, u1, u2⟩ := get g1 h.1.1.2
  obtain ⟨us', u3, u4⟩ := get g2 h.1.2
  exact ⟨us, us', u1, u3, by omega⟩

theorem mem_rv' {T : Stack α} {a : α} {s : Bool} (h : (a, s) ∈ T) : (a, !s) ∈ rv T := by
  simp only [rv, List.mem_reverse, List.mem_map]; exact ⟨_, h, rfl⟩

/-- **At most `4/3` flips for an unsigned pancake and `2` for a signed one**, up to `ε n + C`. -/
theorem mixed_two : Restart.Mixed (4 / 3) 2 := by
  classical
  intro ε hε
  obtain ⟨C, hC, h⟩ := units_bound ε hε
  refine ⟨C + 3, fun α _ _ S P Q hP hQ => ?_⟩
  have hP' : Full (rv P) := by
    have e : (rv P).map Prod.fst = (P.map Prod.fst).reverse := by simp [rv, List.map_reverse, Function.comp_def]
    exact ⟨by rw [e]; exact List.nodup_reverse.2 hP.1, fun a => by rw [e]; exact List.mem_reverse.2 (hP.2 a)⟩
  let k : α → ℕ := fun a => if a ∉ S then 0 else if Same P Q a then 1 else 2
  have opp : ∀ a, ¬ Same P Q a → Opp P Q a := by
    intro a h
    obtain ⟨⟨a, s⟩, h1, rfl⟩ := exists_entry hP a
    obtain ⟨⟨b, s'⟩, h2, h3⟩ := exists_entry hQ a
    obtain rfl : b = a := h3
    refine ⟨s, h1, ?_⟩
    have : s' ≠ s := fun e => h ⟨s, h1, e ▸ h2⟩
    rwa [show (!s) = s' by cases s <;> cases s' <;> simp_all]
  have k1 : ∀ a, IsKind S P Q a (k a) := by
    intro a
    simp only [k]
    split_ifs with h1 h2
    · exact ⟨fun h => by omega, fun _ => h2, fun h => by omega⟩
    · exact ⟨fun h => by omega, fun h => by omega, fun _ => opp a h2⟩
    · exact ⟨fun _ => h1, fun h => by omega, fun h => by omega⟩
  have k2 : ∀ a, IsKind S (rv P) Q a (swp (k a)) := by
    intro a
    simp only [k]
    split_ifs with h1 h2
    · obtain ⟨s, h3, h4⟩ := h2
      exact ⟨fun h => by simp [swp] at h, fun h => by simp [swp] at h, fun _ => ⟨!s, mem_rv' h3, by simpa using h4⟩⟩
    · obtain ⟨s, h3, h4⟩ := opp a h2
      exact ⟨fun h => by simp [swp] at h, fun _ => ⟨!s, mem_rv' h3, h4⟩, fun h => by simp [swp] at h⟩
    · exact ⟨fun _ => h1, fun h => by simp [swp] at h, fun h => by simp [swp] at h⟩
  have k3 : ∀ a, k a < 3 := fun a => by simp only [k]; split_ifs <;> omega
  obtain ⟨us, us', ⟨u1, u2⟩, ⟨u3, u4⟩, u5⟩ := two_views k k1 k2 k3 (Q.map Prod.fst)
  obtain ⟨m, R, r1, r2, r3⟩ := h α S P Q hP hQ us u1 u2
  obtain ⟨m', R', r4, r5, r6⟩ := h α S (rv P) Q hP' hQ us' u3 u4
  have c1 : (Sᶜ).ncard = (Q.map Prod.fst).countP fun a => k a == 0 := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hQ.1.filter _), ← Set.ncard_coe_finset]
    congr 1; ext a
    have := hQ.2 a
    simp only [List.coe_toFinset, List.mem_filter, Set.mem_ofPred_eq, this, true_and, beq_iff_eq, Set.mem_compl_iff, k]
    split_ifs with h1 h2 <;> simp [h1]
  have c2 : (Fintype.card α : ℚ) = S.ncard + (Sᶜ).ncard := by
    rw [← Nat.card_eq_fintype_card]; exact_mod_cast (Set.ncard_add_ncard_compl S).symm
  rw [← c1] at u5
  have u5 := (Int.cast_le (R := ℚ)).2 u5
  simp only [val] at u5
  push_cast at u5
  rw [c2] at r3 r6
  rcases le_total (m : ℚ) m' with hm | hm
  · exact ⟨m, R, r1, r2, by linarith⟩
  · refine ⟨1 + m', R', r4, SReach.trans (by simpa using SReach.one P []) r5, by push_cast; linarith⟩

end Pancake.FT.Lay
