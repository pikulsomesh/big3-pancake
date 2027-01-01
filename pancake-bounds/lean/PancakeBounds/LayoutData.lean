import PancakeBounds.LayoutInput
import PancakeBounds.PlanMain

/-!
# From a layout to the data of the two plans

This is `PlanData` for layouts. The target is again a line of triples `x_i y_i z_i`, but some pancakes are *dummies*, and
every dummy is glued to a neighbour in both stacks all the time:

* `dum`: `x_i` is a dummy, glued to the outer end of the block behind it;
* `idP`: `z_i` is a dummy behind the idle pancake `y_i`, which lies in the target as in the input;
* `idM`: `y_i` is a dummy before the idle pancake `z_i`, which lies in the target the other way round;
* `rig`: the block `i` must not be turned over, since one of its pancakes has a sign.
-/

namespace Pancake.FT
open Pancake.Rows

/-- which pancakes of the triples are dummies, and where they lie in the input -/
structure Kind {t : ℕ} (pos : Pos t) where
  dum : Set (Fin t)
  idP : Set (Fin t)
  idM : Set (Fin t)
  rig : Set (Fin t)
  apart : ∀ i ∈ idP, i ∉ idM
  posP : ∀ i ∈ idP, (pos (i, 2) : ℕ) = pos (i, 1) + 1
  posM : ∀ i ∈ idM, (pos (i, 1) : ℕ) = pos (i, 2) + 1
  posD : ∀ i ∈ dum, i ∉ idM → (pos (i, 1) : ℕ) = pos (i, 0) + 1
  posDM : ∀ i ∈ dum, i ∈ idM → (pos (i, 0) : ℕ) = pos (i, 1) + 1

namespace Kind
open Pos (Wall exists_next)
variable {t : ℕ} (K : ℕ) {pos : Pos t} (κ : Kind pos)

theorem pos_inj' {pos : Pos t} {a b : Lt t} (h : (pos a : ℕ) = pos b) : a = b := pos.injective (Fin.ext h)

/-- the arrow of `x_i` would go to `τ` -/
def Q (i : Fin t) (τ : Tg t) : Prop :=
  i ∉ κ.dum ∧ (i : ℕ) % K ≠ 0 ∧ ¬ Wall K pos (i, 0) ∧ (τ.owner : ℕ) % K ≠ 0 ∧ (pos τ.pk : ℕ) = pos (i, 0) + 1

/-- the input contains `x_i z_i` and `x_{i+1} y_i` -/
def Self (i : Fin t) : Prop :=
  ∃ j : Fin t, (j : ℕ) = i + 1 ∧ Q K κ i (.w (j, false)) ∧ Q K κ j (.w (i, true))

def Broken (i : Fin t) : Prop := Wall K pos (i, 1) ∨ Wall K pos (i, 2) ∨ (i ∈ κ.dum ∧ Wall K pos (i, 0))

/-- the pancake `x_i` is glued to its block -/
def Gl (i : Fin t) : Prop := i ∈ κ.dum ∧ (i : ℕ) % K ≠ 0 ∧ ¬ Broken K κ i

/-- `i` is the left member of an exchanged pair -/
def L (i : Fin t) : Prop := Self K κ i ∧ ¬ Broken K κ i ∧ i ∉ κ.rig
/-- `j` is the right member of an exchanged pair -/
def R (j : Fin t) : Prop := ∃ i : Fin t, (j : ℕ) = i + 1 ∧ L K κ i

open Classical in
/-- the arrows, before the graph is chopped -/
noncomputable def ar (i : Fin t) : Option (Tg t) :=
  if h : (∃ τ, Q K κ i τ) ∧ ¬ Self K κ i ∧ ¬ R K κ i then some h.1.choose else none

def Fc (i j : Fin t) : Prop :=
  i < j ∧ (i : ℕ) / K = j / K ∧ ar K κ i = some (.w (j, false)) ∧ ar K κ j = some (.w (i, true))

open Classical in
/-- the arrows that remain when the triples in `X` are deleted -/
noncomputable def tg (X : Finset (Fin t)) (i : Fin t) : Option (Tg t) :=
  if i ∈ X ∨ ∃ j ∈ X, Fc K κ i j then none else ar K κ i

variable {K κ}

theorem Q.unique {i : Fin t} {τ τ' : Tg t} (h : Q K κ i τ) (h' : Q K κ i τ') : τ = τ' :=
  Tg.pk_inj h.2.2.2.1 h'.2.2.2.1 (pos.injective (Fin.ext (h.2.2.2.2.trans h'.2.2.2.2.symm)))

theorem Q.inj {i i' : Fin t} {τ : Tg t} (h : Q K κ i τ) (h' : Q K κ i' τ) : i = i' := by
  have h1 := h.2.2.2.2; have h2 := h'.2.2.2.2
  exact congrArg Prod.fst (pos.injective (Fin.ext (by omega : (pos (i, 0) : ℕ) = pos (i', 0))))

theorem ar_iff {i : Fin t} {τ : Tg t} :
    ar K κ i = some τ ↔ Q K κ i τ ∧ ¬ Self K κ i ∧ ¬ R K κ i := by
  unfold ar
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => ⟨e ▸ h.1.choose_spec, h.2⟩, fun g => h.1.choose_spec.unique g.1⟩
  · simp only [false_iff]
    exact fun g => h ⟨⟨τ, g.1⟩, g.2⟩

theorem tg_iff {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} :
    tg K κ X i = some τ ↔ ar K κ i = some τ ∧ i ∉ X ∧ ∀ j ∈ X, ¬ Fc K κ i j := by
  unfold tg
  split_ifs with h
  · simp only [false_iff]
    rintro ⟨_, h1, h2⟩
    rcases h with h | ⟨j, h, h'⟩
    · exact h1 h
    · exact h2 j h h'
  · push Not at h
    exact ⟨fun g => ⟨g, h⟩, fun g => g.1⟩

theorem tg_Q {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} (h : tg K κ X i = some τ) : Q K κ i τ :=
  (ar_iff.1 (tg_iff.1 h).1).1

theorem self_z {i j : Fin t} (hj : (j : ℕ) = i + 1) (h : Q K κ i (.w (j, false))) :
    (pos (i, 2) : ℕ) = pos (i, 0) + 1 := by
  have h1 := h.2.2.2.2
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simpa [Tg.pk, sw, this] using h1

theorem self_y {i j : Fin t} (h : Q K κ j (.w (i, true))) : (pos (i, 1) : ℕ) = pos (j, 0) + 1 := h.2.2.2.2

/-- nothing is on both sides of exchanged pairs -/
theorem L.not_R {i : Fin t} (h : L K κ i) : ¬ R K κ i := by
  rintro ⟨k, hk, ⟨j', hj', _, h2⟩, _⟩
  obtain ⟨⟨j, hj, h1, _⟩, _⟩ := h
  obtain rfl : j' = i := Fin.ext (by omega)
  have a := self_z hj h1
  have b := self_y h2
  have := pos.injective (Fin.ext (by omega : (pos (j', 2) : ℕ) = pos (k, 1)))
  simp at this

theorem L.mod {i : Fin t} (h : L K κ i) : (i : ℕ) % K ≠ 0 := by
  obtain ⟨⟨j, _, h1, _⟩, _⟩ := h; exact h1.2.1
theorem R.mod {i : Fin t} (h : R K κ i) : (i : ℕ) % K ≠ 0 := by
  obtain ⟨k, hk, ⟨j, hj, _, h2⟩, _⟩ := h
  obtain rfl : j = i := Fin.ext (by omega)
  exact h2.2.1
theorem L.real {i : Fin t} (h : L K κ i) : i ∉ κ.dum := by
  obtain ⟨⟨j, _, h1, _⟩, _⟩ := h; exact h1.1
theorem R.real {i : Fin t} (h : R K κ i) : i ∉ κ.dum := by
  obtain ⟨k, hk, ⟨j, hj, _, h2⟩, _⟩ := h
  obtain rfl : j = i := Fin.ext (by omega)
  exact h2.1

/-- a block with a dummy is no obstacle -/
theorem Self.pure {i : Fin t} (h : Self K κ i) : i ∉ κ.idP ∧ i ∉ κ.idM := by
  obtain ⟨j, hj, h1, h2⟩ := h
  have a := self_z hj h1
  have b := self_y h2
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := κ.posP i h
    have := pos_inj' (pos := pos) (a := (i, 1)) (b := (i, 0)) (by omega)
    simp at this
  · have := κ.posM i h
    have := pos_inj' (pos := pos) (a := (i, 2)) (b := (j, 0)) (by omega)
    simp at this

/-- no arrow arrives where a dummy is glued -/
theorem Q.ne_y {i j : Fin t} (h : Q K κ i (.w (j, true))) : j ∉ κ.dum ∧ j ∉ κ.idM := by
  have h0 := self_y h
  have hM : j ∉ κ.idM := fun h1 => by
    have := κ.posM j h1
    have := pos_inj' (pos := pos) (a := (j, 2)) (b := (i, 0)) (by omega)
    simp at this
  refine ⟨fun h1 => ?_, hM⟩
  have := κ.posD j h1 hM
  have : j = i := congrArg Prod.fst (pos_inj' (pos := pos) (a := (j, 0)) (b := (i, 0)) (by omega))
  exact h.1 (this ▸ h1)

theorem Q.ne_z {i j k : Fin t} (hk : (k : ℕ) = j + 1) (h : Q K κ i (.w (k, false))) : j ∉ κ.idP := by
  have h0 : (pos (j, 2) : ℕ) = pos (i, 0) + 1 := by
    have h1 := h.2.2.2.2
    have : (⟨(k : ℕ) - 1, by omega⟩ : Fin t) = j := Fin.ext (by simp; omega)
    simpa [Tg.pk, sw, this] using h1
  intro h1
  have := κ.posP j h1
  have := pos_inj' (pos := pos) (a := (j, 1)) (b := (i, 0)) (by omega)
  simp at this

theorem Q.ne_x {i j : Fin t} (h : Q K κ i (.x j)) (hj : j ∈ κ.dum) : j ∉ κ.idM := by
  intro h1
  have h0 : (pos (j, 0) : ℕ) = pos (i, 0) + 1 := h.2.2.2.2
  have := κ.posDM j hj h1
  have := pos_inj' (pos := pos) (a := (j, 1)) (b := (i, 0)) (by omega)
  simp at this

variable (K κ)

/-- the cuts at which the target keeps the link -/
def glue : Set (Ct t) := {c | (c.2 = true ∧ (L K κ c.1 ∨ Gl K κ c.1)) ∨ (c.2 = false ∧ R K κ c.1)}

variable {K κ}
/-- an arrow never goes to a kept link -/
theorem not_glue {i : Fin t} {c : Ct t} (h : Q K κ i (.w c)) (hR : ¬ R K κ i) (hS : ¬ Self K κ i) :
    c ∉ glue K κ := by
  rintro (⟨h1, h2 | h2⟩ | ⟨h1, k, hk, h2⟩)
  · obtain ⟨c, b⟩ := c
    obtain rfl : b = true := h1
    obtain ⟨⟨j, hj, h5, h3⟩, h4⟩ := h2
    obtain rfl := h.inj h3
    exact hR ⟨c, hj, ⟨i, hj, h5, h⟩, h4⟩
  · obtain ⟨c, b⟩ := c
    obtain rfl : b = true := h1
    exact h.ne_y.1 h2.1
  · obtain ⟨c, b⟩ := c
    obtain rfl : b = false := h1
    obtain ⟨⟨j, hj, h3, h5⟩, h4⟩ := h2
    obtain rfl : j = c := Fin.ext (by simp at hk; omega)
    obtain rfl := h.inj h3
    exact hS ⟨j, hj, h3, h5⟩

theorem some_cut {i : Fin t} (hi : (i : ℕ) % K ≠ 0) :
    ∃ b, (i, b) ∈ {c : Ct t | (c.1 : ℕ) % K ≠ 0 ∧ c ∉ glue K κ} := by
  by_cases h : L K κ i ∨ Gl K κ i
  · refine ⟨false, hi, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · simp at h1
    · exact h.elim (fun h => h.not_R h2) fun h => h2.real h.1
  · exact ⟨true, hi, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [h h2, by simp at h1]⟩

variable (K κ)
open Classical in
/-- the data for the target plan -/
noncomputable abbrev target (X : Finset (Fin t)) : TargetData t K where
  cutsIn := {c | (c.1 : ℕ) % K ≠ 0 ∧ c ∉ glue K κ}
  glue := glue K κ
  block := {i | ¬ Broken K κ i}
  tg := tg K κ X
  ch₀ i := decide (L K κ i ∨ (i ∈ κ.dum ∧ i ∉ κ.idM))
  apart := fun c h => h.2
  inside := by
    rintro c (h | ⟨_, h | h⟩ | ⟨_, h⟩)
    · exact h.1
    · exact h.mod
    · exact h.2.1
    · exact h.mod
  both := fun i hi b => by
    obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 hi
    have h1 := ar_iff.1 (tg_iff.1 h).1
    refine ⟨h1.1.2.1, ?_⟩
    rintro (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact h2.elim (fun h2 => h1.2.1 h2.1) fun h2 => h1.1.1 h2.1
    · exact h1.2.2 h2
  tg_w := fun i c h => by
    have h1 := ar_iff.1 (tg_iff.1 h).1
    exact ⟨h1.1.2.2.2.1, not_glue h1.1 h1.2.2 h1.2.1⟩
  tg_x := fun i j h _ => by
    refine ⟨(tg_Q h).2.2.2.1, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_and, not_not] at h1
      rcases h2 with h2 | h2
      · exact h1.1 h2
      · exact (tg_Q h).ne_x h2.1 (h1.2 h2.1)
    · simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
      exact h1.elim (fun h1 => h1.not_R h2) fun h1 => h2.real h1.1
  tg_x' := fun i j h => by
    exact some_cut (tg_Q h).2.2.2.1
  inj := fun i i' τ h h' => (tg_Q h).inj (tg_Q h')
  rank := fun i => pos (i, 0)
  rank_lt := fun i j h => by have := (tg_Q h).2.2.2.2; simp only [Tg.pk] at this; omega
  mid := nextT
  mid_spec := fun i j hij hK h h' => by
    obtain ⟨h1, h2, h3, h4⟩ := nextT_between hij hK
      fun e => (ar_iff.1 (tg_iff.1 h).1).2.1 ⟨j, e, tg_Q h, tg_Q h'⟩
    exact ⟨h1, h2, some_cut h3, fun u hu hu' => absurd hu' (h4 u hu)⟩

/-- the exchanged pairs -/
abbrev Ex (i j : Fin t) : Prop := (j : ℕ) = i + 1 ∧ L K κ i

/-- the pancakes whose link to the next one is used -/
def Kept (X : Finset (Fin t)) (a : Lt t) : Prop :=
  if a.2 = 0 then (tg K κ X a.1 ≠ none ∨ L K κ a.1 ∨ R K κ a.1) ∨ Gl K κ a.1 ∨
    (Self K κ a.1 ∧ ¬ Broken K κ a.1 ∧ a.1 ∈ κ.rig) else ¬ Broken K κ a.1

variable {K κ}

theorem kept_zero {X : Finset (Fin t)} {i : Fin t} :
    Kept K κ X (i, 0) ↔ (tg K κ X i ≠ none ∨ L K κ i ∨ R K κ i) ∨ Gl K κ i ∨
      (Self K κ i ∧ ¬ Broken K κ i ∧ i ∈ κ.rig) := by simp [Kept]
theorem kept_one {X : Finset (Fin t)} {i : Fin t} : Kept K κ X (i, 1) ↔ ¬ Broken K κ i := by
  simp [Kept]
theorem kept_two {X : Finset (Fin t)} {i : Fin t} : Kept K κ X (i, 2) ↔ ¬ Broken K κ i := by
  simp [Kept]

theorem Kept.wall {X : Finset (Fin t)} {a : Lt t} (h : Kept K κ X a) : ¬ Wall K pos a := by
  obtain ⟨i, k⟩ := a
  fin_cases k
  · rcases kept_zero.1 h with (h | h | ⟨k, hk, ⟨j, hj, _, h5⟩, _⟩) | h | h
    · obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
      exact (tg_Q h).2.2.1
    · obtain ⟨⟨j, _, h, _⟩, _⟩ := h
      exact h.2.2.1
    · obtain rfl : j = i := Fin.ext (by omega)
      exact h5.2.2.1
    · exact fun w => h.2.2 (.inr (.inr ⟨h.1, w⟩))
    · obtain ⟨⟨j, _, h, _⟩, _⟩ := h
      exact h.2.2.1
  · exact fun w => kept_one.1 h (Or.inl w)
  · exact fun w => kept_two.1 h (Or.inr (Or.inl w))

theorem Self.next {i j : Fin t} (h : Self K κ i) (hj : (j : ℕ) = i + 1) :
    (pos (i, 2) : ℕ) = pos (i, 0) + 1 ∧ (pos (i, 1) : ℕ) = pos (j, 0) + 1 := by
  obtain ⟨j', h1, h2, h3⟩ := h
  obtain rfl : j' = j := Fin.ext (by omega)
  exact ⟨self_z h1 h2, self_y h3⟩

variable (K κ)
/-- the pancakes after which the link is cut alone -/
def Sing : Set (Lt t) := {a | ¬ Broken K κ a.1 ∧ ((a.2 = 2 ∧ a.1 ∈ κ.idP) ∨ (a.2 = 1 ∧ a.1 ∈ κ.idM ∧ ¬ Gl K κ a.1) ∨
  (a.2 = 0 ∧ a.1 ∈ κ.idM ∧ Gl K κ a.1) ∨ (a.2 = 0 ∧ Self K κ a.1 ∧ a.1 ∈ κ.rig))}

/-- the data for the input plan -/
abbrev input (X : Finset (Fin t)) : LayIn t K where
  pos := pos
  kept := {a | Kept K κ X a}
  inside := fun a ha => by
    have hw : ¬ Wall K pos a := Kept.wall ha
    obtain ⟨b, hb⟩ := exists_next fun h => hw (Or.inl h)
    refine ⟨b, hb, ?_⟩
    rw [hb, Nat.succ_div, ite_eq_right fun h => hw (Or.inr h), add_zero]
  pair := {i | ¬ Broken K κ i ∧ i ∉ κ.idP ∧ i ∉ κ.idM}
  pair_kept := fun i hi => ⟨(kept_one (X := X)).2 hi.1, (kept_two (X := X)).2 hi.1⟩
  sing := Sing K κ
  sing_kept := by
    rintro ⟨i, k⟩ ⟨h, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> simp only at h1 <;> subst h1
    · exact (kept_two (X := X)).2 h
    · exact (kept_one (X := X)).2 h
    · exact (kept_zero (X := X)).2 (.inr (.inl h3))
    · exact (kept_zero (X := X)).2 (.inr (.inr ⟨h2, h, h3⟩))
  sing_pair := by
    rintro ⟨i, k⟩ ⟨h, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ j ⟨hj, hj1, hj2⟩ <;> simp only at h1 <;>
      subst h1 <;> refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp at e
    · exact hj1 (e ▸ h2)
    · exact hj2 (e ▸ h2)
  ex := Ex K κ
  ex_ne := fun i j h e => by have := h.1; rw [e] at this; omega
  ex_z := fun i j h => (h.2.1.next h.1).1
  ex_y := fun i j h => (h.2.1.next h.1).2
  ex_pair := fun i j h => ⟨h.2.2.1, h.2.1.pure⟩
  ex_kept := fun i j h =>
    ⟨(kept_zero (X := X)).2 (.inl (.inr (.inl h.2))), (kept_zero (X := X)).2 (.inl (.inr (.inr ⟨i, h⟩)))⟩
  ex_sing := fun i j h => by
    refine ⟨?_, ?_⟩ <;> rintro ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ <;> simp at h1
    · exact h.2.1.pure.2 h2
    · exact h.2.2.2 h3
    · exact R.real ⟨i, h⟩ h3.1
    · -- `x_j` cannot be the left member of another pair
      have a := (h.2.1.next h.1).2
      obtain ⟨k, hk, h4, h5⟩ := h2
      have b : (pos (j, 2) : ℕ) = pos (j, 0) + 1 := self_z hk h4
      have := pos_inj' (pos := pos) (a := (i, 1)) (b := (j, 2)) (by omega)
      simp at this

/-- the glued links, given by the pancake before them -/
def GlD : Set (Lt t) := {a | ¬ Broken K κ a.1 ∧ ((a.2 = 1 ∧ a.1 ∈ κ.idP) ∨ (a.2 = 2 ∧ a.1 ∈ κ.idM) ∨
  (a.2 = 1 ∧ a.1 ∈ κ.idM ∧ Gl K κ a.1) ∨ (a.2 = 0 ∧ a.1 ∉ κ.idM ∧ Gl K κ a.1))}
/-- the glued links -/
def GLk : Links (Lt t) := {l | ∃ a b, a ∈ GlD K κ ∧ (pos b : ℕ) = pos a + 1 ∧ l = s((a, true), (b, false))}
/-- the arrows, in the input -/
def AR (X : Finset (Fin t)) : Links (Lt t) :=
  {l | ∃ i b, tg K κ X i ≠ none ∧ (pos b : ℕ) = pos (i, 0) + 1 ∧ l = s(((i, 0), true), (b, false))}

/-! ### The two plans fit together -/

end Kind
end Pancake.FT
