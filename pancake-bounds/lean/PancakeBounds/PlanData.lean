import PancakeBounds.PlanTarget

/-!
# From an order of the pancakes to the data of the two plans

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Sections 3 and 4. The places `pos` of the pancakes in
the input decide which links are used, which pairs are exchanged and where the arrows go. Here the data for
`input_plan` and `target_plan` are defined, and it is shown that the two plans fit together.
-/

namespace Pancake.FT
open Pancake.Rows

/-- the pancake at which an arrow arrives -/
def Tg.pk {t : ℕ} : Tg t → Lt t
  | .w c => (sw c).1
  | .x j => (j, 0)

theorem Tg.pk_inj {t K : ℕ} {τ τ' : Tg t} (h : (τ.owner : ℕ) % K ≠ 0) (h' : (τ'.owner : ℕ) % K ≠ 0)
    (e : τ.pk = τ'.pk) : τ = τ' := by
  have pos : ∀ j : Fin t, (j : ℕ) % K ≠ 0 → 0 < (j : ℕ) := fun j h =>
    Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; exact Nat.zero_mod _)
  rcases τ with ⟨j, _ | _⟩ | j <;> rcases τ' with ⟨j', _ | _⟩ | j' <;> simp [Tg.pk, sw] at e
  · have := pos _ h; have := pos _ h'
    simp only [Tg.owner] at *
    obtain rfl : j = j' := Fin.ext (by omega)
    rfl
  · rw [e]
  · rw [e]

theorem tslot_fst {t : ℕ} (ch : Fin t → Bool) (τ : Tg t) : (tslot ch τ).1 = τ.pk := by
  rcases τ with c | j <;> rfl

/-- the places in the input -/
abbrev Pos (t : ℕ) := Lt t ≃ Fin (3 * t)

namespace Pos
variable {t : ℕ} (K : ℕ) (pos : Pos t)

/-- the link after `a` is not used, because `a` is the last pancake of an interval -/
def Wall (a : Lt t) : Prop := (pos a : ℕ) + 1 = 3 * t ∨ K ∣ (pos a : ℕ) + 1

/-- the arrow of `x_i` would go to `τ` -/
def Q (i : Fin t) (τ : Tg t) : Prop :=
  (i : ℕ) % K ≠ 0 ∧ ¬ Wall K pos (i, 0) ∧ (τ.owner : ℕ) % K ≠ 0 ∧ (pos τ.pk : ℕ) = pos (i, 0) + 1

/-- the input contains `x_i z_i` and `x_{i+1} y_i` -/
def Self (i : Fin t) : Prop :=
  ∃ j : Fin t, (j : ℕ) = i + 1 ∧ Q K pos i (.w (j, false)) ∧ Q K pos j (.w (i, true))

def Broken (i : Fin t) : Prop := Wall K pos (i, 1) ∨ Wall K pos (i, 2)

/-- `i` is the left member of an exchanged pair -/
def L (i : Fin t) : Prop := Self K pos i ∧ ¬ Broken K pos i
/-- `j` is the right member of an exchanged pair -/
def R (j : Fin t) : Prop := ∃ i : Fin t, (j : ℕ) = i + 1 ∧ L K pos i

open Classical in
/-- the arrows, before the graph is chopped -/
noncomputable def ar (i : Fin t) : Option (Tg t) :=
  if h : (∃ τ, Q K pos i τ) ∧ ¬ Self K pos i ∧ ¬ R K pos i then some h.1.choose else none

def Fc (i j : Fin t) : Prop :=
  i < j ∧ (i : ℕ) / K = j / K ∧ ar K pos i = some (.w (j, false)) ∧ ar K pos j = some (.w (i, true))

open Classical in
/-- the arrows that remain when the triples in `X` are deleted -/
noncomputable def tg (X : Finset (Fin t)) (i : Fin t) : Option (Tg t) :=
  if i ∈ X ∨ ∃ j ∈ X, Fc K pos i j then none else ar K pos i

variable {K pos}

theorem Q.unique {i : Fin t} {τ τ' : Tg t} (h : Q K pos i τ) (h' : Q K pos i τ') : τ = τ' :=
  Tg.pk_inj h.2.2.1 h'.2.2.1 (pos.injective (Fin.ext (h.2.2.2.trans h'.2.2.2.symm)))

theorem Q.inj {i i' : Fin t} {τ : Tg t} (h : Q K pos i τ) (h' : Q K pos i' τ) : i = i' := by
  have h1 := h.2.2.2; have h2 := h'.2.2.2
  exact congrArg Prod.fst (pos.injective (Fin.ext (by omega : (pos (i, 0) : ℕ) = pos (i', 0))))

theorem ar_iff {i : Fin t} {τ : Tg t} :
    ar K pos i = some τ ↔ Q K pos i τ ∧ ¬ Self K pos i ∧ ¬ R K pos i := by
  unfold ar
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => ⟨e ▸ h.1.choose_spec, h.2⟩, fun g => h.1.choose_spec.unique g.1⟩
  · simp only [false_iff]
    exact fun g => h ⟨⟨τ, g.1⟩, g.2⟩

theorem tg_iff {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} :
    tg K pos X i = some τ ↔ ar K pos i = some τ ∧ i ∉ X ∧ ∀ j ∈ X, ¬ Fc K pos i j := by
  unfold tg
  split_ifs with h
  · simp only [false_iff]
    rintro ⟨_, h1, h2⟩
    rcases h with h | ⟨j, h, h'⟩
    · exact h1 h
    · exact h2 j h h'
  · push Not at h
    exact ⟨fun g => ⟨g, h⟩, fun g => g.1⟩

theorem tg_Q {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} (h : tg K pos X i = some τ) : Q K pos i τ :=
  (ar_iff.1 (tg_iff.1 h).1).1

theorem self_z {i j : Fin t} (hj : (j : ℕ) = i + 1) (h : Q K pos i (.w (j, false))) :
    (pos (i, 2) : ℕ) = pos (i, 0) + 1 := by
  have h1 := h.2.2.2
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simpa [Tg.pk, sw, this] using h1

theorem self_y {i j : Fin t} (h : Q K pos j (.w (i, true))) : (pos (i, 1) : ℕ) = pos (j, 0) + 1 := h.2.2.2

/-- nothing is on both sides of exchanged pairs -/
theorem L.not_R {i : Fin t} (h : L K pos i) : ¬ R K pos i := by
  rintro ⟨k, hk, ⟨j', hj', _, h2⟩, _⟩
  obtain ⟨⟨j, hj, h1, _⟩, _⟩ := h
  obtain rfl : j' = i := Fin.ext (by omega)
  have a := self_z hj h1
  have b := self_y h2
  have := pos.injective (Fin.ext (by omega : (pos (j', 2) : ℕ) = pos (k, 1)))
  simp at this

theorem L.mod {i : Fin t} (h : L K pos i) : (i : ℕ) % K ≠ 0 := by
  obtain ⟨⟨j, _, h1, _⟩, _⟩ := h; exact h1.1
theorem R.mod {i : Fin t} (h : R K pos i) : (i : ℕ) % K ≠ 0 := by
  obtain ⟨k, hk, ⟨j, hj, _, h2⟩, _⟩ := h
  obtain rfl : j = i := Fin.ext (by omega)
  exact h2.1

variable (K pos)

/-- the cuts at which the target keeps the link -/
def glue : Set (Ct t) := {c | (c.2 = true ∧ L K pos c.1) ∨ (c.2 = false ∧ R K pos c.1)}

variable {K pos}
/-- an arrow never goes to a kept link -/
theorem not_glue {i : Fin t} {c : Ct t} (h : Q K pos i (.w c)) (hR : ¬ R K pos i) (hS : ¬ Self K pos i) :
    c ∉ glue K pos := by
  have h0 := h.2.2.2
  rintro (⟨h1, h2⟩ | ⟨h1, k, hk, h2⟩)
  · obtain ⟨c, b⟩ := c
    obtain rfl : b = true := h1
    obtain ⟨⟨j, hj, h5, h3⟩, h4⟩ := h2
    obtain rfl := h.inj h3
    exact hR ⟨c, hj, ⟨i, hj, h5, h⟩, h4⟩
  · obtain ⟨c, b⟩ := c
    obtain rfl : b = false := h1
    obtain ⟨⟨j, hj, h3, h5⟩, h4⟩ := h2
    obtain rfl : j = c := Fin.ext (by simp at hk; omega)
    obtain rfl := h.inj h3
    exact hS ⟨j, hj, h3, h5⟩

/-- one of the two cuts beside an `x` is free -/
theorem some_cut {i : Fin t} (hi : (i : ℕ) % K ≠ 0) :
    ∃ b, ((i, b) : Ct t) ∈ {c : Ct t | (c.1 : ℕ) % K ≠ 0 ∧ c ∉ glue K pos} := by
  by_cases h : L K pos i
  · exact ⟨false, hi, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exacts [by simp at h1, h.not_R h2]⟩
  · exact ⟨true, hi, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [h h2, by simp at h1]⟩

variable (K pos)
open Classical in
/-- the data for the target plan -/
noncomputable abbrev target (X : Finset (Fin t)) : TargetData t K where
  cutsIn := {c | (c.1 : ℕ) % K ≠ 0 ∧ c ∉ glue K pos}
  glue := glue K pos
  block := {i | ¬ Broken K pos i}
  tg := tg K pos X
  ch₀ i := decide (L K pos i)
  apart := fun c h => h.2
  inside := by
    rintro c (h | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h.1
    · exact h.mod
    · exact h.mod
  both := fun i hi b => by
    obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 hi
    have h1 := ar_iff.1 (tg_iff.1 h).1
    refine ⟨h1.1.1, ?_⟩
    rintro (⟨_, h2⟩ | ⟨_, h2⟩)
    · exact h1.2.1 h2.1
    · exact h1.2.2 h2
  tg_w := fun i c h => by
    have h1 := ar_iff.1 (tg_iff.1 h).1
    exact ⟨h1.1.2.2.1, not_glue h1.1 h1.2.2 h1.2.1⟩
  tg_x := fun i j h _ => by
    refine ⟨(tg_Q h).2.2.1, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · simp [show L K pos j from h2] at h1
    · simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
      exact h1.not_R h2
  tg_x' := fun i j h => by
    have hj : (j : ℕ) % K ≠ 0 := (tg_Q h).2.2.1
    by_cases h : L K pos j
    · exact ⟨false, hj, by rintro (⟨h1, _⟩ | ⟨_, h2⟩); exacts [by simp at h1, h.not_R h2]⟩
    · exact ⟨true, hj, by rintro (⟨_, h2⟩ | ⟨h1, _⟩); exacts [h h2, by simp at h1]⟩
  inj := fun i i' τ h h' => (tg_Q h).inj (tg_Q h')
  rank := fun i => pos (i, 0)
  rank_lt := fun i j h => by have := (tg_Q h).2.2.2; simp only [Tg.pk] at this; omega
  mid := nextT
  mid_spec := fun i j hij hK h h' => by
    obtain ⟨h1, h2, h3, h4⟩ := nextT_between hij hK
      fun e => (ar_iff.1 (tg_iff.1 h).1).2.1 ⟨j, e, tg_Q h, tg_Q h'⟩
    exact ⟨h1, h2, some_cut h3, fun u hu hu' => absurd hu' (h4 u hu)⟩

/-- the exchanged pairs -/
abbrev Ex (i j : Fin t) : Prop := (j : ℕ) = i + 1 ∧ L K pos i

/-- the pancakes whose link to the next one is used -/
def Kept (X : Finset (Fin t)) (a : Lt t) : Prop :=
  if a.2 = 0 then tg K pos X a.1 ≠ none ∨ L K pos a.1 ∨ R K pos a.1 else ¬ Broken K pos a.1

variable {K pos}

theorem kept_zero {X : Finset (Fin t)} {i : Fin t} :
    Kept K pos X (i, 0) ↔ tg K pos X i ≠ none ∨ L K pos i ∨ R K pos i := by simp [Kept]
theorem kept_one {X : Finset (Fin t)} {i : Fin t} : Kept K pos X (i, 1) ↔ ¬ Broken K pos i := by
  simp [Kept]
theorem kept_two {X : Finset (Fin t)} {i : Fin t} : Kept K pos X (i, 2) ↔ ¬ Broken K pos i := by
  simp [Kept]

theorem Kept.wall {X : Finset (Fin t)} {a : Lt t} (h : Kept K pos X a) : ¬ Wall K pos a := by
  obtain ⟨i, k⟩ := a
  fin_cases k
  · rcases kept_zero.1 h with h | h | ⟨k, hk, ⟨j, hj, _, h5⟩, _⟩
    · obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
      exact (tg_Q h).2.1
    · obtain ⟨⟨j, _, h, _⟩, _⟩ := h
      exact h.2.1
    · obtain rfl : j = i := Fin.ext (by omega)
      exact h5.2.1
  · exact fun w => kept_one.1 h (Or.inl w)
  · exact fun w => kept_two.1 h (Or.inr w)

theorem exists_next {a : Lt t} (h : (pos a : ℕ) + 1 ≠ 3 * t) : ∃ b, (pos b : ℕ) = pos a + 1 :=
  ⟨pos.symm ⟨pos a + 1, by have := (pos a).2; omega⟩, by simp⟩

variable (K pos)
/-- the data for the input plan -/
abbrev input (X : Finset (Fin t)) : InputData t K where
  pos := pos
  kept := {a | Kept K pos X a}
  inside := fun a ha => by
    have hw : ¬ Wall K pos a := Kept.wall ha
    obtain ⟨b, hb⟩ := exists_next fun h => hw (Or.inl h)
    refine ⟨b, hb, ?_⟩
    rw [hb, Nat.succ_div, ite_eq_right fun h => hw (Or.inr h), add_zero]
  yz := fun i => (kept_one (X := X)).trans (kept_two (X := X)).symm
  ex := Ex K pos
  ex_ne := fun i j h e => by have := h.1; rw [e] at this; omega
  ex_z := fun i j ⟨_, ⟨j', h1, h2, _⟩, _⟩ => self_z h1 h2
  ex_y := fun i j ⟨h, ⟨j', h1, _, h2⟩, _⟩ => by
    obtain rfl : j' = j := Fin.ext (by omega)
    exact self_y h2
  ex_kept := fun i j h =>
    ⟨(kept_zero (X := X)).2 (.inr (.inl h.2)), (kept_zero (X := X)).2 (.inr (.inr ⟨i, h⟩)),
      (kept_one (X := X)).2 h.2.2⟩

/-! ### The two plans fit together -/

open Classical in
/-- how the pancakes lie in the target -/
noncomputable def sg (ch : Fin t → Bool) (a : Lt t) : Bool :=
  if a.2 = 0 then !ch a.1 else if a.2 = 1 then decide (L K pos a.1) else !decide (L K pos a.1)

variable {K pos}
variable {ch : Fin t → Bool} {X : Finset (Fin t)}

theorem tw_arrow {i : Fin t} {τ : Tg t} (h : Q K pos i τ) (hR : ¬ R K pos i) (hS : ¬ Self K pos i) :
    Sym2.map (tw (sg K pos ch)) (arrow ch i τ) = s(((i, 0), true), (τ.pk, false)) := by
  have h1 : tw (sg K pos ch) (sx (i, ch i)) = ((i, 0), true) := by simp [tw, sg, sx]
  have h2 : tw (sg K pos ch) (tslot ch τ) = (τ.pk, false) := by
    rcases τ with ⟨j, _ | _⟩ | j
    · have h3 := not_glue h hR hS
      have h0 : (j : ℕ) % K ≠ 0 := h.2.2.1
      have h4 : ¬ L K pos ⟨j - 1, by omega⟩ := fun h4 => h3 (.inr ⟨rfl, _, by
        have : (j : ℕ) ≠ 0 := fun e => h0 (by rw [e]; exact Nat.zero_mod _)
        simp; omega, h4⟩)
      simp [tw, sg, tslot, sw, Tg.pk, h4]
    · have h4 : ¬ L K pos j := fun h4 => not_glue h hR hS (.inl ⟨rfl, h4⟩)
      simp [tw, sg, tslot, sw, Tg.pk, h4]
    · simp [tw, sg, tslot, sx, Tg.pk]
  rw [arrow, Sym2.map_mk, h1, h2]

theorem twL_F : twL (sg K pos ch) ((target K pos X).F ch) = (input K pos X).F := by
  ext l
  constructor
  · rintro ⟨_, ⟨i, τ, h, rfl⟩, rfl⟩
    have h1 := ar_iff.1 (tg_iff.1 h).1
    refine ⟨i, τ.pk, (kept_zero (X := X)).2 (.inl (by rw [show tg K pos X i = _ from h]; simp)),
      fun j => ⟨fun e => h1.2.1 e.2.1, fun e => h1.2.2 ⟨j, e⟩⟩,
      h1.1.2.2.2, tw_arrow h1.1 h1.2.2 h1.2.1⟩
  · rintro ⟨i, b, h, hx, hb, rfl⟩
    have hR : ¬ R K pos i := fun ⟨j, h⟩ => (hx j).2 h
    rcases (kept_zero (X := X)).1 h with h | h | h
    · obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
      have h1 := ar_iff.1 (tg_iff.1 h).1
      refine ⟨_, ⟨i, τ, h, rfl⟩, ?_⟩
      rw [tw_arrow h1.1 h1.2.2 h1.2.1]
      have : τ.pk = b := pos.injective (Fin.ext (h1.1.2.2.2.trans hb.symm))
      rw [this]
    · have h' := h
      obtain ⟨⟨j, hj, _⟩, _⟩ := h'
      exact absurd ⟨hj, h⟩ (hx j).1
    · exact absurd h hR

open Classical in
theorem tw_block (i : Fin t) : Sym2.map (tw (sg K pos ch)) s(((i, 1), true), ((i, 2), false)) =
    s(((i, 1), !decide (L K pos i)), ((i, 2), !decide (L K pos i))) := by
  simp [tw, sg]

theorem tw_glue_true {i : Fin t} (h : L K pos i) (hc : ch i = true) :
    Sym2.map (tw (sg K pos ch)) (cutL (i, true)) = s(((i, 1), true), ((i, 0), true)) := by
  simp [tw, sg, cutL, sw, sx, h, hc]

theorem tw_glue_false {i j : Fin t} (hj : (j : ℕ) = i + 1) (h : L K pos i) (hc : ch j = false) :
    Sym2.map (tw (sg K pos ch)) (cutL (j, false)) = s(((j, 0), true), ((i, 2), true)) := by
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simp only [Sym2.map_mk, cutL, sw, sx, this]
  rw [Sym2.eq_swap]
  simp [tw, sg, h, hc]

theorem tg_none {i : Fin t} (h : L K pos i ∨ R K pos i) : tg K pos X i = none := by
  by_contra hc
  obtain ⟨τ, hc⟩ := Option.ne_none_iff_exists'.1 hc
  have h1 := ar_iff.1 (tg_iff.1 hc).1
  exact h.elim (fun h => h1.2.1 h.1) h1.2.2

theorem twL_E (hch : ∀ i, (target K pos X).tg i = none → ch i = (target K pos X).ch₀ i) :
    twL (sg K pos ch) (target K pos X).E = (input K pos X).E := by
  have c1 : ∀ i, L K pos i → ch i = true := fun i h => by
    rw [hch i (tg_none (.inl h))]; simpa [target] using h
  have c2 : ∀ i, R K pos i → ch i = false := fun i h => by
    rw [hch i (tg_none (.inr h))]; simpa [target] using fun h' : L K pos i => h'.not_R h
  ext l
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, ⟨h1, h⟩ | ⟨h1, h⟩, rfl⟩ | ⟨i, h, rfl⟩, rfl⟩
    · obtain rfl : b = true := h1
      have h' := h
      obtain ⟨⟨j, hj, _⟩, _⟩ := h'
      exact .inr ⟨i, j, ⟨hj, h⟩, .inl (tw_glue_true h (c1 i h))⟩
    · obtain rfl : b = false := h1
      have h' := h
      obtain ⟨k, hk, h2⟩ := h'
      exact .inr ⟨k, i, ⟨hk, h2⟩, .inr (.inr (tw_glue_false hk h2 (c2 i h)))⟩
    · rw [tw_block]
      by_cases h2 : L K pos i
      · have h' := h2
        obtain ⟨⟨j, hj, _⟩, _⟩ := h'
        refine .inr ⟨i, j, ⟨hj, h2⟩, .inr (.inl ?_)⟩
        simp [h2]
      · refine .inl ⟨i, (kept_one (X := X)).2 h, fun j e => h2 e.2, ?_⟩
        simp [h2]
  · rintro (⟨i, h, hx, rfl⟩ | ⟨i, j, ⟨hj, h⟩, rfl | rfl | rfl⟩)
    · refine ⟨_, .inr ⟨i, (kept_one (X := X)).1 h, rfl⟩, ?_⟩
      have h2 : ¬ L K pos i := fun h2 => by
        have h' := h2
        obtain ⟨⟨j, hj, _⟩, _⟩ := h'
        exact hx j ⟨hj, h2⟩
      rw [tw_block]; simp [h2]
    · exact ⟨_, .inl ⟨(i, true), .inl ⟨rfl, h⟩, rfl⟩, tw_glue_true h (c1 i h)⟩
    · refine ⟨_, .inr ⟨i, h.2, rfl⟩, ?_⟩
      rw [tw_block]; simp [h]
    · exact ⟨_, .inl ⟨(j, false), .inr ⟨rfl, i, hj, h⟩, rfl⟩, tw_glue_false hj h (c2 j ⟨i, hj, h⟩)⟩

/-- the links kept from the input join ends of different kinds, those of the target ends of the same kind -/
theorem disjoint_EF : Disjoint (input K pos X).E (input K pos X).F := by
  rw [Set.disjoint_left]
  rintro l h ⟨i, b, _, _, _, rfl⟩
  rcases h with ⟨i, _, _, h⟩ | ⟨i, j, _, h | h | h⟩ <;>
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all

end Pos
end Pancake.FT
