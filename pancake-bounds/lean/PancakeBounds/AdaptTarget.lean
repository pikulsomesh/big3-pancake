import PancakeBounds.AdaptRows
import PancakeBounds.TransferPlan

/-!
# The second half: a layout as data for the target plan

The published target plan is made for a line of triples `x_i y_i z_i`. Here every letter `a` gets a triple. If `a` is a kept
single, `x_a` is `a` itself, and `y_a z_a` is glued to the block after it. If `a` is in a block, the triple is glued together and stands for
`a`. So blocks of any length, and blocks beside blocks, are contracted to blocks of the published kind (`Lay.target`).
-/

namespace Pancake.FT.Adapt
open Pancake.Rows Long
variable {n K N : ℕ} {d : Line (Fin n) n K}

/-- `z` is not near a wall of the target -/
def In (K : ℕ) (z : Fin n) : Prop :=
  ((z : ℕ) - 1) % K ≠ 0 ∧ (z : ℕ) % K ≠ 0 ∧ ((z : ℕ) + 1) % K ≠ 0 ∧ 1 ≤ (z : ℕ) ∧ (z : ℕ) + 1 < n

namespace Lay
variable (L : Lay d N)

/-- What the second half asks of a layout. Letters that are neither in a block nor have their link below kept are *loose*: no link beside
them is used. -/
structure Fit : Prop where
  wall : ∀ x ∈ L.gl, ((x : ℕ) + 1) % K ≠ 0
  next : ∀ x ∈ L.gl, (x : ℕ) + 1 < n
  /-- no block is crossed -/
  free : ∀ a b : Fin n, ¬ L.Bl a → ¬ L.Bl b → a < b → (∀ x : Fin n, a < x → (x : ℕ) + 1 < b → x ∈ L.gl) →
    a ∈ d.kept → b ∈ d.kept → (d.nx a : ℕ) + 1 = b → (d.nx b : ℕ) ≠ a + 1
  ins : ∀ a ∈ d.kept, ¬ L.Bl a → In K a ∧ In K (d.nx a)
  /-- kept singles have blocks on both sides -/
  left : ∀ a ∈ d.kept, ¬ L.Bl a → ∀ x : Fin n, (a : ℕ) = x + 1 → L.Bl x
  right : ∀ a ∈ d.kept, ¬ L.Bl a → ∀ y : Fin n, (y : ℕ) = a + 1 → L.Bl y
  goal : ∀ a ∈ d.kept, ¬ L.Bl a → ¬ L.Bl (d.nx a) → ∀ x : Fin n, (d.nx a : ℕ) = x + 1 → L.Bl x

/-- the cuts in the target -/
def cutC : Set (Ct n) := {c | (c.1 : ℕ) % K ≠ 0 ∧ if c.2 then ¬ L.Bl c.1 ∧ ∃ y : Fin n, (y : ℕ) = c.1 + 1 ∧ (y : ℕ) % K ≠ 0 ∧ L.Bl y
  else ∃ x : Fin n, (c.1 : ℕ) = x + 1 ∧ L.Bl x ∧ x ∉ L.gl}
def glueC : Set (Ct n) := {c | (c.1 : ℕ) % K ≠ 0 ∧ if c.2 then L.Bl c.1
  else ∃ x : Fin n, (c.1 : ℕ) = x + 1 ∧ (x ∈ L.gl ∨ ¬ L.Bl x)}

variable {L}
theorem cutC_true {a : Fin n} : (a, true) ∈ L.cutC ↔
    (a : ℕ) % K ≠ 0 ∧ ¬ L.Bl a ∧ ∃ y : Fin n, (y : ℕ) = a + 1 ∧ (y : ℕ) % K ≠ 0 ∧ L.Bl y := by
  simp [cutC]
theorem cutC_false {a : Fin n} : (a, false) ∈ L.cutC ↔ (a : ℕ) % K ≠ 0 ∧ ∃ x : Fin n, (a : ℕ) = x + 1 ∧ L.Bl x ∧ x ∉ L.gl := by
  simp [cutC]
theorem glueC_true {a : Fin n} : (a, true) ∈ L.glueC ↔ (a : ℕ) % K ≠ 0 ∧ L.Bl a := by simp [glueC]
theorem glueC_false {a : Fin n} : (a, false) ∈ L.glueC ↔ (a : ℕ) % K ≠ 0 ∧ ∃ x : Fin n, (a : ℕ) = x + 1 ∧ (x ∈ L.gl ∨ ¬ L.Bl x) := by
  simp [glueC]

variable (L) in
/-- the contact of the kept single `a` goes to the place `τ` -/
def Goes (a : Fin n) (τ : Tg n) : Prop := ¬ L.Bl a ∧ a ∈ d.kept ∧ match τ with
  | .x j => j = d.nx a ∧ (¬ L.Bl j ∨ ∃ x : Fin n, (j : ℕ) = x + 1 ∧ L.Bl x ∧ x ∉ L.gl)
  | .w (c, true) => (d.nx a : ℕ) = c + 1 ∧ ¬ L.Bl c ∧ L.Bl (d.nx a)
  | .w (c, false) => (c : ℕ) = d.nx a + 1 ∧ L.Bl (d.nx a) ∧ d.nx a ∉ L.gl

theorem gl_of_bl {x y : Fin n} (h : (y : ℕ) = x + 1) (hx : ¬ L.Bl x) : ¬ ∃ x' ∈ L.gl, (y : ℕ) = x' + 1 := by
  rintro ⟨x', h1, h2⟩
  obtain rfl : x = x' := Fin.ext (by omega)
  exact hx (.inl h1)

theorem Goes.fun {a : Fin n} {τ τ' : Tg n} (h : L.Goes a τ) (h' : L.Goes a τ') : τ = τ' := by
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  have key1 : ∀ c : Fin n, (d.nx a : ℕ) = c + 1 → ¬ L.Bl c → L.Bl (d.nx a) → d.nx a ∈ L.gl := fun c h1 h2 h3 =>
    h3.resolve_right (gl_of_bl h1 h2)
  rcases τ with ⟨c, _ | _⟩ | j <;> rcases τ' with ⟨c', _ | _⟩ | j' <;> simp only at h h'
  · rw [show c = c' from Fin.ext (by omega)]
  · exact absurd (key1 c' h'.1 h'.2.1 h'.2.2) h.2.2
  · obtain ⟨rfl, h2 | ⟨x, h2, h3, h4⟩⟩ := h'
    · exact absurd h.2.1 h2
    · rcases h.2.1 with h5 | ⟨x', h5, h6⟩
      · exact absurd h5 h.2.2
      · obtain rfl : x = x' := Fin.ext (by omega)
        exact absurd h5 h4
  · exact absurd (key1 c h.1 h.2.1 h.2.2) h'.2.2
  · rw [show c = c' from Fin.ext (by omega)]
  · obtain ⟨rfl, h2 | ⟨x, h2, h3, h4⟩⟩ := h'
    · exact absurd h.2.2 h2
    · obtain rfl : x = c := Fin.ext (by omega)
      exact absurd h3 h.2.1
  · obtain ⟨rfl, h2 | ⟨x, h2, h3, h4⟩⟩ := h
    · exact absurd h'.2.1 h2
    · rcases h'.2.1 with h5 | ⟨x', h5, h6⟩
      · exact absurd h5 h'.2.2
      · obtain rfl : x = x' := Fin.ext (by omega)
        exact absurd h5 h4
  · obtain ⟨rfl, h2 | ⟨x, h2, h3, h4⟩⟩ := h
    · exact absurd h'.2.2 h2
    · obtain rfl : x = c' := Fin.ext (by omega)
      exact absurd h3 h'.2.1
  · rw [h.1, h'.1]

theorem Goes.inj {a a' : Fin n} {τ : Tg n} (h : L.Goes a τ) (h' : L.Goes a' τ) : a = a' := by
  refine nx_inj h.2.1 h'.2.1 ?_
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  rcases τ with ⟨c, _ | _⟩ | j <;> simp only at h h'
  · exact Fin.ext (by omega)
  · exact Fin.ext (by omega)
  · rw [← h.1, ← h'.1]

/-- the letter below a kept single is not inside a block -/
theorem nx_outer {a : Fin n} (ha : a ∈ d.kept) (hb : ¬ L.Bl a) (h : d.nx a ∈ L.gl) : ¬ ∃ x ∈ L.gl, (d.nx a : ℕ) = x + 1 := by
  intro h1
  obtain ⟨a', h2, h3, -⟩ := L.above _ h h1
  exact hb (nx_inj (L.kept a' h2) ha h3 ▸ h2)

theorem exists_goes (hL : L.Fit) {a : Fin n} (ha : a ∈ d.kept) (hb : ¬ L.Bl a) : ∃ τ, L.Goes a τ := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := hL.ins a ha hb
  by_cases h7 : L.Bl (d.nx a)
  swap
  · exact ⟨.x (d.nx a), hb, ha, rfl, .inl h7⟩
  by_cases h8 : d.nx a ∈ L.gl
  swap
  · exact ⟨.w (⟨d.nx a + 1, h6⟩, false), hb, ha, rfl, h7, h8⟩
  let x : Fin n := ⟨d.nx a - 1, by omega⟩
  have hx : (d.nx a : ℕ) = x + 1 := by simp only [x]; omega
  by_cases h9 : L.Bl x
  · exact ⟨.x (d.nx a), hb, ha, rfl, .inr ⟨x, hx, h9, fun h => nx_outer ha hb h8 ⟨x, h, hx⟩⟩⟩
  · exact ⟨.w (x, true), hb, ha, hx, h9, h7⟩

variable (L) in
open Classical in
noncomputable def tg (a : Fin n) : Option (Tg n) := if h : ∃ τ, L.Goes a τ then some h.choose else none

theorem tg_iff {a : Fin n} {τ : Tg n} : L.tg a = some τ ↔ L.Goes a τ := by
  rw [tg]
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => h.choose_spec.fun e⟩
  · simp only [false_iff]; exact fun e => h ⟨τ, e⟩

theorem tg_none {a : Fin n} (hL : L.Fit) : L.tg a = none ↔ ¬ (a ∈ d.kept ∧ ¬ L.Bl a) := by
  constructor
  · rintro h ⟨h1, h2⟩
    obtain ⟨τ, h3⟩ := exists_goes hL h1 h2
    rw [tg_iff.2 h3] at h; simp at h
  · intro h
    cases h1 : L.tg a with
    | none => rfl
    | some τ => exact absurd ⟨(tg_iff.1 h1).2.1, (tg_iff.1 h1).1⟩ h

variable (L) in
def CutAt (v : Fin n) : Prop := ∃ b, (v, b) ∈ L.cutC
variable (L) in
/-- `v` is the first letter after `i` with a cut beside it -/
def FirstCut (i v : Fin n) : Prop := i < v ∧ L.CutAt v ∧ ∀ u, i < u → u < v → ¬ L.CutAt u
variable (L) in
open Classical in
noncomputable def mid (i : Fin n) : Fin n := if h : ∃ v, L.FirstCut i v then h.choose else i

theorem FirstCut.fun {i v v' : Fin n} (h : L.FirstCut i v) (h' : L.FirstCut i v') : v = v' := by
  rcases lt_trichotomy v v' with h1 | h1 | h1
  · exact absurd h.2.1 (h'.2.2 v h.1 h1)
  · exact h1
  · exact absurd h'.2.1 (h.2.2 v' h'.1 h1)
theorem mid_eq {i v : Fin n} (h : L.FirstCut i v) : L.mid i = v := by
  have h1 : ∃ v, L.FirstCut i v := ⟨v, h⟩
  rw [mid, dite_eq_left h1]; exact h1.choose_spec.fun h
theorem exists_firstCut {i w : Fin n} (h : i < w) (hw : L.CutAt w) : ∃ v, L.FirstCut i v ∧ v ≤ w := by
  classical
  let A := Finset.univ.filter fun v => i < v ∧ L.CutAt v
  have hA : A.Nonempty := ⟨w, by simp [A, h, hw]⟩
  have h1 := A.min'_mem hA
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  refine ⟨A.min' hA, ⟨h1.1, h1.2, fun u h2 h3 h4 => ?_⟩, A.min'_le _ (by simp [A, h, hw])⟩
  exact absurd (A.min'_le u (by simp [A, h2, h4])) (not_le.2 h3)

/-- both links beside a kept single are cut -/
theorem goes_cut (hL : L.Fit) {a : Fin n} (ha : a ∈ d.kept) (hb : ¬ L.Bl a) : ∀ b, (a, b) ∈ L.cutC := by
  obtain ⟨⟨-, h1, h2, h3, h4⟩, -⟩ := hL.ins a ha hb
  rintro (_ | _)
  · let x : Fin n := ⟨a - 1, by omega⟩
    have hx : (a : ℕ) = x + 1 := by simp only [x]; omega
    exact cutC_false.2 ⟨h1, x, hx, hL.left a ha hb x hx, fun h => hb (.inr ⟨x, h, hx⟩)⟩
  · exact cutC_true.2 ⟨h1, hb, ⟨a + 1, h4⟩, rfl, h2, hL.right a ha hb _ rfl⟩

theorem goes_w (hL : L.Fit) {a : Fin n} {c : Ct n} (h : L.Goes a (.w c)) : c ∈ L.cutC := by
  obtain ⟨-, h1, h2, h3, h4⟩ := (hL.ins a h.2.1 h.1).2
  obtain ⟨hb, ha, h⟩ := h
  rcases c with ⟨c, _ | _⟩ <;> simp only at h
  · exact cutC_false.2 ⟨by rw [h.1]; exact h2, _, h.1, h.2⟩
  · refine cutC_true.2 ⟨?_, h.2.1, _, h.1, h1, h.2.2⟩
    have := (hL.ins a ha hb).2.1
    rwa [h.1, Nat.add_sub_cancel] at this

theorem goes_x (hL : L.Fit) {a j : Fin n} (h : L.Goes a (.x j)) : (j, false) ∈ L.cutC := by
  obtain ⟨-, h1, h2, h3, h4⟩ := (hL.ins a h.2.1 h.1).2
  obtain ⟨hb, ha, rfl, h⟩ := h
  refine cutC_false.2 ⟨h1, ?_⟩
  rcases h with h | h
  · let x : Fin n := ⟨d.nx a - 1, by omega⟩
    have hx : (d.nx a : ℕ) = x + 1 := by simp only [x]; omega
    exact ⟨x, hx, hL.goal a ha hb h x hx, fun h5 => h (.inr ⟨x, h5, hx⟩)⟩
  · exact h

/-- two kept singles that face each other have a cut between them -/
theorem facing_mid (hL : L.Fit) {i j : Fin n} (hij : i < j) (hK : (i : ℕ) / K = j / K) (hi : L.Goes i (.w (j, false)))
    (hj : L.Goes j (.w (i, true))) : L.FirstCut i (L.mid i) ∧ L.mid i < j := by
  obtain ⟨v, hv, hvj⟩ := exists_firstCut hij ⟨false, goes_cut hL hj.2.1 hj.1 _⟩
  rw [mid_eq hv]
  refine ⟨hv, lt_of_le_of_ne hvj ?_⟩
  rintro rfl
  have hmod : ∀ u : ℕ, (i : ℕ) < u → u ≤ v → u % K ≠ 0 := fun u h1 h2 => mod_between h1 h2 hK
  -- without a cut the block after `i` ends at `v`
  have hBl : ∀ m : ℕ, ∀ u : Fin n, (u : ℕ) = i + 1 + m → u < v → L.Bl u ∧ ((u : ℕ) + 1 < v → u ∈ L.gl) := by
    intro m
    have step : ∀ u : Fin n, i < u → L.Bl u → (u : ℕ) + 1 < v → u ∈ L.gl := fun u h1 h2 h3 => by
      by_contra h4
      have h1' : (i : ℕ) < u := h1
      let y : Fin n := ⟨u + 1, by omega⟩
      have hy : (y : ℕ) = u + 1 := rfl
      exact hv.2.2 y (by simp only [Fin.lt_def, hy]; omega) (by simp only [Fin.lt_def, hy]; omega)
        ⟨false, cutC_false.2 ⟨hmod _ (by omega) (by omega), u, hy, h2, h4⟩⟩
    induction m with
    | zero =>
      intro u h1 _
      have h2 : L.Bl u := hL.right i hi.2.1 hi.1 u h1
      exact ⟨h2, step u (by simp only [Fin.lt_def]; omega) h2⟩
    | succ m ih =>
      intro u h1 h2
      have h2' : (u : ℕ) < v := h2
      let x : Fin n := ⟨i + 1 + m, by omega⟩
      have hx : (x : ℕ) = i + 1 + m := rfl
      have h3 := (ih x hx (by simp only [Fin.lt_def, hx]; omega)).2 (by omega)
      have h4 : L.Bl u := .inr ⟨x, h3, by omega⟩
      exact ⟨h4, step u (by simp only [Fin.lt_def]; omega) h4⟩
  refine hL.free i v hi.1 hj.1 hij (fun x h1 h2 => ?_) hi.2.1 hj.2.1 hi.2.2.1.symm hj.2.2.1
  have h1' : (i : ℕ) < x := h1
  exact (hBl (x - (i + 1)) x (by omega) (by simp only [Fin.lt_def]; omega)).2 h2

variable (L) in
/-- **The layout as data for the target plan.** -/
noncomputable def target (hL : L.Fit) : TargetData n K where
  cutsIn := L.cutC
  glue := L.glueC
  block := Set.univ
  tg := L.tg
  ch₀ := fun _ => true
  apart := by
    rintro ⟨c, _ | _⟩ h h'
    · obtain ⟨-, x, h1, h2, h3⟩ := cutC_false.1 h
      obtain ⟨-, x', h4, h5⟩ := glueC_false.1 h'
      obtain rfl : x = x' := Fin.ext (by omega)
      exact h5.elim h3 fun h => h h2
    · exact (cutC_true.1 h).2.1 (glueC_true.1 h').2
  inside := by rintro c (h | h) <;> exact h.1
  both i h b := by
    have h1 : i ∈ d.kept ∧ ¬ L.Bl i := by by_contra h1; exact h ((tg_none hL).2 h1)
    exact goes_cut hL h1.1 h1.2 b
  tg_w i c h := goes_w hL (tg_iff.1 h)
  tg_x i j h _ := goes_x hL (tg_iff.1 h)
  tg_x' i j h := ⟨_, goes_x hL (tg_iff.1 h)⟩
  inj i i' τ h h' := (tg_iff.1 h).inj (tg_iff.1 h')
  rank := fun i => d.pos i
  rank_lt i j h := by
    have h := tg_iff.1 h
    have h1 := d.pos_nx h.2.1
    rw [h.2.2.1]; omega
  mid := L.mid
  mid_spec i j h1 h2 h3 h4 := by
    obtain ⟨h5, h6⟩ := facing_mid hL h1 h2 (tg_iff.1 h3) (tg_iff.1 h4)
    refine ⟨h5.1, h6, h5.2.1, fun u h7 h8 => ?_⟩
    rw [tg_none hL]
    rintro ⟨h9, h10⟩
    exact h5.2.2 u h7 h8 ⟨true, goes_cut hL h9 h10 _⟩

end Lay
end Pancake.FT.Adapt
