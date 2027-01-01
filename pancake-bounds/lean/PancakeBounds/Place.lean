import PancakeBounds.Mix

/-!
# Places with longer blocks

A *place* is a small part of the plan where some `x_i` send no arrow and are kept beside their neighbours in the target (`Place`). If the places
are far apart and no wall is near them, they can be used at the same time (`Fam`); everywhere else the plan is the one of
Qin, Sun and Wang, with pairs `y_i z_i` and exchanged pairs.
-/

namespace Pancake.FT
open Pancake.Rows
namespace Pos
variable {t : ℕ}

/-- the input without links; only the places of the pancakes matter here -/
abbrev bare (pos : Pos t) : Long.Line (Lt t) (3 * t) 1 := ⟨pos, ∅, fun _ h => h.elim⟩

/-- the links inside blocks: `y_i z_i` for the triples in `til`, and the links in `g` beside some `x_i` -/
def blockLinks (σ : Lt t → Bool) (g : Set (Ct t)) (til : Set (Fin t)) : Links (Lt t) :=
  {l | (∃ i, i ∈ til ∧ l = s(((i, 1), !σ (i, 1)), ((i, 2), σ (i, 2)))) ∨
    (∃ i, (i, true) ∈ g ∧ l = s(((i, 0), !σ (i, 0)), ((i, 1), σ (i, 1)))) ∨
    ∃ i j : Fin t, (j : ℕ) = i + 1 ∧ (j, false) ∈ g ∧ l = s(((i, 2), !σ (i, 2)), ((j, 0), σ (j, 0)))}

/-- a row of a place can be carried out. `p` are the earlier rows of the place and `q` the later ones. -/
inductive PRow (K m : ℕ) (pos : Pos t) (rem : Set (Fin t)) (pre : List (Fin t)) (q p : List (Long.LRow (Lt t))) :
    Long.LRow (Lt t) → Prop
  | one (v) : PRow K m pos rem pre q p [v]
  | pair (y z) (h : (pos y : ℕ) < pos z)
      (cut : ∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (pos.bare.row r') → b ∈ Long.lets p) :
      PRow K m pos rem pre q p [(z, true), (y, false)]
  | long (r : Long.LRow (Lt t)) {β : Type} (φ c : Lt t → β) (fr : Set (Lt t)) (L : List (Cut (Fin r.length)))
      (con : ∀ r' ∈ p, ∀ e f, s(e, f) ∈ contacts (pos.bare.row r') → φ e.1 = φ f.1)
      (conp : ∀ j ∈ pre, φ (j, 1) = φ (j, 2))
      (opn : ∀ b, (∃ r' ∈ p, ∃ f, s((b, false), f) ∈ contacts (pos.bare.row r')) → b ∉ Long.lets (p ++ [r]) →
        ∃ e, (pos b : ℕ) < pos e ∧ (pos e : ℕ) ≤ pos b + m ∧
        (e ∈ Long.lets (p ++ [r]) ∨ e.2 ≠ 0 ∧ e.1 ∈ pre) ∧ φ e = φ b ∧
        ∀ g, (pos b : ℕ) < pos g → (pos g : ℕ) < pos e → (g.2 = 0 ∧ g.1 ∉ rem) ∨ g ∈ Long.lets q)
      (stop : ∀ a ∈ r.map Prod.fst, a ∉ fr → ∃ e, (pos a : ℕ) < pos e ∧ (pos e : ℕ) ≤ pos a + m ∧
        (e ∈ Long.lets (p ++ [r]) ∨ e.2 ≠ 0 ∧ e.1 ∈ pre) ∧ φ e = c a ∧
        ∀ b, (pos a : ℕ) < pos b → (pos b : ℕ) < pos e → (b.2 = 0 ∧ b.1 ∉ rem) ∨ b ∈ Long.lets q)
      (one : ∀ a ∈ r.map Prod.fst, ∀ b ∈ r.map Prod.fst, a ∈ fr → b ∈ fr → a = b)
      (free : ∀ a ∈ r.map Prod.fst, a ∈ fr → ∀ e, (e ∈ Long.lets (p ++ [r]) ∨ e.2 ≠ 0 ∧ e.1 ∈ pre) →
        ¬ ((pos a : ℕ) < pos e ∧ (pos e : ℕ) ≤ pos a + K))
      (run : Run (List.finRange r.length) L)
      (face : ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 → (x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr) →
        (y.2 ≠ (r[y.1]).2 → (r[y.1]).1 ∉ fr) → Long.sCol φ c r x = Long.sCol φ c r y → Facing L x y) :
      PRow K m pos rem pre q p r

/-- **A place.** `rem` are the removed `x_i`, `g` the links kept beside some of them, `til` the triples whose `y_i`, `z_i` are cut by `rows`, and `pre` the
triples that are done before, as in the plan without places. -/
structure Place (K m : ℕ) (pos : Pos t) where
  rem : Set (Fin t)
  g : Set (Ct t)
  g_rem : ∀ i b, (i, b) ∈ g → i ∈ rem
  σ : Lt t → Bool
  til : Set (Fin t)
  pre : List (Fin t)
  rows : List (Long.LRow (Lt t))
  once : (Long.lets rows).Nodup
  nonempty : [] ∉ rows
  mem_rows : ∀ a : Lt t, a ∈ Long.lets rows ↔ (a.2 = 0 ∧ a.1 ∈ rem) ∨ (a.2 ≠ 0 ∧ a.1 ∈ til)
  g_til : ∀ i, (i, true) ∈ g → i ∈ til
  g_til' : ∀ i j : Fin t, (j : ℕ) = i + 1 → (j, false) ∈ g → i ∈ til
  pre_once : pre.Nodup
  pre_til : ∀ i ∈ pre, i ∉ til
  con : ∀ l, (∃ r ∈ rows, l ∈ contacts (pos.bare.row r)) ↔ l ∈ blockLinks σ g til
  new : ∀ r ∈ rows, ∀ l ∈ contacts (pos.bare.row r), ∀ a, l ≠ pos.bare.lk a
  self : ∀ i j k : Fin t, i ∈ til → i < j → (∀ u b, i < u → u < j → (u, b) ∈ g) → i ∉ rem → j ∉ rem →
    (j : ℕ) = k + 1 → (pos (k, 2) : ℕ) = pos (i, 0) + 1 → (pos (i, 1) : ℕ) = pos (j, 0) + 1 → False
  ok : ∀ p r q, rows = p ++ r :: q → PRow K m pos rem pre q p r

/-- the pancakes that matter for a place -/
def Place.core {K m : ℕ} {pos : Pos t} (p : Place K m pos) : Set (Lt t) := {a | a ∈ Long.lets p.rows ∨ a.1 ∈ p.pre}

/-- places that are far apart and far from the walls -/
structure Fam (K m : ℕ) (pos : Pos t) (κ : Type) where
  p : κ → Place K m pos
  far : ∀ c c', c ≠ c' → ∀ a ∈ (p c).core, ∀ a' ∈ (p c').core,
    (pos a : ℕ) + m < pos a' ∨ (pos a' : ℕ) + m < pos a
  far' : ∀ c c', c ≠ c' → ∀ a ∈ (p c).core, ∀ a' ∈ (p c').core, a.1 ≠ a'.1
  clean : ∀ c, ∀ a ∈ (p c).core, (a.1 : ℕ) % K ≠ 0 ∧ ∀ k, ¬ Wall K pos (a.1, k)

namespace Fam
variable {K m : ℕ} {pos : Pos t} {κ : Type} (F : Fam K m pos κ)

/-- `x_i` is removed by a place -/
def glu (i : Fin t) : Prop := ∃ c, i ∈ (F.p c).rem
def inT (i : Fin t) : Prop := ∃ c, i ∈ (F.p c).til
def inP (i : Fin t) : Prop := ∃ c, i ∈ (F.p c).pre
/-- `i` is the left member of an exchanged pair -/
def Xc (i : Fin t) : Prop :=
  Self K pos i ∧ ¬ Broken K pos i ∧ ¬ F.glu i ∧ (∀ j : Fin t, (j : ℕ) = i + 1 → ¬ F.glu j) ∧ ¬ F.inT i
/-- `j` is the right member of an exchanged pair -/
def XR (j : Fin t) : Prop := ∃ i : Fin t, (j : ℕ) = i + 1 ∧ F.Xc i

/-- all links kept beside some `x_i` -/
def g : Set (Ct t) := {c | (∃ k, c ∈ (F.p k).g) ∨ (c.2 = true ∧ F.Xc c.1) ∨ (c.2 = false ∧ F.XR c.1)}

/-- all removed `x_i` -/
def rem : Set (Fin t) := {i | F.glu i ∨ F.Xc i ∨ F.XR i}

open Classical in
/-- how the pancakes lie in the target -/
noncomputable def σ (a : Lt t) : Bool :=
  if h : ∃ c, a ∈ Long.lets (F.p c).rows then (F.p h.choose).σ a
  else if a.2 = 1 then decide (F.Xc a.1) else !decide (F.Xc a.1)

variable {F}

theorem own {c c' : κ} {a : Lt t} (h : a ∈ Long.lets (F.p c).rows) (h' : a ∈ Long.lets (F.p c').rows) : c = c' := by
  by_contra hne
  exact F.far' c c' hne a (.inl h) a (.inl h') rfl

theorem σ_eq {c : κ} {a : Lt t} (h : a ∈ Long.lets (F.p c).rows) : F.σ a = (F.p c).σ a := by
  have h' : ∃ c, a ∈ Long.lets (F.p c).rows := ⟨c, h⟩
  rw [σ, dite_eq_left h', own h'.choose_spec h]

open Classical in
theorem σ_out {a : Lt t} (h : ∀ c, a ∉ Long.lets (F.p c).rows) :
    F.σ a = if a.2 = 1 then decide (F.Xc a.1) else !decide (F.Xc a.1) := by
  rw [σ, dite_eq_right (by rintro ⟨c, h'⟩; exact h c h')]

theorem Xc.not_R {i : Fin t} (h : F.Xc i) : ¬ F.XR i := by
  rintro ⟨k, hk, h'⟩
  exact (show L K pos i from ⟨h.1, h.2.1⟩).not_R ⟨k, hk, h'.1, h'.2.1⟩

theorem XR.not_glu {i : Fin t} (h : F.XR i) : ¬ F.glu i := by
  obtain ⟨k, hk, h'⟩ := h
  exact h'.2.2.2.1 i hk

theorem mem_rem {c : κ} {i : Fin t} (h : i ∈ (F.p c).rem) : ((i, 0) : Lt t) ∈ Long.lets (F.p c).rows :=
  ((F.p c).mem_rows _).2 (.inl ⟨rfl, h⟩)
theorem mem_x {c : κ} {i : Fin t} {b : Bool} (h : (i, b) ∈ (F.p c).g) : ((i, 0) : Lt t) ∈ Long.lets (F.p c).rows :=
  mem_rem ((F.p c).g_rem _ _ h)
theorem mem_til {c : κ} {i : Fin t} {k : Fin 3} (hk : k ≠ 0) (h : i ∈ (F.p c).til) : ((i, k) : Lt t) ∈ Long.lets (F.p c).rows :=
  ((F.p c).mem_rows _).2 (.inr ⟨hk, h⟩)
theorem til_of {c : κ} {i : Fin t} {k : Fin 3} (hk : k ≠ 0) (h : ((i, k) : Lt t) ∈ Long.lets (F.p c).rows) : i ∈ (F.p c).til := by
  rcases ((F.p c).mem_rows _).1 h with h | h
  · exact absurd h.1 hk
  · exact h.2
theorem x_of {c : κ} {i : Fin t} (h : ((i, 0) : Lt t) ∈ Long.lets (F.p c).rows) : i ∈ (F.p c).rem := by
  rcases ((F.p c).mem_rows _).1 h with h | h
  · exact h.2
  · exact absurd rfl h.1

theorem wall {c : κ} {a : Lt t} (h : a ∈ Long.lets (F.p c).rows) : ¬ Wall K pos a := (F.clean c a (.inl h)).2 a.2
theorem not_broken {c : κ} {i : Fin t} (h : i ∈ (F.p c).til) : ¬ Broken K pos i := by
  have h' := (F.clean c _ (.inl (mem_til (k := 1) (by simp) h))).2
  rintro (h1 | h1)
  · exact h' _ h1
  · exact h' _ h1
theorem not_broken' {c : κ} {i : Fin t} (h : i ∈ (F.p c).pre) : ¬ Broken K pos i := by
  have h' := (F.clean c (i, 0) (.inr h)).2
  rintro (h1 | h1)
  · exact h' _ h1
  · exact h' _ h1

theorem pos_nx {a : Lt t} (h : ¬ Wall K pos a) : (pos (pos.bare.nx a) : ℕ) = pos a + 1 := by
  obtain ⟨b, hb⟩ := exists_next fun h' => h (Or.inl h')
  rw [pos.bare.nx_eq (b := b) hb, hb]

/-- an upper end inside a block comes after a cut of the same place -/
theorem upper {c : κ} {e : Lt t} {f} (h : s((e, false), f) ∈ blockLinks (F.p c).σ (F.p c).g (F.p c).til) :
    ∃ a ∈ Long.lets (F.p c).rows, (pos e : ℕ) = pos a + 1 := by
  obtain ⟨r, hr, h⟩ := ((F.p c).con _).2 h
  obtain ⟨a, ha, h | h⟩ := pos.bare.contact_end h
  · simp at h
  · have ha' : a ∈ Long.lets (F.p c).rows := Long.mem_lets.2 ⟨r, hr, ha⟩
    have h1 : e = pos.bare.nx a := congrArg Prod.fst h
    exact ⟨a, ha', by rw [h1, pos_nx (wall ha')]⟩

theorem no_arrow {c : κ} {e : Lt t} {f} (h : s((e, false), f) ∈ blockLinks (F.p c).σ (F.p c).g (F.p c).til) {i : Fin t}
    (hi : i ∉ F.rem) (he : (pos e : ℕ) = pos (i, 0) + 1) : False := by
  obtain ⟨a, ha, h1⟩ := upper h
  obtain rfl : a = (i, 0) := pos.injective (Fin.ext (by omega))
  exact hi (.inl ⟨c, x_of ha⟩)

theorem free_x {i : Fin t} (hi : i ∉ F.rem) : ¬ F.glu i ∧ ¬ F.Xc i ∧ ¬ F.XR i :=
  ⟨fun h => hi (.inl h), fun h => hi (.inr (.inl h)), fun h => hi (.inr (.inr h))⟩

theorem to_y {i j : Fin t} (h : Q K pos i (.w (j, true))) (hj : F.Xc j) : F.XR i := by
  obtain ⟨⟨j', h1, h2, h3⟩, h4⟩ := id hj
  obtain rfl := h.inj h3
  exact ⟨j, h1, hj⟩
theorem to_z {i j : Fin t} (h : Q K pos i (.w (j, false))) (hj : F.XR j) : F.Xc i := by
  obtain ⟨k, hk, hX⟩ := hj
  obtain ⟨⟨j', h1, h2, h3⟩, h4⟩ := id hX
  obtain rfl : j' = j := Fin.ext (by omega)
  obtain rfl := h.inj h2
  exact hX

variable (F) in
/-- the plan with all places -/
noncomputable def mix : Mix K pos where
  g := F.g
  rem := F.rem
  g_rem := by
    rintro i b (⟨c, h⟩ | ⟨-, h⟩ | ⟨-, h⟩)
    exacts [.inl ⟨c, (F.p c).g_rem _ _ h⟩, .inr (.inl h), .inr (.inr h)]
  σ := F.σ
  g_mod := by
    rintro ⟨i, b⟩ (⟨c, h⟩ | ⟨-, h⟩ | ⟨-, k, hk, h⟩)
    · exact (F.clean c _ (.inl (mem_x h))).1
    · exact (show L K pos i from ⟨h.1, h.2.1⟩).mod
    · exact (show R K pos i from ⟨k, hk, h.1, h.2.1⟩).mod
  rem_wall := by
    rintro i (⟨c, h⟩ | h | ⟨k, hk, h⟩)
    · exact (F.clean c _ (.inl (mem_rem h))).2 0
    · obtain ⟨j, _, h, _⟩ := h.1; exact h.2.1
    · obtain ⟨j, hj, _, h⟩ := h.1
      obtain rfl : j = i := Fin.ext (by omega)
      exact h.2.1
  arrow_w := by
    rintro i ⟨j, b⟩ h hi (⟨c, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩)
    · have h0 := mod_pos h.2.2.1
      simp only [Tg.owner] at h0
      cases b
      · obtain ⟨k, hk⟩ : ∃ k : Fin t, (j : ℕ) = k + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
        have e : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = k := Fin.ext (by simp; omega)
        have h1 : (pos (k, 2) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk, sw, e] using h.2.2.2
        have l1 : s(((k, 2), !(F.p c).σ (k, 2)), ((j, 0), (F.p c).σ (j, 0))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inr (.inr ⟨k, j, hk, hc, rfl⟩)
        have l2 : s(((k, 2), (F.p c).σ (k, 2)), ((k, 1), !(F.p c).σ (k, 1))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inl ⟨k, (F.p c).g_til' k j hk hc, Sym2.eq_swap⟩
        cases hs : (F.p c).σ (k, 2) <;> rw [hs] at l1 l2
        · exact no_arrow l2 hi h1
        · exact no_arrow l1 hi h1
      · have h1 : (pos (j, 1) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk, sw] using h.2.2.2
        have l1 : s(((j, 1), (F.p c).σ (j, 1)), ((j, 0), !(F.p c).σ (j, 0))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inr (.inl ⟨j, hc, Sym2.eq_swap⟩)
        have l2 : s(((j, 1), !(F.p c).σ (j, 1)), ((j, 2), (F.p c).σ (j, 2))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inl ⟨j, (F.p c).g_til j hc, rfl⟩
        cases hs : (F.p c).σ (j, 1) <;> rw [hs] at l1 l2
        · exact no_arrow l1 hi h1
        · exact no_arrow l2 hi h1
    · exact (free_x hi).2.2 (to_y h hc)
    · exact (free_x hi).2.1 (to_z h hc)
  arrow_y := by
    intro i j h hi
    have h1 : (pos (j, 1) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk, sw] using h.2.2.2
    by_cases hc : ∃ c, ((j, 1) : Lt t) ∈ Long.lets (F.p c).rows
    · obtain ⟨c, hc⟩ := hc
      rw [σ_eq hc]
      have l2 : s(((j, 1), !(F.p c).σ (j, 1)), ((j, 2), (F.p c).σ (j, 2))) ∈
        blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inl ⟨j, til_of (by simp) hc, rfl⟩
      cases hs : (F.p c).σ (j, 1)
      · rfl
      · rw [hs] at l2; exact (no_arrow l2 hi h1).elim
    · rw [σ_out fun c h => hc ⟨c, h⟩]
      have : ¬ F.Xc j := fun h' => (free_x hi).2.2 (to_y h h')
      simp [this]
  arrow_z := by
    intro i j k h hi hk
    have e : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = k := Fin.ext (by simp; omega)
    have h1 : (pos (k, 2) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk, sw, e] using h.2.2.2
    by_cases hc : ∃ c, ((k, 2) : Lt t) ∈ Long.lets (F.p c).rows
    · obtain ⟨c, hc⟩ := hc
      rw [σ_eq hc]
      have l2 : s(((k, 2), (F.p c).σ (k, 2)), ((k, 1), !(F.p c).σ (k, 1))) ∈
        blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inl ⟨k, til_of (by simp) hc, Sym2.eq_swap⟩
      cases hs : (F.p c).σ (k, 2)
      · rw [hs] at l2; exact (no_arrow l2 hi h1).elim
      · rfl
    · rw [σ_out fun c h => hc ⟨c, h⟩]
      have : ¬ F.Xc k := fun h' => (free_x hi).2.1 (to_z h ⟨k, hk, h'⟩)
      simp [this]
  arrow_x := by
    intro i j h hi hg
    have h1 : (pos (j, 0) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk] using h.2.2.2
    by_cases hc : F.glu j
    · obtain ⟨c, hc⟩ := hc
      rw [σ_eq (mem_rem hc)] at hg
      have hg : (j, (F.p c).σ (j, 0)) ∈ (F.p c).g := by
        rcases hg with ⟨c', h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
        · rwa [own (mem_x h') (mem_rem hc)] at h'
        · exact absurd ⟨c, hc⟩ h'.2.2.1
        · exact absurd ⟨c, hc⟩ h'.not_glu
      have h0 := mod_pos (F.clean c _ (.inl (mem_rem hc))).1
      simp only at h0
      cases hs : (F.p c).σ (j, 0) <;> rw [hs] at hg
      · have l1 : s(((j, 0), (F.p c).σ (j, 0)), ((⟨j - 1, by omega⟩, 2), !(F.p c).σ (⟨j - 1, by omega⟩, 2))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til :=
          .inr (.inr ⟨⟨j - 1, by omega⟩, j, by simp; omega, hg, Sym2.eq_swap⟩)
        rw [hs] at l1
        exact no_arrow l1 hi h1
      · have l1 : s(((j, 0), !(F.p c).σ (j, 0)), ((j, 1), (F.p c).σ (j, 1))) ∈
          blockLinks (F.p c).σ (F.p c).g (F.p c).til := .inr (.inl ⟨j, hg, rfl⟩)
        rw [hs] at l1
        exact no_arrow l1 hi h1
    · rw [σ_out fun c h => hc ⟨c, x_of h⟩] at hg
      rcases hg with ⟨c', h'⟩ | ⟨h2, h'⟩ | ⟨h2, h'⟩
      · exact hc ⟨c', (F.p c').g_rem _ _ h'⟩
      · simp [show F.Xc j from h'] at h2
      · have : F.Xc j := by simpa using h2
        exact this.not_R h'
  facing := by
    intro i j hij hK hi hj hS h h'
    have h0 := mod_pos h.2.2.1
    simp only [Tg.owner] at h0
    obtain ⟨k, hk⟩ : ∃ k : Fin t, (j : ℕ) = k + 1 := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
    have e : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = k := Fin.ext (by simp; omega)
    have p1 : (pos (k, 2) : ℕ) = pos (i, 0) + 1 := by simpa [Tg.pk, sw, e] using h.2.2.2
    have p2 : (pos (i, 1) : ℕ) = pos (j, 0) + 1 := by simpa [Tg.pk, sw] using h'.2.2.2
    by_contra hc
    push Not at hc
    have ui : ∀ c, i ∉ (F.p c).rem := fun c hb => hi (.inl ⟨c, hb⟩)
    have uj : ∀ c, j ∉ (F.p c).rem := fun c hb => hj (.inl ⟨c, hb⟩)
    by_cases h1 : (j : ℕ) = i + 1
    · have hs : Self K pos i := ⟨j, h1, h, h'⟩
      have hT : F.inT i := by
        by_contra hT
        refine (free_x hi).2.1 ⟨hs, fun hb => hS ⟨hs, hb⟩, (free_x hi).1, fun j' hj' => ?_, hT⟩
        obtain rfl : j' = j := Fin.ext (by omega)
        exact (free_x hj).1
      obtain ⟨c, hT⟩ := hT
      exact (F.p c).self i j k hT hij (fun u b h2 h3 => by
        have : (i : ℕ) < u := h2
        have : (u : ℕ) < j := h3
        omega) (ui c) (uj c) hk p1 p2
    · have h2 : (i : ℕ) < j := hij
      -- all `x` between are glued by one place
      have pl : ∀ u : Fin t, i < u → u < j → ∀ b, ∃ c, (u, b) ∈ (F.p c).g := by
        intro u h3 h4 b
        have hu : F.glu u := by
          rcases hc u true h3 h4 with ⟨c, h5⟩ | ⟨-, h5⟩ | ⟨h5, -⟩
          · exact ⟨c, (F.p c).g_rem _ _ h5⟩
          · rcases hc u false h3 h4 with ⟨c, h6⟩ | ⟨h6, -⟩ | ⟨-, h6⟩
            · exact ⟨c, (F.p c).g_rem _ _ h6⟩
            · simp at h6
            · exact absurd h6 h5.not_R
          · simp at h5
        rcases hc u b h3 h4 with h5 | ⟨-, h5⟩ | ⟨-, h5⟩
        · exact h5
        · exact absurd hu h5.2.2.1
        · exact absurd hu h5.not_glu
      obtain ⟨c, hc1⟩ := pl ⟨i + 1, by omega⟩ (Fin.lt_def.2 (by simp)) (Fin.lt_def.2 (by simp; omega)) false
      have all : ∀ n : ℕ, ∀ u : Fin t, (u : ℕ) = i + 1 + n → u < j → ∀ b, (u, b) ∈ (F.p c).g := by
        intro n
        induction n with
        | zero =>
          intro u hu h3 b
          obtain ⟨c', h4⟩ := pl u (Fin.lt_def.2 (by omega)) h3 b
          have hu' : u = ⟨i + 1, by omega⟩ := Fin.ext (by simpa using hu)
          rw [hu'] at h4 ⊢
          rwa [own (mem_x h4) (mem_x hc1)] at h4
        | succ n ih =>
          intro u hu h3 b
          have h3' : (u : ℕ) < j := h3
          have h5 := ih ⟨i + 1 + n, by omega⟩ rfl (Fin.lt_def.2 (by simp; omega)) true
          have h6 := (F.p c).g_til _ h5
          obtain ⟨c', h4⟩ := pl u (Fin.lt_def.2 (by omega)) h3 false
          have h7 := (F.p c').g_til' ⟨i + 1 + n, by omega⟩ u (by simp; omega) h4
          have h8 := own (mem_til (k := 1) (by simp) h7) (mem_til (k := 1) (by simp) h6)
          obtain ⟨c'', h9⟩ := pl u (Fin.lt_def.2 (by omega)) h3 b
          rwa [own (mem_x h9) (mem_x h4), h8] at h9
      refine (F.p c).self i j k ((F.p c).g_til' i ⟨i + 1, by omega⟩ rfl hc1) hij (fun u b h3 h4 => ?_) (ui c) (uj c) hk p1 p2
      have h3' : (i : ℕ) < u := h3
      exact all (u - (i + 1)) u (by omega) h4 b
end Fam
end Pos
end Pancake.FT
