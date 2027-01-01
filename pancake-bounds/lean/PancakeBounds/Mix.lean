import PancakeBounds.LongInput
import PancakeBounds.PlanMain

/-!
# Plans with longer blocks

The plan of Qin, Sun and Wang (arXiv 2612.29200) keeps the blocks `y_i z_i` of the target. Here more links of the target are
kept: `g` is a set of cuts beside pancakes `x_i`. These `x_i`, and perhaps some others, are *removed*: they send no arrow.
`mix_bound`: the plan needs at most `4 t + (removed x's) - (links in g)` flips, up to small terms, if the rows of the
first half exist (`Long.Ops`).
-/

namespace Pancake.FT
open Pancake.Rows
namespace Pos
variable {t : ℕ}

/-- links beside the `x_i` that are kept in the target, and how the pancakes lie in the target -/
structure Mix (K : ℕ) (pos : Pos t) where
  g : Set (Ct t)
  /-- the removed `x_i` -/
  rem : Set (Fin t)
  g_rem : ∀ i b, (i, b) ∈ g → i ∈ rem
  /-- `σ a = false`: the upper end of `a` in the input is the left end in the target -/
  σ : Lt t → Bool
  g_mod : ∀ c ∈ g, (c.1 : ℕ) % K ≠ 0
  rem_wall : ∀ i ∈ rem, ¬ Wall K pos (i, 0)
  arrow_w : ∀ i c, Q K pos i (.w c) → i ∉ rem → c ∉ g
  arrow_y : ∀ i j, Q K pos i (.w (j, true)) → i ∉ rem → σ (j, 1) = false
  arrow_z : ∀ i j k : Fin t, Q K pos i (.w (j, false)) → i ∉ rem → (j : ℕ) = k + 1 → σ (k, 2) = true
  arrow_x : ∀ i j, Q K pos i (.x j) → i ∉ rem → (j, σ (j, 0)) ∉ g
  facing : ∀ i j : Fin t, i < j → (i : ℕ) / K = j / K → i ∉ rem → j ∉ rem →
    ¬ (Self K pos i ∧ Broken K pos i) → Q K pos i (.w (j, false)) → Q K pos j (.w (i, true)) → ∃ u b, i < u ∧ u < j ∧ (u, b) ∉ g

namespace Mix
variable {K : ℕ} {pos : Pos t} (m : Mix K pos)

/-- `x_i` sends an arrow to `τ` -/
def A (i : Fin t) (τ : Tg t) : Prop := Q K pos i τ ∧ i ∉ m.rem ∧ ¬ (Self K pos i ∧ Broken K pos i)
/-- `x_i` is removed -/
def Gl (i : Fin t) : Prop := i ∈ m.rem

open Classical in
noncomputable def ar (i : Fin t) : Option (Tg t) := if h : ∃ τ, m.A i τ then some h.choose else none

def Fc (i j : Fin t) : Prop :=
  i < j ∧ (i : ℕ) / K = j / K ∧ m.ar i = some (.w (j, false)) ∧ m.ar j = some (.w (i, true))

open Classical in
noncomputable def tg (X : Finset (Fin t)) (i : Fin t) : Option (Tg t) :=
  if i ∈ X ∨ ∃ j ∈ X, m.Fc i j then none else m.ar i

open Classical in
/-- the first `x` behind `x_i` with a cut beside it -/
noncomputable def mid (i : Fin t) : Fin t :=
  if h : (Finset.univ.filter fun v => i < v ∧ ∃ b, (v, b) ∉ m.g).Nonempty then Finset.min' _ h else i

variable {m}

theorem ar_iff {i : Fin t} {τ : Tg t} : m.ar i = some τ ↔ m.A i τ := by
  unfold ar
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun g => h.choose_spec.1.unique g.1⟩
  · simp only [false_iff]; exact fun g => h ⟨τ, g⟩

theorem tg_iff {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} :
    m.tg X i = some τ ↔ m.A i τ ∧ i ∉ X ∧ ∀ j ∈ X, ¬ m.Fc i j := by
  unfold tg
  split_ifs with h
  · simp only [false_iff]
    rintro ⟨_, h1, h2⟩
    rcases h with h | ⟨j, h, h'⟩
    · exact h1 h
    · exact h2 j h h'
  · push Not at h
    rw [ar_iff]
    exact ⟨fun g => ⟨g, h⟩, fun g => g.1⟩

theorem tg_Q {X : Finset (Fin t)} {i : Fin t} {τ : Tg t} (h : m.tg X i = some τ) : Q K pos i τ := (tg_iff.1 h).1.1

theorem tg_none {X : Finset (Fin t)} {i : Fin t} (h : m.Gl i) : m.tg X i = none := by
  by_contra hc
  obtain ⟨τ, hc⟩ := Option.ne_none_iff_exists'.1 hc
  exact (tg_iff.1 hc).1.2.1 h

theorem mid_of {i u : Fin t} {b : Bool} (h : i < u) (hb : (u, b) ∉ m.g) :
    i < m.mid i ∧ m.mid i ≤ u ∧ (∃ b, (m.mid i, b) ∉ m.g) ∧ ∀ v, i < v → v < m.mid i → ∀ b, (v, b) ∈ m.g := by
  classical
  have hu : u ∈ Finset.univ.filter fun v => i < v ∧ ∃ b, (v, b) ∉ m.g :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h, b, hb⟩
  have hne : (Finset.univ.filter fun v => i < v ∧ ∃ b, (v, b) ∉ m.g).Nonempty := ⟨u, hu⟩
  have e : m.mid i = Finset.min' _ hne := by rw [mid, dite_eq_left hne]
  have h1 := Finset.min'_mem _ hne
  rw [← e, Finset.mem_filter] at h1
  refine ⟨h1.2.1, e ▸ Finset.min'_le _ _ hu, h1.2.2, fun v h2 h3 b => ?_⟩
  by_contra h4
  have h5 : v ∈ Finset.univ.filter fun v => i < v ∧ ∃ b, (v, b) ∉ m.g :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, b, h4⟩
  have := Finset.min'_le _ v h5
  rw [← e] at this
  exact absurd h3 (not_lt.2 this)

variable (m)
/-- the data for the second half -/
noncomputable abbrev target (X : Finset (Fin t)) : TargetData t K where
  cutsIn := {c | (c.1 : ℕ) % K ≠ 0 ∧ c ∉ m.g}
  glue := m.g
  block := {i | ¬ Broken K pos i}
  tg := m.tg X
  ch₀ i := !m.σ (i, 0)
  apart := fun c h => h.2
  inside := by
    rintro c (h | h)
    · exact h.1
    · exact m.g_mod c h
  both := fun i hi b => by
    obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 hi
    exact ⟨(tg_Q h).1, fun hg => (tg_iff.1 h).1.2.1 (m.g_rem _ _ hg)⟩
  tg_w := fun i c h => ⟨(tg_Q h).2.2.1, m.arrow_w i c (tg_Q h) (tg_iff.1 h).1.2.1⟩
  tg_x := fun i j h _ => by
    refine ⟨(tg_Q h).2.2.1, ?_⟩
    have := m.arrow_x i j (tg_Q h) (tg_iff.1 h).1.2.1
    rwa [Bool.not_not]
  tg_x' := fun i j h => ⟨m.σ (j, 0), (tg_Q h).2.2.1, m.arrow_x i j (tg_Q h) (tg_iff.1 h).1.2.1⟩
  inj := fun i i' τ h h' => (tg_Q h).inj (tg_Q h')
  rank := fun i => pos (i, 0)
  rank_lt := fun i j h => by have := (tg_Q h).2.2.2; simp only [Tg.pk] at this; omega
  mid := m.mid
  mid_spec := fun i j hij hK h h' => by
    obtain ⟨u, b, h1, h2, h3⟩ := m.facing i j hij hK (tg_iff.1 h).1.2.1 (tg_iff.1 h').1.2.1 (tg_iff.1 h).1.2.2 (tg_Q h) (tg_Q h')
    obtain ⟨h4, h5, ⟨b', h6⟩, h7⟩ := mid_of (m := m) h1 h3
    have h8 : m.mid i < j := h5.trans_lt h2
    refine ⟨h4, h8, ⟨b', mod_between (i := i) (j := j) (by exact h4) (by exact h8.le) hK, h6⟩, fun v h9 h10 => ?_⟩
    exact tg_none (m.g_rem _ true (h7 v h9 h10 true))

/-- the pancakes whose link to the next one is used -/
def Kept (X : Finset (Fin t)) (a : Lt t) : Prop :=
  if a.2 = 0 then m.tg X a.1 ≠ none ∨ m.Gl a.1 else ¬ Broken K pos a.1
/-- the pancakes whose link to the next one is cut -/
def Cut (a : Lt t) : Prop := if a.2 = 0 then m.Gl a.1 else ¬ Broken K pos a.1

variable {m}
theorem kept_zero {X : Finset (Fin t)} {i : Fin t} : m.Kept X (i, 0) ↔ m.tg X i ≠ none ∨ m.Gl i := by simp [Kept]
theorem kept_one {X : Finset (Fin t)} {i : Fin t} : m.Kept X (i, 1) ↔ ¬ Broken K pos i := by simp [Kept]
theorem kept_two {X : Finset (Fin t)} {i : Fin t} : m.Kept X (i, 2) ↔ ¬ Broken K pos i := by simp [Kept]
theorem Cut.kept {X : Finset (Fin t)} {a : Lt t} (h : m.Cut a) : m.Kept X a := by
  unfold Cut at h; unfold Kept
  split_ifs at h ⊢
  · exact .inr h
  · exact h

theorem Kept.wall {X : Finset (Fin t)} {a : Lt t} (h : m.Kept X a) : ¬ Wall K pos a := by
  obtain ⟨i, k⟩ := a
  fin_cases k
  · rcases kept_zero.1 h with h | h
    · obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 h
      exact (tg_Q h).2.1
    · exact m.rem_wall _ h
  · exact fun w => kept_one.1 h (Or.inl w)
  · exact fun w => kept_two.1 h (Or.inr w)

variable (m)
/-- the input, as a line with walls -/
abbrev line (X : Finset (Fin t)) : Long.Line (Lt t) (3 * t) K where
  pos := pos
  kept := {a | m.Kept X a}
  inside := fun a ha => by
    have hw : ¬ Wall K pos a := Kept.wall ha
    obtain ⟨b, hb⟩ := exists_next fun h => hw (Or.inl h)
    refine ⟨b, hb, ?_⟩
    rw [hb, Nat.succ_div, ite_eq_right fun h => hw (Or.inr h), add_zero]

/-- the links that are kept in the target, in the notation of the input -/
def EL : Links (Lt t) := {l | (∃ i, ¬ Broken K pos i ∧ l = s(((i, 1), !m.σ (i, 1)), ((i, 2), m.σ (i, 2)))) ∨
  (∃ i, (i, true) ∈ m.g ∧ l = s(((i, 0), !m.σ (i, 0)), ((i, 1), m.σ (i, 1)))) ∨
  ∃ i j : Fin t, (j : ℕ) = i + 1 ∧ (j, false) ∈ m.g ∧ l = s(((i, 2), !m.σ (i, 2)), ((j, 0), m.σ (j, 0)))}

/-- how the pancakes lie in the target -/
def sg (ch : Fin t → Bool) (a : Lt t) : Bool := if a.2 = 0 then !ch a.1 else m.σ a

variable {m} {ch : Fin t → Bool} {X : Finset (Fin t)}

theorem tw_cut_true (i : Fin t) : Sym2.map (tw (m.sg ch)) (cutL (i, true)) =
    s(((i, 0), !m.sg ch (i, 0)), ((i, 1), m.sg ch (i, 1))) := by
  rw [Sym2.eq_swap]; simp [tw, cutL, sw, sx]
theorem tw_cut_false {i j : Fin t} (h : (j : ℕ) = i + 1) : Sym2.map (tw (m.sg ch)) (cutL (j, false)) =
    s(((i, 2), !m.sg ch (i, 2)), ((j, 0), m.sg ch (j, 0))) := by
  have : (⟨(j : ℕ) - 1, by omega⟩ : Fin t) = i := Fin.ext (by simp; omega)
  simp [tw, cutL, sw, sx, this]
theorem tw_yz (i : Fin t) : Sym2.map (tw (m.sg ch)) s(((i, 1), true), ((i, 2), false)) =
    s(((i, 1), !m.sg ch (i, 1)), ((i, 2), m.sg ch (i, 2))) := by simp [tw]

theorem tw_arrow {i : Fin t} {τ : Tg t} (h : m.A i τ) :
    Sym2.map (tw (m.sg ch)) (arrow ch i τ) = s(((i, 0), true), (τ.pk, false)) := by
  have h1 : tw (m.sg ch) (sx (i, ch i)) = ((i, 0), true) := by simp [tw, sg, sx]
  have h2 : tw (m.sg ch) (tslot ch τ) = (τ.pk, false) := by
    rcases τ with ⟨j, _ | _⟩ | j
    · have h0 := mod_pos h.1.2.2.1
      simp only [Tg.owner] at h0
      have h4 := m.arrow_z i j ⟨j - 1, by omega⟩ h.1 h.2.1 (by simp; omega)
      simp [tw, sg, tslot, sw, Tg.pk, h4]
    · have h4 := m.arrow_y i j h.1 h.2.1
      simp [tw, sg, tslot, sw, Tg.pk, h4]
    · simp [tw, sg, tslot, sx, Tg.pk]
  rw [arrow, Sym2.map_mk, h1, h2]

theorem twL_F {ι : Type} (o : Long.Ops (m.line X) ι) (ho : ∀ a, (∃ i, a ∈ Long.lets (o.rows i)) ↔ m.Cut a) :
    twL (m.sg ch) ((m.target X).F ch) = o.F := by
  ext l
  constructor
  · rintro ⟨_, ⟨i, τ, h, rfl⟩, rfl⟩
    have h1 := (tg_iff.1 h).1
    refine ⟨(i, 0), kept_zero.2 (.inl (by rw [show m.tg X i = _ from h]; simp)), fun j hj => ?_, ?_⟩
    · exact h1.2.1 (show m.Gl i by simpa [Cut] using (ho _).1 ⟨j, hj⟩)
    · rw [tw_arrow h1, Long.Line.lk, Long.Line.nx_eq (d := m.line X) (b := τ.pk) h1.1.2.2.2]
  · rintro ⟨⟨i, k⟩, h, hx, rfl⟩
    have hx : ¬ m.Cut (i, k) := fun h => by obtain ⟨j, hj⟩ := (ho _).2 h; exact hx j hj
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · have hg : ¬ m.Gl i := by simpa [Cut] using hx
      obtain ⟨τ, h⟩ := Option.ne_none_iff_exists'.1 ((kept_zero.1 h).resolve_right hg)
      have h1 := (tg_iff.1 h).1
      refine ⟨_, ⟨i, τ, h, rfl⟩, ?_⟩
      rw [tw_arrow h1, Long.Line.lk, Long.Line.nx_eq (d := m.line X) (b := τ.pk) h1.1.2.2.2]
    · exact absurd (by simpa [Cut] using (kept_one (m := m) (X := X)).1 h) hx
    · exact absurd (by simpa [Cut] using (kept_two (m := m) (X := X)).1 h) hx

theorem twL_E (hch : ∀ i, (m.target X).tg i = none → ch i = (m.target X).ch₀ i) :
    twL (m.sg ch) (m.target X).E = m.EL := by
  have c1 : ∀ i, m.Gl i → m.sg ch (i, 0) = m.σ (i, 0) := fun i h => by
    simp [sg, hch i (tg_none h)]
  ext l
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, h, rfl⟩ | ⟨i, h, rfl⟩, rfl⟩
    · cases b
      · have h0 := mod_pos (m.g_mod _ h)
        simp only at h0
        have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin t) + 1 := by simp; omega
        refine .inr (.inr ⟨_, i, h1, h, ?_⟩)
        rw [tw_cut_false h1, c1 i (m.g_rem _ _ h)]; simp [sg]
      · refine .inr (.inl ⟨i, h, ?_⟩)
        rw [tw_cut_true, c1 i (m.g_rem _ _ h)]; simp [sg]
    · refine .inl ⟨i, h, ?_⟩
      rw [tw_yz]; simp [sg]
  · rintro (⟨i, h, rfl⟩ | ⟨i, h, rfl⟩ | ⟨i, j, h1, h, rfl⟩)
    · refine ⟨_, .inr ⟨i, h, rfl⟩, ?_⟩
      rw [tw_yz]; simp [sg]
    · refine ⟨_, .inl ⟨(i, true), h, rfl⟩, ?_⟩
      rw [tw_cut_true, c1 i (m.g_rem _ _ h)]; simp [sg]
    · refine ⟨_, .inl ⟨(j, false), h, rfl⟩, ?_⟩
      rw [tw_cut_false h1, c1 j (m.g_rem _ _ h)]; simp [sg]

/-! ### Counting -/

theorem card_arrows (hK : 0 < K) (X : Finset (Fin t)) :
    {i | ¬ m.Kept X (i, 0)}.ncard ≤ 13 * (t / K + 1) + 2 * X.card := by
  have h1 := card_V (t := t) hK
  have h2 : {i | Wall K pos (i, 0)}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (a : Lt t) => a = (i, 0)) (fun i h => ⟨_, h, rfl⟩)
      fun a b i _ _ h h' => congrArg Prod.fst (h.symm.trans h')).trans (card_wall hK)
  have h3 : {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}.ncard ≤ 4 * (t / K + 1) :=
    (card_rel (Set.toFinite _) (fun i (b : Lt t) => (pos b : ℕ) = pos (i, 0) + 1)
      (fun i h => h.elim fun b h => ⟨b, h.2, h.1⟩) fun a b i _ _ h h' => congrArg Prod.fst
        (pos.injective (Fin.ext (by omega : (pos (a, 0) : ℕ) = pos (b, 0))))).trans (card_shut hK)
  have h4 := card_broken (pos := pos) hK
  have h5 : (X : Set (Fin t)).ncard = X.card := Set.ncard_coe_finset X
  have h6 : {i | ∃ j ∈ X, m.Fc i j}.ncard ≤ (X : Set (Fin t)).ncard :=
    card_rel (Set.toFinite _) (fun i j => m.Fc i j) (fun i ⟨j, h, h'⟩ => ⟨j, h, h'⟩)
      fun a b j _ _ h h' => by simpa using h.2.2.2.symm.trans h'.2.2.2
  have hs : {i | ¬ m.Kept X (i, 0)} ⊆ {i : Fin t | K ∣ (i : ℕ)} ∪ ({i | Wall K pos (i, 0)} ∪
      ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪ ({i | Broken K pos i} ∪
      ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, m.Fc i j})))) := by
    intro i hi
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_exists, not_and] at hc hi
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    rw [kept_zero, not_or, not_not] at hi
    obtain ⟨d1, d2⟩ := hi
    obtain ⟨b, hb⟩ := exists_next fun h => c2 (Or.inl h)
    obtain ⟨τ, hτ⟩ := exists_Q c1 c2 hb (c3 b hb)
    have : m.tg X i = some τ := tg_iff.2 ⟨⟨hτ, d2, fun h => c4 h.2⟩, c5, c6⟩
    rw [d1] at this; simp at this
  refine (Set.ncard_le_ncard hs (Set.toFinite _)).trans ?_
  have u1 := Set.ncard_union_le (X : Set (Fin t)) {i | ∃ j ∈ X, m.Fc i j}
  have u2 := Set.ncard_union_le {i | Broken K pos i} ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, m.Fc i j})
  have u3 := Set.ncard_union_le {i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b}
    ({i | Broken K pos i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, m.Fc i j}))
  have u4 := Set.ncard_union_le {i | Wall K pos (i, 0)}
    ({i : Fin t | ∃ b, (pos b : ℕ) = pos (i, 0) + 1 ∧ Shut K b} ∪
    ({i | Broken K pos i} ∪ ((X : Set (Fin t)) ∪ {i | ∃ j ∈ X, m.Fc i j})))
  refine (Set.ncard_union_le _ _).trans ?_
  omega

theorem card_E : t + m.g.ncard ≤ m.EL.ncard + {i | Broken K pos i}.ncard := by
  let R : Fin t ⊕ Ct t → Sym2 (End (Lt t)) → Prop := fun x l => match x with
    | .inl i => l = s(((i, 1), !m.σ (i, 1)), ((i, 2), m.σ (i, 2)))
    | .inr (i, true) => l = s(((i, 0), !m.σ (i, 0)), ((i, 1), m.σ (i, 1)))
    | .inr (i, false) => ∃ j : Fin t, (i : ℕ) = j + 1 ∧ l = s(((j, 2), !m.σ (j, 2)), ((i, 0), m.σ (i, 0)))
  have h1 : (Sum.inl '' {i | ¬ Broken K pos i} ∪ Sum.inr '' m.g).ncard ≤ m.EL.ncard := by
    refine card_rel (Set.toFinite _) R ?_ ?_
    · rintro _ (⟨i, h, rfl⟩ | ⟨⟨i, _ | _⟩, h, rfl⟩)
      · exact ⟨_, .inl ⟨i, h, rfl⟩, rfl⟩
      · have h0 := mod_pos (m.g_mod _ h)
        simp only at h0
        have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin t) + 1 := by simp; omega
        exact ⟨_, .inr (.inr ⟨_, i, h1, h, rfl⟩), _, h1, rfl⟩
      · exact ⟨_, .inr (.inl ⟨i, h, rfl⟩), rfl⟩
    · rintro (i | ⟨i, _ | _⟩) (j | ⟨j, _ | _⟩) l _ _ h h' <;> simp only [R] at h h'
      all_goals first
        | (obtain ⟨a, ha, rfl⟩ := h; obtain ⟨b, hb, h'⟩ := h'
           rcases Sym2.eq_iff.1 h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all)
        | (obtain ⟨a, ha, rfl⟩ := h
           rcases Sym2.eq_iff.1 h' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp_all)
  have h2 : (Sum.inl '' {i | ¬ Broken K pos i} ∪ Sum.inr '' m.g : Set (Fin t ⊕ Ct t)).ncard =
      {i | ¬ Broken K pos i}.ncard + m.g.ncard := by
    rw [Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    rw [Set.disjoint_left]; rintro _ ⟨i, _, rfl⟩ ⟨j, _, h⟩; simp at h
  have h3 := Set.ncard_add_ncard_compl {i | Broken K pos i} (Set.toFinite _) (Set.toFinite _)
  have h4 : {i | Broken K pos i}ᶜ = {i | ¬ Broken K pos i} := rfl
  rw [h4, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  omega

theorem card_F {ι : Type} (o : Long.Ops (m.line X) ι) (ho : ∀ a, (∃ i, a ∈ Long.lets (o.rows i)) ↔ m.Cut a) :
    t ≤ o.F.ncard + {i | m.Gl i}.ncard + {i | ¬ m.Kept X (i, 0)}.ncard := by
  have h1 : {i | m.Kept X (i, 0) ∧ ¬ m.Gl i}.ncard ≤ o.F.ncard := by
    refine card_rel (Set.toFinite _) (fun i l => l = (m.line X).lk (i, 0)) ?_ ?_
    · rintro i ⟨h, h'⟩
      refine ⟨_, ⟨(i, 0), h, fun j hj => h' ?_, rfl⟩, rfl⟩
      simpa [Cut] using (ho _).1 ⟨j, hj⟩
    · rintro a b l _ _ h h'
      exact congrArg Prod.fst ((m.line X).lk_inj (h.symm.trans h'))
  have h2 : (Set.univ : Set (Fin t)) ⊆ {i | m.Kept X (i, 0) ∧ ¬ m.Gl i} ∪
      ({i | m.Gl i} ∪ {i | ¬ m.Kept X (i, 0)}) := by
    intro i _
    by_cases h : m.Kept X (i, 0)
    · by_cases h' : m.Gl i
      · exact .inr (.inl h')
      · exact .inl ⟨h, h'⟩
    · exact .inr (.inr h)
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h3
  have h4 := Set.ncard_union_le {i | m.Kept X (i, 0) ∧ ¬ m.Gl i} ({i | m.Gl i} ∪ {i | ¬ m.Kept X (i, 0)})
  have h5 := Set.ncard_union_le {i | m.Gl i} {i | ¬ m.Kept X (i, 0)}
  omega

/-! ### The links that are not used at the start -/

theorem line_links : (m.line X).G ⊆ links (lineStack pos fun _ => false) := by
  rintro l ⟨a, ha, rfl⟩
  exact (mem_links_lineStack _ _ _).2 ⟨a, (m.line X).nx a, (m.line X).pos_nx ha, rfl⟩

theorem line_loss (hK : 0 < K) :
    (links (lineStack pos fun _ => false) \ (m.line X).G).ncard ≤ 21 * (t / K + 1) + 2 * X.card := by
  have h1 : (links (lineStack pos fun _ => false) \ (m.line X).G).ncard ≤ {a | ¬ m.Kept X a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (pos b : ℕ) = pos a + 1 ∧
      l = s((a, true), (b, false))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      refine ⟨a, fun hk => h' ⟨a, hk, ?_⟩, b, hb, rfl⟩
      rw [Long.Line.lk, Long.Line.nx_eq (d := m.line X) (b := b) hb]; rfl
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [pos.injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ k : Fin 3, {a : Lt t | a.2 = k ∧ ¬ m.Kept X a}.ncard ≤ {i | ¬ m.Kept X (i, k)}.ncard := fun k =>
    card_rel (Set.toFinite _) (fun a i => a.1 = i) (fun ⟨i, k'⟩ ⟨h, h'⟩ => ⟨i, h ▸ h', rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 := (key 0).trans (card_arrows hK X)
  have k1 : _ ≤ 4 * (t / K + 1) := (key 1).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_one.2 h')) (Set.toFinite _)).trans (card_broken (pos := pos) hK))
  have k2 : _ ≤ 4 * (t / K + 1) := (key 2).trans ((Set.ncard_le_ncard (fun i h => by
    by_contra h'; exact h (kept_two.2 h')) (Set.toFinite _)).trans (card_broken (pos := pos) hK))
  have h2 : {a | ¬ m.Kept X a} ⊆ {a : Lt t | a.2 = 0 ∧ ¬ m.Kept X a} ∪
      ({a : Lt t | a.2 = 1 ∧ ¬ m.Kept X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ m.Kept X a}) := by
    rintro ⟨i, k⟩ h
    fin_cases k
    exacts [.inl ⟨rfl, h⟩, .inr (.inl ⟨rfl, h⟩), .inr (.inr ⟨rfl, h⟩)]
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h4 := Set.ncard_union_le {a : Lt t | a.2 = 0 ∧ ¬ m.Kept X a}
    ({a : Lt t | a.2 = 1 ∧ ¬ m.Kept X a} ∪ {a : Lt t | a.2 = 2 ∧ ¬ m.Kept X a})
  have h5 := Set.ncard_union_le {a : Lt t | a.2 = 1 ∧ ¬ m.Kept X a} {a : Lt t | a.2 = 2 ∧ ¬ m.Kept X a}
  omega

theorem target_links : twL (m.sg ch) (m.target X).G ⊆ links (lineStack (goal t) (m.sg ch)) := by
  rintro _ ⟨_, ⟨⟨i, b⟩, h, rfl⟩ | ⟨i, _, rfl⟩, rfl⟩ <;> rw [mem_links_lineStack]
  · cases b
    · have h0 := mod_pos ((m.target X).inside _ h)
      simp only at h0
      have h1 : (i : ℕ) = (⟨i - 1, by omega⟩ : Fin t) + 1 := by simp; omega
      exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_cut_false h1⟩
    · exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_cut_true i⟩
  · exact ⟨_, _, by rw [goal_val, goal_val]; simp; omega, tw_yz i⟩

theorem target_loss (hK : 0 < K) :
    (links (lineStack (goal t) (m.sg ch)) \ twL (m.sg ch) (m.target X).G).ncard ≤ 6 * (t / K + 1) := by
  have h1 : (links (lineStack (goal t) (m.sg ch)) \ twL (m.sg ch) (m.target X).G).ncard ≤
      {a | Lost K pos a}.ncard := by
    refine card_rel (Set.toFinite _) (fun l a => ∃ b, (goal t b : ℕ) = goal t a + 1 ∧
      l = s((a, !m.sg ch a), (b, m.sg ch b))) ?_ ?_
    · rintro l ⟨h, h'⟩
      obtain ⟨a, b, hb, rfl⟩ := (mem_links_lineStack _ _ _).1 h
      refine ⟨a, ?_, b, hb, rfl⟩
      by_contra hl
      replace hl : ¬ Lost K pos a := hl
      simp only [Lost, not_or, not_and] at hl
      obtain ⟨l1, l2, l3⟩ := hl
      apply h'
      have cutmem : ∀ c : Ct t, (c.1 : ℕ) % K ≠ 0 → c ∈ (m.target X).cutsIn ∨ c ∈ (m.target X).glue :=
        fun c hc => by
          by_cases h : c ∈ m.g
          · exact .inr h
          · exact .inl ⟨hc, h⟩
      rw [goal_val, goal_val] at hb
      obtain ⟨i, k⟩ := a; obtain ⟨j, k'⟩ := b
      fin_cases k <;> fin_cases k' <;> simp at hb l1 l2 l3 <;> try omega
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inl ⟨(j, true), cutmem _ fun h => l1 (Nat.dvd_of_mod_eq_zero h), rfl⟩, tw_cut_true j⟩
      · obtain rfl : j = i := Fin.ext (by omega)
        exact ⟨_, .inr ⟨j, l2, rfl⟩, tw_yz j⟩
      · have hj : (j : ℕ) = i + 1 := by omega
        exact ⟨_, .inl ⟨(j, false), cutmem _ fun h => l3 (hj ▸ Nat.dvd_of_mod_eq_zero h), rfl⟩, tw_cut_false hj⟩
    · rintro l l' a _ _ ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
      rw [(goal t).injective (Fin.ext (hb.trans hb'.symm))]
  have key : ∀ (k : Fin 3) (S : Set (Fin t)), {b : Lt t | b.2 = k ∧ b.1 ∈ S}.ncard ≤ S.ncard := fun k S =>
    card_rel (Set.toFinite _) (fun b i => b.1 = i) (fun b h => ⟨_, h.2, rfl⟩)
      fun a b i ha hb h h' => Prod.ext (h.trans h'.symm) (ha.1.trans hb.1.symm)
  have k0 := (key 0 _).trans (card_V (t := t) hK)
  have k1 := (key 1 _).trans (card_broken (pos := pos) hK)
  have k2 := (key 2 _).trans (card_V' (t := t) hK)
  have e : {a : Lt t | Lost K pos a} = {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}} ∪
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}) := rfl
  have h2 := Set.ncard_union_le {b : Lt t | b.2 = 0 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ)}}
    ({b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}} ∪
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}})
  have h3 := Set.ncard_union_le {b : Lt t | b.2 = 1 ∧ b.1 ∈ {i : Fin t | Broken K pos i}}
    {b : Lt t | b.2 = 2 ∧ b.1 ∈ {i : Fin t | K ∣ (i : ℕ) + 1}}
  rw [e] at h1
  omega

/-! ### Chopping -/

variable (m) in
open Classical in
/-- the graph to be chopped: follow the arrow, but the left one of two facing `x_i`, `x_j` goes to `mid i` -/
noncomputable def nxt (i : Fin t) : Option (Fin t) :=
  if ∃ j, m.Fc i j then some (m.mid i) else (m.ar i).map Tg.owner

theorem nxt_left {i j : Fin t} (h : m.Fc i j) : m.nxt i = some (m.mid i) := by
  rw [nxt, ite_eq_left ⟨j, h⟩]
theorem nxt_other {i : Fin t} (h : ∀ j, ¬ m.Fc i j) : m.nxt i = (m.ar i).map Tg.owner := by
  rw [nxt, ite_eq_right]; rintro ⟨j, h'⟩; exact h j h'

theorem ar_inj {i i' : Fin t} {τ : Tg t} (h : m.ar i = some τ) (h' : m.ar i' = some τ) : i = i' :=
  (ar_iff.1 h).1.inj (ar_iff.1 h').1

theorem fc_mid {i j : Fin t} (h : m.Fc i j) : i < m.mid i ∧ ∀ v, i < v → v < m.mid i → ∀ b, (v, b) ∈ m.g := by
  have h1 := ar_iff.1 h.2.2.1; have h2 := ar_iff.1 h.2.2.2
  obtain ⟨u, b, h3, h4, h5⟩ := m.facing i j h.1 h.2.1 h1.2.1 h2.2.1 h1.2.2 h1.1 h2.1
  obtain ⟨h6, -, -, h7⟩ := mid_of (m := m) h3 h5
  exact ⟨h6, h7⟩

theorem mid_inj {i j i' j' : Fin t} (h : m.Fc i j) (h' : m.Fc i' j') (e : m.mid i = m.mid i') : i = i' := by
  obtain ⟨h1, h2⟩ := fc_mid h; obtain ⟨h3, h4⟩ := fc_mid h'
  rcases lt_trichotomy i i' with h5 | h5 | h5
  · exact absurd (m.g_rem _ _ (h2 i' h5 (e ▸ h3) true)) (ar_iff.1 h'.2.2.1).2.1
  · exact h5
  · exact absurd (m.g_rem _ _ (h4 i h5 (e ▸ h1) true)) (ar_iff.1 h.2.2.1).2.1

theorem nxt_deg (v : Fin t) : (Finset.univ.filter fun u => m.nxt u = some v).card ≤ 4 := by
  have key : ∀ k : Fin 4, {u : Fin t | (k = 0 ∧ (∃ j, m.Fc u j) ∧ m.mid u = v) ∨ (k = 1 ∧ m.ar u = some (.x v)) ∨
      (k = 2 ∧ m.ar u = some (.w (v, true))) ∨ (k = 3 ∧ m.ar u = some (.w (v, false)))}.ncard ≤ 1 :=
    fun k => (Set.ncard_le_one (Set.toFinite _)).2 (by
      rintro a (⟨h, ⟨j, ha⟩, ha'⟩ | ⟨h, ha⟩ | ⟨h, ha⟩ | ⟨h, ha⟩) b (⟨h', ⟨j', hb⟩, hb'⟩ | ⟨h', hb⟩ | ⟨h', hb⟩ | ⟨h', hb⟩) <;>
        first
        | (exfalso; omega)
        | exact ar_inj ha hb
        | exact mid_inj ha hb (ha'.trans hb'.symm))
  have h1 : {u | m.nxt u = some v}.ncard ≤ (Set.univ : Set (Fin 4)).ncard :=
    card_rel (Set.toFinite _) (fun u k => (k = 0 ∧ (∃ j, m.Fc u j) ∧ m.mid u = v) ∨ (k = 1 ∧ m.ar u = some (.x v)) ∨
      (k = 2 ∧ m.ar u = some (.w (v, true))) ∨ (k = 3 ∧ m.ar u = some (.w (v, false))))
      (fun u h => by
        by_cases hf : ∃ j, m.Fc u j
        · obtain ⟨j, hj⟩ := hf
          have h : m.nxt u = some v := h
          rw [nxt_left hj, Option.some_inj] at h
          exact ⟨0, trivial, .inl ⟨rfl, ⟨j, hj⟩, h⟩⟩
        · have h : m.nxt u = some v := h
          rw [nxt, ite_eq_right hf, Option.map_eq_some_iff] at h
          clear * - h
          obtain ⟨⟨j, _ | _⟩ | j, h, rfl⟩ := h
          · exact ⟨3, trivial, .inr (.inr (.inr ⟨rfl, h⟩))⟩
          · exact ⟨2, trivial, .inr (.inr (.inl ⟨rfl, h⟩))⟩
          · exact ⟨1, trivial, .inr (.inl ⟨rfl, h⟩)⟩)
      fun a b k _ _ ha hb => (Set.ncard_le_one (Set.toFinite _)).1 (key k) a ha b hb
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  rw [← Set.ncard_coe_finset]
  simpa using h1

variable {lab : Fin t → Fin t}

theorem lab_facing (hl : ∀ u, u ∉ X → ∀ w, m.nxt u = some w → lab u = lab w) {i j : Fin t}
    (h : (m.target X).Facing i j) : lab ((m.target X).mid i) = lab i := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h3 := tg_iff.1 h3; have h4 := tg_iff.1 h4
  exact (hl i h3.2.1 _ (nxt_left ⟨h1, h2, ar_iff.2 h3.1, ar_iff.2 h4.1⟩)).symm

theorem lab_arrow (hl : ∀ u, u ∉ X → ∀ w, m.nxt u = some w → lab u = lab w) {i : Fin t} {τ : Tg t}
    (h : (m.target X).tg i = some τ) : lab τ.owner = lab i := by
  obtain ⟨h1, h2, h3⟩ := tg_iff.1 h
  replace h1 := ar_iff.2 h1
  by_cases hf : ∃ j, m.Fc i j
  · obtain ⟨j, hj⟩ := hf
    have hjX : j ∉ X := fun h => h3 j h hj
    have : ∀ k, ¬ m.Fc j k := fun k hk => by
      have := hk.2.2.1.symm.trans hj.2.2.2; simp at this
    have h4 := hl j hjX i (by rw [nxt_other this, hj.2.2.2]; rfl)
    obtain rfl : τ = .w (j, false) := by simpa using h1.symm.trans hj.2.2.1
    exact h4
  · push Not at hf
    exact (hl i h2 _ (by rw [nxt_other hf, h1]; rfl)).symm
end Mix

/-! ### The bound -/

open Mix in
/-- **Plans with longer blocks.** With the operations `Long.Ops` for the first half, each link in `g` saves a flip and each removed
`x` costs one. `W` are the `x` whose arrows are not used. -/
theorem mix_bound (h : Joining) : ∃ c' : ℚ, 0 ≤ c' ∧ ∀ (B : ℕ) (ε : ℚ), 0 < ε → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K →
    ∃ n₀, ∀ t, n₀ ≤ 3 * t → ∀ (pos : Pos t) (m : Mix K pos) (W : Finset (Fin t)),
      (∀ X, W ⊆ X → ∃ (ι : Type) (_ : Finite ι) (o : Long.Ops (m.line X) ι),
        (∀ i, (Long.lets (o.rows i)).length ≤ B) ∧ (∀ a, (∃ i, a ∈ Long.lets (o.rows i)) ↔ m.Cut a) ∧ o.E = m.EL) →
      ∃ N : ℕ, Reach N (List.ofFn pos.symm) (List.ofFn (goal t).symm) ∧
        (N : ℚ) ≤ 4 * t - m.g.ncard + {i | m.Gl i}.ncard + ε * t + c' * (W.card + 1) := by
  obtain ⟨c, h⟩ := h
  set c₁ := max c 0
  have hc : 0 ≤ c₁ := le_max_right _ _
  refine ⟨22 * (1 + c₁), by positivity, fun B ε hε => ?_⟩
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (25 * (1 + c₁) / (ε / 2))
  refine ⟨K₀, fun K hKK hKn => ?_⟩
  have hK : 25 * (1 + c₁) / (ε / 2) < K := hK₀.trans_le (by exact_mod_cast hKK)
  have hK0 : (0 : ℚ) < K := by exact_mod_cast hKn
  obtain ⟨D₂, hD₂⟩ := target_plan K ((4 + 1) * K + 1) hKn
  obtain ⟨n₀, hn⟩ := h (max B (2 * ((4 + 1) * K + 1))) (max (B * K * B * K) D₂) (ε / 6) (by positivity)
  refine ⟨n₀, fun t ht pos m W hops => ?_⟩
  obtain ⟨X₀, lab, hX, hl, hs⟩ := chop 4 K m.nxt Mix.nxt_deg
  rw [Fintype.card_fin] at hX
  classical
  set X := X₀ ∪ W
  have hl : ∀ u, u ∉ X → ∀ w, m.nxt u = some w → lab u = lab w :=
    fun u hu => hl u fun h => hu (Finset.mem_union_left _ h)
  have hXc : X.card ≤ X₀.card + W.card := Finset.card_union_le _ _
  obtain ⟨ι, _, o, o1, o2, o3⟩ := hops X Finset.subset_union_right
  have := Fintype.ofFinite ι
  obtain ⟨p1, p2⟩ := Long.Ops.long_plan o o1 hKn (I := (Finset.univ.filter fun i => o.rows i ≠ []).toList)
    (Finset.nodup_toList _) (fun i => by simp)
  obtain ⟨ch, opsQ, hch, q1, q2⟩ := hD₂ t (m.target X) lab (fun i τ => Mix.lab_arrow hl) (fun i j => Mix.lab_facing hl) hs
  have q1 := q1.tw (m.sg ch)
  rw [Mix.twL_F o o2, Mix.twL_E hch, ← o3] at q1
  have l1 := line_loss (m := m) (X := X) hKn
  have l2 := Mix.target_loss (m := m) (X := X) (ch := ch) hKn
  have card : Fintype.card (Lt t) = 3 * t := by simp; ring
  have hdis : Disjoint o.E o.F := by
    rw [Set.disjoint_left]
    rintro l ⟨i, r, hr, hl⟩ ⟨a, ha, -, rfl⟩
    exact o.new i r hr _ hl ⟨a, ha, rfl⟩
  obtain ⟨N, hm, hb⟩ := hn (Lt t) (by rw [card]; exact ht) (lineStack pos fun _ => false)
    (lineStack (goal t) (m.sg ch)) _ _ _ _ _ _ (21 * (t / K + 1) + 2 * X.card)
    (lineStack_full _ _) (lineStack_full _ _) line_links Mix.target_links l1 (l2.trans (by omega))
    hdis p1 q1 (p2.mono (le_max_left _ _) (le_max_left _ _))
    ((q2.tw _).mono (le_max_right _ _) (le_max_right _ _))
  rw [map_fst_lineStack, map_fst_lineStack] at hm
  refine ⟨N, hm, hb.trans ?_⟩
  have e1 := card_E (m := m)
  have e2 := Mix.card_arrows (m := m) hKn X
  have e3 := card_broken (pos := pos) hKn
  have e4 := card_F o o2
  rw [← o3] at e1
  have e5 : 2 * t + m.g.ncard ≤ o.E.ncard + o.F.ncard + {i | m.Gl i}.ncard + (17 * (t / K + 1) + 2 * X.card) := by
    omega
  have e5 : (2 * t + m.g.ncard : ℚ) ≤ o.E.ncard + o.F.ncard + {i | m.Gl i}.ncard +
    (17 * ((t / K : ℕ) + 1) + 2 * X.card) := by exact_mod_cast e5
  rw [card]
  push_cast
  have f1 : ((t / K : ℕ) : ℚ) ≤ t / K := Nat.cast_div_le
  have f2 : (X.card : ℚ) ≤ 2 * (t / K) + W.card := by
    have h1 : (K * X₀.card : ℚ) ≤ 2 * t := by exact_mod_cast hX
    have h2 : (X₀.card : ℚ) ≤ 2 * (t / K) := by rw [← mul_div_assoc, le_div_iff₀ hK0]; linarith
    have h3 : (X.card : ℚ) ≤ X₀.card + W.card := by exact_mod_cast hXc
    linarith
  have f3 : (25 * (1 + c₁)) * (t / K : ℚ) ≤ ε / 2 * t := by
    rw [div_lt_iff₀ (by positivity)] at hK
    rw [← mul_div_assoc, div_le_iff₀ hK0]
    have : (0 : ℚ) ≤ t := t.cast_nonneg
    nlinarith
  set q := ((t / K : ℕ) : ℚ)
  set x := (X.card : ℚ)
  set w := (W.card : ℚ)
  set r := (t / K : ℚ)
  have hx : 0 ≤ x := by positivity
  have hw : 0 ≤ w := by positivity
  have hq : 0 ≤ q := by positivity
  have g1 : c * (21 * (q + 1) + 2 * x + 1) ≤ c₁ * (21 * (q + 1) + 2 * x + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have g2 : (1 + c₁) * (21 * (q + 1) + 2 * x + 1) ≤ (1 + c₁) * (25 * r + 22 + 2 * w) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have g3 : (1 + c₁) * (2 * w) ≤ (1 + c₁) * (22 * w) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith
end Pos
end Pancake.FT
