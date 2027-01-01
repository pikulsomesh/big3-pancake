import PancakeBounds.Place

/-!
# The first half of the plan with places

For every place one operation: first the triples in `pre`, as in the plan without places, then the rows of the place.
Every other triple is an operation of its own. `places_bound`: each place saves at least one flip.
-/

namespace Pancake.FT
open Pancake.Rows
namespace Pos
variable {t : ℕ}
namespace Fam
variable {K m : ℕ} {pos : Pos t} {κ : Type} (F : Fam K m pos κ)

/-- the link below `a` is cut when the triple `i` is done as in the plan without places -/
def Hld (i : Fin t) (a : Lt t) : Prop := (a.1 = i ∧ a.2 ≠ 0) ∨ (F.Xc i ∧ a.2 = 0 ∧ (a.1 = i ∨ (a.1 : ℕ) = i + 1))

/-- the row for the triple `i`, if `x_i` and `x_j` are exchanged -/
def xrow (i j : Fin t) (r : Long.LRow (Lt t)) : Prop :=
  ((pos (i, 0) : ℕ) < pos (j, 0) ∧ r = [((i, 1), true), ((i, 0), false), ((j, 0), true), ((i, 2), false)]) ∨
  ((pos (j, 0) : ℕ) < pos (i, 0) ∧ r = [((i, 2), true), ((j, 0), false), ((i, 0), true), ((i, 1), false)])
/-- the row for the triple `i`, if nothing is exchanged -/
def yrow (pos : Pos t) (i : Fin t) (r : Long.LRow (Lt t)) : Prop :=
  ((pos (i, 1) : ℕ) < pos (i, 2) ∧ r = [((i, 2), true), ((i, 1), false)]) ∨
  ((pos (i, 2) : ℕ) < pos (i, 1) ∧ r = [((i, 1), true), ((i, 2), false)])

variable {F}
theorem Xc.next {i : Fin t} (h : F.Xc i) : ∃ j : Fin t, (j : ℕ) = i + 1 ∧ (pos (i, 2) : ℕ) = pos (i, 0) + 1 ∧
    (pos (i, 1) : ℕ) = pos (j, 0) + 1 := by
  obtain ⟨⟨j, h1, h2, h3⟩, _⟩ := h
  exact ⟨j, h1, self_z h1 h2, self_y h3⟩

variable (F) in
theorem exists_prow (i : Fin t) : ∃ r : Long.LRow (Lt t),
    (F.Xc i ∧ ∃ j : Fin t, (j : ℕ) = i + 1 ∧ (pos (i, 2) : ℕ) = pos (i, 0) + 1 ∧ (pos (i, 1) : ℕ) = pos (j, 0) + 1 ∧
      xrow (pos := pos) i j r) ∨ (¬ F.Xc i ∧ yrow pos i r) := by
  have hne : ∀ a b : Lt t, a ≠ b → (pos a : ℕ) ≠ pos b := fun a b h e => h (pos.injective (Fin.ext e))
  by_cases h : F.Xc i
  · obtain ⟨j, h1, h2, h3⟩ := h.next
    have hij : ((i, 0) : Lt t) ≠ (j, 0) := by
      intro e; have := congrArg (fun a : Lt t => (a.1 : ℕ)) e; simp at this; omega
    rcases lt_or_gt_of_ne (hne _ _ hij) with h4 | h4
    · exact ⟨_, .inl ⟨h, j, h1, h2, h3, .inl ⟨h4, rfl⟩⟩⟩
    · exact ⟨_, .inl ⟨h, j, h1, h2, h3, .inr ⟨h4, rfl⟩⟩⟩
  · rcases lt_or_gt_of_ne (hne (i, 1) (i, 2) (by simp)) with h4 | h4
    · exact ⟨_, .inr ⟨h, .inl ⟨h4, rfl⟩⟩⟩
    · exact ⟨_, .inr ⟨h, .inr ⟨h4, rfl⟩⟩⟩

variable (F) in
/-- the row for the triple `i` -/
noncomputable def prow (i : Fin t) : Long.LRow (Lt t) := (F.exists_prow i).choose
theorem prow_spec (i : Fin t) : (F.Xc i ∧ ∃ j : Fin t, (j : ℕ) = i + 1 ∧ (pos (i, 2) : ℕ) = pos (i, 0) + 1 ∧
    (pos (i, 1) : ℕ) = pos (j, 0) + 1 ∧ xrow (pos := pos) i j (F.prow i)) ∨ (¬ F.Xc i ∧ yrow pos i (F.prow i)) :=
  (F.exists_prow i).choose_spec

theorem prow_ne (i : Fin t) : F.prow i ≠ [] := by
  rcases F.prow_spec i with ⟨-, j, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h] <;> simp

theorem mem_prow {i : Fin t} {a : Lt t} : a ∈ (F.prow i).map Prod.fst ↔ F.Hld i a := by
  have h3 : ∀ k : Fin 3, k ≠ 0 ↔ k = 1 ∨ k = 2 := by decide
  obtain ⟨u, k⟩ := a
  rcases F.prow_spec i with ⟨hX, j, hj, -, -, h⟩ | ⟨hX, h⟩
  · have e : ∀ u : Fin t, (u : ℕ) = i + 1 ↔ u = j := fun u => ⟨fun h => Fin.ext (by omega), fun h => h ▸ hj⟩
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Hld, h3, e, hX,
        true_and] <;> tauto
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;>
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, Hld, h3, hX,
        false_and] <;> tauto

theorem prow_nodup (i : Fin t) : ((F.prow i).map Prod.fst).Nodup := by
  rcases F.prow_spec i with ⟨hX, j, hj, -, -, h⟩ | ⟨hX, h⟩
  · have hij : i ≠ j := by rintro rfl; omega
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp [hij, hij.symm]
  · rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> simp

theorem prow_ok {K' : ℕ} {d : Long.Line (Lt t) (3 * t) K'} (hd : d.pos = pos) (N : Set (Lt t)) (p : List (Long.LRow (Lt t)))
    (cut : ∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (d.row r') → b ∈ Long.lets p)
    (i : Fin t) : Long.RowOk d N p (F.prow i) := by
  subst hd
  rcases F.prow_spec i with ⟨hX, j, hj, h1, h2, h⟩ | ⟨hX, h⟩
  · rcases h with ⟨h3, h⟩ | ⟨h3, h⟩ <;> rw [h]
    · exact .ex _ _ _ _ h3 (d.nx_eq h1) (d.nx_eq h2) cut
    · exact .ex _ _ _ _ h3 (d.nx_eq h2) (d.nx_eq h1) cut
  · rcases h with ⟨h3, h⟩ | ⟨h3, h⟩ <;> rw [h]
    · exact .pair _ _ h3 cut
    · exact .pair _ _ h3 cut

/-- the contacts of the row for `i` -/
theorem prow_con {i : Fin t} (hi : ¬ F.inT i) (l : Sym2 (End (Lt t))) : l ∈ contacts (pos.bare.row (F.prow i)) ↔
    l = s(((i, 1), !F.σ (i, 1)), ((i, 2), F.σ (i, 2))) ∨ (F.Xc i ∧ (l = s(((i, 0), !F.σ (i, 0)), ((i, 1), F.σ (i, 1))) ∨
      ∃ j : Fin t, (j : ℕ) = i + 1 ∧ l = s(((i, 2), !F.σ (i, 2)), ((j, 0), F.σ (j, 0))))) := by
  have t1 : ∀ k : Fin 3, k ≠ 0 → ∀ c, ((i, k) : Lt t) ∉ Long.lets (F.p c).rows := fun k hk c h => hi ⟨c, til_of hk h⟩
  have s1 := F.σ_out (t1 1 (by simp))
  have s2 := F.σ_out (t1 2 (by simp))
  rcases F.prow_spec i with ⟨hX, j, hj, h1, h2, h⟩ | ⟨hX, h⟩
  · have t2 : ∀ u : Fin t, ¬ F.glu u → ∀ c, ((u, 0) : Lt t) ∉ Long.lets (F.p c).rows := fun u hu c h => hu ⟨c, x_of h⟩
    have hR : F.XR j := ⟨i, hj, hX⟩
    have s3 := F.σ_out (t2 i hX.2.2.1)
    have s4 := F.σ_out (t2 j hR.not_glu)
    have hXj : ¬ F.Xc j := fun h => h.not_R hR
    simp only [hX, hXj, Fin.isValue, decide_true, decide_false, Bool.not_true, Bool.not_false, zero_ne_one, ite_false, ite_true,
      show (2 : Fin 3) ≠ 1 by decide] at s1 s2 s3 s4
    have n1 : pos.bare.nx (i, 0) = (i, 2) := pos.bare.nx_eq h1
    have n2 : pos.bare.nx (j, 0) = (i, 1) := pos.bare.nx_eq h2
    have e : ∀ l' : Sym2 (End (Lt t)), (∃ u : Fin t, (u : ℕ) = i + 1 ∧ l' = s(((i, 2), !F.σ (i, 2)), ((u, 0), F.σ (u, 0)))) ↔
        l' = s(((i, 2), !F.σ (i, 2)), ((j, 0), F.σ (j, 0))) := fun l' =>
      ⟨fun ⟨u, hu, h'⟩ => (Fin.ext (by omega) : u = j) ▸ h', fun h => ⟨j, hj, h⟩⟩
    rw [e]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      simp only [h, Long.Line.row, Long.Line.vis, List.map_cons, List.map_nil, contacts, List.mem_cons, List.not_mem_nil, or_false,
        ite_true, Bool.false_eq_true, ite_false, n1, n2, s1, s2, s3, s4, hX, true_and, Bool.not_true, Bool.not_false]
    · rw [Sym2.eq_swap (a := ((i, 1), true)), Sym2.eq_swap (a := ((i, 2), false)), Sym2.eq_swap (a := ((j, 0), true))]; tauto
    · tauto
  · simp only [hX, Fin.isValue, decide_false, Bool.not_false, ite_true, show (2 : Fin 3) ≠ 1 by decide, ite_false] at s1 s2
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;>
      simp only [h, Long.Line.row, Long.Line.vis, List.map_cons, List.map_nil, contacts, List.mem_cons, List.not_mem_nil, or_false,
        ite_true, Bool.false_eq_true, ite_false, s1, s2, hX, false_and, Bool.not_true, Bool.not_false]
    rw [Sym2.eq_swap]

theorem Hld.unique {i j : Fin t} {a : Lt t} (h : F.Hld i a) (h' : F.Hld j a) : i = j := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ <;> rcases h' with ⟨h4, h5⟩ | ⟨h4, h5, h6⟩
  · exact h1.symm.trans h4
  · exact absurd h5 h2
  · exact absurd h2 h5
  · rcases h3 with h3 | h3 <;> rcases h6 with h6 | h6
    · exact h3.symm.trans h6
    · exact absurd ⟨j, by rw [← h3, h6], h4⟩ h1.not_R
    · exact absurd ⟨i, by rw [← h6, h3], h1⟩ h4.not_R
    · exact Fin.ext (by omega)

theorem Hld.til {i : Fin t} {a : Lt t} {c : κ} (h : F.Hld i a) (h' : a ∈ Long.lets (F.p c).rows) : i ∈ (F.p c).til := by
  obtain ⟨u, k⟩ := a
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · obtain rfl : u = i := h1
    exact til_of h2 h'
  · obtain rfl : k = 0 := h2
    have hb := x_of h'
    rcases h3 with h3 | h3
    · obtain rfl : u = i := h3
      exact absurd ⟨c, hb⟩ h1.2.2.1
    · exact absurd ⟨c, hb⟩ (h1.2.2.2.1 u h3)

/-- after an exchanged `x` comes a pancake of the triple -/
theorem Hld.next {i : Fin t} {a : Lt t} (h : F.Hld i a) (ha : a.2 = 0) :
    ∃ w : Lt t, w.1 = i ∧ w.2 ≠ 0 ∧ (pos w : ℕ) = pos a + 1 := by
  obtain ⟨u, k⟩ := a
  obtain rfl : k = 0 := ha
  rcases h with ⟨-, h2⟩ | ⟨h1, -, h3⟩
  · exact absurd rfl h2
  · obtain ⟨j, hj, h4, h5⟩ := h1.next
    rcases h3 with h3 | h3
    · obtain rfl : u = i := h3
      exact ⟨(u, 2), rfl, by simp, h4⟩
    · obtain rfl : u = j := Fin.ext (by simp at h3; omega)
      exact ⟨(i, 1), rfl, by simp, h5⟩

theorem pre_own {c c' : κ} {i : Fin t} (h : i ∈ (F.p c).pre) (h' : i ∈ (F.p c').pre) : c = c' := by
  by_contra hne
  exact F.far' c c' hne (i, 0) (.inr h) (i, 0) (.inr h') rfl
theorem pre_til {c c' : κ} {i : Fin t} (h : i ∈ (F.p c).pre) (h' : i ∈ (F.p c').til) : False := by
  by_cases hne : c = c'
  · subst hne; exact (F.p c).pre_til i h h'
  · exact F.far' c c' hne (i, 0) (.inr h) (i, 1) (.inl (mem_til (by simp) h')) rfl
theorem inP_not {i : Fin t} (h : F.inP i) : ¬ F.inT i := by
  rintro ⟨c', h'⟩; obtain ⟨c, h⟩ := h; exact pre_til h h'

open Classical in
variable (F) in
/-- the operations: one for every place, and one for every triple that no place uses -/
noncomputable def rows : Fin t ⊕ κ → List (Long.LRow (Lt t))
  | .inl i => if Broken K pos i ∨ F.inT i ∨ F.inP i then [] else [F.prow i]
  | .inr c => (F.p c).pre.map F.prow ++ (F.p c).rows

theorem lets_append {α : Type} {p q : List (Long.LRow α)} : Long.lets (p ++ q) = Long.lets p ++ Long.lets q := by
  simp [Long.lets]

theorem mem_inl {i : Fin t} {a : Lt t} : a ∈ Long.lets (F.rows (.inl i)) ↔
    ¬ (Broken K pos i ∨ F.inT i ∨ F.inP i) ∧ F.Hld i a := by
  rw [rows]
  split_ifs with h
  · simp [Long.lets, h]
  · simp only [h, not_false_eq_true, true_and, Long.lets, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact mem_prow
theorem mem_pre {l : List (Fin t)} {a : Lt t} : a ∈ Long.lets (l.map F.prow) ↔ ∃ i ∈ l, F.Hld i a := by
  rw [Long.mem_lets]
  constructor
  · rintro ⟨r, hr, h⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
    exact ⟨i, hi, mem_prow.1 h⟩
  · rintro ⟨i, hi, h⟩
    exact ⟨_, List.mem_map_of_mem hi, mem_prow.2 h⟩
theorem mem_inr {c : κ} {a : Lt t} : a ∈ Long.lets (F.rows (.inr c)) ↔
    (∃ i ∈ (F.p c).pre, F.Hld i a) ∨ a ∈ Long.lets (F.p c).rows := by
  rw [rows, lets_append, List.mem_append, mem_pre]

theorem cut_zero {i : Fin t} : F.mix.Cut (i, 0) ↔ F.mix.Gl i := by rw [Mix.Cut, ite_eq_left rfl]
theorem cut_ne {i : Fin t} {k : Fin 3} (hk : k ≠ 0) : F.mix.Cut (i, k) ↔ ¬ Broken K pos i := by
  rw [Mix.Cut, ite_eq_right hk]

/-- the pancakes that are cut -/
theorem mem_rows_iff (a : Lt t) : (∃ i, a ∈ Long.lets (F.rows i)) ↔ F.mix.Cut a := by
  obtain ⟨u, k⟩ := a
  have hH : ∀ i, F.Hld i (u, k) → ¬ Broken K pos i → F.mix.Cut (u, k) := by
    rintro i (⟨h1, h2⟩ | ⟨h1, h2, h3⟩) hb
    · obtain rfl : u = i := h1
      exact (cut_ne h2).2 hb
    · obtain rfl : k = 0 := h2
      rcases h3 with h3 | h3
      · obtain rfl : u = i := h3
        exact cut_zero.2 (.inr (.inl h1))
      · exact cut_zero.2 (.inr (.inr ⟨i, h3, h1⟩))
  constructor
  · rintro ⟨i | c, h⟩
    · obtain ⟨h1, h2⟩ := mem_inl.1 h
      exact hH i h2 fun h => h1 (.inl h)
    · rcases mem_inr.1 h with ⟨i, hi, h⟩ | h
      · exact hH i h (not_broken' hi)
      · by_cases hk : k = 0
        · subst hk
          exact cut_zero.2 (.inl ⟨c, x_of h⟩)
        · exact (cut_ne hk).2 (not_broken (til_of hk h))
  · have key : ∀ i, F.Hld i (u, k) → ¬ Broken K pos i → ∃ i, (u, k) ∈ Long.lets (F.rows i) := by
      intro i h hb
      by_cases hT : F.inT i
      · obtain ⟨c, hT⟩ := hT
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
        · obtain rfl : u = i := h1
          exact ⟨.inr c, mem_inr.2 (.inr (mem_til h2 hT))⟩
        · exact absurd ⟨c, hT⟩ h1.2.2.2.2
      · by_cases hP : F.inP i
        · obtain ⟨c, hP⟩ := hP
          exact ⟨.inr c, mem_inr.2 (.inl ⟨i, hP, h⟩)⟩
        · exact ⟨.inl i, mem_inl.2 ⟨by tauto, h⟩⟩
    intro h
    by_cases hk : k = 0
    · subst hk
      obtain ⟨c, hb⟩ | hX | ⟨i, hi, hX⟩ : F.mix.Gl u := cut_zero.1 h
      · exact ⟨.inr c, mem_inr.2 (.inr (mem_rem hb))⟩
      · exact key u (.inr ⟨hX, rfl, .inl rfl⟩) hX.2.1
      · exact key i (.inr ⟨hX, rfl, .inr hi⟩) hX.2.1
    · exact key u (.inl ⟨rfl, hk⟩) ((cut_ne hk).1 h)

theorem apart (i j : Fin t ⊕ κ) (a : Lt t) (h : a ∈ Long.lets (F.rows i)) (h' : a ∈ Long.lets (F.rows j)) : i = j := by
  rcases i with i | c <;> rcases j with j | c'
  · rw [(mem_inl.1 h).2.unique (mem_inl.1 h').2]
  · exfalso
    obtain ⟨h1, h2⟩ := mem_inl.1 h
    rcases mem_inr.1 h' with ⟨j, hj, h3⟩ | h3
    · exact h1 (.inr (.inr ⟨c', h2.unique h3 ▸ hj⟩))
    · exact h1 (.inr (.inl ⟨c', h2.til h3⟩))
  · exfalso
    obtain ⟨h1, h2⟩ := mem_inl.1 h'
    rcases mem_inr.1 h with ⟨j, hj, h3⟩ | h3
    · exact h1 (.inr (.inr ⟨c, h2.unique h3 ▸ hj⟩))
    · exact h1 (.inr (.inl ⟨c, h2.til h3⟩))
  · rcases mem_inr.1 h with ⟨i, hi, h1⟩ | h1 <;> rcases mem_inr.1 h' with ⟨j, hj, h2⟩ | h2
    · obtain rfl := h1.unique h2
      rw [pre_own hi hj]
    · exact (pre_til hi (h1.til h2)).elim
    · exact (pre_til hj (h2.til h1)).elim
    · rw [own h1 h2]

theorem once (i : Fin t ⊕ κ) : (Long.lets (F.rows i)).Nodup := by
  rcases i with i | c
  · rw [rows]
    split_ifs
    · simp [Long.lets]
    · simpa [Long.lets] using prow_nodup (F := F) i
  · rw [rows, lets_append, List.nodup_append]
    refine ⟨?_, (F.p c).once, ?_⟩
    · have : ∀ l : List (Fin t), l.Nodup → (Long.lets (l.map F.prow)).Nodup := by
        intro l
        induction l with
        | nil => simp [Long.lets]
        | cons i l ih =>
          intro h
          obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
          have e : Long.lets ((i :: l).map F.prow) = (F.prow i).map Prod.fst ++ Long.lets (l.map F.prow) := by
            simp [Long.lets]
          rw [e, List.nodup_append]
          refine ⟨prow_nodup i, ih h2, ?_⟩
          rintro a ha b hb rfl
          obtain ⟨j, hj, h3⟩ := mem_pre.1 hb
          exact h1 ((mem_prow.1 ha).unique h3 ▸ hj)
      exact this _ (F.p c).pre_once
    · rintro a ha b hb rfl
      obtain ⟨i, hi, h⟩ := mem_pre.1 ha
      exact (F.p c).pre_til i hi (h.til hb)

theorem block_mem {c : κ} {e f : End (Lt t)} (h : s(e, f) ∈ blockLinks (F.p c).σ (F.p c).g (F.p c).til) :
    e.1 ∈ Long.lets (F.p c).rows ∧ f.1 ∈ Long.lets (F.p c).rows := by
  have key : ∀ u v : End (Lt t), s(e, f) = s(u, v) → u.1 ∈ Long.lets (F.p c).rows → v.1 ∈ Long.lets (F.p c).rows →
      e.1 ∈ Long.lets (F.p c).rows ∧ f.1 ∈ Long.lets (F.p c).rows := by
    intro u v h hu hv
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hu, hv⟩, ⟨hv, hu⟩]
  rcases h with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, j, hij, hi, h⟩
  · exact key _ _ h (mem_til (by simp) hi) (mem_til (by simp) hi)
  · exact key _ _ h (mem_x hi) (mem_til (by simp) ((F.p c).g_til i hi))
  · exact key _ _ h (mem_til (by simp) ((F.p c).g_til' i j hij hi)) (mem_x hi)

theorem prow_hld {i : Fin t} (hi : ¬ F.inT i) {e f : End (Lt t)} (h : s(e, f) ∈ contacts (pos.bare.row (F.prow i))) :
    F.Hld i e.1 ∧ F.Hld i f.1 := by
  have key : ∀ u v : End (Lt t), s(e, f) = s(u, v) → F.Hld i u.1 → F.Hld i v.1 → F.Hld i e.1 ∧ F.Hld i f.1 := by
    intro u v h hu hv
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hu, hv⟩, ⟨hv, hu⟩]
  have h1 : F.Hld i (i, 1) := .inl ⟨rfl, by simp⟩
  have h2 : F.Hld i (i, 2) := .inl ⟨rfl, by simp⟩
  rcases (prow_con hi _).1 h with h | ⟨hX, h | ⟨j, hj, h⟩⟩
  · exact key _ _ h h1 h2
  · exact key _ _ h (.inr ⟨hX, rfl, .inl rfl⟩) h1
  · exact key _ _ h h2 (.inr ⟨hX, rfl, .inr hj⟩)

open Classical in
variable (F) in
/-- the colours of a place, with the exchanged `x` of the triples in `pre` -/
noncomputable def col {β : Type} (c : κ) (φ : Lt t → β) (a : Lt t) : β :=
  if h : ∃ i ∈ (F.p c).pre, F.Hld i a then φ (h.choose, 1) else φ a

theorem col_pre {β : Type} {c : κ} {φ : Lt t → β} {i : Fin t} {a : Lt t} (hi : i ∈ (F.p c).pre) (h : F.Hld i a) :
    F.col c φ a = φ (i, 1) := by
  have h' : ∃ i ∈ (F.p c).pre, F.Hld i a := ⟨i, hi, h⟩
  rw [col, dite_eq_left h', h'.choose_spec.2.unique h]
theorem col_rows {β : Type} {c : κ} {φ : Lt t → β} {a : Lt t} (h : a ∈ Long.lets (F.p c).rows) : F.col c φ a = φ a := by
  rw [col, dite_eq_right]
  rintro ⟨i, hi, h'⟩
  exact (F.p c).pre_til i hi (h'.til h)

theorem long_ok (hK : 0 < K) (X : Finset (Fin t)) {c : κ} {p₁ q : List (Long.LRow (Lt t))} {r : Long.LRow (Lt t)}
    (e : (F.p c).rows = p₁ ++ r :: q) :
    Long.RowOk (F.mix.line X) {a | a ∈ (F.mix.line X).kept ∧ ((∀ j, a ∉ Long.lets (F.rows j)) ∨ a ∈ Long.lets q)}
      ((F.p c).pre.map F.prow ++ p₁) r := by
  have e' : (F.p c).rows = (p₁ ++ [r]) ++ q := by rw [e]; simp
  have sub1 : ∀ a ∈ Long.lets (p₁ ++ [r]), a ∈ Long.lets (F.p c).rows := fun a h => by
    rw [e', lets_append]; exact List.mem_append_left _ h
  have sub2 : ∀ a ∈ Long.lets q, a ∈ Long.lets (F.p c).rows := fun a h => by
    rw [e', lets_append]; exact List.mem_append_right _ h
  have sub3 : ∀ a ∈ r.map Prod.fst, a ∈ Long.lets (p₁ ++ [r]) := fun a h => Long.mem_lets.2 ⟨r, by simp, h⟩
  have dis : ∀ a ∈ Long.lets (p₁ ++ [r]), a ∉ Long.lets q := fun a h h' => by
    have := (F.p c).once
    rw [e', lets_append, List.nodup_append] at this
    exact this.2.2 a h a h' rfl
  have hnT : ∀ i ∈ (F.p c).pre, ¬ F.inT i := fun i hi => inP_not ⟨c, hi⟩
  have hpq : ∀ i ∈ (F.p c).pre, ∀ a, F.Hld i a → a ∉ Long.lets q := fun i hi a h h' =>
    (F.p c).pre_til i hi (h.til (sub2 a h'))
  have hkept : ∀ a ∈ Long.lets (F.p c).rows, a ∈ (F.mix.line X).kept := fun a h =>
    Mix.Cut.kept ((mem_rows_iff a).1 ⟨.inr c, mem_inr.2 (.inr h)⟩)
  have hlet : ∀ a, a ∈ Long.lets ((F.p c).pre.map F.prow ++ p₁ ++ [r]) ↔
      (∃ i ∈ (F.p c).pre, F.Hld i a) ∨ a ∈ Long.lets (p₁ ++ [r]) := fun a => by
    rw [List.append_assoc, lets_append, List.mem_append, mem_pre]
  have hH : ∀ g, ∀ r' ∈ (F.p c).pre.map F.prow ++ p₁, ∀ f, s((g, false), f) ∈ contacts ((F.mix.line X).row r') →
      (∃ i ∈ (F.p c).pre, F.Hld i g) ∨ ∃ r' ∈ p₁, ∃ f, s((g, false), f) ∈ contacts (pos.bare.row r') := by
    intro g r' hr' f h
    rcases List.mem_append.1 hr' with hr' | hr'
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr'
      exact .inl ⟨i, hi, (prow_hld (hnT i hi) h).1⟩
    · exact .inr ⟨r', hr', f, h⟩
  have hcut : (∀ r' ∈ p₁, ∀ b f, s((b, false), f) ∈ contacts (pos.bare.row r') → b ∈ Long.lets p₁) →
      ∀ r' ∈ (F.p c).pre.map F.prow ++ p₁, ∀ b f, s((b, false), f) ∈ contacts ((F.mix.line X).row r') →
        b ∈ Long.lets ((F.p c).pre.map F.prow ++ p₁) := by
    intro cut r' hr' b f h
    rw [lets_append, List.mem_append]
    rcases hH b r' hr' f h with ⟨i, hi, h⟩ | ⟨r', hr', f, h⟩
    · exact .inl (mem_pre.2 ⟨i, hi, h⟩)
    · exact .inr (cut r' hr' b f h)
  cases (F.p c).ok p₁ r q e with
  | one v => exact .one v
  | pair y z h cut => exact .pair y z h (hcut cut)
  | long _ φ cc fr L con conp opn stop one free run face =>
    -- going down from `s`, near the pancake `a` of the place, to the pancake `w` that the place knows
    have walk : ∀ a ∈ Long.lets (F.p c).rows, ∀ s w : Lt t, (pos a : ℕ) ≤ pos s → (pos s : ℕ) ≤ pos w → (pos w : ℕ) ≤ pos a + m →
        (w ∈ Long.lets (p₁ ++ [r]) ∨ w.2 ≠ 0 ∧ w.1 ∈ (F.p c).pre) →
        (∀ b, (pos s : ℕ) ≤ pos b → (pos b : ℕ) < pos w → (b.2 = 0 ∧ b.1 ∉ (F.p c).rem) ∨ b ∈ Long.lets q) →
        ∀ u, (F.mix.line X).Stop {a | a ∈ (F.mix.line X).kept ∧ ((∀ j, a ∉ Long.lets (F.rows j)) ∨ a ∈ Long.lets q)}ᶜ s u →
        u ∈ (F.mix.line X).kept →
        u ∈ Long.lets ((F.p c).pre.map F.prow ++ p₁ ++ [r]) ∧ F.col c φ u = φ w := by
      intro a hac s w has hsw h2 h3 h5 u hu hk
      -- `w` is the pancake that the place knows
      have hw : w ∈ {a | a ∈ (F.mix.line X).kept ∧ ((∀ j, a ∉ Long.lets (F.rows j)) ∨ a ∈ Long.lets q)}ᶜ ∧
          w ∈ Long.lets ((F.p c).pre.map F.prow ++ p₁ ++ [r]) ∧ F.col c φ w = φ w := by
        rcases h3 with h3 | ⟨h3, h6⟩
        · refine ⟨?_, (hlet w).2 (.inr h3), by rw [col_rows (sub1 w h3)]⟩
          rintro ⟨-, h7 | h7⟩
          · exact h7 (.inr c) (mem_inr.2 (.inr (sub1 w h3)))
          · exact dis w h3 h7
        · have h8 : F.Hld w.1 w := .inl ⟨rfl, h3⟩
          refine ⟨?_, (hlet w).2 (.inl ⟨_, h6, h8⟩), ?_⟩
          · rintro ⟨-, h7 | h7⟩
            · exact h7 (.inr c) (mem_inr.2 (.inl ⟨_, h6, h8⟩))
            · exact hpq _ h6 w h8 h7
          · rw [col_pre h6 h8]
            obtain ⟨i, k⟩ := w
            obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
            · exact absurd rfl h3
            · rfl
            · exact conp i h6
      have hu2 : (pos s : ℕ) ≤ pos u := hu.2.1
      have huw : (pos u : ℕ) ≤ pos w := by
        by_contra hlt
        have h7 : (pos w : ℕ) < pos u := by omega
        exact hu.2.2 w hsw h7 hw.1
      rcases Nat.lt_or_ge (pos u) (pos w) with hlt | hge
      · -- `u` is an exchanged `x` of a triple in `pre`
        have hau : (pos a : ℕ) ≤ pos u := by omega
        have hu1 := hu.1
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_or, not_forall, not_not] at hu1
        obtain ⟨⟨j, hj⟩, hq⟩ := hu1 hk
        obtain ⟨hu0, hug⟩ := (h5 u hu2 hlt).resolve_right hq
        have hH : ∃ i, F.Hld i u := by
          rcases j with i | c'
          · exact ⟨i, (mem_inl.1 hj).2⟩
          · rcases mem_inr.1 hj with ⟨i, -, h⟩ | h
            · exact ⟨i, h⟩
            · exfalso
              have hne : c ≠ c' := by
                rintro rfl
                have h0 : u = (u.1, 0) := Prod.ext rfl hu0
                rw [h0] at h
                exact hug (x_of h)
              rcases F.far c c' hne a (.inl hac) u (.inl h) with h8 | h8 <;> omega
        obtain ⟨i, hi⟩ := hH
        obtain ⟨v, hv1, hv2, hv3⟩ := hi.next hu0
        have hXi : ¬ i ∈ (F.p c).til := by
          rcases hi with ⟨-, h⟩ | ⟨h, -⟩
          · exact absurd hu0 h
          · exact fun h' => h.2.2.2.2 ⟨c, h'⟩
        have hvw : v = w := by
          by_contra hne
          have hne' : (pos v : ℕ) ≠ pos w := fun h => hne (pos.injective (Fin.ext h))
          rcases h5 v (by omega) (by omega) with ⟨h8, -⟩ | h8
          · exact hv2 h8
          · refine hXi (hv1 ▸ ?_)
            exact (show F.Hld v.1 v from .inl ⟨rfl, hv2⟩).til (sub2 v h8)
        subst hvw
        have hip : i ∈ (F.p c).pre := by
          rcases h3 with h3 | ⟨-, h6⟩
          · refine absurd ?_ hXi
            exact hv1 ▸ (show F.Hld v.1 v from .inl ⟨rfl, hv2⟩).til (sub1 v h3)
          · exact hv1 ▸ h6
        refine ⟨(hlet u).2 (.inl ⟨i, hip, hi⟩), ?_⟩
        rw [← hw.2.2, col_pre hip hi, col_pre hip (.inl ⟨hv1, hv2⟩)]
      · obtain rfl : u = w := pos.injective (Fin.ext (by omega))
        exact hw.2
    refine .long r (F.col c φ) cc fr L ?_ ?_ ?_ one ?_ run ?_
    · intro r' hr' u v h
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr'
        obtain ⟨h1, h2⟩ := prow_hld (hnT i hi) h
        rw [col_pre hi h1, col_pre hi h2]
      · have hl : s(u, v) ∈ blockLinks (F.p c).σ (F.p c).g (F.p c).til :=
          ((F.p c).con _).1 ⟨r', by rw [e]; exact List.mem_append_left _ hr', h⟩
        obtain ⟨h1, h2⟩ := block_mem hl
        rw [col_rows h1, col_rows h2]
        exact con r' hr' u v h
    · rintro b ⟨⟨r', hr', f, hl⟩, hb⟩ u hu hk
      have hb' : ∃ r' ∈ p₁, ∃ f, s((b, false), f) ∈ contacts (pos.bare.row r') :=
        (hH b r' hr' f hl).resolve_left fun h => hb ((hlet b).2 (.inl h))
      have hbr : b ∈ Long.lets (F.p c).rows := by
        obtain ⟨r', hr', f, h⟩ := hb'
        exact (block_mem (((F.p c).con _).1 ⟨r', by rw [e]; exact List.mem_append_left _ hr', h⟩)).1
      have hb1 : b ∉ Long.lets (p₁ ++ [r]) := fun h => hb ((hlet b).2 (.inr h))
      have hbq : b ∈ Long.lets q := by
        rw [e', lets_append, List.mem_append] at hbr
        exact hbr.resolve_left hb1
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := opn b hb' hb1
      have h6 := walk b hbr b w le_rfl h1.le h2 h3 (fun g h7 h8 => by
        rcases h7.eq_or_lt with h7 | h7
        · exact .inr (pos.injective (Fin.ext h7) ▸ hbq)
        · exact h5 g h7 h8) u hu hk
      rw [col_rows hbr, ← h4]; exact h6
    · intro a ha hfr u hu hk
      have hac := sub1 a (sub3 a ha)
      have hnx : (pos ((F.mix.line X).nx a) : ℕ) = pos a + 1 := (F.mix.line X).pos_nx (hkept a hac)
      obtain ⟨w, h1, h2, h3, h4, h5⟩ := stop a ha hfr
      have h6 := walk a hac _ w (by omega) (by omega) h2 h3 (fun g h7 h8 => h5 g (by omega) h8) u hu hk
      rw [← h4]; exact h6
    · intro a ha hfr u hu hk
      have hac := sub1 a (sub3 a ha)
      have hnx : (pos ((F.mix.line X).nx a) : ℕ) = pos a + 1 := (F.mix.line X).pos_nx (hkept a hac)
      have hu1 := hu.1.resolve_left (fun h => h hk)
      have hu2 : (pos ((F.mix.line X).nx a) : ℕ) ≤ pos u := hu.2.1
      have h1 : (pos u : ℕ) / K = pos ((F.mix.line X).nx a) / K := Long.Ops.stop_int (fun a h => .inl h) _ _ rfl hu
      have h2 : (pos ((F.mix.line X).nx a) : ℕ) / K = pos a / K := (F.mix.line X).int_nx (hkept a hac)
      have h3 : (pos a : ℕ) < pos u := by omega
      have h4 : (pos u : ℕ) < pos a + K := by
        have h5 := Nat.lt_mul_div_succ (pos u : ℕ) hK
        have h6 := Nat.mul_div_le (pos a : ℕ) K
        rw [h1, h2, Nat.mul_add, Nat.mul_one] at h5
        omega
      rcases (hlet u).1 hu1 with ⟨i, hi, h5⟩ | h5
      · by_cases h0 : u.2 = 0
        · obtain ⟨v, hv1, hv2, hv3⟩ := h5.next h0
          exact free a ha hfr v (.inr ⟨hv2, hv1 ▸ hi⟩) ⟨by omega, by omega⟩
        · rcases h5 with ⟨h5, -⟩ | ⟨-, h5, -⟩
          · exact free a ha hfr u (.inr ⟨h0, h5 ▸ hi⟩) ⟨by omega, by omega⟩
          · exact h0 h5
      · exact free a ha hfr u (.inl h5) ⟨by omega, by omega⟩
    · have hcol : ∀ x : Fin r.length × Bool, Long.sCol (F.col c φ) cc r x = Long.sCol φ cc r x := by
        intro x
        unfold Long.sCol
        split_ifs
        · exact col_rows (sub1 _ (sub3 _ (List.mem_map_of_mem (List.getElem_mem _))))
        · rfl
      intro x y hxy hx hy h
      rw [hcol, hcol] at h
      exact face x y hxy hx hy h

theorem prow_new {i : Fin t} (hi : ¬ F.inT i) {l : Sym2 (End (Lt t))} (h : l ∈ contacts (pos.bare.row (F.prow i))) (a : Lt t) :
    l ≠ pos.bare.lk a := by
  have t1 : ∀ k : Fin 3, k ≠ 0 → ∀ c, ((i, k) : Lt t) ∉ Long.lets (F.p c).rows := fun k hk c h => hi ⟨c, til_of hk h⟩
  have s1 := F.σ_out (t1 1 (by simp))
  have s2 := F.σ_out (t1 2 (by simp))
  have key : ∀ (u v : Lt t) (b : Bool), s((u, b), (v, b)) ≠ pos.bare.lk a := by
    intro u v b h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have h3 := congrArg Prod.snd h1
      have h4 := congrArg Prod.snd h2
      simp at h3 h4
      simp [h3] at h4
  simp only [Fin.isValue, ite_true, show (2 : Fin 3) ≠ 1 by decide, ite_false] at s1 s2
  rcases (prow_con hi l).1 h with rfl | ⟨hX, rfl | ⟨j, hj, rfl⟩⟩
  · rw [s1, s2]; exact key _ _ _
  · have t2 : ∀ c, ((i, 0) : Lt t) ∉ Long.lets (F.p c).rows := fun c h => hX.2.2.1 ⟨c, x_of h⟩
    have s3 := F.σ_out t2
    simp only [Fin.isValue, zero_ne_one, ite_false] at s3
    rw [s1, s3, Bool.not_not]; exact key _ _ _
  · have hR : F.XR j := ⟨i, hj, hX⟩
    have t2 : ∀ c, ((j, 0) : Lt t) ∉ Long.lets (F.p c).rows := fun c h => hR.not_glu ⟨c, x_of h⟩
    have hXj : ¬ F.Xc j := fun h => h.not_R hR
    have s3 := F.σ_out t2
    simp only [Fin.isValue, zero_ne_one, ite_false, hXj, decide_false, Bool.not_false] at s3
    simp only [hX, decide_true, Bool.not_true] at s2
    rw [s2, s3]; exact key _ _ _

/-- a row of the operation of a place belongs to a triple in `pre` or is a row of the place -/
theorem split_row {c : κ} {P Q : List (Long.LRow (Lt t))} {r : Long.LRow (Lt t)}
    (e : F.rows (.inr c) = P ++ r :: Q) : (∃ i ∈ (F.p c).pre, r = F.prow i ∧ ∀ r' ∈ P, ∃ j ∈ (F.p c).pre, r' = F.prow j) ∨
      ∃ p₁, P = (F.p c).pre.map F.prow ++ p₁ ∧ (F.p c).rows = p₁ ++ r :: Q := by
  rw [rows] at e
  rcases List.append_eq_append_iff.1 e with ⟨p₁, h1, h2⟩ | ⟨Q', h1, h2⟩
  · exact .inr ⟨p₁, h1, h2⟩
  · cases Q' with
    | nil => exact .inr ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
    | cons r' Q' =>
      have h3 : r = r' := by simpa using congrArg List.head? h2
      have h4 : r ∈ (F.p c).pre.map F.prow := by rw [h1, h3]; simp
      obtain ⟨i, hi, h5⟩ := List.mem_map.1 h4
      refine .inl ⟨i, hi, h5.symm, fun r' hr' => ?_⟩
      have h6 : r' ∈ (F.p c).pre.map F.prow := by rw [h1]; exact List.mem_append_left _ hr'
      obtain ⟨j, hj, h7⟩ := List.mem_map.1 h6
      exact ⟨j, hj, h7.symm⟩
theorem split_inl {i : Fin t} {P Q : List (Long.LRow (Lt t))} {r : Long.LRow (Lt t)}
    (e : F.rows (.inl i) = P ++ r :: Q) : r = F.prow i ∧ ¬ (Broken K pos i ∨ F.inT i ∨ F.inP i) := by
  have hr : r ∈ F.rows (.inl i) := by rw [e]; simp
  rw [rows] at hr
  split_ifs at hr with h
  · simp at hr
  · exact ⟨by simpa using hr, h⟩

variable (F) in
/-- the operations of the first half -/
noncomputable def ops (hK : 0 < K) (X : Finset (Fin t)) : Long.Ops (F.mix.line X) (Fin t ⊕ κ) where
  rows := F.rows
  once := once
  apart := apart
  kept := fun i a h => Mix.Cut.kept ((mem_rows_iff a).1 ⟨i, h⟩)
  nonempty := by
    rintro (i | c) h
    · obtain ⟨P, Q, h⟩ := List.append_of_mem h
      exact prow_ne i (split_inl h).1.symm
    · obtain ⟨P, Q, h⟩ := List.append_of_mem h
      rcases split_row h with ⟨i, -, h, -⟩ | ⟨p₁, -, h⟩
      · exact prow_ne i h.symm
      · exact (F.p c).nonempty (by rw [h]; simp)
  new := by
    rintro (i | c) r hr l hl ⟨a, -, rfl⟩
    · obtain ⟨P, Q, e⟩ := List.append_of_mem hr
      obtain ⟨rfl, h⟩ := split_inl e
      exact prow_new (fun h' => h (.inr (.inl h'))) hl a rfl
    · obtain ⟨P, Q, e⟩ := List.append_of_mem hr
      rcases split_row e with ⟨i, hi, rfl, -⟩ | ⟨p₁, -, h⟩
      · exact prow_new (inP_not ⟨c, hi⟩) hl a rfl
      · exact (F.p c).new r (by rw [h]; simp) _ hl a rfl
  low := by
    rintro (i | c) r hr b f hl
    · obtain ⟨P, Q, e⟩ := List.append_of_mem hr
      obtain ⟨rfl, h⟩ := split_inl e
      have := (prow_hld (fun h' => h (.inr (.inl h'))) hl).1
      exact Long.mem_lets.2 ⟨_, hr, mem_prow.2 this⟩
    · obtain ⟨P, Q, e⟩ := List.append_of_mem hr
      rcases split_row e with ⟨i, hi, rfl, -⟩ | ⟨p₁, rfl, h⟩
      · have := (prow_hld (inP_not ⟨c, hi⟩) hl).1
        exact Long.mem_lets.2 ⟨_, hr, mem_prow.2 this⟩
      · exact mem_inr.2 (.inr (block_mem (((F.p c).con _).1 ⟨r, by rw [h]; simp, hl⟩)).1)
  ok := by
    rintro (i | c) P r Q e
    · have hP : P = [] := by
        rw [rows] at e
        split_ifs at e with h
        · simp at e
        · rcases P with _ | ⟨r', P⟩
          · rfl
          · simpa using congrArg List.length e
      obtain ⟨rfl, h⟩ := split_inl e
      exact prow_ok rfl _ _ (by simp [hP]) i
    · rcases split_row e with ⟨i, hi, rfl, hP⟩ | ⟨p₁, rfl, h⟩
      · refine prow_ok rfl _ _ ?_ i
        intro r' hr' b f hl
        obtain ⟨j, hj, rfl⟩ := hP r' hr'
        exact Long.mem_lets.2 ⟨_, hr', mem_prow.2 (prow_hld (inP_not ⟨c, hj⟩) hl).1⟩
      · exact long_ok hK X h

theorem prow_in {i : Fin t} (hb : ¬ Broken K pos i) (hT : ¬ F.inT i) : ∃ j, F.prow i ∈ F.rows j := by
  by_cases hP : F.inP i
  · obtain ⟨c, hP⟩ := hP
    exact ⟨.inr c, by rw [rows]; exact List.mem_append_left _ (List.mem_map_of_mem hP)⟩
  · refine ⟨.inl i, ?_⟩
    rw [rows, ite_eq_right (by tauto)]; simp

theorem ops_E (hK : 0 < K) (X : Finset (Fin t)) : (F.ops hK X).E = F.mix.EL := by
  have pr : ∀ i, ¬ Broken K pos i → ¬ F.inT i → ∀ l, l ∈ contacts (pos.bare.row (F.prow i)) → l ∈ F.mix.EL := by
    intro i hb hT l hl
    rcases (prow_con hT l).1 hl with h | ⟨hX, h | ⟨j, hj, h⟩⟩
    · exact .inl ⟨i, hb, h⟩
    · exact .inr (.inl ⟨i, .inr (.inl ⟨rfl, hX⟩), h⟩)
    · exact .inr (.inr ⟨i, j, hj, .inr (.inr ⟨rfl, i, hj, hX⟩), h⟩)
  have pl : ∀ c l, (∃ r ∈ (F.p c).rows, l ∈ contacts (pos.bare.row r)) ↔ l ∈ blockLinks F.σ (F.p c).g (F.p c).til := by
    intro c l
    rw [(F.p c).con l]
    have e1 : ∀ i k, k ≠ 0 → i ∈ (F.p c).til → (F.p c).σ (i, k) = F.σ (i, k) := fun i k hk h => (σ_eq (mem_til hk h)).symm
    have e0 : ∀ i b, (i, b) ∈ (F.p c).g → (F.p c).σ (i, 0) = F.σ (i, 0) := fun i b h => (σ_eq (mem_x h)).symm
    constructor
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, j, hj, hi, h⟩)
      · exact .inl ⟨i, hi, by rw [h, e1 i 1 (by simp) hi, e1 i 2 (by simp) hi]⟩
      · exact .inr (.inl ⟨i, hi, by rw [h, e0 i _ hi, e1 i 1 (by simp) ((F.p c).g_til i hi)]⟩)
      · exact .inr (.inr ⟨i, j, hj, hi, by rw [h, e0 j _ hi, e1 i 2 (by simp) ((F.p c).g_til' i j hj hi)]⟩)
    · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, j, hj, hi, h⟩)
      · exact .inl ⟨i, hi, by rw [h, e1 i 1 (by simp) hi, e1 i 2 (by simp) hi]⟩
      · exact .inr (.inl ⟨i, hi, by rw [h, e0 i _ hi, e1 i 1 (by simp) ((F.p c).g_til i hi)]⟩)
      · exact .inr (.inr ⟨i, j, hj, hi, by rw [h, e0 j _ hi, e1 i 2 (by simp) ((F.p c).g_til' i j hj hi)]⟩)
  ext l
  constructor
  · rintro ⟨i | c, r, hr, hl⟩
    · obtain ⟨P, Q, h⟩ := List.append_of_mem hr
      obtain ⟨rfl, h⟩ := split_inl h
      exact pr i (by tauto) (by tauto) l hl
    · obtain ⟨P, Q, h⟩ := List.append_of_mem hr
      rcases split_row h with ⟨i, hi, rfl, -⟩ | ⟨p₁, -, h⟩
      · exact pr i (not_broken' hi) (inP_not ⟨c, hi⟩) l hl
      · rcases (pl c l).1 ⟨r, by rw [h]; simp, hl⟩ with ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, j, hj, hi, h⟩
        · exact .inl ⟨i, not_broken hi, h⟩
        · exact .inr (.inl ⟨i, .inl ⟨c, hi⟩, h⟩)
        · exact .inr (.inr ⟨i, j, hj, .inl ⟨c, hi⟩, h⟩)
  · have fp : ∀ c, l ∈ blockLinks F.σ (F.p c).g (F.p c).til → l ∈ (F.ops hK X).E := by
      intro c h
      obtain ⟨r, hr, hl⟩ := (pl c l).2 h
      exact ⟨.inr c, r, (by rw [rows]; exact List.mem_append_right _ hr : r ∈ F.rows (.inr c)), hl⟩
    have ft : ∀ i, ¬ Broken K pos i → ¬ F.inT i → l ∈ contacts (pos.bare.row (F.prow i)) → l ∈ (F.ops hK X).E := by
      intro i hb hT hl
      obtain ⟨j, hj⟩ := prow_in hb hT
      exact ⟨j, _, hj, hl⟩
    rintro (⟨i, hb, h⟩ | ⟨i, hg, h⟩ | ⟨i, j, hj, hg, h⟩)
    · by_cases hT : F.inT i
      · obtain ⟨c, hT⟩ := hT; exact fp c (.inl ⟨i, hT, h⟩)
      · exact ft i hb hT ((prow_con hT l).2 (.inl h))
    · rcases hg with ⟨c, hg⟩ | ⟨-, hX⟩ | ⟨hg, -⟩
      · exact fp c (.inr (.inl ⟨i, hg, h⟩))
      · exact ft i hX.2.1 hX.2.2.2.2 ((prow_con hX.2.2.2.2 l).2 (.inr ⟨hX, .inl h⟩))
      · simp at hg
    · rcases hg with ⟨c, hg⟩ | ⟨hg, -⟩ | ⟨-, k, hk, hX⟩
      · exact fp c (.inr (.inr ⟨i, j, hj, hg, h⟩))
      · simp at hg
      · obtain rfl : i = k := Fin.ext (by simp at hk; omega)
        exact ft i hX.2.1 hX.2.2.2.2 ((prow_con hX.2.2.2.2 l).2 (.inr ⟨hX, .inr ⟨j, hj, h⟩⟩))

/-! ### Counting -/

/-- each place saves one flip -/
theorem gain [Finite κ] (h : ∀ c, (F.p c).rem.ncard + 1 ≤ (F.p c).g.ncard) :
    {i | F.mix.Gl i}.ncard + Nat.card κ ≤ F.mix.g.ncard := by
  classical
  have := Fintype.ofFinite κ
  let gc : κ → Finset (Ct t) := fun c => Finset.univ.filter (· ∈ (F.p c).g)
  let Gc : κ → Finset (Fin t) := fun c => Finset.univ.filter (· ∈ (F.p c).rem)
  let X1 : Finset (Fin t) := Finset.univ.filter F.Xc
  let X2 : Finset (Fin t) := Finset.univ.filter F.XR
  have n1 : ∀ c, (F.p c).g.ncard = (gc c).card := fun c => by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [gc]
  have n2 : ∀ c, (F.p c).rem.ncard = (Gc c).card := fun c => by
    rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [Gc]
  have h1 : ∑ c, (Gc c).card + Nat.card κ ≤ ∑ c, (gc c).card := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ => by rw [← n1, ← n2]; exact h c
  have h2 : {i | F.mix.Gl i}.ncard ≤ ∑ c, (Gc c).card + X1.card + X2.card := by
    have : {i | F.mix.Gl i} ⊆ ((Finset.univ.biUnion Gc ∪ X1 ∪ X2 : Finset (Fin t)) : Set (Fin t)) := by
      rintro i (⟨c, hb⟩ | hX | hX)
      · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Gc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact .inl (.inl ⟨c, hb⟩)
      · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, X1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact .inl (.inr hX)
      · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, X2, Finset.mem_filter, Finset.mem_univ, true_and]
        exact .inr hX
    refine (Set.ncard_le_ncard this (Finset.finite_toSet _)).trans ?_
    rw [Set.ncard_coe_finset]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right Finset.card_biUnion_le _)) _)
  have h3 : ∑ c, (gc c).card + X1.card + X2.card ≤ F.mix.g.ncard := by
    have d1 : ∀ c ∈ (Finset.univ : Finset κ), ∀ c' ∈ (Finset.univ : Finset κ), c ≠ c' → Disjoint (gc c) (gc c') := by
      intro c _ c' _ hne
      rw [Finset.disjoint_left]
      rintro ⟨i, b⟩ h h'
      simp only [gc, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
      exact hne (own (mem_x h) (mem_x h'))
    have d2 : Disjoint (Finset.univ.biUnion gc) (X1.image fun i => ((i, true) : Ct t)) := by
      rw [Finset.disjoint_left]
      rintro _ h h'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h'
      simp only [gc, X1, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h hi
      obtain ⟨c, h⟩ := h
      exact hi.2.2.1 ⟨c, (F.p c).g_rem _ _ h⟩
    have d3 : Disjoint (Finset.univ.biUnion gc ∪ X1.image fun i => ((i, true) : Ct t)) (X2.image fun i => ((i, false) : Ct t)) := by
      rw [Finset.disjoint_left]
      rintro _ h h'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h'
      simp only [gc, X1, X2, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at h hi
      rcases h with ⟨c, h⟩ | ⟨j, -, h⟩
      · exact hi.not_glu ⟨c, (F.p c).g_rem _ _ h⟩
      · simp at h
    have i1 : ∀ b : Bool, Function.Injective fun i : Fin t => ((i, b) : Ct t) := fun b i j h => congrArg Prod.fst h
    rw [← Finset.card_biUnion d1, ← Finset.card_image_of_injective X1 (i1 true), ← Finset.card_image_of_injective X2 (i1 false),
      ← Finset.card_union_of_disjoint d2, ← Finset.card_union_of_disjoint d3, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro ⟨i, b⟩ h
    simp only [gc, X1, X2, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    rcases h with (⟨c, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩
    · exact .inl ⟨c, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inl ⟨rfl, hj⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inr (.inr ⟨rfl, hj⟩)
  omega

theorem prow_length (i : Fin t) : (F.prow i).length ≤ 4 := by
  rcases F.prow_spec i with ⟨-, j, -, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> rw [h] <;> simp

theorem size (i : Fin t ⊕ κ) {B : ℕ} (hB : ∀ c, (Long.lets (F.p c).rows).length + 4 * (F.p c).pre.length ≤ B) :
    (Long.lets (F.rows i)).length ≤ B + 4 := by
  rcases i with i | c
  · rw [rows]
    split_ifs
    · simp [Long.lets]
    · have := prow_length (F := F) i
      simp only [Long.lets, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_map]; omega
  · have : ∀ l : List (Fin t), (Long.lets (l.map F.prow)).length ≤ 4 * l.length := by
      intro l
      induction l with
      | nil => simp [Long.lets]
      | cons i l ih =>
        have e : Long.lets ((i :: l).map F.prow) = (F.prow i).map Prod.fst ++ Long.lets (l.map F.prow) := by simp [Long.lets]
        have := prow_length (F := F) i
        rw [e, List.length_append, List.length_map, List.length_cons]; omega
    have h1 := this (F.p c).pre
    have h2 := hB c
    rw [rows, lets_append, List.length_append]; omega

/-- **Places that are far apart save one flip each.** -/
theorem bound (h : Joining) : ∃ c' : ℚ, 0 ≤ c' ∧ ∀ (B : ℕ) (ε : ℚ), 0 < ε → ∃ K₀ : ℕ, ∀ K, K₀ ≤ K → 0 < K →
    ∃ n₀, ∀ t, n₀ ≤ 3 * t → ∀ (pos : Pos t) (m : ℕ) (κ : Type) (_ : Finite κ) (F : Fam K m pos κ),
      (∀ c, (F.p c).rem.ncard + 1 ≤ (F.p c).g.ncard) →
      (∀ c, (Long.lets (F.p c).rows).length + 4 * (F.p c).pre.length ≤ B) →
      ∃ N : ℕ, Reach N (List.ofFn pos.symm) (List.ofFn (goal t).symm) ∧ (N : ℚ) ≤ 4 * t - Nat.card κ + ε * t + c' := by
  obtain ⟨c', hc, h⟩ := mix_bound h
  refine ⟨c', hc, fun B ε hε => ?_⟩
  obtain ⟨K₀, h⟩ := h (B + 4) ε hε
  refine ⟨K₀, fun K h1 hK => ?_⟩
  obtain ⟨n₀, h⟩ := h K h1 hK
  refine ⟨n₀, fun t ht pos m κ _ F hg hB => ?_⟩
  obtain ⟨N, h2, h3⟩ := h t ht pos F.mix ∅ fun X _ =>
    ⟨_, inferInstance, F.ops hK X, fun i => size i hB, mem_rows_iff, ops_E hK X⟩
  refine ⟨N, h2, h3.trans ?_⟩
  have h4 : ({i | F.mix.Gl i}.ncard : ℚ) + Nat.card κ ≤ F.mix.g.ncard := by exact_mod_cast gain hg
  simp only [Finset.card_empty, Nat.cast_zero, zero_add, mul_one]
  linarith
end Fam
end Pos
end Pancake.FT
