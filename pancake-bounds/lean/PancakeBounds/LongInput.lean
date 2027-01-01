import PancakeBounds.PlanInput
import PancakeBounds.PlanTarget

/-!
# The first half of a plan with long rows

The start of a plan is a line of pancakes, cut at walls into intervals of at most `K` pancakes. An *operation* is a list of
rows; a row visits the links below some pancakes. `long_plan`: if every row is a single cut, a pair row with the lower pancake
first, an exchange row, or a *closed* row that can be carried out (`RowOk`), then the operations can be done in any order.

In a closed row, going down from an open upper end, the first pancake that is cut at all is cut in the same row or in an
earlier row of the same operation. Then the pieces that join two ends of the row are the same in every state of the other
operations. This is why one finite test for each row is enough.
-/

namespace Pancake.FT.Long
open Pancake.Rows
variable {α : Type} {n K : ℕ} {ι : Type}

/-- a line of pancakes; `a ∈ kept` says that the link below `a` is there -/
structure Line (α : Type) (n K : ℕ) where
  pos : α ≃ Fin n
  kept : Set α
  inside : ∀ a ∈ kept, ∃ b, (pos b : ℕ) = pos a + 1 ∧ (pos b : ℕ) / K = pos a / K

/-- a row: the pancakes whose lower links are visited, with `true` if the end of this pancake is the output -/
abbrev LRow (α : Type) := List (α × Bool)
/-- the pancakes whose lower links are cut by some rows -/
def lets (p : List (LRow α)) : List α := p.flatten.map Prod.fst

theorem mem_lets {p : List (LRow α)} {a : α} : a ∈ lets p ↔ ∃ r ∈ p, a ∈ r.map Prod.fst := by
  simp only [lets, List.mem_map, List.mem_flatten]
  constructor
  · rintro ⟨v, ⟨r, h1, h2⟩, rfl⟩; exact ⟨r, h1, v, h2, rfl⟩
  · rintro ⟨r, h1, v, h2, rfl⟩; exact ⟨v, ⟨r, h1, h2⟩, rfl⟩

namespace Line
variable (d : Line α n K)

theorem pos_inj {a b : α} (h : (d.pos a : ℕ) = d.pos b) : a = b := d.pos.injective (Fin.ext h)

/-- the next pancake -/
def nx (a : α) : α := if h : (d.pos a : ℕ) + 1 < n then d.pos.symm ⟨d.pos a + 1, h⟩ else a
/-- the link below `a` -/
def lk (a : α) : Sym2 (End α) := s((a, true), (d.nx a, false))
/-- the links at the start -/
def G : Links α := {l | ∃ a ∈ d.kept, l = d.lk a}

theorem nx_eq {a b : α} (h : (d.pos b : ℕ) = d.pos a + 1) : d.nx a = b := by
  have h1 : (d.pos a : ℕ) + 1 < n := h ▸ (d.pos b).2
  apply d.pos_inj
  rw [nx, dite_eq_left h1, h]; simp
theorem pos_nx {a : α} (h : a ∈ d.kept) : (d.pos (d.nx a) : ℕ) = d.pos a + 1 := by
  obtain ⟨b, hb, -⟩ := d.inside a h; rw [d.nx_eq hb, hb]
theorem int_nx {a : α} (h : a ∈ d.kept) : (d.pos (d.nx a) : ℕ) / K = d.pos a / K := by
  obtain ⟨b, hb, hi⟩ := d.inside a h; rw [d.nx_eq hb, hi]
theorem lk_inj {a b : α} (h : d.lk a = d.lk b) : a = b := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp at h; exact h

/-- the visit of a link -/
def vis (v : α × Bool) : Visit α :=
  if v.2 then ((d.nx v.1, false), (v.1, true)) else ((v.1, true), (d.nx v.1, false))
/-- a row with its ends -/
def row (r : LRow α) : Row α := r.map d.vis

theorem cut_vis (v : α × Bool) : cut (d.vis v) = d.lk v.1 := by
  rcases v with ⟨a, _ | _⟩
  · rfl
  · exact Sym2.eq_swap
theorem vis_ends (v : α × Bool) (b : Bool) : (if b then (d.vis v).2 else (d.vis v).1) = (v.1, true) ∨
    (if b then (d.vis v).2 else (d.vis v).1) = (d.nx v.1, false) := by
  rcases v with ⟨a, _ | _⟩ <;> cases b <;> simp [vis]

theorem mem_cuts_row {r : LRow α} {l} : l ∈ cuts (d.row r) ↔ ∃ a ∈ r.map Prod.fst, l = d.lk a := by
  simp only [cuts, row, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v.1, ⟨v, hv, rfl⟩, d.cut_vis v⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨_, ⟨v, hv, rfl⟩, (d.cut_vis v).symm⟩
theorem map_cut_row (r : LRow α) : (d.row r).map cut = (r.map Prod.fst).map d.lk := by
  simp only [row, List.map_map]
  exact List.map_congr_left fun v _ => d.cut_vis v

/-- the ends joined by a row lie at its cuts -/
theorem contact_end {r : LRow α} {e f : End α} (h : s(e, f) ∈ contacts (d.row r)) :
    ∃ a ∈ r.map Prod.fst, e = (a, true) ∨ e = (d.nx a, false) := by
  obtain ⟨A, v, v', B, h1, h2⟩ := mem_contacts_iff.1 h
  have hv : v ∈ d.row r := by rw [h1]; simp
  have hv' : v' ∈ d.row r := by rw [h1]; simp
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hv'
  rcases Sym2.eq_iff.1 h2 with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact ⟨u.1, List.mem_map_of_mem hu, by rw [h3]; exact d.vis_ends u true⟩
  · exact ⟨u'.1, List.mem_map_of_mem hu', by rw [h3]; exact d.vis_ends u' false⟩

/-! ### The first missing link -/

/-- `e` is the first pancake at or below `a` whose lower link is missing, if the missing ones are those of `R` -/
def Stop (R : Set α) (a e : α) : Prop :=
  e ∈ R ∧ (d.pos a : ℕ) ≤ d.pos e ∧ ∀ b, (d.pos a : ℕ) ≤ d.pos b → (d.pos b : ℕ) < d.pos e → b ∉ R

variable {d}
theorem Stop.self {R : Set α} {a : α} (h : a ∈ R) : d.Stop R a a := ⟨h, le_rfl, fun b h1 h2 => by omega⟩
theorem Stop.unique {R : Set α} {a e e' : α} (h : d.Stop R a e) (h' : d.Stop R a e') : e = e' := by
  apply d.pos_inj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact h'.2.2 e h.2.1 h1 h.1
  · exact h.2.2 e' h'.2.1 h1 h'.1
theorem Stop.nx {R : Set α} {a e : α} (h : d.Stop R a e) (ha : a ∉ R) (hk : a ∈ d.kept) : d.Stop R (d.nx a) e := by
  have h1 : (d.pos a : ℕ) ≠ d.pos e := fun h1 => ha (d.pos_inj h1 ▸ h.1)
  have h2 := h.2.1
  have h3 := d.pos_nx hk
  exact ⟨h.1, by omega, fun b hb hb' => h.2.2 b (by omega) hb'⟩
theorem Stop.mono {R R' : Set α} {a e : α} (h : d.Stop R a e) (he : e ∈ R') (hs : R' ⊆ R) : d.Stop R' a e :=
  ⟨he, h.2.1, fun b h1 h2 h3 => h.2.2 b h1 h2 (hs h3)⟩

theorem exists_stop {R : Set α} (hR : ∀ a, a ∉ d.kept → a ∈ R) : ∀ (m : ℕ) (a : α), n - (d.pos a : ℕ) = m →
    ∃ e, d.Stop R a e := by
  intro m
  induction m with
  | zero => intro a ha; have := (d.pos a).2; omega
  | succ m ih =>
    intro a ha
    by_cases h : a ∈ R
    · exact ⟨a, .self h⟩
    have hk : a ∈ d.kept := by by_contra hk; exact h (hR a hk)
    have h3 := d.pos_nx hk
    obtain ⟨e, he⟩ := ih (d.nx a) (by omega)
    refine ⟨e, he.1, by have := he.2.1; omega, fun b hb hb' => ?_⟩
    rcases Nat.lt_or_ge (d.pos b) (d.pos (d.nx a)) with h1 | h1
    · rwa [d.pos_inj (by omega : (d.pos b : ℕ) = d.pos a)]
    · exact he.2.2 b h1 hb'

open Classical in
variable (d) in
noncomputable def stop (R : Set α) (a : α) : α := if h : ∃ e, d.Stop R a e then h.choose else a
theorem Stop.eq {R : Set α} {a e : α} (h : d.Stop R a e) : d.stop R a = e := by
  have h' : ∃ e, d.Stop R a e := ⟨e, h⟩
  rw [stop, dite_eq_left h']; exact h'.choose_spec.unique h

variable (d) in
/-- the links below the pancakes outside `R`, and the links `Cn` -/
def H (R : Set α) (Cn : Links α) : Links α := {l | (∃ a, a ∉ R ∧ l = d.lk a) ∨ l ∈ Cn}

/-- **Pieces have a colour.** If the first pancakes without lower link, going down from the two ends of a contact, always
have the same colour, then this holds for any two pancakes of one piece. -/
theorem piece_const {R : Set α} (hR : ∀ a, a ∉ d.kept → a ∈ R) {Cn : Links α} {β : Type*} (φ : α → β)
    (h1 : ∀ e f : End α, s(e, f) ∈ Cn → ∀ u v, d.Stop R e.1 u → d.Stop R f.1 v → φ u = φ v) {a b : α}
    (h : SamePiece (d.H R Cn) a b) {e f : α} (ha : d.Stop R a e) (hb : d.Stop R b f) : φ e = φ f := by
  rw [← ha.eq, ← hb.eq]
  refine SamePiece.const (fun a => φ (d.stop R a)) ?_ h
  have key : ∀ a, a ∉ R → d.stop R a = d.stop R (d.nx a) := by
    intro a ha
    have hk : a ∈ d.kept := by by_contra hk; exact ha (hR a hk)
    obtain ⟨e, he⟩ := exists_stop hR _ a rfl
    rw [he.eq, (he.nx ha hk).eq]
  rintro e f (⟨a, ha, h⟩ | h)
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg φ (key a ha)
    · exact (congrArg φ (key a ha)).symm
  · obtain ⟨u, hu⟩ := exists_stop hR _ e.1 rfl
    obtain ⟨v, hv⟩ := exists_stop hR _ f.1 rfl
    show φ (d.stop R e.1) = φ (d.stop R f.1)
    rw [hu.eq, hv.eq]; exact h1 e f h u v hu hv
end Line

/-! ### Operations -/

/-- the end of a slot of a row -/
def sEnd (d : Line α n K) (r : LRow α) (x : Fin r.length × Bool) : End α :=
  if x.2 = (r[x.1]).2 then ((r[x.1]).1, true) else (d.nx (r[x.1]).1, false)
/-- the colour of a slot: `φ a` at the lower end of `a`, `c a` at the upper end below the link of `a` -/
def sCol {β : Type} (φ c : α → β) (r : LRow α) (x : Fin r.length × Bool) : β :=
  if x.2 = (r[x.1]).2 then φ (r[x.1]).1 else c (r[x.1]).1

theorem row_sEnd (d : Line α n K) (r : LRow α) : row (sEnd d r) (List.finRange r.length) = d.row r := by
  apply List.ext_getElem
  · simp [row, Line.row]
  · intro i h1 h2
    simp only [row, Line.row, List.getElem_map, List.getElem_finRange, sEnd, Line.vis, Fin.cast_mk, Fin.getElem_fin]
    cases (r[i]'(by simpa [Line.row] using h2)).2 <;> simp

/-- the upper end of `b` has a contact made by the rows `p`, but the link below `b` is cut neither by these rows nor by `r` -/
def Hang (d : Line α n K) (p : List (LRow α)) (r : LRow α) (b : α) : Prop :=
  (∃ r' ∈ p, ∃ f, s((b, false), f) ∈ contacts (d.row r')) ∧ b ∉ lets (p ++ [r])

/-- **Rows that work in every state.** `N` are the pancakes whose lower link is there and is not cut before this row is
done, `p` the earlier rows of the operation. In `long` the colour `φ` is the same at both ends of every contact of an
earlier row, and `c a` is the colour of the first pancake below the link of `a` whose lower link is missing (if it is
missing from the start, there is no condition). At most one pancake `a` of the row is *free*: there the next pancake of
the operation is behind a link that is missing from the start, and the upper end below the link of `a` is not joined to
any other end of the row. If the upper end of `b` has a contact already, but the link below `b` is still there (`Hang`), then
going down from `b` the first pancake whose lower link is missing has the colour of `b`, or its link is missing from the start. -/
inductive RowOk (d : Line α n K) (N : Set α) (p : List (LRow α)) : LRow α → Prop
  | one (v : α × Bool) : RowOk d N p [v]
  | pair (y z : α) (h : (d.pos y : ℕ) < d.pos z)
      (cut : ∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (d.row r') → b ∈ lets p) : RowOk d N p [(z, true), (y, false)]
  | ex (x₁ w₁ x₂ w₂ : α) (h : (d.pos x₁ : ℕ) < d.pos x₂) (h1 : d.nx x₁ = w₂) (h2 : d.nx x₂ = w₁)
      (cut : ∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (d.row r') → b ∈ lets p) :
      RowOk d N p [(w₁, true), (x₁, false), (x₂, true), (w₂, false)]
  | long (r : LRow α) {β : Type} (φ c : α → β) (fr : Set α) (L : List (Cut (Fin r.length)))
      (con : ∀ r' ∈ p, ∀ e f, s(e, f) ∈ contacts (d.row r') → φ e.1 = φ f.1)
      (opn : ∀ b, Hang d p r b → ∀ e, d.Stop Nᶜ b e → e ∈ d.kept → e ∈ lets (p ++ [r]) ∧ φ e = φ b)
      (stop : ∀ a ∈ r.map Prod.fst, a ∉ fr → ∀ e, d.Stop Nᶜ (d.nx a) e → e ∈ d.kept → e ∈ lets (p ++ [r]) ∧ φ e = c a)
      (one : ∀ a ∈ r.map Prod.fst, ∀ b ∈ r.map Prod.fst, a ∈ fr → b ∈ fr → a = b)
      (free : ∀ a ∈ r.map Prod.fst, a ∈ fr → ∀ e, d.Stop {b | b ∉ d.kept ∨ b ∈ lets (p ++ [r])} (d.nx a) e → e ∉ d.kept)
      (run : Run (List.finRange r.length) L)
      (face : ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 → (x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr) →
        (y.2 ≠ (r[y.1]).2 → (r[y.1]).1 ∉ fr) → sCol φ c r x = sCol φ c r y → Facing L x y) :
      RowOk d N p r

/-- the operations of the first half -/
structure Ops (d : Line α n K) (ι : Type) where
  rows : ι → List (LRow α)
  once : ∀ i, (lets (rows i)).Nodup
  apart : ∀ i j a, a ∈ lets (rows i) → a ∈ lets (rows j) → i = j
  kept : ∀ i, ∀ a ∈ lets (rows i), a ∈ d.kept
  nonempty : ∀ i, [] ∉ rows i
  /-- no contact is there from the start -/
  new : ∀ i, ∀ r ∈ rows i, ∀ l ∈ contacts (d.row r), l ∉ d.G
  /-- when an upper end is joined, the link below this pancake is cut in this operation, before or later -/
  low : ∀ i, ∀ r ∈ rows i, ∀ b f, s((b, false), f) ∈ contacts (d.row r) → b ∈ lets (rows i)
  ok : ∀ i p r q, rows i = p ++ r :: q → RowOk d {a | a ∈ d.kept ∧ ((∀ j, a ∉ lets (rows j)) ∨ a ∈ lets q)} p r

namespace Ops
variable {d : Line α n K} (o : Ops d ι)

/-- the rows of an operation -/
def R (i : ι) : List (Row α) := (o.rows i).map d.row
def F : Links α := {l | ∃ a ∈ d.kept, (∀ j, a ∉ lets (o.rows j)) ∧ l = d.lk a}
def E : Links α := {l | ∃ i, ∃ r ∈ o.rows i, l ∈ contacts (d.row r)}

/-- the pancakes whose lower link is missing after the operations `J` and the rows `p` -/
def done (J : List ι) (p : List (LRow α)) : Set α := {a | a ∉ d.kept ∨ (∃ j ∈ J, a ∈ lets (o.rows j)) ∨ a ∈ lets p}
/-- the contacts made by the operations `J` and the rows `p` -/
def con (J : List ι) (p : List (LRow α)) : Links α :=
  {l | (∃ j ∈ J, ∃ r ∈ o.rows j, l ∈ contacts (d.row r)) ∨ ∃ r ∈ p, l ∈ contacts (d.row r)}

variable {o}

theorem mem_rows {i : ι} {r : LRow α} (h : r ∈ o.rows i) : ∃ p q, o.rows i = p ++ r :: q := List.append_of_mem h

/-- both pancakes at a contact have their lower links cut in the operation -/
theorem con_rows {i : ι} {r : LRow α} (hr : r ∈ o.rows i) {x y : End α} (h : s(x, y) ∈ contacts (d.row r)) :
    x.1 ∈ lets (o.rows i) ∧ y.1 ∈ lets (o.rows i) := by
  have key : ∀ x y : End α, s(x, y) ∈ contacts (d.row r) → x.1 ∈ lets (o.rows i) := by
    rintro ⟨b, c⟩ y h
    cases c with
    | false => exact o.low i r hr b y h
    | true =>
      obtain ⟨a, ha, h1 | h1⟩ := d.contact_end h
      · cases h1; exact mem_lets.2 ⟨r, hr, ha⟩
      · simp at h1
  exact ⟨key x y h, key y x (by rwa [Sym2.eq_swap])⟩

/-- at a contact made by the rows `p`, the link below the pancake is cut by these rows, or the contact is at its upper end -/
theorem con_first {p : List (LRow α)} {r : LRow α} (hr : r ∈ p) {x y : End α} (h : s(x, y) ∈ contacts (d.row r)) :
    x.1 ∈ lets p ∨ x = (x.1, false) := by
  obtain ⟨a, ha, h1 | h1⟩ := d.contact_end h
  · exact .inl (by rw [h1]; exact mem_lets.2 ⟨r, hr, ha⟩)
  · exact .inr (by rw [h1])

/-- the links after some rows, without those of the next row -/
theorem after_sub {J : List ι} {p : List (LRow α)} {r : LRow α} :
    afterRows d.G ((J.map o.R).flatten ++ p.map d.row) \ cuts (d.row r) ⊆
      d.H (o.done J (p ++ [r])) (o.con J p) := by
  rintro l ⟨⟨⟨a, ha, rfl⟩, h1⟩ | ⟨r', hr', hl⟩, h2⟩
  · refine .inl ⟨a, ?_, rfl⟩
    rintro (h | ⟨j, hj, h⟩ | h)
    · exact h ha
    · obtain ⟨r', h3, h4⟩ := mem_lets.1 h
      refine h1 ⟨d.row r', List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem hj, List.mem_map_of_mem h3⟩), ?_⟩
      exact d.mem_cuts_row.2 ⟨a, h4, rfl⟩
    · obtain ⟨r', h3, h4⟩ := mem_lets.1 h
      rcases List.mem_append.1 h3 with h3 | h3
      · exact h1 ⟨d.row r', List.mem_append_right _ (List.mem_map_of_mem h3), d.mem_cuts_row.2 ⟨a, h4, rfl⟩⟩
      · rw [List.mem_singleton.1 h3] at h4
        exact h2 (d.mem_cuts_row.2 ⟨a, h4, rfl⟩)
  · refine .inr ?_
    rcases List.mem_append.1 hr' with h | h
    · obtain ⟨_, h3, h4⟩ := List.mem_flatten.1 h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h3
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h4
      exact .inl ⟨j, hj, r₀, hr₀, hl⟩
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
      exact .inr ⟨r₀, hr₀, hl⟩

/-! ### Every row works in every state -/

theorem lets_part {i : ι} {p q : List (LRow α)} (e : o.rows i = p ++ q) {a : α} (h : a ∈ lets p) : a ∈ lets (o.rows i) := by
  obtain ⟨r', h1, h2⟩ := mem_lets.1 h
  exact mem_lets.2 ⟨r', by rw [e]; simp [h1], h2⟩

theorem lets_later {i : ι} {p q : List (LRow α)} (e : o.rows i = p ++ q) {a : α} (h : a ∈ lets q) :
    a ∈ lets (o.rows i) ∧ a ∉ lets p := by
  obtain ⟨r', h1, h2⟩ := mem_lets.1 h
  refine ⟨mem_lets.2 ⟨r', by rw [e]; simp [h1], h2⟩, fun h' => ?_⟩
  have := o.once i
  rw [e] at this
  simp only [lets, List.flatten_append, List.map_append, List.nodup_append] at this
  exact this.2.2 a h' a h rfl

/-- the pancakes whose lower link is there and is not cut before the rows `q` -/
def quiet (o : Ops d ι) (q : List (LRow α)) : Set α := {a | a ∈ d.kept ∧ ((∀ j, a ∉ lets (o.rows j)) ∨ a ∈ lets q)}

theorem quiet_not {i : ι} {p q : List (LRow α)} (e : o.rows i = p ++ q) {a : α} (h : a ∈ lets p) : a ∉ o.quiet q := by
  rintro ⟨-, h' | h'⟩
  · exact h' i (lets_part e h)
  · exact (lets_later e h').2 h

/-- going down to the next pancake that is not quiet, no link is missing -/
theorem quiet_stop {J : List ι} {i : ι} (hi : i ∉ J) {p q : List (LRow α)} (e : o.rows i = p ++ q) {a b : α}
    (h : d.Stop (o.quiet q)ᶜ a b) (hb : b ∈ o.done J p) : d.Stop (o.done J p) a b := by
  refine h.mono hb ?_
  rintro g (hg | ⟨j, hj, hg⟩ | hg) h
  · exact hg h.1
  · rcases h.2 with h6 | h6
    · exact h6 j hg
    · exact hi (o.apart i j g (lets_later e h6).1 hg ▸ hj)
  · exact quiet_not e hg h

theorem Hang.prev {p : List (LRow α)} {r : LRow α} {b : α} (h : Hang d p r b) : ∃ a ∈ lets p, d.nx a = b := by
  obtain ⟨⟨r', hr', f, hl⟩, -⟩ := h
  obtain ⟨a, ha, h1 | h1⟩ := d.contact_end hl
  · simp at h1
  · exact ⟨a, mem_lets.2 ⟨r', hr', ha⟩, by simpa using (congrArg Prod.fst h1).symm⟩

theorem Hang.unique {i : ι} {p : List (LRow α)} {r : LRow α} {q : List (LRow α)} (e : o.rows i = p ++ r :: q) {b b' u : α}
    (h : Hang d p r b) (h' : Hang d p r b') (hu : d.Stop (o.quiet q)ᶜ b u) (hu' : d.Stop (o.quiet q)ᶜ b' u) : b = b' := by
  have e' : o.rows i = (p ++ [r]) ++ q := by rw [e]; simp
  have key : ∀ b b', Hang d p r b' → d.Stop (o.quiet q)ᶜ b u → d.Stop (o.quiet q)ᶜ b' u → ¬ (d.pos b : ℕ) < d.pos b' := by
    intro b b' h' hu hu' hlt
    obtain ⟨a, ha, rfl⟩ := Hang.prev h'
    have h1 := d.pos_nx (o.kept i a (lets_part e ha))
    have h2 := hu'.2.1
    refine hu.2.2 a (by omega) (by omega) (quiet_not e' ?_)
    rw [lets, List.flatten_append, List.map_append]; exact List.mem_append_left _ ha
  apply d.pos_inj
  have h1 := key b b' h' hu hu'
  have h2 := key b' b h hu' hu
  omega

/-- Colours of the pieces at the cuts of a row: two ends on one piece have the same colour. Here `u` is the first pancake
without lower link below `a`, and `v` the one below `b`. -/
theorem colour {J : List ι} {i : ι} (hi : i ∉ J) {p : List (LRow α)} {r : LRow α} {q : List (LRow α)}
    (e : o.rows i = p ++ r :: q) {β : Type} (φ : α → β)
    (con : ∀ r' ∈ p, ∀ x y, s(x, y) ∈ contacts (d.row r') → φ x.1 = φ y.1)
    (opn : ∀ b, Hang d p r b → ∀ e, d.Stop (o.quiet q)ᶜ b e → e ∈ d.kept → e ∈ lets (p ++ [r]) ∧ φ e = φ b)
    {a b u v : α}
    (h : SamePiece (afterRows d.G ((J.map o.R).flatten ++ p.map d.row) \ cuts (d.row r)) a b)
    (ha : d.Stop (o.done J (p ++ [r])) a u) (hb : d.Stop (o.done J (p ++ [r])) b v) :
    (u ∈ lets (p ++ [r]) → (v ∈ lets (p ++ [r]) ∧ φ u = φ v) ∨ v ∉ d.kept ∧ ∃ g, Hang d p r g ∧ d.Stop (o.quiet q)ᶜ g v) ∧
    (u ∉ d.kept → (∀ g, Hang d p r g → ¬ d.Stop (o.quiet q)ᶜ g u) → u = v) := by
  classical
  have e' : o.rows i = (p ++ [r]) ++ q := by rw [e]; simp
  have hk : ∀ g, g ∈ lets (p ++ [r]) → g ∈ d.kept := fun g hg => o.kept i g (lets_part e' hg)
  let ψ : α → Option β ⊕ α := fun g =>
    if g ∈ lets (p ++ [r]) then .inl (some (φ g)) else if g ∈ d.kept then .inl none else
      if h : ∃ b, Hang d p r b ∧ d.Stop (o.quiet q)ᶜ b g then .inl (some (φ h.choose)) else .inr g
  have h1 := Line.piece_const (d := d) (R := o.done J (p ++ [r])) (fun a ha => .inl ha) ψ (Cn := o.con J p) ?_
    (h.mono_links after_sub) ha hb
  · simp only [ψ] at h1
    refine ⟨fun hu => ?_, fun hu hg => ?_⟩
    · rw [ite_eq_left hu] at h1
      by_cases hv : v ∈ lets (p ++ [r])
      · rw [ite_eq_left hv] at h1
        exact .inl ⟨hv, Option.some.inj (Sum.inl.inj h1)⟩
      · rw [ite_eq_right hv] at h1
        split_ifs at h1 with h2 h3
        · simp at h1
        · exact .inr ⟨h2, h3⟩
    · rw [ite_eq_right fun h => hu (hk u h), ite_eq_right hu, dite_eq_right (by push Not; exact hg)] at h1
      split_ifs at h1
      exact Sum.inr.inj h1
  · rintro x y (⟨j, hj, r', hr', hl⟩ | ⟨r', hr', hl⟩)
    · obtain ⟨h2, h3⟩ := con_rows hr' hl
      have hno : ∀ g, g ∈ lets (o.rows j) → g ∉ lets (p ++ [r]) := fun g hg hg' =>
        hi (o.apart i j g (lets_part e' hg') hg ▸ hj)
      intro u v hu hv
      obtain rfl := hu.unique (.self (.inr (.inl ⟨j, hj, h2⟩)))
      obtain rfl := hv.unique (.self (.inr (.inl ⟨j, hj, h3⟩)))
      simp only [ψ]
      rw [ite_eq_right (hno _ h2), ite_eq_right (hno _ h3), ite_eq_left (o.kept j _ h2), ite_eq_left (o.kept j _ h3)]
    · have sub : ∀ g, g ∈ lets p → g ∈ lets (p ++ [r]) := fun g hg => by
        obtain ⟨r'', h4, h5⟩ := mem_lets.1 hg
        exact mem_lets.2 ⟨r'', by simp [h4], h5⟩
      -- the colour at one end
      have key : ∀ x y : End α, s(x, y) ∈ contacts (d.row r') → ∀ u, d.Stop (o.done J (p ++ [r])) x.1 u →
          ψ u = .inl (some (φ x.1)) := by
        intro x y hl u hu
        by_cases hx : x.1 ∈ lets (p ++ [r])
        · obtain rfl := hu.unique (.self (.inr (.inr hx)))
          exact ite_eq_left hx
        · rcases con_first hr' hl with h2 | h2
          · exact absurd (sub _ h2) hx
          rw [h2] at hl
          have hH : Hang d p r x.1 := ⟨⟨r', hr', _, hl⟩, hx⟩
          obtain ⟨e₁, he₁⟩ := Line.exists_stop (d := d) (R := (o.quiet q)ᶜ) (fun a ha h => ha h.1) _ x.1 rfl
          by_cases hk₁ : e₁ ∈ d.kept
          · obtain ⟨h3, h4⟩ := opn _ hH e₁ he₁ hk₁
            obtain rfl := hu.unique (quiet_stop hi e' he₁ (.inr (.inr h3)))
            rw [← h4]; exact ite_eq_left h3
          · obtain rfl := hu.unique (quiet_stop hi e' he₁ (.inl hk₁))
            have h3 : ∃ b, Hang d p r b ∧ d.Stop (o.quiet q)ᶜ b u := ⟨_, hH, he₁⟩
            simp only [ψ]
            rw [ite_eq_right fun h => hk₁ (hk u h), ite_eq_right hk₁, dite_eq_left h3,
              Hang.unique e h3.choose_spec.1 hH h3.choose_spec.2 he₁]
      intro u v hu hv
      rw [key x y hl u hu, key y x (by rwa [Sym2.eq_swap]) v hv, con r' hr' x y hl]

/-- the piece at the lower end of a pancake `y` of the row stays above `y` -/
theorem above {J : List ι} {i : ι} (hi : i ∉ J) {p : List (LRow α)} {r : LRow α} {q : List (LRow α)}
    (e : o.rows i = p ++ r :: q) (cut : ∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (d.row r') → b ∈ lets p)
    {y : α} (hy : y ∈ r.map Prod.fst) {b : α} (hb : (d.pos y : ℕ) < d.pos b) :
    ¬ SamePiece (afterRows d.G ((J.map o.R).flatten ++ p.map d.row) \ cuts (d.row r)) y b := by
  intro h
  have hy' : y ∈ lets (p ++ [r]) := mem_lets.2 ⟨r, by simp, hy⟩
  have hyp : y ∉ lets p := (lets_later e (mem_lets.2 ⟨r, by simp, hy⟩)).2
  obtain ⟨f, hf⟩ := Line.exists_stop (d := d) (R := o.done J (p ++ [r])) (fun a ha => .inl ha) _ b rfl
  have hcut : ∀ r' ∈ p, ∀ x x' : End α, s(x, x') ∈ contacts (d.row r') → x.1 ∈ lets p := by
    intro r' hr' x x' hl
    rcases con_first hr' hl with h2 | h2
    · exact h2
    · rw [h2] at hl; exact cut r' hr' _ _ hl
  have hH : ∀ g, ¬ Hang d p r g := by
    rintro g ⟨⟨r', hr', f, hl⟩, hg⟩
    obtain ⟨r'', h4, h5⟩ := mem_lets.1 (cut r' hr' g f hl)
    exact hg (mem_lets.2 ⟨r'', by simp [h4], h5⟩)
  have h2 : f = y := by
    rcases (colour hi e (fun g => g = y) (fun r' hr' x x' hl => by
      have h2 := hcut r' hr' x x' hl
      have h3 := hcut r' hr' x' x (by rwa [Sym2.eq_swap])
      exact propext ⟨fun h => absurd (h ▸ h2) hyp, fun h => absurd (h ▸ h3) hyp⟩)
      (fun b hb => absurd hb (hH b)) h (.self (.inr (.inr hy'))) hf).1 hy' with ⟨-, h1⟩ | ⟨-, g, h1, -⟩
    · simpa using h1
    · exact absurd h1 (hH g)
  have := hf.2.1
  rw [h2] at this; omega

theorem row_works [DecidableEq α] {J : List ι} {i : ι} (hi : i ∉ J) {p : List (LRow α)} {r : LRow α} {q : List (LRow α)}
    (e : o.rows i = p ++ r :: q) {T : Stack α} (hT : Full T)
    (hG : Realizes T (afterRows d.G ((J.map o.R).flatten ++ p.map d.row)))
    (hc : cuts (d.row r) ⊆ afterRows d.G ((J.map o.R).flatten ++ p.map d.row)) (hn : ((d.row r).map cut).Nodup) :
    Works (afterRows d.G ((J.map o.R).flatten ++ p.map d.row)) (d.row r) := by
  have e' : o.rows i = (p ++ [r]) ++ q := by rw [e]; simp
  have own : ∀ a ∈ r.map Prod.fst, a ∈ lets (p ++ [r]) := fun a ha => mem_lets.2 ⟨r, by simp, ha⟩
  have inR : ∀ a ∈ lets (p ++ [r]), a ∈ o.done J (p ++ [r]) := fun a ha => .inr (.inr ha)
  have isk : ∀ a ∈ r.map Prod.fst, a ∈ d.kept := fun a ha => o.kept i a (lets_part e' (own a ha))
  have hab : (∀ r' ∈ p, ∀ b f, s((b, false), f) ∈ contacts (d.row r') → b ∈ lets p) → ∀ y ∈ r.map Prod.fst, ∀ b,
      (d.pos y : ℕ) < d.pos b → ¬ SamePiece (afterRows d.G ((J.map o.R).flatten ++ p.map d.row) \ cuts (d.row r)) y b :=
    fun cut y hy b hb => above hi e cut hy hb
  rcases o.ok i p r q e with v | ⟨y, z, hyz, cut⟩ | ⟨x₁, w₁, x₂, w₂, h12, h1, h2, cut⟩ |
    ⟨_, φ, c, fr, L, con, opn, stop, one, free, run, face⟩
  · refine works_of_arrangement hT hG hc hn [((0 : Fin 1), true)] (.cons [] [] .nil) fun x x' hne _ => ?_
    exact absurd (Subsingleton.elim (α := Fin 1) x.1 x'.1) hne
  · have p1 := d.pos_nx (isk y (by simp))
    have p2 := d.pos_nx (isk z (by simp))
    refine works_ordRow hT hG y (d.nx y) z (d.nx z) hc hn ?_
    rintro ⟨x, b⟩ hx h
    fin_cases x <;> cases b
    · exact hab cut y (by simp) (d.nx z) (by omega) h
    · exact hab cut y (by simp) z hyz h
    · exact hx rfl
    · exact hab cut y (by simp) (d.nx y) (by omega) h
  · have p1 := d.pos_nx (isk x₁ (by simp))
    have p2 := d.pos_nx (isk x₂ (by simp))
    have p3 := d.pos_nx (isk w₁ (by simp))
    have p4 := d.pos_nx (isk w₂ (by simp))
    rw [h1] at p1
    rw [h2] at p2
    refine works_exRow hT hG x₁ w₁ (d.nx w₁) x₂ w₂ (d.nx w₂) (by simp [Line.row, Line.vis, exRow, h1, h2]) hc hn ?_ ?_
    · rintro ⟨x, b⟩ hx h
      fin_cases x <;> cases b
      · exact hab cut x₁ (by simp) (d.nx w₁) (by omega) h
      · exact hab cut x₁ (by simp) w₁ (by omega) h
      · exact hx rfl
      · exact hab cut x₁ (by simp) w₂ (by omega) h
      · exact hab cut x₁ (by simp) w₁ (by omega) h
      · exact hab cut x₁ (by simp) x₂ (by omega) h
      · exact hab cut x₁ (by simp) w₂ (by omega) h
      · exact hab cut x₁ (by simp) (d.nx w₂) (by omega) h
    · exact hab cut x₂ (by simp) (d.nx w₁) (by omega)
  · have hm : ∀ x : Fin r.length × Bool, (r[x.1]).1 ∈ r.map Prod.fst :=
      fun x => List.mem_map_of_mem (List.getElem_mem _)
    have hs : ∀ x : Fin r.length × Bool, (x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr) →
        ∃ u, d.Stop (o.done J (p ++ [r])) (sEnd d r x).1 u ∧
        (u ∈ lets (p ++ [r]) ∧ φ u = sCol φ c r x ∨ u ∉ d.kept ∧ (sEnd d r x).1 = d.nx (r[x.1]).1) := by
      intro x hx
      unfold sEnd sCol
      split_ifs with h0
      · exact ⟨_, .self (inR _ (own _ (hm x))), .inl ⟨own _ (hm x), rfl⟩⟩
      · obtain ⟨f, h1⟩ := Line.exists_stop (d := d)
          (R := (o.quiet q)ᶜ) (fun a ha h => ha h.1) _ (d.nx (r[x.1]).1) rfl
        obtain ⟨u, hu⟩ := Line.exists_stop (d := d) (R := o.done J (p ++ [r])) (fun a ha => .inl ha) _
          (d.nx (r[x.1]).1) rfl
        refine ⟨u, hu, ?_⟩
        by_cases hk : u ∈ d.kept
        · have hfR : f ∈ o.done J (p ++ [r]) := by
            by_cases hf : f ∈ d.kept
            · exact inR _ (stop _ (hm x) (hx h0) f h1 hf).1
            · exact .inl hf
          have huf : u = f := by
            apply d.pos_inj
            by_contra hne
            rcases lt_or_gt_of_ne hne with h3 | h3
            · have h4 := h1.2.2 u hu.2.1 h3
              simp only [quiet, Set.mem_compl_iff, not_not, Set.mem_ofPred_eq] at h4
              replace h4 := h4.2
              rcases hu.1 with h5 | ⟨j, hj, h5⟩ | h5
              · exact h5 hk
              · rcases h4 with h4 | h4
                · exact h4 j h5
                · exact hi (o.apart i j u (lets_later e' h4).1 h5 ▸ hj)
              · rcases h4 with h4 | h4
                · exact h4 i (lets_part e' h5)
                · exact (lets_later e' h4).2 h5
            · exact hu.2.2 f h1.2.1 h3 hfR
          subst huf
          exact .inl (stop _ (hm x) (hx h0) u h1 hk)
        · exact .inr ⟨hk, rfl⟩
    have hfree : ∀ x : Fin r.length × Bool, ¬ (x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr) →
        ∃ u, d.Stop (o.done J (p ++ [r])) (sEnd d r x).1 u ∧ u ∉ lets (p ++ [r]) ∧
          (sEnd d r x).1 = d.nx (r[x.1]).1 := by
      intro x hx
      push Not at hx
      have h0 : (sEnd d r x).1 = d.nx (r[x.1]).1 := by rw [sEnd, ite_eq_right hx.1]
      obtain ⟨u, hu⟩ := Line.exists_stop (d := d) (R := o.done J (p ++ [r])) (fun a ha => .inl ha) _
        (sEnd d r x).1 rfl
      refine ⟨u, hu, fun h1 => ?_, h0⟩
      rw [h0] at hu
      refine free _ (hm x) hx.2 u (hu.mono (.inr h1) ?_) (o.kept i u (lets_part e' h1))
      rintro g (hg | hg)
      · exact .inl hg
      · exact .inr (.inr hg)
    have hnd : (r.map Prod.fst).Nodup := by
      have := o.once i
      rw [e'] at this
      simp only [lets, List.flatten_append, List.map_append, List.nodup_append, List.flatten_cons,
        List.flatten_nil, List.append_nil] at this
      exact this.1.2.1
    have hlet : ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 → (r[x.1]).1 ≠ (r[y.1]).1 := by
      intro x y hxy h
      have := (List.Nodup.getElem_inj_iff hnd (i := x.1) (j := y.1) (hi := by simp) (hj := by simp)).1 (by simpa using h)
      exact hxy (Fin.ext this)
    -- two open upper ends cannot lead to the same missing link
    have htwo : ∀ (x y : Fin r.length × Bool) (u : α), x.1 ≠ y.1 → (sEnd d r x).1 = d.nx (r[x.1]).1 →
        (sEnd d r y).1 = d.nx (r[y.1]).1 → d.Stop (o.done J (p ++ [r])) (sEnd d r x).1 u →
        d.Stop (o.done J (p ++ [r])) (sEnd d r y).1 u → False := by
      intro x y u hxy h6 h7 h1 h3
      rw [h6] at h1
      rw [h7] at h3
      have p1 := d.pos_nx (isk _ (hm x))
      have p2 := d.pos_nx (isk _ (hm y))
      have q1 := h1.2.1
      have q2 := h3.2.1
      have hne' : (d.pos (r[x.1]).1 : ℕ) ≠ d.pos (r[y.1]).1 := fun h => hlet x y hxy (d.pos_inj h)
      rcases lt_or_gt_of_ne hne' with h8 | h8
      · exact h1.2.2 _ (by omega) (by omega) (inR _ (own _ (hm y)))
      · exact h3.2.2 _ (by omega) (by omega) (inR _ (own _ (hm x)))
    -- the missing link below an open upper end is not below a hanging pancake
    have hwall : ∀ (x : Fin r.length × Bool) (u : α), (sEnd d r x).1 = d.nx (r[x.1]).1 →
        d.Stop (o.done J (p ++ [r])) (sEnd d r x).1 u → ∀ g, Hang d p r g → ¬ d.Stop (o.quiet q)ᶜ g u := by
      intro x u h6 h1 g hg h2
      obtain ⟨a, ha, rfl⟩ := Hang.prev hg
      rw [h6] at h1
      have p1 := d.pos_nx (isk _ (hm x))
      have p2 := d.pos_nx (o.kept i a (lets_part e ha))
      have q1 := h1.2.1
      have q2 := h2.2.1
      have ha' : a ∈ lets (p ++ [r]) := by
        obtain ⟨r'', h4, h5⟩ := mem_lets.1 ha
        exact mem_lets.2 ⟨r'', by simp [h4], h5⟩
      have hne : (d.pos a : ℕ) ≠ d.pos (r[x.1]).1 := fun h =>
        (lets_later e (mem_lets.2 ⟨r, by simp, hm x⟩)).2 (d.pos_inj h ▸ ha)
      rcases lt_or_gt_of_ne hne with h8 | h8
      · exact h2.2.2 _ (by omega) (by omega) (quiet_not e' (own _ (hm x)))
      · exact h1.2.2 _ (by omega) (by omega) (inR _ ha')
    -- a free end is not joined to another end
    have hno : ∀ x y : Fin r.length × Bool, x.1 ≠ y.1 → ¬ (x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr) →
        ¬ SamePiece (afterRows d.G ((J.map o.R).flatten ++ p.map d.row) \ cuts (d.row r)) (sEnd d r x).1 (sEnd d r y).1 := by
      intro x y hxy hx h
      obtain ⟨u, h1, h2, h3⟩ := hfree x hx
      by_cases hy : y.2 ≠ (r[y.1]).2 → (r[y.1]).1 ∉ fr
      · obtain ⟨v, h4, h5⟩ := hs y hy
        obtain ⟨c1, c2⟩ := colour hi e φ con opn h.symm h4 h1
        rcases h5 with ⟨h5, -⟩ | ⟨h5, h6⟩
        · rcases c1 h5 with ⟨h7, -⟩ | ⟨-, g, h7, h8⟩
          · exact h2 h7
          · exact hwall x u h3 h1 g h7 h8
        · obtain rfl := c2 h5 (hwall y v h6 h4)
          exact htwo x y v hxy h3 h6 h1 h4
      · push Not at hx hy
        exact hlet x y hxy (one _ (hm x) _ (hm y) hx.2 hy.2)
    have hr := row_sEnd d r
    rw [← hr] at hc hn ⊢
    refine works_named hT hG (sEnd d r) (fun i => List.mem_finRange i) hc hn L run fun x y hxy h => ?_
    rw [hr] at h
    have hx : x.2 ≠ (r[x.1]).2 → (r[x.1]).1 ∉ fr := by
      by_contra hx; exact hno x y hxy hx h
    have hy : y.2 ≠ (r[y.1]).2 → (r[y.1]).1 ∉ fr := by
      by_contra hy; exact hno y x hxy.symm hy h.symm
    refine face x y hxy hx hy ?_
    obtain ⟨u, h1, h2⟩ := hs x hx
    obtain ⟨v, h3, h4⟩ := hs y hy
    obtain ⟨c1, c2⟩ := colour hi e φ con opn h h1 h3
    rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · rcases h4 with ⟨h10, h9⟩ | ⟨h9, h10⟩
      · rcases c1 h5 with ⟨-, h8⟩ | ⟨h8, -⟩
        · rw [← h6, ← h9, h8]
        · exact absurd (o.kept i v (lets_part e' h10)) h8
      · rcases c1 h5 with ⟨h7, -⟩ | ⟨-, g, h7, h8⟩
        · exact absurd (o.kept i v (lets_part e' h7)) h9
        · exact (hwall y v h10 h3 g h7 h8).elim
    · obtain rfl := c2 h5 (hwall x u h6 h1)
      rcases h4 with ⟨h7, -⟩ | ⟨-, h7⟩
      · exact absurd (o.kept i u (lets_part e' h7)) h5
      · exact (htwo x y u hxy h6 h7 h1 h3).elim

theorem R_cut (i : ι) : (o.R i).flatten.map cut = (lets (o.rows i)).map d.lk := by
  have : (o.R i).flatten = (o.rows i).flatten.map d.vis := by rw [List.map_flatten]; rfl
  rw [this, lets, List.map_map, List.map_map]
  exact List.map_congr_left fun v _ => d.cut_vis v

theorem mem_cut_R {J : List ι} {l} : (∃ v ∈ (J.map o.R).flatten.flatten, l = cut v) ↔
    ∃ j ∈ J, ∃ a ∈ lets (o.rows j), l = d.lk a := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨r, hr, hv⟩ := List.mem_flatten.1 hv
    obtain ⟨_, h1, h2⟩ := List.mem_flatten.1 hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h1
    have : cut v ∈ (o.R j).flatten.map cut := List.mem_map_of_mem (List.mem_flatten.2 ⟨r, h2, hv⟩)
    rw [R_cut] at this
    obtain ⟨a, ha, h⟩ := List.mem_map.1 this
    exact ⟨j, hj, a, ha, h.symm⟩
  · rintro ⟨j, hj, a, ha, rfl⟩
    have : d.lk a ∈ (o.R j).flatten.map cut := by rw [R_cut]; exact List.mem_map_of_mem ha
    obtain ⟨v, hv, h⟩ := List.mem_map.1 this
    obtain ⟨r, h2, hv⟩ := List.mem_flatten.1 hv
    exact ⟨v, List.mem_flatten.2 ⟨r, List.mem_flatten.2 ⟨_, List.mem_map_of_mem hj, h2⟩, hv⟩, h.symm⟩

theorem proper {J : List ι} (hJ : J.Nodup) : Proper d.G (J.map o.R).flatten := by
  have hm : ∀ r ∈ (J.map o.R).flatten, ∃ j, ∃ r₀ ∈ o.rows j, r = d.row r₀ := by
    intro r hr
    obtain ⟨_, h1, h2⟩ := List.mem_flatten.1 hr
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 h1
    obtain ⟨r₀, h3, rfl⟩ := List.mem_map.1 h2
    exact ⟨j, r₀, h3, rfl⟩
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · clear hm
    induction J with
    | nil => simp
    | cons a J ih =>
      rw [List.nodup_cons] at hJ
      rw [List.map_cons, List.flatten_cons, List.flatten_append, List.map_append, List.nodup_append]
      refine ⟨?_, ih hJ.2, fun l hl l' hl' e => ?_⟩
      · rw [R_cut]; exact (o.once a).map fun _ _ => d.lk_inj
      · subst e
        rw [R_cut] at hl
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
        obtain ⟨v, hv, h⟩ := List.mem_map.1 hl'
        obtain ⟨j, hj, c, hc, h'⟩ := mem_cut_R.1 ⟨v, hv, h.symm⟩
        have := d.lk_inj h'
        subst this
        exact hJ.1 (o.apart a j b hb hc ▸ hj)
  · obtain ⟨j, r₀, h, rfl⟩ := hm r hr
    intro l hl
    obtain ⟨a, ha, rfl⟩ := d.mem_cuts_row.1 hl
    exact ⟨a, o.kept j a (mem_lets.2 ⟨r₀, h, ha⟩), rfl⟩
  · obtain ⟨j, r₀, h, rfl⟩ := hm r hr
    exact o.new j r₀ h
  · obtain ⟨j, r₀, h, rfl⟩ := hm r hr
    intro h'
    have : r₀ = [] := by simpa [Line.row] using h'
    exact o.nonempty j (this ▸ h)

/-! ### Which operations can meet -/

/-- the interval of a pancake -/
def int (d : Line α n K) (a : α) : ℕ := (d.pos a : ℕ) / K

theorem stop_int {R : Set α} (hR : ∀ a, a ∉ d.kept → a ∈ R) {e : α} : ∀ (m : ℕ) (a : α), (d.pos e : ℕ) - d.pos a = m →
    d.Stop R a e → int d e = int d a := by
  intro m
  induction m with
  | zero => intro a ha h; rw [d.pos_inj (by have := h.2.1; omega : (d.pos a : ℕ) = d.pos e)]
  | succ m ih =>
    intro a ha h
    have h1 : a ∉ R := h.2.2 a le_rfl (by omega)
    have hk : a ∈ d.kept := by by_contra hk; exact h1 (hR a hk)
    have h2 := d.pos_nx hk
    exact (ih (d.nx a) (by omega) (h.nx h1 hk)).trans (d.int_nx hk)

/-- after whole operations, a piece that joins two intervals goes through the contacts of one operation -/
theorem piece_int {J : List ι} {a b : α} (h : SamePiece (afterRows d.G (J.map o.R).flatten) a b) :
    int d a = int d b ∨ ∃ j ∈ J, ∃ u ∈ lets (o.rows j), ∃ v ∈ lets (o.rows j), int d u = int d a ∧ int d v = int d b := by
  classical
  have hR : ∀ a, a ∉ d.kept → a ∈ o.done J [] := fun a ha => .inl ha
  have sub : afterRows d.G (J.map o.R).flatten ⊆ d.H (o.done J []) (o.con J []) := by
    have := after_sub (o := o) (J := J) (p := []) (r := [])
    have h0 : cuts (d.row []) = ∅ := by ext l; simp [cuts, Line.row]
    have h1 : o.done J [[]] = o.done J [] := by ext a; simp [done, lets]
    simpa [h0, h1] using this
  obtain ⟨e, he⟩ := Line.exists_stop hR _ a rfl
  obtain ⟨f, hf⟩ := Line.exists_stop hR _ b rfl
  have ie := stop_int hR _ a rfl he
  have jf := stop_int hR _ b rfl hf
  let ψ : α → ι ⊕ α := fun g => if h : ∃ j ∈ J, g ∈ lets (o.rows j) then .inl h.choose else .inr g
  have hψ : ∀ g, ∀ j ∈ J, g ∈ lets (o.rows j) → ψ g = .inl j := by
    intro g j hj hg
    have h' : ∃ j ∈ J, g ∈ lets (o.rows j) := ⟨j, hj, hg⟩
    have h2 : ψ g = .inl h'.choose := dite_eq_left h'
    rw [h2, o.apart _ _ g h'.choose_spec.2 hg]
  have hψ' : ∀ g, (¬ ∃ j ∈ J, g ∈ lets (o.rows j)) → ψ g = .inr g := fun g h => dite_eq_right h
  have h1 := Line.piece_const hR ψ (Cn := o.con J []) ?_ (h.mono_links sub) he hf
  · by_cases h2 : ∃ j ∈ J, e ∈ lets (o.rows j)
    · obtain ⟨j, hj, h2⟩ := h2
      rw [hψ e j hj h2] at h1
      by_cases h3 : ∃ j ∈ J, f ∈ lets (o.rows j)
      · obtain ⟨j', hj', h3⟩ := h3
        rw [hψ f j' hj' h3] at h1
        cases h1
        exact .inr ⟨j, hj, e, h2, f, h3, ie, jf⟩
      · rw [hψ' f h3] at h1; cases h1
    · rw [hψ' e h2] at h1
      by_cases h3 : ∃ j ∈ J, f ∈ lets (o.rows j)
      · obtain ⟨j', hj', h3⟩ := h3
        rw [hψ f j' hj' h3] at h1; cases h1
      · rw [hψ' f h3] at h1
        cases h1
        exact .inl (ie.symm.trans jf)
  · rintro x y (⟨j, hj, r', hr', hl⟩ | ⟨r', hr', -⟩)
    · obtain ⟨h2, h3⟩ := con_rows hr' hl
      intro u v hu hv
      obtain rfl := hu.unique (.self (.inr (.inl ⟨j, hj, h2⟩)))
      obtain rfl := hv.unique (.self (.inr (.inl ⟨j, hj, h3⟩)))
      rw [hψ _ j hj h2, hψ _ j hj h3]
    · simp at hr'

variable (o) in
/-- the fixed graph: both operations have cuts in intervals where one operation has cuts -/
def Conf (i₁ i₂ : ι) : Prop := ∃ j, ∃ u₁ ∈ lets (o.rows i₁), ∃ v₁ ∈ lets (o.rows j), ∃ v₂ ∈ lets (o.rows j),
  ∃ u₂ ∈ lets (o.rows i₂), int d v₁ = int d u₁ ∧ int d u₂ = int d v₂

theorem conf_degree {B : ℕ} (hB : ∀ i, (lets (o.rows i)).length ≤ B) (hK : 0 < K) (i₁ : ι) :
    {i₂ | o.Conf i₁ i₂ ∧ lets (o.rows i₂) ≠ []}.ncard ≤ B * K * B * K := by
  classical
  let : Fintype α := .ofEquiv _ d.pos.symm
  have hcell : ∀ a, (Finset.univ.filter fun b => int d b = int d a).card ≤ K := by
    intro a
    have : (Finset.Ico (int d a * K) (int d a * K + K)).card = K := by simp
    refine (Finset.card_le_card_of_injOn (fun b => (d.pos b : ℕ)) ?_ ?_).trans this.le
    · intro b hb
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hb
      have h1 := Nat.div_add_mod (d.pos b) K
      have h2 := Nat.mod_lt (d.pos b) hK
      have h3 : (d.pos b : ℕ) / K = int d a := hb
      rw [h3, Nat.mul_comm] at h1
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · exact fun b _ c _ h => d.pos_inj h
  let own : α → ι := fun a => if h : ∃ i, a ∈ lets (o.rows i) then h.choose else i₁
  have hown : ∀ i a, a ∈ lets (o.rows i) → own a = i := by
    intro i a h
    have h' : ∃ i, a ∈ lets (o.rows i) := ⟨i, h⟩
    have : own a = h'.choose := dite_eq_left h'
    rw [this]; exact o.apart _ _ a h'.choose_spec h
  have hC : ∀ i, (lets (o.rows i)).toFinset.card ≤ B := fun i => (List.toFinset_card_le _).trans (hB i)
  let A := (lets (o.rows i₁)).toFinset.biUnion fun u => Finset.univ.filter fun b => int d b = int d u
  let B' := A.biUnion fun v => (lets (o.rows (own v))).toFinset
  let D := B'.biUnion fun u => Finset.univ.filter fun b => int d b = int d u
  have cA : A.card ≤ B * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hcell a).trans
    (Nat.mul_le_mul_right _ (hC _))
  have cB : B'.card ≤ B * K * B := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hC _).trans
    (Nat.mul_le_mul_right _ cA)
  have cD : D.card ≤ B * K * B * K := (Finset.card_biUnion_le_card_mul _ _ _ fun a _ => hcell a).trans
    (Nat.mul_le_mul_right _ cB)
  refine le_trans ?_ (Finset.card_image_le.trans cD : (D.image own).card ≤ _)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro i₂ ⟨⟨j, u₁, h1, v₁, h3, v₂, h4, u₂, h6, h2, h5⟩, -⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨u₂, ?_, hown _ _ h6⟩
  simp only [D, B', A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨v₂, ⟨v₁, ⟨u₁, h1, h2⟩, by rwa [hown _ _ h3]⟩, h5⟩

theorem end_int {i : ι} {r : LRow α} (hr : r ∈ o.rows i) {v : Visit α} (hv : v ∈ d.row r) :
    ∃ a ∈ lets (o.rows i), int d v.1.1 = int d a := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
  have h : u.1 ∈ lets (o.rows i) := mem_lets.2 ⟨r, hr, List.mem_map_of_mem hu⟩
  refine ⟨u.1, h, ?_⟩
  rcases d.vis_ends u false with h1 | h1 <;> simp only [Bool.false_eq_true, ite_false] at h1 <;> rw [h1]
  exact d.int_nx (o.kept i _ h)

theorem conf_of_meet {J : List ι} {i j : ι} {r r' : LRow α} (hr : r ∈ o.rows i) (hr' : r' ∈ o.rows j)
    (h : Meet (afterRows d.G (J.map o.R).flatten) (d.row r) (d.row r')) : o.Conf i j := by
  obtain ⟨v, hv, v', hv', h⟩ := h
  obtain ⟨a, ha, h1⟩ := end_int hr hv
  obtain ⟨b, hb, h2⟩ := end_int hr' hv'
  rcases piece_int h with h | ⟨k, -, u, hu, w, hw, h3, h4⟩
  · exact ⟨i, a, ha, a, ha, a, ha, b, hb, rfl, by rw [← h1, ← h2, h]⟩
  · exact ⟨k, a, ha, u, hu, w, hw, b, hb, h3.trans h1, (h4.trans h2).symm⟩

/-- **The first half of a plan with long rows.** `I` lists all operations once. -/
theorem long_plan [DecidableEq α] [Finite ι] (o : Ops d ι) {B : ℕ} (hB : ∀ i, (lets (o.rows i)).length ≤ B) (hK : 0 < K) {I : List ι} (hI : I.Nodup)
    (hI' : ∀ i, i ∈ I ↔ o.rows i ≠ []) :
    IsPlan d.G o.F o.E (I.map o.R) ∧ Flexible d.G (I.map o.R) B (B * K * B * K) := by
  classical
  have hG : Realizes (lineStack d.pos fun _ => false) d.G := by
    rintro l ⟨a, ha, rfl⟩
    exact (mem_links_lineStack _ _ _).2 ⟨a, d.nx a, d.pos_nx ha, rfl⟩
  have hT := lineStack_full d.pos fun _ => false
  have hP := proper (o := o) hI
  have hemp : ∀ i, lets (o.rows i) = [] → o.rows i = [] := by
    intro i h
    by_contra h1
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h1
    have h2 : r ≠ [] := fun h => o.nonempty i (h ▸ hr)
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h2
    have : v.1 ∈ lets (o.rows i) := mem_lets.2 ⟨r, hr, List.mem_map_of_mem hv⟩
    rw [h] at this; simp at this
  refine ⟨⟨?_, hP.nodup, ?_, ?_, hP.nonempty⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro l ⟨a, h, -, rfl⟩; exact ⟨a, h, rfl⟩
  · intro l
    rw [mem_cut_R]
    constructor
    · rintro ⟨⟨a, hk, rfl⟩, hF⟩
      obtain ⟨j, hj⟩ : ∃ j, a ∈ lets (o.rows j) := by
        by_contra! hno; exact hF ⟨a, hk, hno, rfl⟩
      exact ⟨j, (hI' j).2 (fun h => by rw [h] at hj; simp [lets] at hj), a, hj, rfl⟩
    · rintro ⟨j, -, a, ha, rfl⟩
      refine ⟨⟨a, o.kept j a ha, rfl⟩, ?_⟩
      rintro ⟨b, -, hb, h⟩
      exact hb j (d.lk_inj h ▸ ha)
  · intro l
    constructor
    · rintro ⟨i, r, hr, hl⟩
      refine ⟨d.row r, List.mem_flatten.2 ⟨_, List.mem_map_of_mem ((hI' i).2 (List.ne_nil_of_mem hr)), List.mem_map_of_mem hr⟩, hl⟩
    · rintro ⟨_, h, hl⟩
      obtain ⟨_, h1, h2⟩ := List.mem_flatten.1 h
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 h1
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h2
      exact ⟨i, r, hr, hl⟩
  · intro _ h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    have : ((o.R i).flatten.map cut).length = (lets (o.rows i)).length := by rw [R_cut, List.length_map]
    rw [← List.length_map cut, this]; exact hB i
  · intro ops' hperm
    obtain ⟨J, hJ, rfl⟩ : ∃ J : List ι, J.Perm I ∧ ops' = J.map o.R := by
      obtain ⟨J, h1, h2⟩ := (congrFun₂ (List.eq_map_comp_perm o.R) ops' I).mpr hperm
      exact ⟨J, h2, h1⟩
    have hJn : J.Nodup := hJ.nodup_iff.2 hI
    have hPJ := proper (o := o) hJn
    refine workAll_of hPJ hT hG ?_
    intro rs₁ r rs₂ e T' hT' hG'
    obtain ⟨J₁, i, J₂, p', q', rfl, h1, rfl⟩ := split_ops o.R J rs₁ r rs₂ e
    obtain ⟨p, q₀, hi, rfl, h2⟩ := List.map_eq_append_iff.1 h1
    obtain ⟨r₀, q, rfl, rfl, -⟩ := List.map_eq_cons_iff.1 h2
    have hin : i ∉ J₁ := fun h => (List.nodup_append.1 hJn).2.2 _ h _ List.mem_cons_self rfl
    rw [e] at hPJ
    exact row_works hin hi hT' hG' hPJ.cuts_after.1 hPJ.cuts_after.2
  · have hlen : (I.map o.R).length = I.length := List.length_map _
    let g : Fin (I.map o.R).length → ι := fun k => I[k.1]'(hlen ▸ k.2)
    have hg : ∀ k, (I.map o.R)[k] = o.R (g k) := fun k => by simp [g]
    have hgi : Function.Injective g := fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hI).1 h)
    have hgk : ∀ k, lets (o.rows (g k)) ≠ [] := fun k h => (hI' _).1 (List.getElem_mem _) (hemp _ h)
    refine ⟨fun a b => o.Conf (g a) (g b), fun a => ?_, ?_⟩
    · refine le_trans ?_ (conf_degree (o := o) hB hK (g a))
      exact Set.ncard_le_ncard_of_injOn g (fun b hb => ⟨hb, hgk b⟩) hgi.injOn (Set.toFinite _)
    · rintro S a b hS - - - ⟨r, hr, r', hr', h⟩
      have e : (S.map ((I.map o.R)[·])).flatten = ((S.map g).map o.R).flatten := by
        rw [List.map_map]
        exact congrArg _ (List.map_congr_left fun k _ => hg k)
      rw [e, performAll_eq_afterRows (proper (hS.map hgi))] at h
      rw [hg] at hr hr'
      obtain ⟨r₀, h1, rfl⟩ := List.mem_map.1 hr
      obtain ⟨r₀', h2, rfl⟩ := List.mem_map.1 hr'
      exact conf_of_meet (o := o) h1 h2 h
end Ops
end Pancake.FT.Long
