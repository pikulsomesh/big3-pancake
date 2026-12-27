import PancakeBounds.FourThirds

/-!
# Common notions for the two plans of the 4/3 bound

Towards Theorem 1 of Qin, Sun and Wang (arXiv 2612.29200), Sections 3 and 4. The state after some rows is
written down directly (`afterRows`), and `OneLink` says that the ends of the cuts of a row are linked at most
in one prescribed way.
-/

namespace Pancake.FT
open Pancake.Rows

variable {α : Type}

/-- every end is in at most one link -/
def IsMatching (G : Links α) : Prop :=
  (∀ e f g, s(e, f) ∈ G → s(e, g) ∈ G → f = g) ∧ ∀ e, s(e, e) ∉ G

/-- the end `e` is in no link -/
def Free (G : Links α) (e : End α) : Prop := ∀ f, s(e, f) ∉ G

/-- the links after the rows `rs`, if no contact is cut later -/
def afterRows (G : Links α) (rs : List (Row α)) : Links α :=
  (G \ {l | ∃ r ∈ rs, l ∈ cuts r}) ∪ {l | ∃ r ∈ rs, l ∈ contacts r}

/-- all cuts are different links of `G`, and no contact is a link of `G` -/
structure Proper (G : Links α) (rs : List (Row α)) : Prop where
  nodup : (rs.flatten.map cut).Nodup
  sub : ∀ r ∈ rs, cuts r ⊆ G
  new : ∀ r ∈ rs, ∀ l ∈ contacts r, l ∉ G
  nonempty : ∀ r ∈ rs, r ≠ []

/-- the ends of two different cuts of `r` lie on one piece of `H` only if they are `s` and `t` -/
def OneLink (H : Links α) (r : Row α) (s t : End α) : Prop :=
  ∀ v ∈ r, ∀ v' ∈ r, v ≠ v' → ∀ u w : End α, (u = v.1 ∨ u = v.2) → (w = v'.1 ∨ w = v'.2) →
    SamePiece H u.1 w.1 → s(u, w) = s(s, t)

/-- the row in the opposite direction; it makes the same contacts -/
def back (r : Row α) : Row α := (r.map Prod.swap).reverse

theorem SamePiece.mono_links {G H : Links α} (h : G ⊆ H) {a b : α} (g : SamePiece G a b) :
    SamePiece H a b := by
  induction g with
  | rel a b h1 => obtain ⟨s, t, h1⟩ := h1; exact .rel _ _ ⟨s, t, h h1⟩
  | refl a => exact .refl a
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ h1 h2 => exact .trans _ _ _ h1 h2

/-- a map of the pancakes that sends every link of `G` into one piece of `H` sends pieces into pieces -/
theorem SamePiece.map {G H : Links α} (φ : α → α)
    (h : ∀ e f : End α, s(e, f) ∈ G → SamePiece H (φ e.1) (φ f.1)) {a b : α} (g : SamePiece G a b) :
    SamePiece H (φ a) (φ b) := by
  induction g with
  | rel a b h1 => obtain ⟨s, t, h1⟩ := h1; exact h _ _ h1
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ h1 h2 => exact .trans _ _ _ h1 h2

/-- a quantity that is the same at both ends of every link is the same on a piece -/
theorem SamePiece.const {G : Links α} {β : Type*} (φ : α → β)
    (h : ∀ e f : End α, s(e, f) ∈ G → φ e.1 = φ f.1) {a b : α} (g : SamePiece G a b) : φ a = φ b := by
  induction g with
  | rel a b h1 => obtain ⟨s, t, h1⟩ := h1; exact h _ _ h1
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ h1 h2 => exact h1.trans h2

theorem OneLink.mono {G H : Links α} (h : G ⊆ H) {r : Row α} {s t : End α} (g : OneLink H r s t) :
    OneLink G r s t :=
  fun v hv v' hv' hne u w hu hw hp => g v hv v' hv' hne u w hu hw (hp.mono_links h)

end Pancake.FT
