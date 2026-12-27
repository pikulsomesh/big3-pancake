import FaceOverlap.Four
import FaceOverlap.Facts

/-! The statement marked GUESSED in section 6 of `lovasz/FACE_OVERLAP.md`. **It is not proved.** This file only
defines it. -/

namespace FaceOverlap

open Finset HardCase PathTheorem NormalLift
open HardCase.Pts (Kept)
open FaceAny (Arc)
open Face.Rep0 (cyc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- **Unproved.** Let the Cayley graph be bipartite, `(ab)³ = 1`, `|ac|` and `|bc|` even and at least 6, and the
number of points even. In `G/N'` let the order of `ac` be at most the number of neighbours of a point. Suppose that
the points of the face `⟨a, c⟩` are not exactly the neighbours of some point. Then the face works: some hexagons
form a forest that joins all points off the face and all cycles left on the face. A hexagon `g` may be used if the
face changes none of its edges (`Alt`) and its three points lie on three different cycles (`cyc`; a point off the
face has one cycle of its own). Two of its points may be on the face, on different cycles. With at most one point on
the face the statement fails for some groups (`lovasz/FACE_CYCLES.md`, section 2, by computation). -/
def FaceGuess : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b c : G), TheoremD.Invs a b c → Tri a b c →
    (∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) →
    Even (orderOf (a * c)) → 6 ≤ orderOf (a * c) → Even (orderOf (b * c)) → 6 ≤ orderOf (b * c) →
    Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) →
    orderOf ((a * c : G) : G ⧸ core b a c) ≤
      (nbrs (a : G ⧸ core b a c) (im (core b a c) (Subgroup.closure {b, c}))).ncard →
    ∀ Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)), IsFace a c (Subgroup.closure {b, c}) Z →
      (¬ ∃ w, ∀ p, p ∈ Z ↔ Arc a (Subgroup.closure {b, c}) w p) →
      ∃ S : Finset G,
        (∀ g ∈ S, Alt a b (gadget a c) a b g ∧ cyc a b c g ≠ cyc a b c (g * a) ∧
          cyc a b c g ≠ cyc a b c (g * b * a) ∧ cyc a b c (g * a) ≠ cyc a b c (g * b * a)) ∧
        (∀ x y, joinS (fun g : G => ({cyc a b c g, cyc a b c (g * a), cyc a b c (g * b * a)} : Finset _))
          (S : Set G) x y) ∧
        2 * S.card + 1 = Nat.card (Pt a b c (gadget a c))

end FaceOverlap
