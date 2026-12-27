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
the points of the face `⟨a, c⟩` are not exactly the neighbours of some point. Then the face works: some triples
with at most one point on the face form a forest that joins all points and all cycles left on the face (`trip`
replaces a point on the face by the cycle through the flag). -/
def FaceGuess : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b c : G), TheoremD.Invs a b c → Tri a b c →
    (∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) →
    Even (orderOf (a * c)) → 6 ≤ orderOf (a * c) → Even (orderOf (b * c)) → 6 ≤ orderOf (b * c) →
    Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) →
    orderOf ((a * c : G) : G ⧸ core b a c) ≤
      (nbrs (a : G ⧸ core b a c) (im (core b a c) (Subgroup.closure {b, c}))).ncard →
    ∀ Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)), IsFace a c (Subgroup.closure {b, c}) Z →
      (¬ ∃ w, ∀ p, p ∈ Z ↔ Arc a (Subgroup.closure {b, c}) w p) →
      ∃ S : Finset {g : G // Kept a b (Subgroup.closure ({b, c} : Set G)) Z g},
        (∀ x y, joinS (trip a b (Subgroup.closure ({b, c} : Set G)) Z (cyc a b c)) (S : Set _) x y) ∧
          2 * S.card + 1 = Nat.card (Pt a b c (gadget a c))

end FaceOverlap
