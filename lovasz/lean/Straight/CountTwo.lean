import Straight.CountNormal
import Straight.CountColour

/-! The two counts for an odd degree (`PROOF_DRAFT.md`, section 3, Lemmas 3 and 4). -/

namespace Straight

universe u

open Finset HardCase ExplodeSharp
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

/-- **Lemma 3.** A normal form with constant 2 has only parts with one vertex. `hsym` is what the
symmetry of the points gives: for two vertices of weight two with `c` common triples (in units of
`u`), at least `c - 2` of the two points of the second are neighbours of both points of the first. -/
theorem normal_two (H : SysS τ w n u) (hn : 27 ≤ n)
    (hsym : ∑ x ∈ univ.filter (fun x => w x = 2), ∑ y ∈ (univ.filter fun x => w x = 2).erase x,
      ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card - 2 * u) ≤
        3 * (univ.filter fun t => ∀ x ∈ τ t, w x = 2).card)
    (N : Normal τ 2) : Function.Injective N.π :=
  Count.normal_two H N hn hsym

/-- **Lemma 4.** If the ranks of the colours, each rounded down to an even number, add up to at most
`|V| - 2`, then the triples of one colour connect all vertices. -/
theorem colour_one (H : SysS τ w n u) (hn : 14 ≤ n) {C : Type*} [Fintype C] (p : T → C)
    (h : ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V) :
    ∃ c, classes (joinS τ {t | p t = c}) = 1 :=
  Count.colour_one p H hn h

end Straight
