import Girth6.Signature
import Girth6.Torus
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! Every connected cubic vertex-transitive graph of girth 6 has a Hamilton path. This uses the
published classification of these graphs, which is not proved here and appears as a hypothesis. -/

open SimpleGraph

namespace Girth6

universe u

/-- The classification of Potočnik and Vidali (Cubic vertex-transitive graphs of girth six,
Theorem 1, arXiv:2005.01635), for finite graphs, in the form used here: a connected cubic
vertex-transitive graph of girth 6 is a hexagonal grid on a torus, or has signature (1,1,2), or has
signature (0,1,1), or is the Desargues graph. It is a statement, not a theorem of this library. -/
def PotocnikVidali : Prop :=
  ∀ (V : Type u) [Finite V] (X : SimpleGraph V), X.Connected →
    (∀ v, (X.neighborSet v).ncard = 3) → (∀ u v, ∃ φ : X ≃g X, φ u = v) → X.girth = 6 →
      (∃ Λ : AddSubgroup (ℤ × ℤ), Nonempty (X ≃g honeycomb Λ)) ∨
      HasSignature X 1 1 2 ∨ HasSignature X 0 1 1 ∨ Nonempty (X ≃g desargues)

/-- Theorem 1 of `GIRTH6.md`: assuming the published classification, every connected cubic
vertex-transitive graph of girth 6 has a Hamilton path. -/
theorem hamilton_path_of_girth_six (hPV : PotocnikVidali.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] (X : SimpleGraph V) (hconn : X.Connected)
    (hcubic : ∀ v, (X.neighborSet v).ncard = 3) (htrans : ∀ u v, ∃ φ : X ≃g X, φ u = v)
    (hgirth : X.girth = 6) : ∃ a b, ∃ p : X.Walk a b, p.IsHamiltonian := by
  classical
  rcases hPV V X hconn hcubic htrans hgirth with ⟨Λ, ⟨e⟩⟩ | h | h | ⟨⟨e⟩⟩
  · haveI : Finite (((ℤ × ℤ) ⧸ Λ) × Bool) := Finite.of_equiv V e.toEquiv
    haveI : Finite ((ℤ × ℤ) ⧸ Λ) := Finite.of_surjective _ (Prod.fst_surjective (β := Bool))
    exact path_of_iso e.symm (honeycomb_path Λ)
  · exact hamilton_path_of_signature_one_one_two X hconn htrans h
  · exact hamilton_path_of_oneHexagon X hconn hcubic htrans h.oneHexagon
  · exact path_of_iso e.symm desargues_path

end Girth6
