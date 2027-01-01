import ThreeSmall.EvenTree
import AnyBags.Curve
import ReflShift.FTrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The trees for a short turn, with no condition on common neighbours, and for few common neighbours, for the curve through `P₀`
and `P₁` if `D = ⟨b, c⟩` and `D ∩ aDa = {1, r}` (`THIRD_EVEN.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflEv (kinds)
open ReflShift (Per Prog)
open Reflection (Fl Cyl Ring t2)
open ThreeRefl (Room)
open ManyNeighbours (trh)
open ReflMap (TU bagC)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **A connected set of triples that is not larger than a tree is a tree.** -/
lemma forest_of_joined {V T : Type u} [Fintype V] {τ : T → Finset V} {S : Finset T} (h3 : ∀ t ∈ S, (τ t).card = 3)
    (hj : ∀ x y, joinS τ (S : Set T) x y) (hc : 2 * S.card + 1 ≤ Fintype.card V) :
    IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V := by
  have hV : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have ex : ∀ t : T, ∃ e : V × V × V, t ∈ S → τ t = {e.1, e.2.1, e.2.2} := fun t => by
    by_cases h : t ∈ S
    · obtain ⟨x, y, z, -, -, -, h1⟩ := Finset.card_eq_three.1 (h3 t h)
      exact ⟨(x, y, z), fun _ => h1⟩
    · exact ⟨(Classical.arbitrary V, Classical.arbitrary V, Classical.arbitrary V), fun h' => absurd h' h⟩
  choose e he using ex
  let A : Finset (Sym2 V) := S.biUnion fun t => {s((e t).1, (e t).2.1), s((e t).1, (e t).2.2)}
  let Γ : SimpleGraph V := SimpleGraph.fromEdgeSet (A : Set (Sym2 V))
  have adj : ∀ t ∈ S, ∀ w, w = (e t).2.1 ∨ w = (e t).2.2 → Γ.Reachable (e t).1 w := fun t ht w hw => by
    by_cases h : (e t).1 = w
    · rw [h]
    · refine SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).2 ⟨Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨t, ht, ?_⟩), h⟩)
      rcases hw with rfl | rfl <;> simp
  have hall : ∀ t ∈ S, ∀ w ∈ τ t, Γ.Reachable (e t).1 w := fun t ht w hw => by
    rw [he t ht] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | hw
    · exact SimpleGraph.Reachable.refl _
    · exact adj t ht w hw
  have hle : joinS τ (S : Set T) ≤ Γ.reachableSetoid := by
    refine Setoid.eqvGen_le ?_
    rintro x y ⟨t, ht, hx, hy⟩
    exact (hall t ht x hx).symm.trans (hall t ht y hy)
  have hconn : Γ.Connected := ⟨fun x y => hle (hj x y)⟩
  have h4 := hconn.card_vert_le_card_edgeSet_add_one
  have h5 : Nat.card Γ.edgeSet ≤ 2 * S.card := by
    have h6 : Γ.edgeSet ⊆ (A : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]; exact Set.sdiff_subset
    have h7 : Nat.card Γ.edgeSet ≤ A.card := by
      rw [← Set.ncard_coe_finset A]
      exact Set.ncard_le_ncard h6 A.finite_toSet
    have h8 : A.card ≤ S.card * 2 := Finset.card_biUnion_le_card_mul _ _ _ fun t _ => Finset.card_le_two
    omega
  rw [Nat.card_eq_fintype_card] at h4
  have h9 : 2 * S.card + 1 = Fintype.card V := by omega
  refine ⟨?_, h9⟩
  have h10 : classes (joinS τ (S : Set T)) = 1 := by
    rw [classes, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (hj _ _)⟩, ⟨Quotient.mk _ (Classical.arbitrary V)⟩⟩
  rw [IsForest, h10, Nat.card_eq_fintype_card, ← h9]; ring

section
variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n)
include H I xa xb xc E

/-- **The tree for a short turn**, with no condition on common neighbours. -/
theorem tree_short {z : ℕ} (hz : 2 ≤ z) (hzm : 6 * z ≤ orderOf (c * b)) (hzz : 3 * orderOf (c * b) ≤ z * (z + 5))
    (h : 8 * n + z ≤ orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E (by omega)
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hn := ReflMap.nbrs_eq H E hD
  have HT := AnyBags.tri_hx H xb xc hD (by omega)
  rw [hn] at HT
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  have hcard := AnyBags.card_bags H I xa xb xc E R
  rw [Nat.card_eq_fintype_card] at hodd hcard
  have h2 := hi 0
  obtain ⟨S, hS, hc⟩ : ∃ S : Finset (TU (trh a b D) (bagC a b c D g i neg)),
      IsForest (ReflMap.ta (trh a b D) (bagC a b c D g i neg)) S ∧
        2 * S.card + 1 = Fintype.card (Cyl a b c g i neg) :=
    AnyBags.exists_tree_z HT (ReflMap.bagC_surj H I xa xb xc E R) hodd hz hzm hzz (by omega)
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, hc⟩

/-- **The tree for few common neighbours and any turn**: `|bc| ≥ 11532` and `52L ≤ |bc|`, or `|bc| ≥ 12896` and `48L ≤ |bc|`. -/
theorem tree_few (h2n : 2 * n < orderOf (c * b)) (hD : Nat.card D = 2 * orderOf (c * b)) {L : ℕ} (hL : ColCommon a D L)
    (hm : 11532 ≤ orderOf (c * b)) (hLm : ReflShift.F.Trade L 124 (orderOf (c * b))) (hv : Even (Nat.card (G ⧸ D))) :
    HasTree a b c D χ n := by
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E h2n
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have hodd := Reflection.odd_cycles H I xa xb xc E R hv
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, hS, hc⟩ := ReflShift.F.exists_tree (ReflChain.toSyC H I xa xb xc E R hL hD) hm hLm hodd
  obtain ⟨h1, h2⟩ := forest_of_joined (fun t _ => by
    rw [ReflMap.ta, Finset.card_image_of_injOn fun p hp q hq h => t.2 p hp q hq h]
    obtain ⟨e, he⟩ := QuotientGroup.mk_surjective t.1
    rw [← he]
    exact (congrArg Finset.card (ManyNeighbours.trh_hx H e)).trans (H.tri_card e)) hS hc
  exact ⟨g, i, neg, R, hneg, hi, this, S, h1, h2⟩

/-- **The tree for few common neighbours and a turn not close to half of `|bc|`**: `|bc| ≥ 1000`, `20L + 21 ≤ |bc|` and
`5n ≤ 2|bc|`. -/
theorem tree_wide (hD : Nat.card D = 2 * orderOf (c * b)) {L : ℕ} (hL : ColCommon a D L)
    (hm : 1000 ≤ orderOf (c * b)) (hLm : 20 * L + 21 ≤ orderOf (c * b)) (hw : 5 * n ≤ 2 * orderOf (c * b))
    (hv : Even (Nat.card (G ⧸ D))) : HasTree a b c D χ n := by
  have n0 := E.n0
  obtain ⟨g, i, neg, R, hneg, hi⟩ := curve H I xa xb xc E (by omega)
  have : Fintype (Cyl a b c g i neg) := Fintype.ofFinite _
  have h2 := hi 0
  have h3 := le_max_left L 28
  have h4 := le_max_right L 28
  have h5 : max L 28 = L ∨ max L 28 = 28 := max_choice _ _
  obtain ⟨S, hS, hc⟩ := ReflCore.exists_tree H I xa xb xc E R (ReflLift.col_mono hL h3) hD hm h4 (by omega) (by omega) hv
  exact ⟨g, i, neg, R, hneg, hi, this, S, hS, by convert hc⟩

end

end ThreeSmall
