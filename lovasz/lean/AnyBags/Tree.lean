import AnyBags.Few
import AnyBags.Many
import Graphic.Main

/-! **The tree theorem.** Points are joined to bags in any way that lowers their number by about a quarter of the
number of neighbours, or less, and the number of bags is odd. Then the triples with three different bags contain a
spanning tree on the bags. -/

namespace AnyBags

universe u

open Finset HardCase
open Classical

variable {P T V : Type u} [Fintype P] [Fintype T] [Fintype V]
variable {tr : T → Finset P} {l d m : ℕ} {bag : P → V}

/-- a triple with three different bags -/
def Us (tr : T → Finset P) (bag : P → V) (t : T) : Prop := ∀ p ∈ tr t, ∀ q ∈ tr t, bag p = bag q → p = q

/-- its bags -/
noncomputable def ta (tr : T → Finset P) (bag : P → V) (t : {t : T // Us tr bag t}) : Finset V := (tr t.1).image bag

theorem exists_tree_z (H : Tri tr l d m) (hs : Function.Surjective bag) (hodd : Odd (Fintype.card V)) {z : ℕ}
    (hz : 2 ≤ z) (hzd : 6 * z ≤ d) (hzz : 3 * d ≤ z * (z + 5))
    (hE : 4 * (Fintype.card P - Fintype.card V) + z ≤ d + 4) :
    ∃ S : Finset {t : T // Us tr bag t}, IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  refine (forest_or_normal Graphic.graphicParity (ta tr bag) (fun t => ?_) hodd).resolve_right ?_
  · rw [ta, card_image_of_injOn, H.card3]
    exact fun p hp q hq h => t.2 p hp q hq h
  rintro ⟨N⟩
  letI := N.fin
  let π : P → N.P := fun p => N.π (bag p)
  have K : Blk tr π (N.𝓑.filter fun B => 3 ≤ B.card) := by
    refine ⟨N.surj.comp hs, fun B hB => (mem_filter.1 hB).2, fun t ht => ?_, fun B hB C hC h =>
      N.inter B (mem_filter.1 hB).1 C (mem_filter.1 hC).1 h⟩
    have hinj : Set.InjOn π (tr t : Set P) := by
      refine card_image_iff.1 ?_
      rw [H.card3]; exact ht
    have hu : Us tr bag t := fun p hp q hq h => hinj hp hq (congrArg N.π h)
    have e : (ta tr bag ⟨t, hu⟩).image N.π = im tr π t := by rw [ta, image_image]; rfl
    obtain ⟨B, hB, hB'⟩ := N.cover ⟨t, hu⟩ (by rw [e, ht]; omega)
    rw [e] at hB'
    exact ⟨B, mem_filter.2 ⟨hB, by have := card_le_card hB'; omega⟩, hB'⟩
  have h1 := N.count
  have h2 : ∑ B ∈ N.𝓑.filter (fun B => 3 ≤ B.card), wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
    sum_le_sum_of_subset (filter_subset _ _)
  have h3 : Fintype.card N.P ≤ Fintype.card V := Fintype.card_le_of_surjective _ N.surj
  have h4 : Fintype.card V ≤ Fintype.card P := Fintype.card_le_of_surjective _ hs
  by_cases h5 : 2 * Fintype.card P + 4 ≤ d + 2 * Fintype.card N.P
  · exact H.few K h5 (by omega) (by omega)
  · exact H.many K (E := Fintype.card P - Fintype.card V) hz hzd hzz (by omega) (by omega) hE (by omega)

/-- **The tree theorem.** At least 100 neighbours, and at most `d/5 + 2` points fewer. -/
theorem exists_tree (H : Tri tr l d m) (hs : Function.Surjective bag) (hodd : Odd (Fintype.card V)) (hd : 100 ≤ d)
    (hE : 5 * (Fintype.card P - Fintype.card V) ≤ d + 10) :
    ∃ S : Finset {t : T // Us tr bag t}, IsForest (ta tr bag) S ∧ 2 * S.card + 1 = Fintype.card V := by
  by_cases h : d ≤ 126
  · refine exists_tree_z H hs hodd (z := (d + 4) / 5 - 5) (by omega) (by omega) ?_ (by omega)
    interval_cases d <;> norm_num
  · refine exists_tree_z H hs hodd (z := d / 6) (by omega) (by omega) ?_ (by omega)
    have h1 : 18 ≤ d / 6 + 5 - 3 := by omega
    have h2 : d ≤ 6 * (d / 6) + 5 := by omega
    have h3 : 21 ≤ d / 6 := by omega
    nlinarith

end AnyBags
