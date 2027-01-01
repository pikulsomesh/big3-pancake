import ReflChain.Lines
import ReflMap.Sys

/-! Bags that are removed in pairs, each pair with one triple that joins it to a bag that stays. -/

namespace ReflChain

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P} {bag : P → V}

/-- `R` is a set of `2k` bags, and `S` a set of at most `k` lines that join each of them to a bag not in `R`. -/
structure Rem (tr : T → Finset P) (bag : P → V) (R : Finset V) (S : Finset (TU tr bag)) (k : ℕ) : Prop where
  cR : R.card = 2 * k
  cS : S.card ≤ k
  con : ∀ v, ∃ u, u ∉ R ∧ joinS (ta tr bag) (S : Set (TU tr bag)) v u

lemma joinS_mono {τ : T → Finset V} {S S' : Set T} (h : S ⊆ S') : joinS τ S ≤ joinS τ S' := by
  refine Setoid.eqvGen_le ?_
  rintro x y ⟨t, ht, h1, h2⟩
  exact Relation.EqvGen.rel _ _ ⟨t, h ht, h1, h2⟩

lemma joinS_of {τ : T → Finset V} {S : Set T} {t : T} (ht : t ∈ S) {x y : V} (hx : x ∈ τ t) (hy : y ∈ τ t) :
    joinS τ S x y := Relation.EqvGen.rel _ _ ⟨t, ht, hx, hy⟩

/-- the points of the bags in `R` -/
noncomputable def Xs (bag : P → V) (R : Finset V) : Finset P := univ.filter fun p => bag p ∈ R

lemma mem_Xs {R : Finset V} {p : P} : p ∈ Xs bag R ↔ bag p ∈ R := by simp [Xs]

/-- One more pair of bags. -/
lemma Rem.step (c3 : ∀ t, (tr t).card = 3) {R : Finset V} {S : Finset (TU tr bag)} {k : ℕ} (K : Rem tr bag R S k) {p : P} (hp : bag p ∉ R)
    {t : TU tr bag} (ht : p ∈ tr t.1) (hX : ∀ q ∈ tr t.1, bag q ∉ R) :
    ∃ R' S', Rem tr bag R' S' (k + 1) ∧ R ⊆ R' ∧ bag p ∈ R' := by
  obtain ⟨u, v, huv, he⟩ := card_eq_two.1 (by rw [card_erase_of_mem ht, c3] : ((tr t.1).erase p).card = 2)
  have hu : u ∈ (tr t.1).erase p := by rw [he]; simp
  have hv : v ∈ (tr t.1).erase p := by rw [he]; simp
  obtain ⟨u1, u2⟩ := mem_erase.1 hu
  obtain ⟨v1, v2⟩ := mem_erase.1 hv
  have n1 : bag u ≠ bag p := fun h => u1 (t.2 u u2 p ht h)
  have n2 : bag v ≠ bag p := fun h => v1 (t.2 v v2 p ht h)
  have n3 : bag u ≠ bag v := fun h => huv (t.2 u u2 v v2 h)
  have mt : ∀ q ∈ tr t.1, bag q ∈ ta tr bag t := fun q hq => mem_image_of_mem _ hq
  have hmono : joinS (ta tr bag) (S : Set (TU tr bag)) ≤ joinS (ta tr bag) ((insert t S : Finset (TU tr bag)) : Set (TU tr bag)) :=
    joinS_mono (by rw [coe_insert]; exact Set.subset_insert _ _)
  have tS : t ∈ ((insert t S : Finset (TU tr bag)) : Set (TU tr bag)) := by simp
  refine ⟨insert (bag p) (insert (bag v) R), insert t S, ⟨?_, ?_, fun x => ?_⟩,
    (subset_insert _ _).trans (subset_insert _ _), mem_insert_self _ _⟩
  · rw [card_insert_of_notMem, card_insert_of_notMem (hX v v2), K.cR]
    · ring
    · rw [mem_insert, not_or]; exact ⟨n2.symm, hp⟩
  · exact (card_insert_le _ _).trans (Nat.add_le_add_right K.cS 1)
  · have uo : bag u ∉ insert (bag p) (insert (bag v) R) := by
      simp only [mem_insert, not_or]; exact ⟨n1, n3, hX u u2⟩
    obtain ⟨y, hy, hxy⟩ := K.con x
    by_cases h1 : y = bag p
    · exact ⟨bag u, uo, Setoid.trans' _ (hmono hxy) (h1 ▸ joinS_of tS (mt p ht) (mt u u2))⟩
    by_cases h2 : y = bag v
    · exact ⟨bag u, uo, Setoid.trans' _ (hmono hxy) (h2 ▸ joinS_of tS (mt v v2) (mt u u2))⟩
    · exact ⟨y, by simp only [mem_insert, not_or]; exact ⟨h1, h2, hy⟩, hmono hxy⟩

/-- A line for the step. -/
lemma exists_line {m : ℕ} (two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2)
    (deg : ∀ p, (At tr p).card = m) {R : Finset V} {p : P} (hp : bag p ∉ R)
    (h : un tr bag p + 2 * (Xs bag R).card < m) :
    ∃ t : TU tr bag, p ∈ tr t.1 ∧ ∀ q ∈ tr t.1, bag q ∉ R := by
  by_contra hcon
  push Not at hcon
  have h1 : At tr p ⊆ ((At tr p).filter fun t => ¬ Us tr bag t) ∪
      (Xs bag R).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t := by
    intro t ht
    by_cases hU : Us tr bag t
    · obtain ⟨q, hq, hqR⟩ := hcon ⟨t, hU⟩ (mem_At.1 ht)
      exact mem_union_right _ (mem_biUnion.2 ⟨q, mem_Xs.2 hqR, mem_filter.2 ⟨mem_univ _, mem_At.1 ht, hq⟩⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨ht, hU⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((Xs bag R).biUnion fun q => univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ (Xs bag R).card * 2 :=
    card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => two p q fun h => hp (h ▸ mem_Xs.1 hq))
  rw [deg] at h2
  unfold un at h
  omega

/-- **The bags of some points can be removed.** -/
theorem exists_rem {m F : ℕ} (c3 : ∀ t, (tr t).card = 3)
    (two : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2)
    (deg : ∀ p, (At tr p).card = m) {v₀ : V}
    (fb : ∀ v, v ≠ v₀ → (univ.filter fun p => bag p = v).card ≤ 3) (fb0 : (univ.filter fun p => bag p = v₀).card ≤ 4)
    (Ex : Finset P) (hF : Ex.card ≤ F) (h : ∀ p ∈ Ex, un tr bag p + (12 * F + 2) < m) :
    ∃ R S k, Rem tr bag R S k ∧ k ≤ F ∧ (∀ p ∈ Ex, bag p ∈ R) ∧ (Xs bag R).card ≤ 6 * k + 1 := by
  have cX : ∀ R : Finset V, (Xs bag R).card ≤ 3 * R.card + 1 := by
    intro R
    have h1 : (Xs bag R).card = ∑ v ∈ R, (univ.filter fun p => bag p = v).card := by
      rw [card_eq_sum_card_fiberwise (f := bag) (t := R) fun p hp => mem_Xs.1 hp]
      refine sum_congr rfl fun v hv => ?_
      congr 1; ext p
      simp only [mem_filter, mem_Xs, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
    have h2 : ∀ v ∈ R, (univ.filter fun p => bag p = v).card ≤ 3 + if v = v₀ then 1 else 0 := fun v _ => by
      split_ifs with h
      · rw [h]; exact fb0
      · exact fb v h
    have h3 := sum_le_sum h2
    rw [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, mul_comm] at h3
    have h4 : (R.filter fun v => v = v₀).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => (mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm
    omega
  have key : ∀ A ⊆ Ex, ∃ R S k, Rem tr bag R S k ∧ k ≤ A.card ∧ ∀ p ∈ A, bag p ∈ R := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨∅, ∅, 0, ⟨by simp, by simp, fun v => ⟨v, by simp, Setoid.refl' _ v⟩⟩, by simp, by simp⟩
    | @insert p A hpA ih =>
      intro hA
      obtain ⟨R, S, k, K, hk, hR⟩ := ih ((subset_insert _ _).trans hA)
      have c1 : (insert p A).card = A.card + 1 := card_insert_of_notMem hpA
      have c2 := card_le_card hA
      by_cases hp : bag p ∈ R
      · refine ⟨R, S, k, K, by omega, fun q hq => ?_⟩
        rcases mem_insert.1 hq with rfl | hq
        exacts [hp, hR q hq]
      have h1 := h p (hA (mem_insert_self _ _))
      have h2 := cX R
      rw [K.cR] at h2
      obtain ⟨t, ht, hX⟩ := exists_line two deg hp (by omega)
      obtain ⟨R', S', K', h3, h4⟩ := K.step c3 hp ht hX
      refine ⟨R', S', k + 1, K', by omega, fun q hq => ?_⟩
      rcases mem_insert.1 hq with rfl | hq
      exacts [h4, h3 (hR q hq)]
  obtain ⟨R, S, k, K, hk, hR⟩ := key Ex subset_rfl
  refine ⟨R, S, k, K, hk.trans hF, hR, ?_⟩
  have := cX R
  rw [K.cR] at this
  omega

end ReflChain
