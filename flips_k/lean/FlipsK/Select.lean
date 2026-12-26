import Mathlib.Tactic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choosing without conflicts

Every index `i` has a finite set `V i` of candidates, and some pairs of candidates are in conflict. If each candidate
has few conflicts, one can choose one candidate for every index with no conflict between them. The proof counts
partial choices: each new index multiplies their number by at least `β i`.
-/

namespace FlipsK
open Finset

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

open Classical in
/-- choices for the indices in `S` without conflicts; the value elsewhere is `x₀` -/
noncomputable def Ch (V : ι → Finset α) (conf : ι → α → ι → α → Prop) (x₀ : α) (S : Finset ι) : Finset (ι → α) :=
  (Fintype.piFinset fun i => if i ∈ S then V i else {x₀}).filter
    fun f => ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬conf i (f i) j (f j)

omit [DecidableEq α] in
theorem mem_Ch {V : ι → Finset α} {conf : ι → α → ι → α → Prop} {x₀ : α} {S : Finset ι} {f : ι → α} :
    f ∈ Ch V conf x₀ S ↔ (∀ i ∈ S, f i ∈ V i) ∧ (∀ i, i ∉ S → f i = x₀) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬conf i (f i) j (f j) := by
  classical
  unfold Ch
  rw [mem_filter, Fintype.mem_piFinset, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i => ?_⟩
  · simpa [hi] using h i
  · simpa [hi] using h i
  · by_cases hi : i ∈ S
    · simpa [hi] using h.1 i hi
    · simpa [hi] using h.2 i hi

open Classical in
theorem Ch_step (V : ι → Finset α) (conf : ι → α → ι → α → Prop) (hs : ∀ i x j y, conf i x j y → conf j y i x)
    (β : ι → ℚ) (hβ : ∀ i, 0 < β i) (h1 : ∀ i, 2 * β i ≤ (V i).card)
    (h2 : ∀ i, ∀ x ∈ V i, ∑ j, (((V j).filter fun y => conf i x j y).card : ℚ) / β j ≤ 1 / 2) (x₀ : α) :
    ∀ (N : ℕ) (S : Finset ι), S.card = N → ∀ v ∉ S,
      β v * (Ch V conf x₀ S).card ≤ (Ch V conf x₀ (insert v S)).card := by
  intro N
  induction N with
  | zero => 
    intro S hS v hv
    rw [card_eq_zero] at hS; subst hS
    have e : Ch V conf x₀ ∅ = {fun _ => x₀} := by
      ext f; rw [mem_Ch, mem_singleton]; simp [funext_iff]
    have : (V v).card ≤ (Ch V conf x₀ (insert v ∅)).card := by
      refine card_le_card_of_injOn (fun x => Function.update (fun _ => x₀) v x) (fun x hx => ?_) (fun x _ y _ h => ?_)
      · rw [mem_coe, mem_Ch]
        beta_reduce
        refine ⟨by simpa using hx, fun i hi => ?_, by simp⟩
        rw [Function.update_of_ne (by simpa using hi)]
      · simpa using congrFun h v
    have h3 : ((V v).card : ℚ) ≤ (Ch V conf x₀ (insert v ∅)).card := by exact_mod_cast this
    have := h1 v; have := hβ v
    rw [e, card_singleton]; push_cast; linarith
  | succ N ih =>
    intro S hS v hv
    set I := Ch V conf x₀ S with hI
    set G := (V v ×ˢ I).filter fun p => ∀ j ∈ S, ¬conf v p.1 j (p.2 j) with hG
    set D := (V v ×ˢ I).filter fun p => ¬∀ j ∈ S, ¬conf v p.1 j (p.2 j) with hD
    have hsum : G.card + D.card = (V v).card * I.card := by
      rw [hG, hD, card_filter_add_card_filter_not, card_product]
    have hGc : G.card ≤ (Ch V conf x₀ (insert v S)).card := by
      refine card_le_card_of_injOn (fun p => Function.update p.2 v p.1) (fun p hp => ?_) (fun p hp q hq h => ?_)
      · rw [mem_coe, hG, mem_filter, mem_product, hI, mem_Ch] at hp
        obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hp
        have ne : ∀ i ∈ S, i ≠ v := fun i hi h => hv (h ▸ hi)
        rw [mem_coe, mem_Ch]
        beta_reduce
        refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij => ?_⟩
        · rcases mem_insert.1 hi with rfl | hi
          · simpa using a1
          · rw [Function.update_of_ne (ne i hi)]; exact a2 i hi
        · rw [mem_insert, not_or] at hi
          rw [Function.update_of_ne hi.1]; exact a3 i hi.2
        · rcases mem_insert.1 hi with rfl | hi' <;> rcases mem_insert.1 hj with rfl | hj'
          · exact absurd rfl hij
          · rw [Function.update_self, Function.update_of_ne (ne j hj')]; exact a5 j hj'
          · rw [Function.update_self, Function.update_of_ne (ne i hi')]; exact fun h => a5 i hi' (hs _ _ _ _ h)
          · rw [Function.update_of_ne (ne i hi'), Function.update_of_ne (ne j hj')]; exact a4 i hi' j hj' hij
      · rw [mem_coe, hG, mem_filter, mem_product, hI, mem_Ch] at hp hq
        have e1 : p.1 = q.1 := by simpa using congrFun h v
        refine Prod.ext e1 (funext fun i => ?_)
        by_cases hi : i = v
        · subst hi; rw [hp.1.2.2.1 _ hv, hq.1.2.2.1 _ hv]
        · have := congrFun h i
          simpa [Function.update_of_ne hi] using this
    -- choices with a prescribed value at `j`
    have hfix : ∀ j ∈ S, ∀ y, ((I.filter fun f => f j = y).card : ℚ) ≤ I.card / β j := by
      intro j hj y
      have h3 := ih (S.erase j) (by rw [card_erase_of_mem hj, hS]; rfl) j (by simp)
      rw [insert_erase hj, ← hI] at h3
      rw [le_div_iff₀ (hβ j)]
      refine le_trans ?_ h3
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hβ j).le
      have : (I.filter fun f => f j = y).card ≤ (Ch V conf x₀ (S.erase j)).card := by
        refine card_le_card_of_injOn (fun f => Function.update f j x₀) (fun f hf => ?_) (fun f hf g hg h => ?_)
        · rw [mem_coe, mem_filter, hI, mem_Ch] at hf
          obtain ⟨⟨a2, a3, a4⟩, _⟩ := hf
          rw [mem_coe, mem_Ch]
          beta_reduce
          refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi l hl hil => ?_⟩
          · rw [mem_erase] at hi
            rw [Function.update_of_ne hi.1]; exact a2 i hi.2
          · by_cases h : i = j
            · subst h; simp
            · rw [Function.update_of_ne h]; exact a3 i fun h' => hi (mem_erase.2 ⟨h, h'⟩)
          · rw [mem_erase] at hi hl
            rw [Function.update_of_ne hi.1, Function.update_of_ne hl.1]; exact a4 i hi.2 l hl.2 hil
        · rw [mem_coe, mem_filter] at hf hg
          funext i
          by_cases hi : i = j
          · subst hi; rw [hf.2, hg.2]
          · have := congrFun h i
            simpa [Function.update_of_ne hi] using this
      exact_mod_cast this
    have hDc : (D.card : ℚ) ≤ (V v).card * (I.card / 2) := by
      have hsub : D ⊆ (V v).biUnion fun x => univ.biUnion fun j => ((V j).filter fun y => conf v x j y).biUnion
          fun y => if j ∈ S then (I.filter fun f => f j = y).image (Prod.mk x) else ∅ := by
        rintro ⟨x, f⟩ hp
        rw [hD, mem_filter, mem_product] at hp
        obtain ⟨⟨a1, a2⟩, a3⟩ := hp
        push Not at a3
        obtain ⟨j, hj, hc⟩ := a3
        simp only [mem_biUnion]
        refine ⟨x, a1, j, mem_univ _, f j, mem_filter.2 ⟨?_, hc⟩, ?_⟩
        · rw [hI, mem_Ch] at a2; exact a2.1 j hj
        · rw [ite_eq_left hj]
          exact mem_image.2 ⟨f, mem_filter.2 ⟨a2, rfl⟩, rfl⟩
      have hI0 : (0 : ℚ) ≤ I.card := by positivity
      calc (D.card : ℚ) ≤ ∑ x ∈ V v, ∑ j, ∑ y ∈ (V j).filter fun y => conf v x j y, (I.card : ℚ) / β j := by
            refine le_trans (Nat.cast_le.2 ((card_le_card hsub).trans card_biUnion_le)) ?_
            push_cast
            refine sum_le_sum fun x _ => ?_
            refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
            push_cast
            refine sum_le_sum fun j _ => ?_
            refine le_trans (Nat.cast_le.2 card_biUnion_le) ?_
            push_cast
            refine sum_le_sum fun y _ => ?_
            split
            · next hj => exact le_trans (by exact_mod_cast card_image_le) (hfix j hj y)
            · rw [card_empty]; have := hβ j; positivity
        _ ≤ ∑ x ∈ V v, (I.card : ℚ) / 2 := by
            refine sum_le_sum fun x hx => ?_
            have := mul_le_mul_of_nonneg_left (h2 v x hx) hI0
            rw [mul_sum] at this
            refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (this.trans (by linarith))
            rw [sum_const, nsmul_eq_mul]; ring
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have h3 : ((G.card : ℚ) + D.card) = (V v).card * I.card := by exact_mod_cast hsum
    have h4 : (G.card : ℚ) ≤ (Ch V conf x₀ (insert v S)).card := by exact_mod_cast hGc
    have h5 : β v * I.card ≤ (V v).card / 2 * I.card :=
      mul_le_mul_of_nonneg_right (by have := h1 v; linarith) (by positivity)
    linarith

open Classical in
theorem select (V : ι → Finset α) (conf : ι → α → ι → α → Prop) (hs : ∀ i x j y, conf i x j y → conf j y i x)
    (β : ι → ℚ) (hβ : ∀ i, 0 < β i) (h1 : ∀ i, 2 * β i ≤ (V i).card)
    (h2 : ∀ i, ∀ x ∈ V i, ∑ j, (((V j).filter fun y => conf i x j y).card : ℚ) / β j ≤ 1 / 2) (x₀ : α) :
    ∃ f : ι → α, (∀ i, f i ∈ V i) ∧ ∀ i j, i ≠ j → ¬conf i (f i) j (f j) := by
  have key : ∀ S : Finset ι, 0 < (Ch V conf x₀ S).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact card_pos.2 ⟨fun _ => x₀, mem_Ch.2 (by simp)⟩
    | insert v S hv ih =>
      have h3 := Ch_step V conf hs β hβ h1 h2 x₀ _ S rfl v hv
      have h4 : (0 : ℚ) < (Ch V conf x₀ S).card := by exact_mod_cast ih
      have h5 := mul_pos (hβ v) h4
      exact_mod_cast h5.trans_le h3
  obtain ⟨f, hf⟩ := card_pos.1 (key univ)
  rw [mem_Ch] at hf
  exact ⟨f, fun i => hf.1 i (mem_univ _), fun i j => hf.2.2 i (mem_univ _) j (mem_univ _)⟩

end FlipsK
