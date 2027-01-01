import PancakeBounds.SparseCycle
import Mathlib.Data.List.Permutation

/-!
# A random stack has few short cycles

`unc_sum`: `q` is a fixed order of `n` pancakes and `p` runs through all `n!` orders. The mean number of pancakes that are on a closed walk of at most `R` steps in `p`
and `q`, without a step back, is at most a constant that depends only on `R`.
-/

set_option linter.unusedSectionVars false

namespace Pancake.FT.Scat
open Pancake.FT.Game Pancake.FT Finset

variable {α : Type}

/-- the pancakes on a closed walk of at most `R` steps without a step back -/
def Unc (R : ℕ) (p q : List α) : Set α := {a | ∃ w : List (Bool × Bool), w ≠ [] ∧ w.length ≤ R ∧ w.IsChain NB ∧ Wk (St p q) w a a}

theorem walk_wk {P Q : Stack α} : ∀ {w : List (Bool × Bool)} {a b : α}, Walk P Q w a b ↔ Wk (St (P.map Prod.fst) (Q.map Prod.fst)) w a b
  | [], _, _ => Iff.rfl
  | x :: w, a, b => by
    refine exists_congr fun c => and_congr ?_ walk_wk
    rcases x with ⟨_ | _, _ | _⟩ <;> exact Iff.rfl

theorem not_clear {P Q : Stack α} {R : ℕ} {a : α} : ¬ Clear P Q R a ↔ a ∈ Unc R (P.map Prod.fst) (Q.map Prod.fst) := by
  unfold Clear Unc
  push Not
  exact exists_congr fun w => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl walk_wk))

/-- the words with at most `R` letters -/
noncomputable def Wds (R : ℕ) : Finset (List (Bool × Bool)) := (List.finite_length_le (Bool × Bool) R).toFinset

theorem mem_Wds {R : ℕ} {w : List (Bool × Bool)} : w ∈ Wds R ↔ w.length ≤ R := by simp [Wds]

/-- the forms of a cycle near a pancake -/
noncomputable def Frm (R : ℕ) : Finset (List (Bool × Bool) × Bool × List (Bool × Bool) × Bool) := Wds R ×ˢ univ ×ˢ Wds R ×ˢ univ

section
variable [Fintype α] [DecidableEq α]

open Classical in
theorem unc_le (R : ℕ) {p q : List α} (hp : p.Nodup) (hq : q.Nodup) :
    (Unc R p q).ncard ≤ ∑ x ∈ Frm R, (univ.filter fun c => Cyc p q c x.2.1 x.2.2.1 x.2.2.2).card := by
  have h1 : Unc R p q ⊆ (((Frm R).biUnion fun x => univ.filter fun a => ∃ c, Wk (St p q) x.1 a c ∧ Cyc p q c x.2.1 x.2.2.1 x.2.2.2 : Finset α) : Set α) := by
    rintro a ⟨w, w1, w2, w3, w4⟩
    obtain ⟨u, d, w', d', c, h1, h2, h3, h4⟩ := extract hp hq w1 w3 w4
    rw [mem_coe, mem_biUnion]
    exact ⟨(u, d, w', d'), by simp only [Frm, mem_product, mem_Wds, mem_univ, true_and, and_true]; exact ⟨h1.trans w2, h2.trans w2⟩,
      mem_filter.2 ⟨mem_univ _, c, h3, h4⟩⟩
  refine (Set.ncard_le_ncard h1 (Set.toFinite _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine card_biUnion_le.trans (sum_le_sum fun x _ => ?_)
  rw [← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  refine card_rel (Set.toFinite _) (fun a c => Wk (St p q) x.1 a c) ?_ ?_
  · intro a ha
    obtain ⟨c, h1, h2⟩ := (mem_filter.1 (mem_coe.1 ha)).2
    exact ⟨c, mem_coe.2 (mem_filter.2 ⟨mem_univ _, h2⟩), h1⟩
  · intro a a' c _ _ h h'; exact Wk.left hp hq h h'

open Classical in
theorem cyc_card {L q : List α} (hL : L.Nodup) (hq : q.Nodup) {c : α} (hc : c ∈ L) (d : Bool) (w : List (Bool × Bool)) (d' : Bool) :
    (L.permutations.toFinset.filter fun p => Cyc p q c d w d').card ≤ (L.length - 1).factorial := by
  have h1 : ((L.erase c).permutations.toFinset).card = (L.length - 1).factorial := by
    rw [List.toFinset_card_of_nodup (List.nodup_permutations _ (hL.erase c)), List.length_permutations, List.length_erase_of_mem hc]
  rw [← h1]
  refine card_le_card_of_injOn (fun p => p.erase c) (fun p hp => ?_) fun p hp p' hp' e => ?_
  · have := (mem_filter.1 (mem_coe.1 hp)).1
    rw [List.mem_toFinset, List.mem_permutations] at this
    rw [mem_coe, List.mem_toFinset, List.mem_permutations]
    exact this.erase c
  · obtain ⟨h2, h3⟩ := mem_filter.1 (mem_coe.1 hp)
    obtain ⟨h2', h3'⟩ := mem_filter.1 (mem_coe.1 hp')
    rw [List.mem_toFinset, List.mem_permutations] at h2 h2'
    exact cyc_inj (h2.nodup_iff.2 hL) (h2'.nodup_iff.2 hL) hq h3 h3' e

/-- **The mean number of pancakes near short cycles is bounded.** -/
theorem unc_sum (R : ℕ) {L q : List α} (hL : L.Nodup) (hL' : ∀ a, a ∈ L) (hq : q.Nodup) :
    ∑ p ∈ L.permutations.toFinset, (Unc R p q).ncard ≤ (Frm R).card * L.length.factorial := by
  classical
  have hn : L.length = Fintype.card α := by
    rw [← List.toFinset_card_of_nodup hL, ← card_univ]; congr 1; ext a; simp [hL' a]
  calc _ ≤ ∑ p ∈ L.permutations.toFinset, ∑ x ∈ Frm R, (univ.filter fun c => Cyc p q c x.2.1 x.2.2.1 x.2.2.2).card := by
        refine sum_le_sum fun p hp => unc_le R ?_ hq
        rw [List.mem_toFinset, List.mem_permutations] at hp
        exact hp.nodup_iff.2 hL
    _ = ∑ x ∈ Frm R, ∑ c, (L.permutations.toFinset.filter fun p => Cyc p q c x.2.1 x.2.2.1 x.2.2.2).card := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        simp only [card_filter]
        rw [sum_comm]
    _ ≤ ∑ _x ∈ Frm R, L.length.factorial := by
        refine sum_le_sum fun x _ => ?_
        refine (sum_le_sum fun c _ => cyc_card hL hq (hL' c) _ _ _).trans ?_
        rw [sum_const, card_univ, ← hn, smul_eq_mul]
        cases h : L.length with
        | zero => simp
        | succ n => rw [Nat.add_sub_cancel, Nat.factorial_succ]
    _ = _ := by rw [sum_const, smul_eq_mul]
end

end Pancake.FT.Scat
