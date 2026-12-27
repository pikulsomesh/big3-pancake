import PancakeBounds.ScatterSched
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Gaps of a set on a circle

`q` is a permutation that moves every point to every other one. `up q S a` is the distance from `a` to the next point of `S`. `val q S` is the sum of
`ee (up q S r)` over `S`, where `ee` is `0, 1, -1` for `0, 1, 2` modulo `3`.
-/

namespace Pancake.FT.Scat
open Equiv Finset

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {α : Type} {q : Perm α} {S : Set α}

def Tr (q : Perm α) : Prop := ∀ a b, ∃ k : ℕ, (q ^ k) a = b

noncomputable def up (q : Perm α) (S : Set α) (a : α) : ℕ := sInf {u | 1 ≤ u ∧ (q ^ u) a ∈ S}

theorem Tr.ex (h : Tr q) (hS : S.Nonempty) (a : α) : ∃ u, 1 ≤ u ∧ (q ^ u) a ∈ S := by
  obtain ⟨r, hr⟩ := hS
  obtain ⟨k, hk⟩ := h (q a) r
  exact ⟨k + 1, by omega, by rw [pow_succ, Perm.mul_apply, hk]; exact hr⟩

theorem up_spec (h : Tr q) (hS : S.Nonempty) (a : α) : 1 ≤ up q S a ∧ (q ^ up q S a) a ∈ S := Nat.sInf_mem (h.ex hS a)
theorem up_min {a : α} {v : ℕ} (h1 : 1 ≤ v) (h2 : v < up q S a) : (q ^ v) a ∉ S := fun h =>
  absurd (Nat.sInf_le (s := {u | 1 ≤ u ∧ (q ^ u) a ∈ S}) ⟨h1, h⟩) (not_le.2 h2)
theorem up_eq {a : α} {u : ℕ} (h1 : 1 ≤ u) (h2 : (q ^ u) a ∈ S) (h3 : ∀ v, 1 ≤ v → v < u → (q ^ v) a ∉ S) : up q S a = u := by
  refine le_antisymm (Nat.sInf_le ⟨h1, h2⟩) (not_lt.1 fun h => ?_)
  have := Nat.sInf_mem (s := {u | 1 ≤ u ∧ (q ^ u) a ∈ S}) ⟨u, h1, h2⟩
  exact h3 _ this.1 h this.2

theorem Tr.inv [Finite α] (h : Tr q) : Tr q⁻¹ := by
  intro a b
  obtain ⟨k, hk⟩ := h b a
  exact ⟨k, by rw [inv_pow, Perm.inv_eq_iff_eq]; exact hk.symm⟩

theorem pow_sub_apply {v x : ℕ} (h : v ≤ x) (c : α) : (q ^ v) ((q⁻¹ ^ x) c) = (q⁻¹ ^ (x - v)) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, Perm.mul_apply, inv_pow q v]; simp
theorem pow_add_apply (y x : ℕ) (c : α) : (q ^ (x + y)) ((q⁻¹ ^ x) c) = (q ^ y) c := by
  rw [Nat.add_comm, pow_add, Perm.mul_apply, pow_sub_apply le_rfl]; simp

theorem back_ne {c : α} {x v : ℕ} (hx : x = up q⁻¹ S c) (h1 : 1 ≤ v) (h2 : v < x) : (q ^ v) ((q⁻¹ ^ x) c) ∉ S := by
  rw [pow_sub_apply h2.le]; exact up_min (by omega) (by omega)

/-- the gap around `c` -/
theorem up_pred [Finite α] (h : Tr q) (hS : S.Nonempty) {c : α} (hc : c ∉ S) :
    up q S ((q⁻¹ ^ up q⁻¹ S c) c) = up q⁻¹ S c + up q S c := by
  have h1 := up_spec h hS c
  refine up_eq (by omega) (by rw [pow_add_apply]; exact h1.2) fun v hv hv' => ?_
  rcases lt_trichotomy v (up q⁻¹ S c) with h2 | h2 | h2
  · exact back_ne rfl hv h2
  · rw [h2, pow_sub_apply le_rfl]; simpa using hc
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h2
    rw [show up q⁻¹ S c + d + 1 = up q⁻¹ S c + (d + 1) by omega, pow_add_apply]
    exact up_min (by omega) (by omega)

theorem up_ins_pred [Finite α] (h : Tr q) (hS : S.Nonempty) (c : α) (hc : c ∉ S) :
    up q (insert c S) ((q⁻¹ ^ up q⁻¹ S c) c) = up q⁻¹ S c := by
  have h0 := up_spec h.inv hS c
  refine up_eq h0.1 (.inl (by rw [pow_sub_apply le_rfl]; simp)) fun v hv hv' => ?_
  rintro (h1 | h1)
  · -- then `c` itself comes earlier
    have h2 := pow_sub_apply (q := q) hv'.le c
    rw [h1] at h2
    have h3 : (q⁻¹ ^ v) c ∈ S := by
      have := h0.2
      rw [show up q⁻¹ S c = v + (up q⁻¹ S c - v) by omega, pow_add, Perm.mul_apply, ← h2] at this
      exact this
    exact up_min hv hv' h3
  · exact back_ne rfl hv hv' h1

theorem up_ins_self [Finite α] (h : Tr q) (hS : S.Nonempty) (c : α) (hc : c ∉ S) : up q (insert c S) c = up q S c := by
  have h0 := up_spec h hS c
  refine up_eq h0.1 (.inr h0.2) fun v hv hv' => ?_
  rintro (h1 | h1)
  · have h2 := h0.2
    rw [show up q S c = (up q S c - v) + v by omega, pow_add, Perm.mul_apply, h1] at h2
    exact up_min (by omega) (by omega) h2
  · exact up_min hv hv' h1

theorem up_ins_other [Finite α] (h : Tr q) (hS : S.Nonempty) {c r : α} (hr : r ∈ S) (hne : r ≠ (q⁻¹ ^ up q⁻¹ S c) c) :
    up q (insert c S) r = up q S r := by
  have h0 := up_spec h hS r
  refine up_eq h0.1 (.inr h0.2) fun v hv hv' => ?_
  rintro (h1 | h1)
  · refine hne ?_
    have e : ∀ w, w ≤ v → (q⁻¹ ^ w) c = (q ^ (v - w)) r := by
      intro w hw
      rw [← h1, inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← pow_add]; congr 2; omega
    rw [show up q⁻¹ S c = v from up_eq hv (by rw [e v le_rfl]; simpa using hr) fun w hw hw' => by
      rw [e w hw'.le]; exact up_min (by omega) (by omega), e v le_rfl]; simp
  · exact up_min hv hv' h1

def ee (g : ℕ) : ℤ := if g % 3 = 0 then 0 else if g % 3 = 1 then 1 else -1

/-- what a point gains with distances `x`, `y` to its neighbours, divided by `3` -/
def gn (x y : ℕ) : ℤ := if x % 3 = 1 ∧ y % 3 = 1 then 1 else if x % 3 = 2 ∧ y % 3 = 2 then -1 else 0

theorem ee_add (x y : ℕ) : ee x + ee y - ee (x + y) = 3 * gn x y := by
  unfold ee gn
  have h1 : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have h2 : y % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rw [Nat.add_mod]
  generalize x % 3 = a at *
  generalize y % 3 = b at *
  interval_cases a <;> interval_cases b <;> rfl

theorem gn_ge (x y : ℕ) : -1 ≤ gn x y := by unfold gn; split_ifs <;> norm_num
theorem gn_le (x y : ℕ) : gn x y ≤ 1 := by unfold gn; split_ifs <;> norm_num
theorem ee_ge (x : ℕ) : -1 ≤ ee x := by unfold ee; split_ifs <;> norm_num
theorem ee_le (x : ℕ) : ee x ≤ 1 := by unfold ee; split_ifs <;> norm_num

variable [Fintype α] [DecidableEq α]

noncomputable def val (q : Perm α) (S : Finset α) : ℤ := ∑ r ∈ S, ee (up q S r)

theorem val_insert (h : Tr q) {S : Finset α} (hS : S.Nonempty) {c : α} (hc : c ∉ S) :
    val q (insert c S) = val q S + 3 * gn (up q⁻¹ S c) (up q S c) := by
  have hS' : (S : Set α).Nonempty := hS
  have hc' : c ∉ (S : Set α) := hc
  have hs : (q⁻¹ ^ up q⁻¹ S c) c ∈ S := (up_spec h.inv hS' c).2
  unfold val
  rw [sum_insert hc, ← add_sum_erase _ _ hs, ← add_sum_erase _ (fun r => ee (up q S r)) hs, coe_insert, up_ins_self h hS' c hc',
    up_ins_pred h hS' c hc', up_pred h hS' hc', ← ee_add]
  rw [sum_congr rfl fun r hr => by rw [up_ins_other h hS' (mem_coe.2 (mem_of_mem_erase hr)) (ne_of_mem_erase hr)]]
  ring

theorem val_le_card (S : Finset α) : val q S ≤ S.card := by
  unfold val
  refine (sum_le_sum fun r _ => ee_le _).trans ?_
  simp

/-- to leave out points costs at most `3` for each -/
theorem val_sub (h : Tr q) {S : Finset α} (D : Finset α) (hD : Disjoint S D) : val q (S ∪ D) ≤ val q S + 3 * D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert c D hc ih =>
    rw [disjoint_insert_right] at hD
    have ih := ih hD.2
    rw [union_insert, card_insert_of_notMem hc]
    have hc' : c ∉ S ∪ D := by simp [hD.1, hc]
    rcases (S ∪ D).eq_empty_or_nonempty with h0 | h0
    · rw [union_eq_empty] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := val_le_card (q := q) (insert c (∅ : Finset α))
      have e : val q (∅ : Finset α) = 0 := rfl
      rw [union_empty, e]
      simp at *; linarith
    · rw [val_insert h h0 hc']
      have := gn_le (up q⁻¹ (S ∪ D : Finset α) c) (up q (S ∪ D : Finset α) c)
      push_cast at *; linarith

/-- all points, sorted by the last point of `S` before them -/
theorem sum_gaps {M : Type*} [AddCommMonoid M] (h : Tr q) {S : Finset α} (hS : S.Nonempty) (f : α → M) :
    ∑ a, f a = ∑ r ∈ S, ∑ t ∈ range (up q S r), f ((q ^ t) r) := by
  have hS' : (S : Set α).Nonempty := hS
  rw [sum_sigma']
  symm
  refine sum_bij (fun x _ => (q ^ x.2) x.1) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · have key : ∀ r ∈ S, ∀ r' ∈ S, ∀ t t', t < up q S r → t' < up q S r' → (q ^ t) r = (q ^ t') r' → t ≤ t' → r = r' ∧ t = t' := by
      intro r hr r' hr' t t' ht ht' e hl
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
      rw [pow_add, Perm.mul_apply] at e
      have e := (q ^ t).injective e
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact ⟨by simpa using e, rfl⟩
      · exact absurd (e ▸ hr : (q ^ d) r' ∈ (S : Set α)) (up_min hd (by omega))
    rintro ⟨r, t⟩ h1 ⟨r', t'⟩ h2 e
    simp only [mem_sigma, mem_range] at h1 h2 e
    rcases le_total t t' with h3 | h3
    · obtain ⟨rfl, rfl⟩ := key r h1.1 r' h2.1 t t' h1.2 h2.2 e h3; rfl
    · obtain ⟨rfl, rfl⟩ := key r' h2.1 r h1.1 t' t h2.2 h1.2 e.symm h3; rfl
  · intro a _
    by_cases ha : a ∈ S
    · exact ⟨⟨a, 0⟩, by
        have := (up_spec h hS' a).1
        simp only [mem_sigma, mem_range]; exact ⟨ha, by omega⟩, by simp⟩
    · have h1 := up_spec h.inv hS' a
      refine ⟨⟨(q⁻¹ ^ up q⁻¹ S a) a, up q⁻¹ S a⟩, ?_, ?_⟩
      · rw [mem_sigma, mem_range, up_pred h hS' (by simpa using ha)]
        have h2 := (up_spec h hS' a).1
        exact ⟨h1.2, by show up q⁻¹ S a < _; omega⟩
      · rw [pow_sub_apply le_rfl]; simp

theorem sum_up (h : Tr q) {S : Finset α} (hS : S.Nonempty) : ∑ r ∈ S, up q S r = Fintype.card α := by
  have := sum_gaps h hS fun _ => 1
  simp at this; exact this.symm

end Pancake.FT.Scat
