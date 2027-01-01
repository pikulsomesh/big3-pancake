import Parallel.Return
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card

/-! Switching cosets of `⟨x⟩` in the directed Cayley graph for `r` and `x * r`, and the general step:
parallel copies of a few cosets of `⟨x⟩` are switched, and the cycle grows. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C]

/-- `S` is a union of left cosets of `⟨x⟩`. -/
def Inv (x : C) (S : Set C) : Prop := ∀ g, g * x ∈ S ↔ g ∈ S

open Classical in
/-- Every `g` goes to `g * r`, and to `g * x * r` if `g` lies in `S`. -/
noncomputable def sw (x r : C) (S : Set C) (hS : Inv x S) : Perm C where
  toFun g := (if g ∈ S then g * x else g) * r
  invFun g := if g * r⁻¹ ∈ S then g * r⁻¹ * x⁻¹ else g * r⁻¹
  left_inv g := by
    by_cases h : g ∈ S
    · simp [h, (hS g).2 h]
    · simp [h]
  right_inv g := by
    by_cases h : g * r⁻¹ ∈ S
    · have : g * r⁻¹ * x⁻¹ ∈ S := by rw [← hS]; simpa using h
      simp [h, this]
    · simp [h]

variable {x r : C} {S : Set C}

lemma sw_mem (hS : Inv x S) {g : C} (h : g ∈ S) : sw x r S hS g = g * x * r := by
  simp [sw, h]

lemma sw_not (hS : Inv x S) {g : C} (h : g ∉ S) : sw x r S hS g = g * r := by
  simp [sw, h]

lemma run (hS : Inv x S) {g : C} {d : ℕ} (h : ∀ k < d, g * r ^ k ∉ S) :
    ∀ k ≤ d, (sw x r S hS ^ k) g = g * r ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    rw [pow_succ', Perm.mul_apply, ih (by omega), sw_not hS (h k (by omega)), mul_assoc, ← pow_succ]

/-- The state of the construction: `S` is switched, and the lines in `U` form one cycle. -/
structure Good (x r : C) (e : ℕ) (S U : Set C) : Prop where
  inv : Inv x S
  line : ∀ g, g * r ∈ U ↔ g ∈ U
  sub : S ⊆ U
  one : ∀ u ∈ U, ∀ v ∈ U, (sw x r S inv).SameCycle u v
  cnt : ∀ g, (S ∩ {y | ∃ i : ℤ, y = g * (r ^ e) ^ i}).ncard ≤ 4
  start : (∃ g ∈ U, g * x ∈ U) ∨ ∃ g ∈ U, g * x ^ 2 ∉ U

namespace Good
variable {e : ℕ} {U : Set C} (G : Good x r e S U)
include G

lemma line_zpow (g : C) (k : ℤ) : g * r ^ k ∈ U ↔ g ∈ U := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, ← mul_assoc, G.line, ih]
  | pred i ih => rw [← ih, ← G.line, mul_assoc, ← zpow_add_one]; simp

lemma line_pow (g : C) (k : ℕ) : g * r ^ k ∈ U ↔ g ∈ U := by
  have := G.line_zpow g k; simpa using this

lemma maps {g : C} (h : g ∈ U) : sw x r S G.inv g ∈ U := by
  by_cases hs : g ∈ S
  · rw [sw_mem G.inv hs, G.line]; exact G.sub ((G.inv g).2 hs)
  · rw [sw_not G.inv hs, G.line]; exact h

lemma maps_pow {g : C} (h : g ∈ U) (k : ℕ) : (sw x r S G.inv ^ k) g ∈ U := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ', Perm.mul_apply]; exact G.maps ih

/-- On a line outside `U` nothing is switched. -/
lemma new_free {g : C} (h : g ∉ U) (k : ℕ) : g * r ^ k ∉ S := fun hs =>
  h ((G.line_pow g k).1 (G.sub hs))

end Good

/-- The marked points: the block `b` at four consecutive copies. -/
def str {β : Type*} (r : C) (e : ℕ) (p : β → C) (n : β × Fin 4) : C := p n.1 * r ^ (e * (n.2 : ℕ))

open Classical in
/-- **The general step.** -/
theorem op [Finite C] {e : ℕ} {U : Set C} (G : Good x r e S U) (hcen : x * r ^ e = r ^ e * x)
    (he : 0 < e) (hm : 4 * e ≤ orderOf r)
    {β : Type*} [Finite β] (p : β → C) (rt : β → β) (hrt : ∀ b, p (rt b) = p b * x)
    (rts : Function.Surjective rt)
    (sep : ∀ b b' (i : ℤ), p b * (r ^ e) ^ i = p b' → b = b')
    (unused : ∀ b (i : ℤ), p b * (r ^ e) ^ i ∉ S)
    (pat : β → Fin 4 → Bool) (hpat : ∀ b c, pat (rt b) c = pat b c)
    (hold : ∃ b, p b ∈ U) (n0 : β × Fin 4)
    (htr : ∀ n, ∃ k, (fun n => ret (sw x r S G.inv) (str r e p)
      (if pat n.1 n.2 then (rt n.1, n.2) else n))^[k] n0 = n) :
    ∃ S' U', Good x r e S' U' ∧ U ⊆ U' ∧ ∀ b, p b ∈ U' := by
  have cen : ∀ c : ℕ, x * r ^ (e * c) = r ^ (e * c) * x := fun c => by
    rw [pow_mul]; exact ((show Commute x (r ^ e) from hcen).pow_right c).eq
  have hinj : Function.Injective (str r e p) := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    simp only [str] at h
    have hb : b = b' := by
      apply sep b b' ((c : ℤ) - c')
      rw [zpow_sub, zpow_natCast, zpow_natCast, ← pow_mul, ← pow_mul, ← mul_assoc, h, mul_inv_cancel_right]
    subst hb
    have h1 : r ^ (e * (c : ℕ)) = r ^ (e * (c' : ℕ)) := mul_left_cancel h
    have h2 : ∀ c : Fin 4, e * (c : ℕ) < orderOf r := fun c => by
      have := c.2; calc e * (c : ℕ) < e * 4 := by nlinarith
        _ ≤ _ := by omega
    have h3 := pow_injOn_Iio_orderOf (h2 c) (h2 c') h1
    have h4 : (c : ℕ) = c' := Nat.eq_of_mul_eq_mul_left he h3
    rw [Fin.ext h4]
  have hx : ∀ b c, str r e p (rt b, c) = str r e p (b, c) * x := fun b c => by
    simp only [str, hrt]; rw [mul_assoc, cen, mul_assoc]
  have hS : ∀ n, str r e p n ∉ S := fun n h => by
    apply unused n.1 (n.2 : ℕ)
    rw [zpow_natCast, ← pow_mul]; exact h
  set Q : Set C := {y | ∃ n : β × Fin 4, pat n.1 n.2 = true ∧ y = str r e p n} with hQ
  set L : Set C := {y | ∃ b, ∃ k : ℤ, y = p b * r ^ k} with hL
  have hQx : ∀ g, g * x ∈ Q ↔ g ∈ Q := by
    intro g
    constructor
    · rintro ⟨⟨b, c⟩, h1, h2⟩
      obtain ⟨b', rfl⟩ := rts b
      refine ⟨(b', c), by rw [hpat] at h1; exact h1, ?_⟩
      rw [hx] at h2; exact mul_right_cancel h2
    · rintro ⟨⟨b, c⟩, h1, rfl⟩
      exact ⟨(rt b, c), by rw [hpat]; exact h1, (hx b c).symm⟩
  have hinv : Inv x (S ∪ Q) := fun g => by
    simp only [Set.mem_union, G.inv g, hQx]
  have hQL : Q ⊆ L := by
    rintro _ ⟨⟨b, c⟩, -, rfl⟩
    exact ⟨b, (e * (c : ℕ) : ℕ), by rw [zpow_natCast]; rfl⟩
  have hpL : ∀ b, p b ∈ L := fun b => ⟨b, 0, by simp⟩
  have hsurj : Function.Surjective (fun n : β × Fin 4 => if pat n.1 n.2 then (rt n.1, n.2) else n) := by
    rintro ⟨b, c⟩
    by_cases h : pat b c = true
    · obtain ⟨b', rfl⟩ := rts b
      rw [hpat] at h
      exact ⟨(b', c), by simp [h]⟩
    · exact ⟨(b, c), by simp [h]⟩
  have key : ∀ y ∈ U ∪ L, (sw x r (S ∪ Q) hinv).SameCycle (str r e p n0) y := by
    intro y hy
    refine switch_same (sw x r S G.inv) hinj (sw x r (S ∪ Q) hinv)
      (fun n => if pat n.1 n.2 then (rt n.1, n.2) else n) ?_ ?_ hsurj htr ?_
    · rintro ⟨b, c⟩
      by_cases h : pat b c = true
      · rw [sw_mem hinv (Or.inr ⟨(b, c), h, rfl⟩)]
        simp only [h, ite_true]
        rw [sw_not G.inv (hS _), hx]
      · have h1 : str r e p (b, c) ∉ S ∪ Q := by
          rintro (h1 | ⟨n, h1, h2⟩)
          · exact hS _ h1
          · rw [← hinj h2] at h1; exact h h1
        rw [sw_not hinv h1]
        simp only [h]
        rw [ite_eq_right (by simp), sw_not G.inv (hS _)]
    · intro y hy
      by_cases h : y ∈ S
      · rw [sw_mem hinv (Or.inl h), sw_mem G.inv h]
      · have h1 : y ∉ S ∪ Q := by
          rintro (h1 | ⟨n, h1, h2⟩)
          · exact h h1
          · exact hy n h2
        rw [sw_not hinv h1, sw_not G.inv h]
    · rcases hy with hy | ⟨b, k, rfl⟩
      · obtain ⟨b, hb⟩ := hold
        exact ⟨(b, 0), G.one _ (by simpa [str] using hb) _ hy⟩
      · by_cases hb : p b ∈ U
        · exact ⟨(b, 0), G.one _ (by simpa [str] using hb) _ ((G.line_zpow _ _).2 hb)⟩
        · refine ⟨(b, 0), ?_⟩
          obtain ⟨j, hj⟩ : ∃ j : ℕ, r ^ k = r ^ j := by
            have h1 := (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2
              (Subgroup.mem_zpowers_iff.2 ⟨k, rfl⟩)
            obtain ⟨j, hj⟩ := Submonoid.mem_powers_iff _ _ |>.1 h1
            exact ⟨j, hj.symm⟩
          have h2 := run (r := r) G.inv (d := j) (fun i _ => G.new_free hb i) j le_rfl
          rw [hj, ← h2]
          have h3 : str r e p (b, 0) = p b := by simp [str]
          rw [h3]
          exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
  refine ⟨S ∪ Q, U ∪ L, ⟨hinv, ?_, ?_, ?_, ?_, ?_⟩, Set.subset_union_left, fun b => Or.inr (hpL b)⟩
  · intro g
    simp only [Set.mem_union, G.line g]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨b, k, h⟩
      exact ⟨b, k - 1, by rw [zpow_sub_one, ← mul_assoc, ← h, mul_inv_cancel_right]⟩
    · rintro ⟨b, k, rfl⟩
      exact ⟨b, k + 1, by rw [zpow_add_one, mul_assoc]⟩
  · exact Set.union_subset_union G.sub hQL
  · intro u hu v hv
    exact (key u hu).symm.trans (key v hv)
  · intro g
    by_cases hg : ∃ n : β × Fin 4, ∃ i : ℤ, str r e p n = g * (r ^ e) ^ i
    · obtain ⟨⟨b, c⟩, i, hi⟩ := hg
      have hg' : ∀ j : ℤ, g * (r ^ e) ^ j = p b * (r ^ e) ^ ((c : ℤ) - i + j) := fun j => by
        have h1 : g = p b * (r ^ e) ^ ((c : ℤ) - i) := by
          rw [zpow_sub, zpow_natCast, ← pow_mul, ← mul_assoc]
          exact eq_mul_inv_of_mul_eq hi.symm
        rw [h1, mul_assoc, ← zpow_add]
      have hsub : (S ∪ Q) ∩ {y | ∃ i : ℤ, y = g * (r ^ e) ^ i} ⊆
          Set.range (fun c : Fin 4 => str r e p (b, c)) := by
        rintro y ⟨hy, j, rfl⟩
        rw [hg'] at hy ⊢
        rcases hy with hy | ⟨⟨b', c'⟩, -, hy⟩
        · exact absurd hy (unused _ _)
        · have : b = b' := by
            apply sep b b' ((c : ℤ) - i + j - c')
            rw [zpow_sub, ← mul_assoc, hy]
            simp only [str]
            rw [zpow_natCast, ← pow_mul, mul_inv_cancel_right]
          subst this
          exact ⟨c', hy.symm⟩
      calc _ ≤ (Set.range (fun c : Fin 4 => str r e p (b, c))).ncard :=
            Set.ncard_le_ncard hsub (Set.finite_range _)
        _ ≤ 4 := by
            rw [← Set.image_univ]
            refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
            simp [Set.ncard_univ]
    · have : (S ∪ Q) ∩ {y | ∃ i : ℤ, y = g * (r ^ e) ^ i} =
          S ∩ {y | ∃ i : ℤ, y = g * (r ^ e) ^ i} := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1 | ⟨n, -, h1⟩, i, h2⟩
          · exact ⟨h1, i, h2⟩
          · exact absurd ⟨n, i, by rw [← h1, h2]⟩ hg
        · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      rw [this]; exact G.cnt g
  · exact Or.inl ⟨p n0.1, Or.inr (hpL _), by rw [← hrt]; exact Or.inr (hpL _)⟩

/-- **A free window.** At most `48 e` of the `M` translates are blocked. -/
lemma window [Finite C] {e M : ℕ} (hr : orderOf r = e * M) (hM : 48 * e < M) (he : 0 < e)
    (cnt : ∀ g, (S ∩ {y | ∃ i : ℤ, y = g * (r ^ e) ^ i}).ncard ≤ 4) (q : Fin 4 → C) :
    ∃ i : ℕ, ∀ s, ∀ k < 3 * e, q s * r ^ (e * i) * r ^ k ∉ S := by
  classical
  by_contra hcon
  push Not at hcon
  set A : Finset (Fin 4 × ℕ) := Finset.univ ×ˢ Finset.range (3 * e) with hA
  set B : Fin 4 × ℕ → Finset ℕ := fun a =>
    (Finset.range M).filter fun i => q a.1 * r ^ (e * i) * r ^ a.2 ∈ S with hB
  have h1 : Finset.range M ⊆ A.biUnion B := by
    intro i hi
    obtain ⟨s, k, hk, h⟩ := hcon i
    rw [Finset.mem_biUnion]
    exact ⟨(s, k), by simp [hA, hk], by rw [hB, Finset.mem_filter]; exact ⟨hi, h⟩⟩
  have h2 : ∀ a ∈ A, (B a).card ≤ 4 := by
    intro a _
    refine le_trans ?_ (cnt (q a.1 * r ^ a.2))
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun i => q a.1 * r ^ (e * i) * r ^ a.2) ?_ ?_ (Set.toFinite _)
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      refine ⟨hi', (i : ℤ), ?_⟩
      rw [zpow_natCast, ← pow_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm]
    · intro i hi i' hi' h
      have hi := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).1
      have hi' := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hi')).1
      have h3 : r ^ (e * i) = r ^ (e * i') := mul_left_cancel (mul_right_cancel h)
      have h4 : ∀ j, j < M → e * j < orderOf r := fun j hj => by
        rw [hr]; exact Nat.mul_lt_mul_of_pos_left hj he
      exact Nat.eq_of_mul_eq_mul_left he (pow_injOn_Iio_orderOf (h4 i hi) (h4 i' hi') h3)
  have h3 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul A B 4 h2)
  rw [Finset.card_range, hA, Finset.card_product, Finset.card_range] at h3
  simp at h3
  omega

end Parallel
