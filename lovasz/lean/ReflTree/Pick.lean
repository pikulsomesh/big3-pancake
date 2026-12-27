import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One candidate from each class without conflicts: possible if every candidate has at most `Δ`
conflicts and every class has at least `4Δ` candidates. The proof counts the choices. -/

namespace ReflTree

open Finset
open Classical

variable {α ι : Type*} (U : Finset α) (π : α → ι) (R : α → α → Prop)

/-- The choices for the classes in `A`: sets with one element in each of them and no conflict. -/
noncomputable def picks (A : Finset ι) : Finset (Finset α) :=
  U.powerset.filter fun S => S.image π = A ∧ (∀ x ∈ S, ∀ y ∈ S, π x = π y → x = y) ∧
    ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → ¬ R x y

variable {U π R}

lemma mem_picks {A : Finset ι} {S : Finset α} : S ∈ picks U π R A ↔ S ⊆ U ∧ S.image π = A ∧
    (∀ x ∈ S, ∀ y ∈ S, π x = π y → x = y) ∧ ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → ¬ R x y := by
  simp [picks]

lemma picks_erase {A : Finset ι} {S : Finset α} (h : S ∈ picks U π R A) {w : α} (hw : w ∈ S) :
    S.erase w ∈ picks U π R (A.erase (π w)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_picks.1 h
  refine mem_picks.2 ⟨(erase_subset _ _).trans h1, ?_, fun x hx y hy => h3 x (mem_of_mem_erase hx) y
    (mem_of_mem_erase hy), fun x hx y hy => h4 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
  ext i
  simp only [← h2, mem_image, mem_erase]
  constructor
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨fun h => hx (h3 x hx' w hw h), x, hx', rfl⟩
  · rintro ⟨hi, x, hx, rfl⟩
    exact ⟨x, ⟨fun h => hi (by rw [h]), hx⟩, rfl⟩

/-- Adding one class multiplies the number of choices by at least `2Δ`. -/
lemma picks_step (hR : ∀ x y, R x y → R y x) {Δ : ℕ} (hΔ : 0 < Δ) {A₀ : Finset ι}
    (hd : ∀ v ∈ U, (U.filter fun w => R v w).card ≤ Δ)
    (hC : ∀ i ∈ A₀, 4 * Δ ≤ (U.filter fun w => π w = i).card) (k : ℕ) :
    ∀ A ⊆ A₀, A.card = k → ∀ i ∈ A₀, i ∉ A →
      2 * Δ * (picks U π R A).card ≤ (picks U π R (insert i A)).card := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hA hk i hi hiA
  set C := U.filter fun w => π w = i with hCi
  set F := picks U π R A with hF
  -- pairs without and with a conflict
  let good := (F ×ˢ C).filter fun x => ∀ w ∈ x.1, ¬ R x.2 w
  let bad := (F ×ˢ C).filter fun x => ¬ ∀ w ∈ x.1, ¬ R x.2 w
  have h0 : good.card + bad.card = F.card * C.card := by
    rw [← card_product]; exact card_filter_add_card_filter_not _
  have notin : ∀ x ∈ F ×ˢ C, x.2 ∉ x.1 := by
    rintro ⟨S, v⟩ hx h
    obtain ⟨h1, h2⟩ := mem_product.1 hx
    obtain ⟨-, h3, -⟩ := mem_picks.1 h1
    exact hiA (by rw [← h3, ← (mem_filter.1 h2).2]; exact mem_image_of_mem _ h)
  have cls : ∀ x ∈ F ×ˢ C, ∀ w ∈ x.1, π w ≠ i := by
    rintro ⟨S, v⟩ hx w hw h
    obtain ⟨-, h3, -⟩ := mem_picks.1 (mem_product.1 hx).1
    exact hiA (by rw [← h3, ← h]; exact mem_image_of_mem _ hw)
  have h1 : good.card ≤ (picks U π R (insert i A)).card := by
    refine card_le_card_of_injOn (fun x => insert x.2 x.1) ?_ ?_
    · rintro ⟨S, v⟩ hx
      obtain ⟨hx, hg⟩ := mem_filter.1 (mem_coe.1 hx)
      have hcl := cls _ hx
      obtain ⟨h1, h2⟩ := mem_product.1 hx
      obtain ⟨k1, k2, k3, k4⟩ := mem_picks.1 h1
      obtain ⟨k5, k6⟩ := mem_filter.1 h2
      simp only at *
      refine mem_coe.2 (mem_picks.2 ⟨insert_subset k5 k1, by rw [image_insert, k2, k6], ?_, ?_⟩)
      · intro x hx y hy h
        rcases mem_insert.1 hx with rfl | hx1 <;> rcases mem_insert.1 hy with rfl | hy1
        · rfl
        · exact absurd (h.symm.trans k6) (hcl y hy1)
        · exact absurd (h.trans k6) (hcl x hx1)
        · exact k3 x hx1 y hy1 h
      · intro x hx y hy h
        rcases mem_insert.1 hx with rfl | hx1 <;> rcases mem_insert.1 hy with rfl | hy1
        · exact absurd rfl h
        · exact hg y hy1
        · exact fun h' => hg x hx1 (hR _ _ h')
        · exact k4 x hx1 y hy1 h
    · rintro ⟨S, v⟩ hx ⟨S', v'⟩ hx' h
      have q := (mem_filter.1 (mem_coe.1 hx)).1
      have q' := (mem_filter.1 (mem_coe.1 hx')).1
      have e1 := (mem_filter.1 (mem_product.1 q).2).2
      have e2 := (mem_filter.1 (mem_product.1 q').2).2
      simp only at h e1 e2
      have e3 : v = v' := by
        have : v ∈ insert v' S' := by rw [← h]; exact mem_insert_self _ _
        exact (mem_insert.1 this).resolve_right fun h' => cls _ q' v h' e1
      subst e3
      have := congrArg (fun T => T.erase v) h
      have n1 : v ∉ S := notin _ q
      have n2 : v ∉ S' := notin _ q'
      simp only [erase_insert n1, erase_insert n2] at this
      rw [this]
  have h2 : bad.card ≤ ∑ v ∈ C, ∑ w ∈ U.filter fun w => R v w ∧ π w ∈ A,
      (picks U π R (A.erase (π w))).card := by
    simp_rw [← card_sigma]
    have hch : ∀ x : Finset α × α, ∃ w, x ∈ bad → w ∈ x.1 ∧ R x.2 w := fun x => by
      by_cases hx : x ∈ bad
      · have := (mem_filter.1 hx).2
        push Not at this
        obtain ⟨w, h, h'⟩ := this
        exact ⟨w, fun _ => ⟨h, h'⟩⟩
      · exact ⟨x.2, fun h => absurd h hx⟩
    choose w hw using hch
    refine card_le_card_of_injOn (fun x => ⟨x.2, w x, x.1.erase (w x)⟩) ?_ ?_
    · intro x hx
      have hx := mem_coe.1 hx
      obtain ⟨h1, h2⟩ := hw x hx
      obtain ⟨h3, h4⟩ := mem_product.1 (mem_filter.1 hx).1
      obtain ⟨h5, h6, -⟩ := mem_picks.1 h3
      exact mem_coe.2 (mem_sigma.2 ⟨h4, mem_sigma.2 ⟨mem_filter.2 ⟨h5 h1, h2, by
        rw [← h6]; exact mem_image_of_mem _ h1⟩, picks_erase h3 h1⟩⟩)
    · intro x hx y hy h
      have hx := (hw x (mem_coe.1 hx)).1
      have hy := (hw y (mem_coe.1 hy)).1
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨e1, e2, e3⟩ := h
      refine Prod.ext ?_ e1
      rw [← insert_erase hx, e3, e2, insert_erase hy]
  have h3 : 2 * Δ * bad.card ≤ C.card * (Δ * F.card) := by
    refine (Nat.mul_le_mul_left _ h2).trans ?_
    rw [mul_sum, ← smul_eq_mul (C.card)]
    refine sum_le_card_nsmul _ _ _ fun v hv => ?_
    rw [mul_sum]
    refine (sum_le_card_nsmul _ _ F.card fun w hw => ?_).trans ?_
    · obtain ⟨-, -, hwA⟩ := mem_filter.1 hw
      have := ih (A.erase (π w)).card (by rw [← hk]; exact card_erase_lt_of_mem hwA) _
        ((erase_subset _ _).trans hA) rfl (π w) (hA hwA) (notMem_erase _ _)
      rwa [insert_erase hwA] at this
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ((card_le_card fun w hw => ?_).trans (hd v (mem_filter.1 hv).1))
      obtain ⟨h1, h2, -⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨h1, h2⟩
  have h4 : 2 * bad.card ≤ C.card * F.card := by
    refine Nat.le_of_mul_le_mul_left (c := Δ) ?_ hΔ
    calc Δ * (2 * bad.card) = 2 * Δ * bad.card := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have h5 : 4 * Δ * F.card ≤ C.card * F.card := Nat.mul_le_mul_right _ (hC i hi)
  have h6 : 4 * Δ * F.card = 2 * (2 * Δ * F.card) := by ring
  rw [mul_comm F.card] at h0
  omega

/-- **One candidate from each class, without conflicts.** -/
theorem exists_pick (hR : ∀ x y, R x y → R y x) {Δ : ℕ} (hΔ : 0 < Δ) (A₀ : Finset ι)
    (hd : ∀ v ∈ U, (U.filter fun w => R v w).card ≤ Δ)
    (hC : ∀ i ∈ A₀, 4 * Δ ≤ (U.filter fun w => π w = i).card) :
    ∃ S ⊆ U, S.image π = A₀ ∧ ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → ¬ R x y := by
  suffices h : ∀ A ⊆ A₀, 0 < (picks U π R A).card by
    obtain ⟨S, hS⟩ := card_pos.1 (h _ subset_rfl)
    obtain ⟨h1, h2, -, h4⟩ := mem_picks.1 hS
    exact ⟨S, h1, h2, h4⟩
  intro A
  induction A using Finset.induction_on with
  | empty => exact fun _ => card_pos.2 ⟨∅, mem_picks.2 ⟨by simp, by simp, by simp, by simp⟩⟩
  | insert i A hi ih =>
    intro hA
    have h1 := ih ((subset_insert _ _).trans hA)
    exact lt_of_lt_of_le (by positivity) (picks_step hR hΔ hd hC A.card A
      ((subset_insert _ _).trans hA) rfl i (hA (mem_insert_self _ _)) hi)

/-- The same, for any way to decide the relations. -/
theorem exists_pick' [∀ v, DecidablePred (R v)] [∀ i, DecidablePred fun w => π w = i]
    (hR : ∀ x y, R x y → R y x) {Δ : ℕ} (hΔ : 0 < Δ) (A₀ : Finset ι)
    (hd : ∀ v ∈ U, (U.filter (R v)).card ≤ Δ)
    (hC : ∀ i ∈ A₀, 4 * Δ ≤ (U.filter fun w => π w = i).card) :
    ∃ S ⊆ U, (∀ i ∈ A₀, ∃ x ∈ S, π x = i) ∧ ∀ x ∈ S, ∀ y ∈ S, π x ≠ π y → ¬ R x y := by
  obtain ⟨S, h1, h2, h3⟩ := exists_pick (U := U) (π := π) hR hΔ A₀
    (fun v hv => by convert hd v hv) (fun i hi => by convert hC i hi)
  exact ⟨S, h1, fun i hi => by rw [← h2] at hi; exact mem_image.1 hi, h3⟩

end ReflTree
