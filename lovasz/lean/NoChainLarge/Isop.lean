import NoChainLarge.Grow
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! An isoperimetric inequality (`NO_CHAIN_LARGE.md`): if balls of radius `n` have at least `N`
elements, a union `E` of cosets of `D` with `N ≤ |E| ≤ |G| / 2` is left by at least
`N / (6 (2n + 1))` edges of the generator `a`. -/

namespace NoChainLarge

open HardCase PathTheorem OddOrders Finset
open scoped Pointwise

set_option linter.unusedSectionVars false

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

open Classical in
/-- The elements that use the letter `a` at most once. -/
noncomputable def Ql [Fintype G] (a : G) (D : Subgroup G) : Finset G :=
  univ.filter fun x => x ∈ D ∨ ∃ d ∈ D, ∃ d' ∈ D, x = d * a * d'

section
open Classical
variable [Fintype G] (H : Pts a b c D)
include H

omit H in
lemma mem_Ql {x : G} : x ∈ Ql a D ↔ x ∈ D ∨ ∃ d ∈ D, ∃ d' ∈ D, x = d * a * d' := by simp [Ql]

omit H in
lemma one_Ql : (1 : G) ∈ Ql a D := mem_Ql.2 (Or.inl D.one_mem)

lemma inv_Ql : (Ql a D)⁻¹ = Ql a D := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  ext x
  rw [Finset.mem_inv', mem_Ql, mem_Ql]
  refine or_congr D.inv_mem_iff ⟨?_, ?_⟩
  · rintro ⟨d, hd, d', hd', h⟩
    exact ⟨d'⁻¹, D.inv_mem hd', d⁻¹, D.inv_mem hd, by
      rw [← inv_inv x, h, mul_inv_rev, mul_inv_rev, ia, mul_assoc]⟩
  · rintro ⟨d, hd, d', hd', h⟩
    exact ⟨d'⁻¹, D.inv_mem hd', d⁻¹, D.inv_mem hd, by
      rw [h, mul_inv_rev, mul_inv_rev, ia, mul_assoc]⟩

/-- The words with `n` letters `a`. -/
lemma ev_mem (w : ℕ → G) (hw : ∀ i, w i ∈ D) (n : ℕ) : OddOrders.ev a w n * a ∈ Ql a D ^ (n + 1) := by
  have ha : a ∈ Ql a D := mem_Ql.2 (Or.inr ⟨1, D.one_mem, 1, D.one_mem, by simp⟩)
  induction n with
  | zero => simpa [OddOrders.ev] using ha
  | succ n ih =>
    rw [pow_succ, OddOrders.ev, mul_assoc]
    refine mul_mem_mul ?_ (mem_Ql.2 (Or.inr ⟨w n, hw n, 1, D.one_mem, by simp⟩))
    exact ih

variable {E : Finset G} (hE : ∀ x ∈ E, ∀ d ∈ D, x * d ∈ E)
include hE

omit H in
lemma leave (r : ℕ) : ∀ h ∈ Ql a D ^ r, (E.filter fun g => g * h ∉ E).card ≤
    r * (E.filter fun x => x * a ∉ E).card := by
  induction r with
  | zero =>
    intro h hh
    rw [pow_zero, mem_one] at hh
    subst hh
    rw [filter_eq_empty_iff.2 (fun x hx => by rw [mul_one]; exact not_not.2 hx)]; simp
  | succ r ih =>
    intro h hh
    rw [pow_succ] at hh
    obtain ⟨h', hh', q, hq, rfl⟩ := mem_mul.1 hh
    have h1 : (E.filter fun g => g * (h' * q) ∉ E) ⊆ (E.filter fun g => g * h' ∉ E) ∪
        univ.filter fun g => g * h' ∈ E ∧ g * h' * q ∉ E := by
      intro g hg
      obtain ⟨g1, g2⟩ := mem_filter.1 hg
      by_cases h3 : g * h' ∈ E
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h3, by rwa [mul_assoc]⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨g1, h3⟩)
    have h2 : (univ.filter fun g => g * h' ∈ E ∧ g * h' * q ∉ E).card ≤
        (E.filter fun x => x * a ∉ E).card := by
      rcases mem_Ql.1 hq with hq | ⟨d, hd, d', hd', rfl⟩
      · rw [filter_eq_empty_iff.2 fun g _ h => h.2 (hE _ h.1 q hq)]; simp
      · refine card_le_card_of_injOn (fun g => g * h' * d) (fun g hg => ?_) fun x _ y _ h => ?_
        · obtain ⟨-, g1, g2⟩ := mem_filter.1 (mem_coe.1 hg)
          refine mem_coe.2 (mem_filter.2 ⟨hE _ g1 d hd, fun h => g2 ?_⟩)
          have := hE _ h d' hd'
          simpa only [mul_assoc] using this
        · exact mul_right_cancel (mul_right_cancel h)
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 := ih h' hh'
    rw [Nat.succ_mul]; omega

omit H in
lemma double (r : ℕ) : E.card * ((Ql a D ^ r).card - E.card) ≤
    (Ql a D ^ r).card * (r * (E.filter fun x => x * a ∉ E).card) := by
  have h1 : ∑ h ∈ Ql a D ^ r, (E.filter fun g => g * h ∉ E).card =
      ∑ g ∈ E, ((Ql a D ^ r).filter fun h => g * h ∉ E).card := by
    simp only [card_filter]; exact sum_comm
  have h2 : ∀ g ∈ E, (Ql a D ^ r).card - E.card ≤ ((Ql a D ^ r).filter fun h => g * h ∉ E).card := by
    intro g _
    have h3 := card_filter_add_card_filter_not (s := Ql a D ^ r) fun h => g * h ∈ E
    have h4 : ((Ql a D ^ r).filter fun h => g * h ∈ E).card ≤ E.card :=
      card_le_card_of_injOn (fun h => g * h) (fun h hh => (mem_filter.1 (mem_coe.1 hh)).2)
        fun x _ y _ h => mul_left_cancel h
    omega
  have h3 := card_nsmul_le_sum _ _ _ h2
  rw [← h1, smul_eq_mul] at h3
  refine h3.trans ?_
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun h hh => leave hE r h hh

omit hE in
/-- Balls grow at least linearly. -/
lemma ball_grow (n j : ℕ) : j * (Ql a D ^ n).card ≤ (Ql a D ^ (j * (2 * n + 1))).card ∨
    Ql a D ^ (j * (2 * n + 1)) = univ := by
  have mono : ∀ {r s : ℕ}, r ≤ s → Ql a D ^ r ⊆ Ql a D ^ s := fun h => pow_subset_pow_right one_Ql h
  induction j with
  | zero => left; simp
  | succ j ih =>
    rcases ih with ih | ih
    swap
    · right
      rw [eq_univ_iff_forall] at ih ⊢
      exact fun x => mono (Nat.mul_le_mul_right _ (Nat.le_succ j)) (ih x)
    set R := j * (2 * n + 1) with hR
    have e : (j + 1) * (2 * n + 1) = R + 2 * n + 1 := by rw [hR]; ring
    rw [e]
    by_cases hz : ∃ z ∈ Ql a D ^ (R + n + 1), z ∉ Ql a D ^ (R + n)
    · left
      obtain ⟨z, h1, h2⟩ := hz
      have h3 : Disjoint (Ql a D ^ R) ((Ql a D ^ n).image fun x => z * x) := by
        rw [disjoint_left]
        intro x hx hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
        refine h2 ?_
        rw [pow_add]
        refine mem_mul.2 ⟨z * y, hx, y⁻¹, ?_, by group⟩
        have : y⁻¹ ∈ (Ql a D ^ n)⁻¹ := Finset.inv_mem_inv hy
        rwa [← inv_pow, inv_Ql H] at this
      have h4 : (Ql a D ^ R) ∪ ((Ql a D ^ n).image fun x => z * x) ⊆ Ql a D ^ (R + 2 * n + 1) := by
        intro x hx
        rcases mem_union.1 hx with hx | hx
        · exact mono (by omega) hx
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
          rw [show R + 2 * n + 1 = (R + n + 1) + n by ring, pow_add]
          exact mul_mem_mul h1 hy
      have h5 := card_le_card h4
      rw [card_union_of_disjoint h3, card_image_of_injective _ (mul_right_injective z)] at h5
      rw [Nat.succ_mul]; omega
    · right
      push Not at hz
      have cl : ∀ x ∈ Ql a D ^ (R + n), ∀ s ∈ Ql a D, x * s ∈ Ql a D ^ (R + n) := fun x hx s hs =>
        hz _ (by rw [pow_succ]; exact mul_mem_mul hx hs)
      have sub : ∀ s ∈ ({a, b, c} : Set G), s ∈ Ql a D := by
        rintro s (rfl | rfl | rfl)
        · exact mem_Ql.2 (Or.inr ⟨1, D.one_mem, 1, D.one_mem, by simp⟩)
        · exact mem_Ql.2 (Or.inl H.b_mem)
        · exact mem_Ql.2 (Or.inl H.c_mem)
      rw [eq_univ_iff_forall]
      intro x
      refine mono (show R + n ≤ _ by omega) ?_
      have hx : x ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.gen]; exact Subgroup.mem_top x
      induction hx using Subgroup.closure_induction_right with
      | one => exact mono (Nat.zero_le _) (by simp)
      | mul_right x _ y hy ih => exact cl _ ih _ (sub y hy)
      | mul_inv_cancel x _ y hy ih =>
        refine cl _ ih _ ?_
        rw [← inv_Ql H]; exact Finset.inv_mem_inv (sub y hy)

/-- **The isoperimetric inequality.** -/
theorem isop {n N : ℕ} (hN : 0 < N) (h1 : N ≤ (Ql a D ^ n).card) (h2 : N ≤ E.card)
    (h3 : 2 * E.card ≤ Fintype.card G) :
    N ≤ 6 * (2 * n + 1) * (E.filter fun x => x * a ∉ E).card := by
  set X := (E.filter fun x => x * a ∉ E).card
  set e := E.card
  set j := 2 * e / N + 1 with hj
  have j1 : 2 * e ≤ j * N := by
    have := Nat.lt_div_mul_add (a := 2 * e) hN
    rw [hj, Nat.add_mul (2 * e / N) 1 N, one_mul]; omega
  have j2 : j * N ≤ 3 * e := by
    have := Nat.div_mul_le_self (2 * e) N
    rw [hj, Nat.add_mul (2 * e / N) 1 N, one_mul]; omega
  have hT : 2 * e ≤ (Ql a D ^ (j * (2 * n + 1))).card := by
    rcases ball_grow H n j with h | h
    · exact (j1.trans (Nat.mul_le_mul_left _ h1)).trans h
    · rw [h, card_univ]; exact h3
  have h4 := double (a := a) hE (j * (2 * n + 1))
  change e * (_ - e) ≤ _ * (_ * X) at h4
  generalize (Ql a D ^ (j * (2 * n + 1))).card = t at *
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hT
  have h5 : e ≤ 2 * (j * (2 * n + 1) * X) := by
    rw [show 2 * e + s - e = e + s by omega] at h4
    have h6 : (e + s) * e ≤ (e + s) * (2 * (j * (2 * n + 1) * X)) := by
      calc _ = e * (e + s) := by ring
        _ ≤ _ := h4
        _ ≤ (2 * (e + s)) * (j * (2 * n + 1) * X) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left h6 (by omega)
  have h7 : e * N ≤ e * (6 * (2 * n + 1) * X) := by
    calc e * N ≤ 2 * (j * (2 * n + 1) * X) * N := Nat.mul_le_mul_right _ h5
      _ = j * N * (2 * ((2 * n + 1) * X)) := by ring
      _ ≤ 3 * e * (2 * ((2 * n + 1) * X)) := Nat.mul_le_mul_right _ j2
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h7 (by omega)

end

end NoChainLarge
