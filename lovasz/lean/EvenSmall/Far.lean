import EvenOverlap.Central
import EvenRot.Tree

/-! With a central reflection in `D ∩ aDa` no point has exactly one other point that is not its
neighbour. -/

namespace EvenSmall

open Finset HardCase PathTheorem TheoremD
open EvenOverlap (Ref)
open HardCase.Pts (smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The neighbours that the reflection fixes are `aD` and `baD`. -/
lemma fix_ref (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n) {x : G} (hx : x ∈ D)
    (h : a * (x⁻¹ * ((c * b) ^ n * b) * x) * a ∈ D) : a * x * a ∈ D ∨ a * (b * x) * a ∈ D := by
  have hb2 := I.b2
  have hc2 := I.c2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left hb2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left hc2
  have hconj : ∀ i : ℤ, b * (c * b) ^ i = (c * b) ^ (-i) * b := by
    intro i
    have h1 : b * (c * b) * b⁻¹ = (c * b)⁻¹ := by
      rw [mul_inv_rev, ib, ic]; simp only [mul_assoc, hb2, mul_one]
    have h2 := conj_zpow (i := i) (a := b) (b := c * b)
    rw [h1, inv_zpow', ib] at h2
    rw [h2, mul_assoc, hb2, mul_one]
  have hn := R.pos
  have hxD := hx
  rw [H.D_eq, Set.pair_comm, mem_dihedral hc2 hb2] at hx
  obtain ⟨i, rfl | rfl⟩ := hx
  · have e : ((c * b) ^ i)⁻¹ * ((c * b) ^ n * b) * (c * b) ^ i = (c * b) ^ (n - 2 * i) * b := by
      rw [← zpow_neg, mul_assoc, mul_assoc, hconj, ← mul_assoc, ← mul_assoc, ← zpow_add, ← zpow_add]
      congr 2; ring
    rw [e, R.ref] at h
    rw [R.rot, hconj, R.ref]
    obtain ⟨k, hk⟩ := h
    have h1 : i = n * -k := by linarith
    rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
    · left; exact ⟨-j, by rw [h1, hj]; ring⟩
    · right; exact ⟨j, by rw [h1, hj]; ring⟩
  · have e : ((c * b) ^ i * b)⁻¹ * ((c * b) ^ n * b) * ((c * b) ^ i * b) =
        (c * b) ^ (2 * i - n) * b := by
      rw [mul_inv_rev, ib, ← zpow_neg]
      calc _ = b * ((c * b) ^ (-i) * (c * b) ^ n) * (b * (c * b) ^ i) * b := by group
        _ = _ := by
          rw [← zpow_add, hconj, hconj, ← mul_assoc, mul_assoc _ b (_ ^ _), hconj, ← mul_assoc,
            ← zpow_add, mul_assoc _ b b, hb2, mul_one]
          congr 2; ring
    rw [e, R.ref] at h
    have e2 : b * ((c * b) ^ i * b) = (c * b) ^ (-i) := by
      rw [← mul_assoc, hconj, mul_assoc, hb2, mul_one]
    rw [R.ref, e2, R.rot]
    obtain ⟨k, hk⟩ := h
    have h1 : i = n * (k + 1) := by linarith
    rcases Int.even_or_odd' k with ⟨j, hj | hj⟩
    · left; exact ⟨j, by rw [h1, hj]; ring⟩
    · right; exact ⟨-(j + 1), by rw [h1, hj]; ring⟩

/-- If exactly one other point `q` is no neighbour of `D`, then `D` fixes `q`, and `aq` is a neighbour. -/
lemma two_far [Finite G] (H : Pts a b c D) (hv : Nat.card (G ⧸ D) = (nbrs a D).ncard + 2) :
    ∃ q : G ⧸ D, q ≠ ((1 : G) : G ⧸ D) ∧ q ∉ nbrs a D ∧ (∀ x ∈ D, x • q = q) ∧ a • q ∈ nbrs a D ∧
      ∀ p : G ⧸ D, p ∈ nbrs a D ∨ p = ((1 : G) : G ⧸ D) ∨ p = q := by
  have : Finite (G ⧸ D) := inferInstance
  have ha2 := H.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  have hF : ((nbrs a D)ᶜ).ncard = 2 := by
    have := Set.ncard_add_ncard_compl (nbrs a D)
    omega
  have hinv : ∀ x ∈ D, ∀ p : G ⧸ D, x • p ∈ nbrs a D → p ∈ nbrs a D := by
    rintro x hx p ⟨y, hy, h⟩
    refine ⟨x⁻¹ * y, D.mul_mem (D.inv_mem hx) hy, ?_⟩
    rw [mul_assoc, ← smul_mk, ← h, inv_smul_smul]
  have hone : ((1 : G) : G ⧸ D) ∈ (nbrs a D)ᶜ := by
    rintro ⟨y, hy, h⟩
    have h1 := QuotientGroup.eq.1 h
    rw [inv_one, one_mul] at h1
    exact H.a_notMem ((D.mul_mem_cancel_left hy).1 h1)
  obtain ⟨q, hq1, hqF⟩ : ∃ q : G ⧸ D, q ≠ ((1 : G) : G ⧸ D) ∧ (nbrs a D)ᶜ = {((1 : G) : G ⧸ D), q} := by
    obtain ⟨p, q, hpq, h⟩ := Set.ncard_eq_two.1 hF
    rw [h] at hone ⊢
    rcases hone with h1 | h1
    · exact ⟨q, by rw [h1]; exact hpq.symm, by rw [h1]⟩
    · rw [Set.mem_singleton_iff] at h1
      exact ⟨p, by rw [h1]; exact hpq, by rw [h1, Set.pair_comm]⟩
  have hqn : q ∉ nbrs a D := by
    have : q ∈ (nbrs a D)ᶜ := by rw [hqF]; simp
    exact this
  -- `D` fixes `q`
  have hfix : ∀ x ∈ D, x • q = q := by
    intro x hx
    have h1 : x • q ∈ (nbrs a D)ᶜ := fun h => hqn (hinv x hx q h)
    rw [hqF] at h1
    rcases h1 with h1 | h1
    · exfalso
      apply hq1
      rw [← inv_smul_smul x q, h1, smul_mk, mul_one]
      exact QuotientGroup.eq.2 (by simpa using hx)
    · exact h1
  have haa : ∀ p : G ⧸ D, a • a • p = p := fun p => by rw [smul_smul, ha2, one_smul]
  have haq : a • q ∈ nbrs a D := by
    by_contra h
    have h1 : a • q ∈ (nbrs a D)ᶜ := h
    rw [hqF] at h1
    rcases h1 with h1 | h1
    · apply hqn
      exact ⟨1, D.one_mem, by rw [← haa q, h1, smul_mk, mul_one, one_mul]⟩
    · rw [Set.mem_singleton_iff] at h1
      have h2 : MulAction.stabilizer G q = ⊤ := by
        rw [eq_top_iff, ← H.gen, Subgroup.closure_le]
        rintro x (rfl | rfl | rfl)
        · exact h1
        · exact hfix _ H.b_mem
        · exact hfix _ H.c_mem
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      apply hq1
      have h3 : g⁻¹ ∈ MulAction.stabilizer G (g : G ⧸ D) := by rw [h2]; trivial
      have h4 : g⁻¹ • (g : G ⧸ D) = g := h3
      change (g : G ⧸ D) = _
      rw [← h4, smul_mk, inv_mul_cancel]
  refine ⟨q, hq1, hqn, hfix, haq, fun p => ?_⟩
  by_cases h : p ∈ nbrs a D
  · exact Or.inl h
  · have h1 : p ∈ (nbrs a D)ᶜ := h
    rw [hqF] at h1
    exact Or.inr h1

/-- **There is not exactly one other point that is no neighbour.** -/
lemma far_ne_two [Finite G] (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n) :
    Nat.card (G ⧸ D) ≠ (nbrs a D).ncard + 2 := by
  intro hv
  have ha2 := I.a2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha2
  have haa : ∀ p : G ⧸ D, a • a • p = p := fun p => by rw [smul_smul, ha2, one_smul]
  obtain ⟨q, hq1, hqn, hfix, haq, -⟩ := two_far H hv
  obtain ⟨x, hx, hxq⟩ := haq
  have hr : (c * b) ^ n * b ∈ D :=
    D.mul_mem (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _) H.b_mem
  have hra : a * ((c * b) ^ n * b) * a ∈ D := (R.ref n).2 (by rw [sub_self]; exact dvd_zero _)
  have h1 : ((c * b) ^ n * b) • (a • q) = a • q := by
    have : ((c * b) ^ n * b) • (a • q) = a • (a * ((c * b) ^ n * b) * a) • q := by
      rw [smul_smul, smul_smul]
      congr 1
      simp only [← mul_assoc, ha2, one_mul]
    rw [this, hfix _ hra]
  rw [hxq, smul_mk] at h1
  have h2 := QuotientGroup.eq.1 h1.symm
  rcases fix_ref H I R hx (by
    rw [mul_inv_rev, ia] at h2
    simpa only [mul_assoc] using h2) with h3 | h3
  · -- `a • q = aD`
    apply hq1
    rw [← haa q, hxq, smul_mk, ← mul_assoc]
    exact QuotientGroup.eq.2 (by rw [mul_one, mul_assoc] at *; exact D.inv_mem h3)
  · -- `a • q = baD`
    apply hqn
    refine ⟨b, H.b_mem, ?_⟩
    rw [← haa q, hxq, smul_mk]
    refine (QuotientGroup.eq.2 ?_).symm
    have h4 : (b * a)⁻¹ * (a * (x * a)) = b * (a * (b * x) * a) := by
      have h5 : a * b * a = b * a * b := H.braid
      rw [mul_inv_rev, ia, inv_eq_of_mul_eq_one_left I.b2]
      calc a * b * (a * (x * a)) = (a * b * a) * (x * a) := by group
        _ = _ := by rw [h5]; group
    rw [h4]
    exact D.mul_mem H.b_mem h3

/-- There are at least three other points that are no neighbours. -/
lemma far_ge [Fintype G] (H : Pts a b c D) (I : Invs a b c) {n : ℤ} (R : Ref a b c D n)
    (hv : Even (Nat.card (G ⧸ D))) : (nbrs a D).ncard + 4 ≤ Nat.card (G ⧸ D) := by
  have h1 := far_ne_two H I R
  have h2 := R.degree H
  have h3 := Set.ncard_add_ncard_compl (nbrs a D)
  have h4 : 0 < ((nbrs a D)ᶜ).ncard := by
    refine (Set.ncard_pos (Set.toFinite _)).2 ⟨((1 : G) : G ⧸ D), ?_⟩
    rintro ⟨y, hy, h⟩
    have h1 := QuotientGroup.eq.1 h
    rw [inv_one, one_mul] at h1
    exact H.a_notMem ((D.mul_mem_cancel_left hy).1 h1)
  obtain ⟨j, hj⟩ := hv
  omega

end EvenSmall
