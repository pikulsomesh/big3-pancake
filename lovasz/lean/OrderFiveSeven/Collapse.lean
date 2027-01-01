import OrderFiveSeven.Tree

/-! |ac| = |bc| = 7: relations that are impossible. Let `t = abac` and `E = ⟨aba, c⟩`, so `t ∈ E`. If some words are powers of `t`, they lie in `E`.
If then a table for the cosets of `E` shows `a ∈ E`, there is a contradiction: `a` would invert `t` or commute with it, and both are impossible if
`⟨b, c⟩` and `a⟨b, c⟩a` meet in 1. -/

namespace OrderFiveSeven

universe u

open HardCase OrderSix PathTheorem Finset
open OrderFive (Facts ac ac_mul ac_one)

variable {G : Type u} [Group G] {a b c : G}

lemma turn_mem_E (I : TheoremD.Invs a b c) : turn a b c ∈ Subgroup.closure {a * b * a, c} := by
  rw [show turn a b c = a * b * a * c from rfl]
  exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

lemma conj_E (I : TheoremD.Invs a b c) {g : G} (hg : g ∈ Subgroup.closure {a * b * a, c}) :
    g * turn a b c * g⁻¹ = turn a b c ∨ g * turn a b c * g⁻¹ = (turn a b c)⁻¹ := by
  have x2 : a * b * a * (a * b * a) = 1 := by
    rw [show a * b * a * (a * b * a) = a * b * (a * a) * b * a by simp only [mul_assoc], I.a2, mul_one, show a * b * b * a = a * (b * b) * a by simp only [mul_assoc],
      I.b2, mul_one, I.a2]
  have ht : turn a b c = a * b * a * c := rfl
  have ti : (turn a b c)⁻¹ = c * (a * b * a) := by
    rw [ht, mul_inv_rev, inv_eq_of_mul_eq_one_left I.c2, inv_eq_of_mul_eq_one_left x2]
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    right
    rcases hx with rfl | hx
    · rw [ti, ht, inv_eq_of_mul_eq_one_left x2, show a * b * a * (a * b * a * c) * (a * b * a) = a * b * a * (a * b * a) * c * (a * b * a) by simp only [mul_assoc],
        x2, one_mul]
    · rw [Set.mem_singleton_iff.1 hx, ti, ht, inv_eq_of_mul_eq_one_left I.c2, show c * (a * b * a * c) * c = c * (a * b * a) * (c * c) by simp only [mul_assoc],
        I.c2, mul_one]
  | one => left; simp
  | mul x y _ _ hx hy =>
    have e : x * y * turn a b c * (x * y)⁻¹ = x * (y * turn a b c * y⁻¹) * x⁻¹ := by group
    rw [e]
    rcases hy with h | h <;> rw [h]
    · exact hx
    · rw [← conj_inv]
      rcases hx with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
  | inv x _ hx =>
    rw [inv_inv]
    rcases hx with h | h
    · left
      calc x⁻¹ * turn a b c * x = x⁻¹ * (x * turn a b c * x⁻¹) * x := by rw [h]
        _ = _ := by group
    · right
      calc x⁻¹ * turn a b c * x = x⁻¹ * (x * turn a b c * x⁻¹)⁻¹ * x := by rw [h, inv_inv]
        _ = _ := by group

lemma a_notE {l m : ℕ} (O : OkS a b c l m) : a ∉ Subgroup.closure {a * b * a, c} := by
  have I := O.I
  have ia := inv_eq_of_mul_eq_one_left I.a2
  have ib := inv_eq_of_mul_eq_one_left I.b2
  have ic := inv_eq_of_mul_eq_one_left I.c2
  have mb : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have mc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have br := braid_of_pow I O.h3
  intro h
  rcases conj_E I h with h | h
  · -- `a` commutes with `t`: then `a = c b c`
    have h1 : b * a * c * a = b * a * b * c := by
      calc b * a * c * a = a * a * b * a * c * a := by rw [I.a2, one_mul]
        _ = a * (a * b * a * c) * a⁻¹ := by rw [ia]; simp only [mul_assoc]
        _ = a * b * a * c := h
        _ = _ := by rw [br]
    have h2 : c * a = b * c := by
      have h3 := congrArg (fun x => a * (b * x)) h1
      simpa [← mul_assoc, I.b2, I.a2] using h3
    have h3 : a = c * b * c := by
      rw [mul_assoc, ← h2, ← mul_assoc, I.c2, one_mul]
    exact a_not O (by rw [h3]; exact mul_mem (mul_mem mc mb) mc)
  · -- `a` inverts `t`: then `a c b a = b c`
    have h1 : b * a * c * a = c * a * b * a := by
      calc b * a * c * a = a * a * b * a * c * a := by rw [I.a2, one_mul]
        _ = a * (a * b * a * c) * a⁻¹ := by rw [ia]; simp only [mul_assoc]
        _ = (a * b * a * c)⁻¹ := h
        _ = _ := by rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, ia, ib, ic]; simp only [mul_assoc]
    have h2 : b * a * c = c * a * b := by
      have := congrArg (fun x => x * a) h1
      simpa [mul_assoc, I.a2] using this
    have h3 : a * (c * b) * a = b * c := by
      have h4 : a * c = b * c * a * b := by
        have := congrArg (fun x => b * x) h2
        simpa [← mul_assoc, I.b2] using this
      rw [← mul_assoc, h4, mul_assoc _ b b, I.b2, mul_one, mul_assoc, I.a2, mul_one]
    have h4 := O.free (c * b) (mul_mem mc mb) (by rw [h3]; exact mul_mem mb mc)
    exact I.bc ((eq_inv_of_mul_eq_one_left h4).trans ib).symm

/-- The relations `R` are impossible if the words of `Q` are powers of `t`. -/
theorem collapse {l m : ℕ} (O : OkS a b c l m) {R Q : List (List ℕ)} {A : Facts} {n S : ℕ}
    (h : thm l m A R ([0, 1, 0] :: [2] :: Q) [0] n S = true) (hR : ∀ v ∈ R, ev a b c v = 1)
    (hQ : ∀ q ∈ Q, ev a b c q ∈ Subgroup.zpowers (turn a b c)) : False := by
  have I := O.I
  have hT : Subgroup.zpowers (turn a b c) ≤ Subgroup.closure {a * b * a, c} := Subgroup.zpowers_le.2 (turn_mem_E I)
  have fix : ∀ g ∈ Subgroup.closure {a * b * a, c}, ac (((1 : G) : G ⧸ Subgroup.closure {a * b * a, c})) g = (1 : G) := fun g hg => by
    rw [ac, Pts.smul_mk, mul_one]; exact QuotientGroup.eq.2 (by simpa using hg)
  obtain ⟨h1, h2⟩ := thm_ok h
  have := h1.word I.a2 I.b2 I.c2 (fun v hv => (List.mem_append.1 hv).elim O.toOk.base (hR v)) (((1 : G) : G ⧸ Subgroup.closure {a * b * a, c}))
    (fun q hq => fix _ (by
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · rw [show ev a b c [0, 1, 0] = a * b * a by simp [ev_cons, mul_assoc]]; exact Subgroup.subset_closure (by simp)
      · rw [show ev a b c [2] = c by simp [ev_cons]]; exact Subgroup.subset_closure (by simp)
      · exact hT (hQ q hq))) h2
  rw [ac, Pts.smul_mk, mul_one] at this
  have h3 := QuotientGroup.eq.1 this
  rw [inv_inv, mul_one] at h3
  exact a_notE O (by simpa [ev_cons] using h3)

end OrderFiveSeven

#print axioms OrderFiveSeven.collapse
