import Parallel.Switch
import Parallel.Patterns
import Parallel.Lines

/-! The two steps in a free window: one coset of `⟨x⟩` with four strands, and two cosets that share one line, with seven
strands. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C] {x r : C} {S U : Set C} {e : ℕ}

/-! ### The moves -/

/-- Switch the first `j` copies, at the times `0, e, 2e`. -/
def wone (e j k : ℕ) (i : Fin 4) : Fin 4 := if k % e = 0 ∧ k / e < j then i + 1 else i

lemma wone_surj (e j k : ℕ) : Function.Surjective (wone e j k) := by
  intro i
  by_cases h : k % e = 0 ∧ k / e < j
  · exact ⟨i - 1, by simp [wone, h]⟩
  · exact ⟨i, by simp only [wone, h]; rfl⟩

lemma wone_moves (he : 0 < e) (j : Fin 4) : moves (wone e j) (2 * e + 1) = fun i => i + j := by
  have idle : ∀ c k, e * c < k → k < e * c + e → wone e j k = id := by
    intro c k h1 h2
    funext i
    have : k % e ≠ 0 := by
      intro h
      obtain ⟨d, rfl⟩ := Nat.dvd_of_mod_eq_zero h
      have h3 : c < d := Nat.lt_of_mul_lt_mul_left h1
      have h4 : d < c + 1 := Nat.lt_of_mul_lt_mul_left (a := e) (by rw [mul_add, mul_one]; exact h2)
      omega
    simp [wone, this]
  have val : ∀ c, wone e j (e * c) = fun i => if c < (j : ℕ) then i + 1 else i := by
    intro c; funext i
    simp [wone, Nat.mul_div_cancel_left _ he]
  have h0 := moves_one (w := wone e j) (a := e * 0) he (idle 0)
  have h1 := moves_one (w := wone e j) (a := e * 1) he (idle 1)
  have h2 : moves (wone e j) (2 * e + 1) = wone e j (e * 2) ∘ moves (wone e j) (e * 1 + e) := by
    rw [show e * 1 + e = e * 2 by ring, show 2 * e = e * 2 by ring]; rfl
  rw [show e * 0 + e = e * 1 by ring] at h0
  rw [h2, h1, h0, val, val, val]
  have h3 : moves (wone e j) (e * 0) = id := by rw [mul_zero]; rfl
  rw [h3]
  revert j
  intro j _ _ _ _ _ _
  fin_cases j <;> funext i <;> fin_cases i <;> rfl

/-- The two cosets of `⟨x⟩` in turns: the first one at the times `e c`, the second one at the times `e c + 1`. -/
def wtwo (e m n k : ℕ) (i : Fin 7) : Fin 7 :=
  if k % e = 0 ∧ m.testBit (k / e) = true then turn i
  else if k % e = 1 ∧ n.testBit (k / e) = true then turn' i else i

lemma wtwo_surj (e m n k : ℕ) : Function.Surjective (wtwo e m n k) := by
  have h1 : Function.Surjective turn := by decide
  have h2 : Function.Surjective turn' := by decide
  by_cases h : k % e = 0 ∧ m.testBit (k / e) = true
  · have : wtwo e m n k = turn := by funext i; simp [wtwo, h]
    rw [this]; exact h1
  · by_cases h' : k % e = 1 ∧ n.testBit (k / e) = true
    · have : wtwo e m n k = turn' := by funext i; simp [wtwo, h']
      rw [this]; exact h2
    · have : wtwo e m n k = id := by funext i; simp only [wtwo, h, h']; rfl
      rw [this]; exact Function.surjective_id

lemma wtwo_moves (he : 1 < e) (m n : ℕ) : moves (wtwo e m n) (3 * e + 2) = four m n := by
  have he0 : 0 < e := by omega
  have idle : ∀ c k, e * c + 1 < k → k < e * c + e → wtwo e m n k = id := by
    intro c k h1 h2
    funext i
    have h3 : k % e = k - e * c := by
      rw [show k = k - e * c + e * c by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      omega
    have h4 : k % e ≠ 0 := by omega
    have h5 : k % e ≠ 1 := by omega
    simp [wtwo, h4, h5]
  have val : ∀ c i, wtwo e m n (e * c + 1) (wtwo e m n (e * c) i) = both m n c i := by
    intro c i
    have h1 : (e * c + 1) % e = 1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt he]
    have h2 : (e * c + 1) / e = c := by
      rw [Nat.mul_add_div he0, Nat.div_eq_of_lt he, add_zero]
    simp only [wtwo, both, h1, h2, Nat.mul_mod_right, Nat.mul_div_cancel_left _ he0]
    simp
  have h0 := moves_two (w := wtwo e m n) (a := e * 0) he (idle 0)
  have h1 := moves_two (w := wtwo e m n) (a := e * 1) he (idle 1)
  have h2 := moves_two (w := wtwo e m n) (a := e * 2) he (idle 2)
  have h3 : moves (wtwo e m n) (3 * e + 2) =
      wtwo e m n (e * 3 + 1) ∘ wtwo e m n (e * 3) ∘ moves (wtwo e m n) (e * 2 + e) := by
    rw [show e * 2 + e = e * 3 by ring, show 3 * e = e * 3 by ring]; rfl
  rw [show e * 0 + e = e * 1 by ring] at h0
  rw [show e * 1 + e = e * 2 by ring] at h1
  rw [h3, h2, h1, h0]
  have h4 : moves (wtwo e m n) (e * 0) = id := by rw [mul_zero]; rfl
  rw [h4]
  funext i
  simp only [Function.comp_apply, id, val, four]

/-! ### The seven strands -/

/-- The strands of the cosets `⟨x⟩` and `x r ⟨x⟩`; both contain a point of the line of `x`. -/
def arm (x r : C) : Fin 7 → C :=
  ![1, x, x ^ 2, x ^ 3, x * r * x * r⁻¹, x * r * x ^ 2 * r⁻¹, x * r * x ^ 3 * r⁻¹]

/-- The seven strands lie on different lines. -/
lemma Hyp.sep7 (H : Hyp x r e) {E : Subgroup C} (rE : r ∈ E) (xE : x ^ 2 ∈ E) (h1 : x ∉ E)
    (h2 : x * r * x ∉ E) (g : C) (i j : Fin 7) (k : ℤ) (h : g * arm x r i * r ^ k = g * arm x r j) :
    i = j := by
  rw [mul_assoc, mul_right_inj] at h
  set ty : Fin 7 → Fin 3 := ![0, 1, 0, 1, 2, 1, 2] with hty
  set rep : Fin 3 → C := ![1, x, x * r * x] with hrep
  set rest : Fin 7 → C := ![1, 1, x ^ 2, x ^ 2, r⁻¹, r * x ^ 2 * r⁻¹, x ^ 2 * r⁻¹] with hrest
  have e3 : x ^ 3 = x * x ^ 2 := pow_succ' x 2
  have ha : ∀ i, arm x r i = rep (ty i) * rest i := by
    intro i
    fin_cases i <;> simp [arm, hty, hrep, hrest, e3, mul_assoc]
  have hr : ∀ i, rest i ∈ E := by
    intro i
    fin_cases i
    · exact one_mem _
    · exact one_mem _
    · exact xE
    · exact xE
    · exact inv_mem rE
    · exact mul_mem (mul_mem rE xE) (inv_mem rE)
    · exact mul_mem xE (inv_mem rE)
  have h3 : (rep (ty i))⁻¹ * rep (ty j) ∈ E := by
    have : (rep (ty i))⁻¹ * rep (ty j) = rest i * r ^ k * (rest j)⁻¹ := by
      rw [ha, ha, mul_assoc] at h
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
    rw [this]
    exact mul_mem (mul_mem (hr i) (Subgroup.zpow_mem _ rE k)) (inv_mem (hr j))
  have h4 : ∀ s t : Fin 3, (rep s)⁻¹ * rep t ∈ E → s = t := by
    intro s t hst
    have a0 : rep 0 = 1 := rfl
    have a1 : rep 1 = x := rfl
    have a2 : rep 2 = x * r * x := rfl
    have b0 : x⁻¹ * (x * r * x) = r * x := by group
    have b1 : (x * r * x)⁻¹ * x = (r * x)⁻¹ := by group
    have b2 : r * x ∉ E := fun h => h1 ((Subgroup.mul_mem_cancel_left _ rE).1 h)
    fin_cases s <;> fin_cases t
    · rfl
    · exact absurd hst (by change (rep 0)⁻¹ * rep 1 ∉ E; rw [a0, a1, inv_one, one_mul]; exact h1)
    · exact absurd hst (by change (rep 0)⁻¹ * rep 2 ∉ E; rw [a0, a2, inv_one, one_mul]; exact h2)
    · exact absurd hst (by change (rep 1)⁻¹ * rep 0 ∉ E; rw [a0, a1, mul_one, inv_mem_iff]; exact h1)
    · rfl
    · exact absurd hst (by change (rep 1)⁻¹ * rep 2 ∉ E; rw [a2, a1, b0]; exact b2)
    · exact absurd hst (by change (rep 2)⁻¹ * rep 0 ∉ E; rw [a0, a2, mul_one, inv_mem_iff]; exact h2)
    · exact absurd hst (by change (rep 2)⁻¹ * rep 1 ∉ E; rw [a2, a1, b1, inv_mem_iff]; exact b2)
    · rfl
  have h5 := h4 _ _ h3
  have h6 : rest i * r ^ k = rest j := by
    rw [ha, ha, ← h5, mul_assoc] at h; exact mul_left_cancel h
  have rR : r ∈ Subgroup.zpowers r := Subgroup.mem_zpowers r
  have kR : r ^ k ∈ Subgroup.zpowers r := Subgroup.zpow_mem_zpowers r k
  have x4 := H.x4
  have f1 : ∀ y ∈ Subgroup.zpowers r, x ^ 2 ≠ y := fun y hy h => H.x2 (h ▸ hy)
  have f2 : ∀ y ∈ Subgroup.zpowers r, x ^ 2 * r * x ^ 2 ≠ y := fun y hy h => H.nor (h ▸ hy)
  have x22 : ∀ y : C, x ^ 2 * (x ^ 2 * y) = y := fun y => by rw [← mul_assoc, ← pow_add, x4, one_mul]
  by_contra hne
  have c02 : ¬ (1 : C) * r ^ k = x ^ 2 := fun h => f1 _ kR (by rw [← h, one_mul])
  have c20 : ¬ x ^ 2 * r ^ k = 1 := fun h => f1 _ (inv_mem kR) (eq_inv_of_mul_eq_one_left h)
  have c15 : ¬ (1 : C) * r ^ k = r * x ^ 2 * r⁻¹ := fun h =>
    f1 (r⁻¹ * (1 * r ^ k) * r) (mul_mem (mul_mem (inv_mem rR) (mul_mem (one_mem _) kR)) rR)
      (by rw [h]; group)
  have c51 : ¬ r * x ^ 2 * r⁻¹ * r ^ k = 1 := fun h =>
    f1 (r⁻¹ * 1 * (r ^ k)⁻¹ * r) (mul_mem (mul_mem (mul_mem (inv_mem rR) (one_mem _)) (inv_mem kR)) rR)
      (by rw [← h]; group)
  have c35 : ¬ x ^ 2 * r ^ k = r * x ^ 2 * r⁻¹ := fun h =>
    f2 (r ^ k * r) (mul_mem kR rR) (by
      have h7 : r * x ^ 2 = x ^ 2 * r ^ k * r := by rw [h, inv_mul_cancel_right]
      rw [mul_assoc, h7, mul_assoc, x22])
  have c53 : ¬ r * x ^ 2 * r⁻¹ * r ^ k = x ^ 2 := fun h =>
    f2 ((r ^ k)⁻¹ * r) (mul_mem (inv_mem kR) rR) (by
      have h7 : r * x ^ 2 = x ^ 2 * ((r ^ k)⁻¹ * r) := by
        nth_rw 2 [← h]; simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one]
      rw [mul_assoc, h7, x22])
  have c46 : ¬ r⁻¹ * r ^ k = x ^ 2 * r⁻¹ := fun h =>
    f1 (r⁻¹ * r ^ k * r) (mul_mem (mul_mem (inv_mem rR) kR) rR) (by rw [h, inv_mul_cancel_right])
  have c64 : ¬ x ^ 2 * r⁻¹ * r ^ k = r⁻¹ := fun h =>
    f1 (r⁻¹ * (r ^ k)⁻¹ * r) (mul_mem (mul_mem (inv_mem rR) (inv_mem kR)) rR) (by
      nth_rw 1 [← h]; simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one])
  fin_cases i <;> fin_cases j <;>
    first
      | exact hne rfl
      | exact absurd h5 (by decide)
      | exact c02 h6
      | exact c20 h6
      | exact c15 h6
      | exact c51 h6
      | exact c35 h6
      | exact c53 h6
      | exact c46 h6
      | exact c64 h6

end Parallel
