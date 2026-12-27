import EvenRefl.Arcs

/-! The solutions `e` of `(sᵉx)³ = 1`: three of them in arithmetic progression give the whole
progression. So nine places in a row contain a free one if two points have few common neighbours. -/

namespace ReflTree

open ReflDense EvenRefl

section
variable {G : Type*} [Group G] {s x : G}

/-- **Three solutions `e, e + t, e + 2t` give all `e + tk`.** -/
theorem sol_progression (hx : x * x = 1) {e t : ℤ} (h0 : Sol s x e) (h1 : Sol s x (e + t))
    (h2 : Sol s x (e + 2 * t)) (k : ℤ) : Sol s x (e + t * k) := by
  have c := Sol.comm hx (e := e) (e' := e + t) (d := t) h0 h1 h1
    (by rw [show e + t + t = e + 2 * t by ring]; exact h2)
  rw [add_sub_cancel_left] at c
  have sh := h0.shift hx h1
  have e1 : (x * s * x) ^ e = s ^ (-e) * x * s ^ (-e) := by rw [← conj_pow hx]; exact h0
  unfold Sol
  rw [conj_pow hx]
  set v := x * s * x with hv
  set A := s ^ t with hA
  set B := v ^ t with hB
  have h9 : (v ^ e)⁻¹ * A ^ (-k) * v ^ e = A ^ k * B ^ k := by
    have h := conj_zpow (i := -k) (a := (v ^ e)⁻¹) (b := A)
    rw [inv_inv, sh, ← mul_inv_rev, inv_zpow', neg_neg, c.mul_zpow, (c.zpow_zpow k k).eq] at h
    exact h.symm
  rw [show (-(e + t * k) : ℤ) = t * (-k) + -e by ring]
  nth_rw 2 [show t * (-k) + -e = -e + t * (-k) by ring]
  rw [zpow_add v, zpow_add s, zpow_add s (-e), zpow_mul, zpow_mul, ← hA, ← hB]
  calc v ^ e * B ^ k = v ^ e * (A ^ k * B ^ k * A ^ (-k)) := by
        rw [← (c.zpow_zpow k k).eq, mul_assoc (B ^ k), ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    _ = A ^ (-k) * v ^ e * A ^ (-k) := by rw [← h9]; group
    _ = A ^ (-k) * (s ^ (-e) * x * s ^ (-e)) * A ^ (-k) := by rw [← e1]
    _ = _ := by simp only [mul_assoc]

end

/-- Two sets that cover nine numbers in a row: one contains `i, i + t, i + 2t`. -/
lemma nine : ∀ f : Fin 9 → Bool, ∃ (i t : Fin 9), ∃ h : i.1 + 2 * t.1 < 9, 0 < t.1 ∧ t.1 ≤ 4 ∧
    f ⟨i.1 + t.1, by omega⟩ = f i ∧ f ⟨i.1 + 2 * t.1, h⟩ = f i := by
  decide +kernel

open HardCase PathTheorem CoreLoop OddOrders Finset
open ShortChains (Common)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- The free places on an interval. -/
noncomputable def free (a b c r : G) (n : ℕ) (t : Bool) : Finset ℕ :=
  (range (len b c n t)).filter fun j => 0 < j ∧ ¬ Sol (c * b) (a * r) j ∧
    ¬ Sol (c * b) (a * r) (len b c n t - j)

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) {J : ℕ} (hJ : Common a D J)
include H xa xb xc E hJ

lemma no_ap (h : J < orderOf (c * b) / 4) {e : ℤ} {t : ℕ} (t0 : 0 < t) (t4 : t ≤ 4)
    (h0 : Sol (c * b) (a * r) e) (h1 : Sol (c * b) (a * r) (e + t))
    (h2 : Sol (c * b) (a * r) (e + 2 * t)) : False := by
  have := card_sols H xa xb xc E hJ ((range (orderOf (c * b) / 4)).image fun k : ℕ => (e + t * k : ℤ))
    (fun z hz => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hz
      exact sol_progression (E.xx H) h0 h1 h2 k)
    (fun z hz z' hz' h => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
      obtain ⟨k', hk', rfl⟩ := mem_image.1 hz'
      rw [mem_range] at hk hk'
      rw [zpow_add, zpow_add] at h
      have b1 : ∀ k : ℕ, k < orderOf (c * b) / 4 → t * k < orderOf (c * b) := fun k hk => by
        have := Nat.mul_le_mul_right k t4
        omega
      rw [zpow_ne' H xa xb xc E (j := t * k) (j' := t * k') (by positivity) (by exact_mod_cast b1 k hk)
        (by positivity) (by exact_mod_cast b1 k' hk') (mul_left_cancel h)])
  rw [card_image_of_injective _ fun x y h => by
    have : (t : ℤ) * x = t * y := add_left_cancel h
    have : t * x = t * y := by exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_left t0 this, card_range] at this
  omega

/-- Nine places in a row contain a free one. -/
lemma free_nine (h : J < orderOf (c * b) / 4) (t : Bool) {i : ℕ} (hi : i + 9 < len b c n t) :
    ∃ j ∈ free a b c r n t, i < j ∧ j ≤ i + 9 := by
  by_contra hcon
  push Not at hcon
  set L := len b c n t with hL
  have key : ∀ q : ℕ, q < 9 → ¬ Sol (c * b) (a * r) ((i + 1 + q : ℕ) : ℤ) →
      Sol (c * b) (a * r) ((L : ℤ) - ((i + 1 + q : ℕ) : ℤ)) := fun q hq h1 => by
    by_contra h2
    have := hcon (i + 1 + q) (mem_filter.2 ⟨mem_range.2 (by rw [← hL]; omega), by omega, h1, by
      rw [← hL]; exact h2⟩) (by omega)
    omega
  obtain ⟨p, d, h1, d0, d4, h2, h3⟩ := nine fun q =>
    decide (Sol (c * b) (a * r) ((i + 1 + q.1 : ℕ) : ℤ))
  rw [decide_eq_decide] at h2 h3
  simp only at h2 h3
  by_cases h4 : Sol (c * b) (a * r) ((i + 1 + p.1 : ℕ) : ℤ)
  · refine no_ap H xa xb xc E hJ h d0 d4 h4 ?_ ?_
    · have := h2.2 h4; rw [← add_assoc] at this; exact_mod_cast this
    · have := h3.2 h4; rw [← add_assoc] at this; exact_mod_cast this
  · have k1 := key _ (by omega) h4
    have k2 := key _ (by omega) (mt h2.1 h4)
    have k3 := key _ h1 (mt h3.1 h4)
    refine no_ap H xa xb xc E hJ h d0 d4 k3 ?_ ?_
    · convert k2 using 1; push_cast; ring
    · convert k1 using 1; push_cast; ring

/-- **Many free places.** -/
lemma free_card (h : J < orderOf (c * b) / 8) {N : ℕ} (hN : N = min n (orderOf (c * b) - n))
    (h2 : 2 ≤ N) (h4 : 8 * N ≤ orderOf (c * b)) (t : Bool) : N ≤ 18 * (free a b c r n t).card := by
  have hnm := E.nm
  have hNL : N ≤ len b c n t := by
    unfold len; cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have one : 1 ≤ (free a b c r n t).card := by
    have hr : ∀ z w : ℤ, a * r * (c * b) ^ z * (a * r) = (c * b) ^ w → (c * b) ^ z = 1 := fun z w h => by
      rw [E.conj_a H] at h
      have h3 := E.rot H xa xb xc (-z) (by rw [h]; exact EvenOverlap.s_mem H w)
      rwa [zpow_neg, inv_eq_one] at h3
    have h13 : ¬ (Sol (c * b) (a * r) 1 ∧ Sol (c * b) (a * r) 3) := by
      rintro ⟨h1, h3⟩
      refine no_ap H xa xb xc E hJ (by omega) (t := 2) (e := -1) (by norm_num) (by norm_num)
        (h1.neg (E.xx H)) ?_ ?_
      · norm_num; exact h1
      · norm_num; exact h3
    set m := orderOf (c * b)
    have n1 : ∀ z : ℤ, z ≠ 0 → -(m : ℤ) < z → z < 2 * m → z ≠ m → ¬ (m : ℤ) ∣ z := by
      rintro z z0 z1 z2 z3 ⟨k, rfl⟩
      have q1 : -1 < k := by by_contra h; push Not at h; nlinarith
      have q2 : k < 2 := by by_contra h; push Not at h; nlinarith
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact z0 (mul_zero _)
      · exact z3 (mul_one _)
    have hL : (len b c n t : ℤ) = N ∨ (len b c n t : ℤ) = m - N := by
      rw [nm_len H xa xb xc E]; cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    have ex := exists_free (E.xx H) hr (n1 3 (by omega) (by omega) (by omega) (by omega))
      (n1 (2 * (len b c n t : ℤ) - 1) (by omega) (by omega) (by omega) (by omega))
      (n1 (2 * (len b c n t : ℤ) - 5) (by omega) (by omega) (by omega) (by omega))
      (h2.trans hNL) (sol_len H xa xb xc E t) h13
    obtain ⟨j, j0, j1, j2, j3⟩ := ex
    exact card_pos.2 ⟨j, mem_filter.2 ⟨mem_range.2 j1, j0, j2, j3⟩⟩
  have many : (N - 1) / 9 ≤ (free a b c r n t).card := by
    have hch : ∀ q : ℕ, ∃ j, q < (N - 1) / 9 → j ∈ free a b c r n t ∧ 9 * q < j ∧ j ≤ 9 * q + 9 := by
      intro q
      by_cases hq : q < (N - 1) / 9
      · obtain ⟨j, h1, h2⟩ := free_nine H xa xb xc E hJ (by omega) t (i := 9 * q) (by omega)
        exact ⟨j, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose g hg using hch
    rw [← card_range ((N - 1) / 9)]
    refine card_le_card_of_injOn g (fun q hq => (hg q (mem_range.1 (mem_coe.1 hq))).1) ?_
    intro q hq q' hq' h
    have h1 := (hg q (mem_range.1 (mem_coe.1 hq))).2
    have h2 := (hg q' (mem_range.1 (mem_coe.1 hq'))).2
    omega
  omega

end

end ReflTree
