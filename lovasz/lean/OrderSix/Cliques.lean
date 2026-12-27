import OrderSix.Face
import OrderSix.Checked.TRI_8_5
import OrderSix.Checked.TRI_10_7
import OrderSix.Checked.PAIRS_10_7

/-! Complete subgraphs of the graph of points for (8,5) and (10,7) (`lovasz/order6/ORDER6.md`, section 6.4). -/

namespace OrderSix

universe u

open HardCase PathTheorem

variable {G : Type u} [Group G] {a b c : G} {l m : ℕ}

lemma ev_tw (y z w : ℕ) : ev a b c (tw y z w) =
    a * ev a b c (dw y) * a * ev a b c (dw z) * a * ev a b c (dw w) := by
  simp [tw, mul_assoc]

section
variable (O : Ok a b c l m) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
include O X

/-- What the list TRI says about a common neighbour of `D` and `aD`. -/
lemma Ok.tri (hm : 0 < m) {surv : List (List ℕ)} {cs : List Cert} (h : OrderSix.run l m surv (listT m) cs = true)
    {y : G} (hy : Tri a (Subgroup.closure {b, c}) y) : ∃ s t u x, tw s t u ∈ surv ∧ s < 2 * m ∧ t < 2 * m ∧
      u < 2 * m ∧ ev a b c (tw s t u) = 1 ∧ (x = s ∨ x = t ∨ x = u) ∧ y = ev a b c (dw x) := by
  obtain ⟨hy, hy1, z, hz, w, hw, h1⟩ := hy
  obtain ⟨s, hs, rfl⟩ := O.num hm hy
  obtain ⟨t, ht, rfl⟩ := O.num hm hz
  obtain ⟨u, hu, rfl⟩ := O.num hm hw
  have h0 : ev a b c (dw 0) = 1 := by simp [ev_dw]
  have hs0 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exact absurd h0 hy1
    · exact h
  have ht0 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · refine (O.a_notMem ?_).elim
      rw [h0, mul_one, mul_assoc _ a a, O.I.a2, mul_one, mul_assoc] at h1
      rw [eq_inv_of_mul_eq_one_left h1]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ hy hw)
    · exact h
  have hu0 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with rfl | h
    · refine (O.a_notMem ?_).elim
      have h2 : ev a b c (dw s) * a * ev a b c (dw t) = 1 := by
        rw [h0, mul_one] at h1
        have : ev a b c (dw s) * a * ev a b c (dw t) =
            a⁻¹ * (a * ev a b c (dw s) * a * ev a b c (dw t) * a) * a⁻¹ := by group
        rw [this, h1, mul_one, inv_eq_of_mul_eq_one_left O.I.a2, O.I.a2]
      have h3 : a = (ev a b c (dw s))⁻¹ * (ev a b c (dw t))⁻¹ := by
        have : a = (ev a b c (dw s))⁻¹ * (ev a b c (dw s) * a * ev a b c (dw t)) * (ev a b c (dw t))⁻¹ := by
          group
        rwa [h2, mul_one] at this
      rw [h3]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hy) (Subgroup.inv_mem _ hz)
    · exact h
  have hpar : (s + t + u) % 2 = 1 := by
    have := congrArg χ h1
    simp only [map_mul, X.xa, X.dw, map_one] at this
    apply neg_pow_odd
    rw [pow_add, pow_add]
    simp only [neg_one_mul, mul_neg_one, neg_mul, neg_neg] at this
    rw [one_mul] at this
    exact neg_eq_iff_eq_neg.1 this
  have r1 : ev a b c (tw s t u) = 1 := by rw [ev_tw]; exact h1
  have rot : ∀ s t u, ev a b c (tw s t u) = 1 → ev a b c (tw t u s) = 1 := by
    intro s t u h
    rw [ev_tw] at h ⊢
    have : a * ev a b c (dw t) * a * ev a b c (dw u) * a * ev a b c (dw s) = (a * ev a b c (dw s))⁻¹ *
        (a * ev a b c (dw s) * a * ev a b c (dw t) * a * ev a b c (dw u)) * (a * ev a b c (dw s)) := by group
    rw [this, h, mul_one, inv_mul_cancel]
  have r2 := rot _ _ _ r1
  have r3 := rot _ _ _ r2
  rcases (by omega : s ≤ t ∧ s ≤ u ∨ t ≤ u ∧ t ≤ s ∨ u ≤ s ∧ u ≤ t) with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact ⟨s, t, u, s, O.run h (mem_listT hs0 ht hu h2 h3 hpar) r1, hs, ht, hu, r1, by simp, rfl⟩
  · exact ⟨t, u, s, s, O.run h (mem_listT ht0 hu hs h2 h3 (by omega)) r2, ht, hu, hs, r2, by simp, rfl⟩
  · exact ⟨u, s, t, s, O.run h (mem_listT hu0 hs ht h2 h3 (by omega)) r3, hu, hs, ht, r3, by simp, rfl⟩

end

variable [Fintype G]

/-- **(8,5)**: no four points are pairwise neighbours. -/
theorem no_K4 (O : Ok a b c 8 5) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
    (H : Pts a b c (Subgroup.closure {b, c})) (K : Finset (G ⧸ Subgroup.closure {b, c}))
    (hK : Clique a (Subgroup.closure {b, c}) K) : K.card ≠ 4 := by
  intro h4
  obtain ⟨Y, hY, h1, h2⟩ := exists_tri H hK 2 h4
  have hodd : ∀ y, Tri a (Subgroup.closure {b, c}) y → χ y = -1 := by
    intro y hy
    obtain ⟨s, t, u, x, h3, hs, ht, hu, -, hx, rfl⟩ := O.tri X (by norm_num) run_TRI_8_5 hy
    have := key85 s hs t ht u hu h3
    rw [X.dw]
    exact (Nat.odd_iff.2 (by omega)).neg_one_pow
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 (by omega : 1 < Y.card)
  have := hodd _ (h2 y hy z hz hyz)
  rw [map_mul, map_inv, hodd y (h1 y hy), hodd z (h1 z hz)] at this
  exact absurd this (by decide)

/-- **(10,7)**: no nine points are pairwise neighbours. -/
theorem no_K9 (O : Ok a b c 10 7) {χ : G →* ℤˣ} (X : Odd3 χ a b c)
    (H : Pts a b c (Subgroup.closure {b, c})) (K : Finset (G ⧸ Subgroup.closure {b, c}))
    (hK : Clique a (Subgroup.closure {b, c}) K) : K.card ≠ 9 := by
  classical
  intro h9
  obtain ⟨Y, hY, h1, -⟩ := exists_tri H hK 7 h9
  -- it is enough to find six numbers
  have small : ∀ L : Finset ℕ, L.card ≤ 6 → (∀ y ∈ Y, ∃ x ∈ L, y = ev a b c (dw x)) → False := by
    intro L hL h
    have : Y ⊆ L.image fun x => ev a b c (dw x) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := h y hy
      exact Finset.mem_image_of_mem _ hx
    have := (Finset.card_le_card this).trans Finset.card_image_le
    omega
  by_cases k1 : ev a b c (tw 3 8 6) = 1
  · refine small {1, 3, 8, 6} (by decide) fun y hy => ?_
    obtain ⟨s, t, u, x, h3, hs, ht, hu, h4, hx, rfl⟩ := O.tri X (by norm_num) run_TRI_10_7 (h1 y hy)
    refine ⟨x, ?_, rfl⟩
    rcases key107 s hs t ht u hu h3 with ⟨rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp; omega
    · exact (O.run2 run_PAIRS_10_7 (pairs_mem _ hs).2 h4 k1).elim
    · simp; omega
    · exact (O.run2 run_PAIRS_10_7 (w := (tw 4 7 10, tw 3 8 6)) (by decide +kernel) h4 k1).elim
  by_cases k2 : ev a b c (tw 4 7 10) = 1
  · refine small {1, 4, 7, 10} (by decide) fun y hy => ?_
    obtain ⟨s, t, u, x, h3, hs, ht, hu, h4, hx, rfl⟩ := O.tri X (by norm_num) run_TRI_10_7 (h1 y hy)
    refine ⟨x, ?_, rfl⟩
    rcases key107 s hs t ht u hu h3 with ⟨rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp; omega
    · exact (O.run2 run_PAIRS_10_7 (pairs_mem _ hs).1 h4 k2).elim
    · exact absurd h4 k1
    · simp; omega
  · refine small {1, 3, 5, 7, 9, 11} (by decide) fun y hy => ?_
    obtain ⟨s, t, u, x, h3, hs, ht, hu, h4, hx, rfl⟩ := O.tri X (by norm_num) run_TRI_10_7 (h1 y hy)
    refine ⟨x, ?_, rfl⟩
    rcases key107 s hs t ht u hu h3 with ⟨rfl, rfl, rfl⟩ | ⟨hs, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp; omega
    · simp at hs ⊢; omega
    · exact absurd h4 k1
    · exact absurd h4 k2

end OrderSix
