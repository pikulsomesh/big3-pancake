import ReflSharp.Account

/-! No normal partition of a system of triples whose vertices, but a few, have weight 1. -/

namespace ReflSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt)
open Classical

/-- **No normal partition** if almost all vertices have weight 1. -/
theorem no_normal {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n κ e l : ℕ}
    (H : SysN τ w m n κ e l (2 * n / m)) (he : 5 * (κ * e) ≤ m) (N : Normal τ) : False := by
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  have acc := account H N
  set HH := univ.filter (Hg N m) with hHH
  set ka := ∑ Y ∈ HH, sz N Y with hka
  set qa := ∑ Y ∈ HH, cQ N Y with hqa
  set ta := ∑ Y ∈ HH, tt N Y with hta
  have hθ : (0 : ℚ) ≤ 2 * n / m := by positivity
  have hθ' : (2 * n / m : ℚ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    have : (4 * n : ℚ) ≤ m := by exact_mod_cast H.hn
    linarith
  have h1 : (ka : ℚ) - 2 * HH.card - (1 + 2 * n / m) * (qa / m) - ta / m / 100 ≤
      ∑ Y, keep N w m (2 * n / m) Y := by
    have h2 : ∀ Y, (if Hg N m Y then (sz N Y : ℚ) - 2 - (1 + 2 * n / m) * ((cQ N Y : ℚ) / m) -
        (tt N Y : ℚ) / m / 100 else 0) ≤ keep N w m (2 * n / m) Y := by
      intro Y
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / m := by positivity
      have hθL : (0 : ℚ) ≤ 2 * n / m * ((cL N Y : ℚ) / m) := by positivity
      rw [keep]
      by_cases h : Hg N m Y
      · rw [ite_eq_left h, ite_eq_left h]; linarith
      · rw [ite_eq_right h, ite_eq_right h]
        by_cases h' : Z0 N w Y
        · rw [ite_eq_left h']
          obtain ⟨x, rfl⟩ := N.surj Y
          have k1 := H.deg_ge x
          rw [h'.2.1 x rfl, mul_one, mul_one] at k1
          have k2 : (univ.filter fun t => x ∈ τ t).card ≤ ∑ t, ct N (N.π x) t := by
            rw [← sum_deg N (N.π x)]
            exact single_le_sum (f := fun x => (univ.filter fun t => x ∈ τ t).card)
              (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, rfl⟩)
          have k3 : (1 - n / m : ℚ) ≤ (∑ t, ct N (N.π x) t : ℕ) / m := by
            rw [le_div_iff₀ hM, sub_mul, div_mul_cancel₀ _ hM.ne']
            have : (m : ℚ) ≤ (∑ t, ct N (N.π x) t : ℕ) + n := by exact_mod_cast k1.trans (Nat.add_le_add_right k2 _)
            linarith
          have k4 : (2 * n / m : ℚ) = 2 * (n / m) := by ring
          rw [k4] at hθ hθ' ⊢
          have := mul_le_mul_of_nonneg_left k3 (by linarith : (0 : ℚ) ≤ 1 + 2 * (n / m))
          nlinarith
        · rw [ite_eq_right h']; linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun Y _ => h2 Y)
    rw [← sum_filter, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_div, ← sum_div, ← sum_div]
    simp only [hka, hqa, hta]
    push_cast; ring
  have hhuge : ∀ Y ∈ HH, m ≤ 240 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_cod H N Y
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk] at h3 h4 ⊢
    rw [show 3 + k - 2 = k + 1 by omega] at h3
    have h5 : m * (3 + k) ≤ 240 * (3 + k) * (3 + k) := by
      have : m * (3 + k) ≤ 3 * (m * (k + 1)) := by nlinarith
      linarith
    exact Nat.le_of_mul_le_mul_right h5 (by omega)
  rcases HH.eq_empty_or_nonempty with h0 | ⟨Y₀, hY₀⟩
  · rw [hka, hqa, hta, h0] at h1
    simp only [sum_empty, card_empty, Nat.cast_zero] at h1
    norm_num at h1
    linarith
  have hK1 : m ≤ 240 * ka := (hhuge Y₀ hY₀).trans (Nat.mul_le_mul_left _
    (single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY₀))
  have hH1 : HH.card * m ≤ 240 * ka := by
    rw [hka, mul_sum, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hhuge
  -- degrees
  set 𝓢 := univ.filter (fun x : V => Hg N m (N.π x)) with h𝓢
  have hfib : ∀ f : V → ℕ, ∑ Y ∈ HH, ∑ x ∈ univ.filter (fun x => N.π x = Y), f x = ∑ x ∈ 𝓢, f x := by
    intro f
    rw [← sum_fiberwise_of_maps_to (s := 𝓢) (t := HH) (g := N.π)
      fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2⟩]
    refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
    ext x; simp only [h𝓢, mem_filter, mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ (mem_filter.1 hY).2, h⟩, fun h => h.2⟩
  have eK : ka = ∑ x ∈ 𝓢, 1 := by
    rw [← hfib, hka]; exact sum_congr rfl fun Y _ => by rw [sz, card_eq_sum_ones]
  set W := ∑ x ∈ 𝓢, w x with hWd
  have hW2 : W ≤ 2 * ka := by
    rw [eK, mul_sum]
    exact sum_le_sum fun x _ => (H.w12 x).2
  have hW : W ≤ ka + e := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans H.exc) _)
    rw [eK, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by omega
  have hQW : 2 * qa ≤ κ * (W * W) := by
    have h2 : ∑ Y ∈ HH, wP N w Y = W := hfib w
    rw [hqa, mul_sum]
    refine (sum_le_sum fun Y hY => (q_wP H N Y).trans (Nat.mul_le_mul_left κ
      (Nat.mul_le_mul_left (wP N w Y) ((single_le_sum (f := fun Y => wP N w Y)
        (fun _ _ => Nat.zero_le _) hY).trans h2.le)))).trans (le_of_eq ?_)
    rw [← mul_sum, ← sum_mul, h2]
  have hdeg : 2 * qa + ta ≤ m * W := by
    rw [hWd, ← hfib, hqa, hta, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    have h2 := split_deg H.card3 N Y
    have h3 : ∑ t, ct N Y t ≤ m * ∑ x ∈ univ.filter (fun x => N.π x = Y), w x := by
      rw [← sum_deg N Y, mul_sum]
      exact sum_le_sum fun x _ => H.deg_le x
    simp only [tt]; omega
  have c1 : (m : ℚ) ≤ 240 * ka := by exact_mod_cast hK1
  have c2 : (HH.card * m : ℚ) ≤ 240 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * W := by exact_mod_cast hdeg
  have c4 : (5 * (κ * e) : ℚ) ≤ m := by exact_mod_cast he
  have c8 : (2 * qa : ℚ) ≤ κ * (W * W) := by exact_mod_cast hQW
  have c9 : (W : ℚ) ≤ 2 * ka := by exact_mod_cast hW2
  have c10 : (W : ℚ) ≤ ka + e := by exact_mod_cast hW
  have k0 : (0 : ℚ) < ka := by linarith
  have c5 : (HH.card : ℚ) ≤ ka / 4000 := by
    have h3 : (HH.card : ℚ) * 1000000 ≤ HH.card * m := by gcongr
    linarith
  have c6 : 2 * ((qa : ℚ) / m) + ta / m ≤ W := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hM]; linarith
  have q0 : (0 : ℚ) ≤ (qa : ℚ) / m := by positivity
  have t0 : (0 : ℚ) ≤ (ta : ℚ) / m := by positivity
  have c7 : (2 * n / m : ℚ) * ((qa : ℚ) / m) ≤ 1 / 2 * ((qa : ℚ) / m) := by gcongr
  have hκ0 : (0 : ℚ) ≤ κ := by positivity
  have W0 : (0 : ℚ) ≤ W := by positivity
  have c12 : ∀ t : ℚ, 0 ≤ t → (W : ℚ) ≤ t * e → 2 * ((qa : ℚ) / m) ≤ t / 5 * W := by
    intro t t0 ht
    rw [← mul_div_assoc, div_le_iff₀ hM]
    have h1 : (κ * W : ℚ) ≤ κ * (t * e) := mul_le_mul_of_nonneg_left ht hκ0
    have h2 : (t * (5 * (κ * e)) : ℚ) ≤ t * m := mul_le_mul_of_nonneg_left c4 t0
    have h3 : (κ * W : ℚ) * W ≤ (t / 5 * m) * W :=
      mul_le_mul_of_nonneg_right (by linarith) W0
    linarith
  rcases le_total (W : ℚ) (13 / 10 * ka) with h | h
  · linarith
  rcases le_total (W : ℚ) (3 / 2 * ka) with h' | h'
  · have := c12 (13 / 3) (by norm_num) (by linarith)
    linarith
  · have := c12 3 (by norm_num) (by linarith)
    linarith

end ReflSharp
