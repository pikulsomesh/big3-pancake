import ReflLow.Account

/-! No normal partition of a system of triples whose vertices, but a few, have weight 1. -/

namespace ReflLow

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open OddOrders (tt)
open Classical

/-- **No normal partition** if almost all vertices have weight 1. -/
theorem no_normal {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {m n e : ℕ}
    (H : SysN τ w m n) (he : ∑ x, (w x - 1) ≤ e) (hem : 50 * e ≤ m) (N : Normal τ) : False := by
  have hm : (1000000 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hM : (0 : ℚ) < m := by linarith
  have acc := account H N
  set HH := univ.filter (Hg N m) with hHH
  set ka := ∑ Y ∈ HH, sz N Y with hka
  set qa := ∑ Y ∈ HH, cQ N Y with hqa
  set ta := ∑ Y ∈ HH, tt N Y with hta
  have hθ : (0 : ℚ) ≤ 2 * n / m := by positivity
  have hθ' : (2 * n / m : ℚ) ≤ 1 / 20 := by
    rw [div_le_div_iff₀ hM (by norm_num)]
    have : (40 * n : ℚ) ≤ m := by exact_mod_cast H.hn
    linarith
  have h1 : (ka : ℚ) - 2 * HH.card - (1 + 2 * n / m) * (qa / m) - ta / m / 100 ≤
      ∑ Y, keep N w m n Y := by
    have h2 : ∀ Y, (if Hg N m Y then (sz N Y : ℚ) - 2 - (1 + 2 * n / m) * ((cQ N Y : ℚ) / m) -
        (tt N Y : ℚ) / m / 100 else 0) ≤ keep N w m n Y := by
      intro Y
      have hL : (0 : ℚ) ≤ (cL N Y : ℚ) / m := by positivity
      have hQ : (0 : ℚ) ≤ (cQ N Y : ℚ) / m := by positivity
      have hθL : (0 : ℚ) ≤ 2 * n / m * ((cL N Y : ℚ) / m) := by positivity
      rw [keep]
      by_cases h : Hg N m Y
      · rw [ite_eq_left h, ite_eq_left h]; linarith
      · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> linarith
    refine le_trans (le_of_eq ?_) (sum_le_sum fun Y _ => h2 Y)
    rw [← sum_filter, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_div, ← sum_div, ← sum_div]
    simp only [hka, hqa, hta]
    push_cast; ring
  have hhuge : ∀ Y ∈ HH, m ≤ 41 * sz N Y := by
    intro Y hY
    obtain ⟨h2, h3⟩ := (mem_filter.1 hY).2
    have h4 := q_cod H N Y
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
    rw [hk] at h3 h4 ⊢
    rw [show 3 + k - 2 = k + 1 by omega] at h3
    rw [show 3 + k - 1 = k + 2 by omega] at h4
    have e3 : (3 + k) * ((k + 2) * 16) = 16 * (k * k) + 80 * k + 96 := by ring
    have hm6 := H.hm
    by_contra hcon
    push Not at hcon
    rcases Nat.lt_or_ge k 39 with hk' | hk'
    · have h6 : m * 1 ≤ m * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      have h7 : k * k ≤ 39 * k := Nat.mul_le_mul_right _ hk'.le
      omega
    · have h5 : 41 * (3 + k) * (k + 1) ≤ m * (k + 1) := Nat.mul_le_mul_right _ hcon.le
      have e4 : 41 * (3 + k) * (k + 1) = 41 * (k * k) + 164 * k + 123 := by ring
      have h7 : 39 * k ≤ k * k := Nat.mul_le_mul_right _ hk'
      omega
  rcases HH.eq_empty_or_nonempty with h0 | ⟨Y₀, hY₀⟩
  · rw [hka, hqa, hta, h0] at h1
    simp only [sum_empty, card_empty, Nat.cast_zero] at h1
    norm_num at h1
    linarith
  have hK1 : m ≤ 41 * ka := (hhuge Y₀ hY₀).trans (Nat.mul_le_mul_left _
    (single_le_sum (f := fun Y => sz N Y) (fun _ _ => Nat.zero_le _) hY₀))
  have hH1 : HH.card * m ≤ 41 * ka := by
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
  have hW : ∑ x ∈ 𝓢, w x ≤ ka + e := by
    refine le_trans ?_ (Nat.add_le_add_left ((sum_le_sum_of_subset (subset_univ 𝓢)).trans he) _)
    rw [eK, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by omega
  have hdeg : 2 * qa + ta ≤ m * (ka + e) := by
    refine le_trans ?_ (Nat.mul_le_mul_left m hW)
    rw [← hfib, hqa, hta, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun Y _ => ?_
    have h2 := split_deg H.card3 N Y
    have h3 : ∑ t, ct N Y t ≤ m * ∑ x ∈ univ.filter (fun x => N.π x = Y), w x := by
      rw [← sum_deg N Y, mul_sum]
      exact sum_le_sum fun x _ => H.deg_le x
    simp only [tt]; omega
  have c1 : (m : ℚ) ≤ 41 * ka := by exact_mod_cast hK1
  have c2 : (HH.card * m : ℚ) ≤ 41 * ka := by exact_mod_cast hH1
  have c3 : (2 * qa + ta : ℚ) ≤ m * (ka + e) := by exact_mod_cast hdeg
  have c4 : (50 * e : ℚ) ≤ m := by exact_mod_cast hem
  have k0 : (0 : ℚ) < ka := by linarith
  have c5 : (HH.card : ℚ) ≤ ka / 1000 := by
    have h3 : (HH.card : ℚ) * 1000000 ≤ HH.card * m := by gcongr
    linarith
  have c6 : 2 * ((qa : ℚ) / m) + ta / m ≤ ka + e := by
    rw [← mul_div_assoc, ← add_div, div_le_iff₀ hM]; linarith
  have q0 : (0 : ℚ) ≤ (qa : ℚ) / m := by positivity
  have t0 : (0 : ℚ) ≤ (ta : ℚ) / m := by positivity
  have c7 : (2 * n / m : ℚ) * ((qa : ℚ) / m) ≤ 1 / 20 * ((qa : ℚ) / m) := by gcongr
  linarith

end ReflLow
