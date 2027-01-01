import AnyBags.Pay

/-! Many points are joined: the count. -/

namespace AnyBags

universe u

open Finset HardCase
open Classical

variable {P Q T : Type u} [Fintype P] [Fintype Q] [Fintype T]
variable {tr : T → Finset P} {l d m : ℕ} {π : P → Q} {𝓑 : Finset (Finset Q)}

lemma sum_pt (π : P → Q) : ∑ Y : Q, (pt π Y).card = Fintype.card P := by
  have := card_pts (π := π) univ
  rw [← this, ← card_univ]; exact congrArg card (Finset.ext fun p => by simp [mem_pts])

/-- What a part keeps. -/
lemma Tri.part_keeps (H : Tri tr l d m) (K : Blk tr π 𝓑) {z : ℕ} (hz : 2 ≤ z) (hzd : 6 * z ≤ d)
    (hzz : 3 * d ≤ z * (z + 5)) (Y : Q) :
    ((1 : ℚ) - (z + 5) / d) / 2 * ((pt π Y).card - 1) + 2 ≤ ∑ B ∈ 𝓑.filter (Y ∈ ·), (1 - pay tr π d m z B Y) +
      ((c1 tr π Y : ℚ) - c2 tr π Y) / m + (pt π Y).card := by
  have l0 := H.l0
  have dl := H.dl
  have m0 : 0 < m := by
    have : 0 < l * d := Nat.mul_pos l0 (by omega)
    omega
  have mq : (0 : ℚ) < m := by exact_mod_cast m0
  have dq : (0 : ℚ) < d := by have : 0 < d := by omega
                              exact_mod_cast this
  have dlq : (l : ℚ) * d = 2 * m := by exact_mod_cast dl
  have ld : (l : ℚ) / m = 2 / d := by
    rw [div_eq_div_iff mq.ne' dq.ne', dlq]
  have hc3 : ∑ B ∈ 𝓑.filter (Y ∈ ·), (cI tr π B Y : ℚ) = c3 tr π Y := by exact_mod_cast K.sum_cI Y
  set k := (pt π Y).card with hk
  have k1 : 1 ≤ k := K.pt_pos Y
  set η : ℚ := 1 / d with hη
  have η0 : 0 < η := by positivity
  have hzη : 6 * (z * η) ≤ 1 := by
    have : (6 * z : ℚ) ≤ d := by exact_mod_cast hzd
    rw [hη, mul_one_div, ← mul_div_assoc, div_le_one dq]; exact this
  have hρ : ((1 : ℚ) - (z + 5) / d) / 2 = (1 - (z + 5) * η) / 2 := by rw [hη, mul_one_div]
  rw [hρ]
  have z2 : (2 : ℚ) ≤ z := by exact_mod_cast hz
  by_cases h1 : k = 1
  · have e : ∑ B ∈ 𝓑.filter (Y ∈ ·), (1 - pay tr π d m z B Y) = c3 tr π Y / m := by
      rw [← hc3, sum_div]
      refine sum_congr rfl fun B _ => ?_
      rw [pay, if_pos (hk ▸ h1)]; ring
    have h2 := H.single_two (π := π) (hk ▸ h1)
    have h3 : (c1 tr π Y + c3 tr π Y : ℚ) = m := by exact_mod_cast H.single_deg (π := π) (hk ▸ h1)
    rw [e, h2, h1]; push_cast
    have : (c3 tr π Y : ℚ) / m + (c1 tr π Y - 0) / m = 1 := by rw [← add_div, sub_zero, add_comm, h3, div_self mq.ne']
    linarith
  have k2 : (2 : ℚ) ≤ k := by have : 2 ≤ k := by omega
                              exact_mod_cast this
  by_cases h2 : k ≤ z
  · have kz : (k : ℚ) ≤ z := by exact_mod_cast h2
    have e : ∀ B, 1 - pay tr π d m z B Y = (1 - (z + 1) * η) / 2 := fun B => by
      rw [pay, if_neg (hk ▸ h1), if_pos (hk ▸ h2), hη]; field_simp; ring
    have h3 : (c2 tr π Y : ℚ) / m ≤ k * (k - 1) * η := by
      have h4 := H.two_le (π := π) Y
      have h5 : (2 * c2 tr π Y : ℚ) ≤ l * (k * (k - 1)) := by
        have : ((k - 1 : ℕ) : ℚ) = k - 1 := by push_cast [k1]; ring
        rw [← this]; exact_mod_cast h4
      have h6 := div_le_div_of_nonneg_right h5 mq.le
      have h7 : (l * (k * (k - 1)) : ℚ) / m = l / m * (k * (k - 1)) := by ring
      rw [h7, ld] at h6
      have h8 : (2 * c2 tr π Y : ℚ) / m = 2 * (c2 tr π Y / m) := by ring
      have h9 : (2 : ℚ) / d * (k * (k - 1)) = 2 * (k * (k - 1) * η) := by rw [hη]; ring
      rw [h8, h9] at h6; linarith
    rw [sub_div (c1 tr π Y : ℚ), sum_congr rfl fun B _ => e B, sum_const, nsmul_eq_mul]
    by_cases hb : (𝓑.filter (Y ∈ ·)).card = 0
    · have h4 : c3 tr π Y = 0 := by rw [← K.sum_cI, card_eq_zero.1 hb, sum_empty]
      have h5 := H.one_ge h4
      have h6 : (m * k : ℚ) ≤ c1 tr π Y + l * (k * (k - 1)) := by
        have : ((k - 1 : ℕ) : ℚ) = k - 1 := by push_cast [k1]; ring
        rw [← this]; exact_mod_cast h5
      have h7 := div_le_div_of_nonneg_right h6 mq.le
      have h8 : (c1 tr π Y + l * (k * (k - 1)) : ℚ) / m = c1 tr π Y / m + l / m * (k * (k - 1)) := by ring
      have h9 : (2 : ℚ) / d * (k * (k - 1)) = 2 * (k * (k - 1) * η) := by rw [hη]; ring
      rw [mul_div_cancel_left₀ _ mq.ne', h8, ld, h9] at h7
      rw [hb]; push_cast
      have h10 : (k : ℚ) * η ≤ z * η := mul_le_mul_of_nonneg_right kz η0.le
      have h11 : 0 ≤ ((k : ℚ) - 1) * (1 - 6 * (k * η)) := mul_nonneg (by linarith) (by linarith)
      have h12 : 0 ≤ ((k : ℚ) - 1) * ((z + 5) * η) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    · have hb : (1 : ℚ) ≤ (𝓑.filter (Y ∈ ·)).card := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hb
      have hη1 : η ≤ z * η := by nlinarith
      have h4 : (1 - (z + 1) * η) / 2 ≤ (𝓑.filter (Y ∈ ·)).card * ((1 - (z + 1) * η) / 2) :=
        le_mul_of_one_le_left (by nlinarith) hb
      have h5 : 0 ≤ (c1 tr π Y : ℚ) / m := by positivity
      have h10 : (k : ℚ) * η ≤ z * η := mul_le_mul_of_nonneg_right kz η0.le
      have h6 : 0 ≤ ((k : ℚ) - 2) * (1 + (z + 3 - 2 * k) * η) := mul_nonneg (by linarith) (by nlinarith)
      nlinarith
  · have e : ∑ B ∈ 𝓑.filter (Y ∈ ·), (1 - pay tr π d m z B Y) = - (c3 tr π Y / (2 * m)) := by
      rw [← hc3, sum_div, ← sum_neg_distrib]
      refine sum_congr rfl fun B _ => ?_
      rw [pay, if_neg (hk ▸ h1), if_neg (hk ▸ h2)]; ring
    have h3 : (2 * c2 tr π Y + c1 tr π Y + c3 tr π Y : ℚ) ≤ m * k := by exact_mod_cast H.part_deg (π := π) Y
    have h4 := div_le_div_of_nonneg_right h3 (by positivity : (0 : ℚ) ≤ 2 * m)
    have h5 : (m * k : ℚ) / (2 * m) = k / 2 := by field_simp
    have h6 : (2 * c2 tr π Y + c1 tr π Y + c3 tr π Y : ℚ) / (2 * m) =
      c2 tr π Y / m + c1 tr π Y / m / 2 + c3 tr π Y / (2 * m) := by field_simp
    have h7 : 0 ≤ (c1 tr π Y : ℚ) / m := by positivity
    rw [h5, h6] at h4
    rw [e, sub_div (c1 tr π Y : ℚ)]
    have h8 : (z : ℚ) + 1 ≤ k := by exact_mod_cast (by omega : z + 1 ≤ k)
    have h9 : 3 ≤ z * (z + 5) * η := by
      have : (3 * d : ℚ) ≤ z * (z + 5) := by exact_mod_cast hzz
      rw [hη, mul_one_div, le_div_iff₀ dq]; exact this
    have h10 : z * (z + 5) * η ≤ ((k : ℚ) - 1) * ((z + 5) * η) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith

/-- **Many joined points.** -/
theorem Tri.many (H : Tri tr l d m) (K : Blk tr π 𝓑) {z E : ℕ} (hz : 2 ≤ z) (hzd : 6 * z ≤ d)
    (hzz : 3 * d ≤ z * (z + 5)) (hM : Fintype.card Q + 3 * z ≤ Fintype.card P + 1)
    (hM' : d ≤ 2 * (Fintype.card P - Fintype.card Q) + 3) (hE : 4 * E + z ≤ d + 4)
    (count : Fintype.card P + 3 + ∑ B ∈ 𝓑, wt B.card ≤ 2 * Fintype.card Q + E) : False := by
  have dq : (0 : ℚ) < d := by have : 0 < d := by omega
                              exact_mod_cast this
  have h1 := sum_le_sum fun B (hB : B ∈ 𝓑) => H.block_paid K hz hzd hM hB
  rw [sum_add_distrib] at h1
  have h2 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset Q)) => H.part_keeps K hz hzd hzz Y
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← sum_div] at h2
  have h3 : ∑ Y : Q, (c1 tr π Y : ℚ) = ∑ Y : Q, (c2 tr π Y : ℚ) := by exact_mod_cast H.sum_one_two (π := π)
  have h4 : ∑ Y : Q, ((pt π Y).card : ℚ) = Fintype.card P := by exact_mod_cast sum_pt π
  have sw : ∀ f : Finset Q → Q → ℚ, ∑ Y : Q, ∑ B ∈ 𝓑.filter (Y ∈ ·), f B Y = ∑ B ∈ 𝓑, ∑ Y ∈ B, f B Y := by
    intro f
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun B _ => ?_
    rw [← sum_filter]; refine sum_congr (by ext; simp) fun _ _ => rfl
  rw [h3, sub_self, zero_div, h4] at h2
  have e1 : ∑ Y : Q, ∑ B ∈ 𝓑.filter (Y ∈ ·), (1 : ℚ) = ∑ B ∈ 𝓑, (B.card : ℚ) := by
    rw [sw]; simp
  rw [e1, sw] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h2
  have h5 : (Fintype.card P + 3 + ∑ B ∈ 𝓑, (wt B.card : ℚ)) ≤ 2 * Fintype.card Q + E := by exact_mod_cast count
  set M : ℚ := Fintype.card P - Fintype.card Q with hMd
  have h6 : ((1 : ℚ) - (z + 5) / d) / 2 * M + 3 ≤ E := by linarith
  have hQP : Fintype.card Q ≤ Fintype.card P := by omega
  have h7 : (d : ℚ) ≤ 2 * M + 3 := by
    have : (d : ℚ) ≤ 2 * ((Fintype.card P - Fintype.card Q : ℕ) : ℚ) + 3 := by exact_mod_cast hM'
    rwa [Nat.cast_sub hQP] at this
  have h8 : (4 * E + z : ℚ) ≤ d + 4 := by exact_mod_cast hE
  have z2 : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have h9 : (6 * z : ℚ) ≤ d := by exact_mod_cast hzd
  have h10 : (z + 5 : ℚ) / d * d = z + 5 := div_mul_cancel₀ _ dq.ne'
  set ε : ℚ := (z + 5) / d with hε
  have ε0 : 0 < ε := by positivity
  have ε1 : ε ≤ 1 := by rw [hε, div_le_one dq]; linarith
  have h11 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ (1 - ε) / 2)
  nlinarith

end AnyBags
