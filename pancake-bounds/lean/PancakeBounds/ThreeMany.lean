import PancakeBounds.ThreeScale2

/-!
# The counting part: choice of the scale

`many_places`: the statement `ManyPlaces`.
-/

namespace Pancake.Three
open Finset Classical

theorem cnt_ncard (n : ℤ) (P : ℤ → Prop) : {x : ℤ | 0 ≤ x ∧ x < n ∧ P x}.ncard = cnt (Ico 0 n) P := by
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1; ext x
  simp [and_assoc]

theorem bounded (f : ℕ → ℤ) (T : ℕ) : ∃ B, ∀ i < T, f i ≤ B := by
  induction T with
  | zero => exact ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ T ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max B (f T), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · exact (hB i h).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem emod_div (y g m : ℤ) (hg : 0 < g) (hm : 0 < m) : y % (g * m) / g = y / g % m := by
  have h1 := Int.mul_ediv_add_emod y (g * m)
  have h2 : y / g = y % (g * m) / g + m * (y / (g * m)) := by
    conv_lhs => rw [← h1]
    rw [show g * m * (y / (g * m)) + y % (g * m) = y % (g * m) + g * (m * (y / (g * m))) by ring, Int.add_mul_ediv_left _ _ hg.ne']
  rw [h2, Int.add_mul_emod_self_left]
  rw [Int.emod_eq_of_lt (Int.ediv_nonneg (Int.emod_nonneg _ (by positivity)) hg.le)]
  exact (Int.ediv_lt_iff_lt_mul hg).2 (by rw [mul_comm m g]; exact Int.emod_lt_of_pos _ (by positivity))

/-- **Choice of the scale**: words of medium length are rare at one of the scales. -/
theorem pick (p : Equiv.Perm ℤ) (n : ℤ) (g : ℕ → ℤ) (hg : Monotone g) (b : ℕ) : ∃ i < 6 ^ 50 * b + 1,
    (b : ℤ) * cnt (Ico 0 n) (fun x => ∃ y, Ball p 50 x y ∧ g i < |y - x| ∧ |y - x| ≤ g (i + 1)) ≤ #(Ico 0 n) := by
  set S : ℕ → ℤ → Prop := fun i x => ∃ y, Ball p 50 x y ∧ g i < |y - x| ∧ |y - x| ≤ g (i + 1)
  by_contra hcon
  push Not at hcon
  set T := 6 ^ 50 * b + 1 with hT
  have h1 : ∀ x ∈ Ico 0 n, #{i ∈ range T | S i x} ≤ 6 ^ 50 := by
    intro x _
    obtain ⟨U, h2, h3⟩ := ball_fin p x 50
    refine le_trans ?_ h2
    have h4 : ∀ i, ∃ y, S i x → Ball p 50 x y ∧ g i < |y - x| ∧ |y - x| ≤ g (i + 1) := fun i => by
      by_cases h : S i x
      · obtain ⟨y, hy⟩ := h; exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose f hf using h4
    refine card_le_card_of_injOn f (fun i hi => h3 _ (hf i (mem_filter.1 (mem_coe.1 hi)).2).1) ?_
    intro i hi j hj hij
    obtain ⟨-, a1, a2⟩ := hf i (mem_filter.1 (mem_coe.1 hi)).2
    obtain ⟨-, b1, b2⟩ := hf j (mem_filter.1 (mem_coe.1 hj)).2
    rw [hij] at a1 a2
    rcases lt_trichotomy i j with h | h | h
    · have := hg (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
    · exact h
    · have := hg (Nat.succ_le_of_lt h); simp only [Nat.succ_eq_add_one] at this; omega
  have h2 : ∑ i ∈ range T, cnt (Ico 0 n) (S i) ≤ #(Ico 0 n) * 6 ^ 50 := by
    have h3 : ∑ i ∈ range T, cnt (Ico 0 n) (S i) = ∑ x ∈ Ico 0 n, #{i ∈ range T | S i x} := by
      unfold cnt
      simp only [card_filter]
      exact sum_comm
    rw [h3]
    exact sum_le_card_nsmul _ _ _ h1
  have h3 : T * (#(Ico 0 n) + 1) ≤ b * (#(Ico 0 n) * 6 ^ 50) := by
    have h4 : #(range T) • (#(Ico 0 n) + 1) ≤ ∑ i ∈ range T, b * cnt (Ico 0 n) (S i) := card_nsmul_le_sum _ _ _ fun i hi => by
      have := hcon i (mem_range.1 hi); exact_mod_cast this
    rw [card_range, smul_eq_mul, ← mul_sum] at h4
    exact h4.trans (Nat.mul_le_mul_left _ h2)
  rw [hT] at h3
  generalize (6 ^ 50 : ℕ) = q at h3
  generalize #(Ico 0 n) = r at h3
  nlinarith

/-- exceptional letters -/
def Raw (n g L : ℤ) (p : Equiv.Perm ℤ) (top y : ℤ) : Prop :=
  y % L < g ∨ L < y % L + g ∨ n ≤ y + 9 ∨ y = top ∨ p y = top ∨ p y = y + 1 ∨ p y = y - 1

theorem cnt_one (Z : Finset ℤ) (P : ℤ → Prop) (h : ∀ x ∈ Z, P x → ∀ y ∈ Z, P y → x = y) : cnt Z P ≤ 1 := by
  unfold cnt
  refine card_le_one.2 fun x hx y hy => ?_
  exact h x (mem_filter.1 hx).1 (mem_filter.1 hx).2 y (mem_filter.1 hy).1 (mem_filter.1 hy).2

theorem raw_count (n g m : ℤ) (p : Equiv.Perm ℤ) (top : ℤ) (hn : 0 ≤ n) (hg : 0 < g) (hm : 1 < m) :
    (cnt (Ico 0 n) (Raw n g (g * m) p top) : ℤ) ≤ 2 * (n / m + g) + 11 + cnt (Ico 0 n) (fun x => p x = x + 1 ∨ p x = x - 1) := by
  have c1 := cnt_or (Ico 0 n) (Raw n g (g * m) p top) _ _ (fun x _ hx => hx)
  have c2 := cnt_or (Ico 0 n) (fun y => g * m < y % (g * m) + g ∨ n ≤ y + 9 ∨ y = top ∨ p y = top ∨ p y = y + 1 ∨ p y = y - 1) _ _ (fun x _ hx => hx)
  have c3 := cnt_or (Ico 0 n) (fun y => n ≤ y + 9 ∨ y = top ∨ p y = top ∨ p y = y + 1 ∨ p y = y - 1) _ _ (fun x _ hx => hx)
  have c4 := cnt_or (Ico 0 n) (fun y => y = top ∨ p y = top ∨ p y = y + 1 ∨ p y = y - 1) _ _ (fun x _ hx => hx)
  have c5 := cnt_or (Ico 0 n) (fun y => p y = top ∨ p y = y + 1 ∨ p y = y - 1) _ _ (fun x _ hx => hx)
  have d1 := cnt_one (Ico 0 n) (fun y => y = top) (fun x _ h y _ h' => h.trans h'.symm)
  have d2 := cnt_one (Ico 0 n) (fun y => p y = top) (fun x _ h y _ h' => p.injective (h.trans h'.symm))
  have d3 : cnt (Ico 0 n) (fun y => n ≤ y + 9) ≤ 9 := by
    have h1 : cnt (Ico 0 n) (fun y => n ≤ y + 9) ≤ cnt (Ico (n - 9) n) (fun _ => True) :=
      cnt_sub id (fun x h1 h2 => ⟨mem_Ico.2 ⟨by simp only [id]; omega, (mem_Ico.1 h1).2⟩, trivial⟩) (fun x _ _ y _ _ h => h)
    have h2 : cnt (Ico (n - 9) n) (fun _ => True) ≤ #(Ico (n - 9) n) := card_le_card (@filter_subset _ _ (fun _ => Classical.propDecidable _) _)
    rw [Int.card_Ico] at h2
    omega
  have e1 := cnt_mod n g m 0 hg (by omega) hn
  have e2 := cnt_mod n g m (m - 1) hg (by omega) hn
  rw [ncnt] at e1 e2
  have f1 : cnt (Ico 0 n) (fun y => y % (g * m) < g) ≤ cnt (Ico 0 n) (fun x => x / g % m = 0) :=
    cnt_sub id (fun x h1 h2 => ⟨h1, by
      change x / g % m = 0
      rw [← emod_div x g m hg (by omega)]
      exact Int.ediv_eq_zero_of_lt (Int.emod_nonneg _ (by positivity)) h2⟩) (fun x _ _ y _ _ h => h)
  have f2 : cnt (Ico 0 n) (fun y => g * m < y % (g * m) + g) ≤ cnt (Ico 0 n) (fun x => x / g % m = m - 1) :=
    cnt_sub id (fun x h1 h2 => ⟨h1, by
      change x / g % m = m - 1
      rw [← emod_div x g m hg (by omega), Int.ediv_eq_iff_of_pos hg]
      have := Int.emod_lt_of_pos x (show 0 < g * m by positivity)
      constructor <;> linarith⟩) (fun x _ _ y _ _ h => h)
  omega

/-- **The counting part.** -/
theorem many_places : ManyPlaces := by
  obtain ⟨k, μ₀, b₀, C, hk, hμ₀, hb₀, hC, main⟩ := one_scale
  obtain ⟨W, hW⟩ : ∃ W, W = b₀ * 6 ^ 50 := ⟨_, rfl⟩
  have hW0 : 0 < W := by rw [hW]; positivity
  refine ⟨1 / (8 * W), fun _ => 1 / C, by positivity, fun _ => by positivity, fun F => ?_⟩
  -- the scales
  let L : ℤ → ℤ := fun G => (G + 10) * (24 * W)
  let D : ℤ → ℤ := fun G => k * L G
  let μ : ℤ → ℤ := fun G => max μ₀ (F (2 * D G))
  let g : ℕ → ℤ := fun i => Nat.rec 1 (fun _ G => D G * μ G) i
  have gs : ∀ i, g (i + 1) = D (g i) * μ (g i) := fun i => rfl
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hW1 : (1 : ℤ) ≤ W := by exact_mod_cast hW0
  have hμ1 : ∀ G, 1 ≤ μ G := fun G => le_trans (by exact_mod_cast hμ₀) (le_max_left _ _)
  have big : ∀ G : ℤ, 0 ≤ G → G + 10 ≤ L G ∧ L G ≤ D G ∧ D G ≤ D G * μ G := by
    intro G hG
    have a1 : G + 10 ≤ L G := le_mul_of_one_le_right (by omega) (by omega)
    have a2 : L G ≤ D G := le_mul_of_one_le_left (by omega) hk1
    exact ⟨a1, a2, le_mul_of_one_le_right (by omega) (hμ1 G)⟩
  have g0 : ∀ i, 0 ≤ g i := by
    intro i
    induction i with
    | zero => exact zero_le_one
    | succ i ih => rw [gs]; have := big _ ih; omega
  have gm : Monotone g := monotone_nat_of_le_succ fun i => by rw [gs]; have := big _ (g0 i); omega
  set T := 6 ^ 50 * (8 * b₀) + 1
  obtain ⟨H₁, hH₁⟩ := bounded (fun i => g (i + 1)) T
  refine ⟨2 * H₁, H₁, 8 * W * (2 * H₁ + 11) + 4 * H₁, ?_⟩
  intro n hn p top hp _ _ hcyc hlink
  obtain ⟨i, hi, hmed⟩ := pick p n g gm (8 * b₀)
  have hHi := hH₁ i hi
  change g (i + 1) ≤ H₁ at hHi
  rw [gs] at hHi
  have hG0 := g0 i
  have hgs := gs i
  rw [hgs] at hmed
  generalize g i = G at hG0 hHi hmed
  obtain ⟨b1, b2, b3⟩ := big G hG0
  have hWH : 0 ≤ (W : ℤ) * H₁ := by have : 0 ≤ H₁ := by omega
                                    positivity
  have hn0 : 0 ≤ n := by linarith
  refine ⟨2 * D G, D G * μ G, by omega, by omega, ?_, hHi, ?_⟩
  · have h1 : F (2 * D G) ≤ μ G := le_max_right _ _
    have h2 : μ G ≤ D G * μ G := le_mul_of_one_le_left (by have := hμ1 G; omega) (by omega)
    exact h1.trans h2
  intro Gd Gd₂ Dp hR
  set H := D G * μ G with hH
  rw [cnt_ncard] at hlink
  let V₀ : ℤ → Prop := fun x => (0 ≤ x ∧ x < n) ∧ ¬ Raw n (G + 10) (L G) p top x
  let Med : ℤ → Prop := fun x => ∃ y, Ball p 50 x y ∧ G < |y - x| ∧ |y - x| ≤ H
  let V : ℤ → Prop := fun x => Nb p V₀ 50 x ∧ ¬ Med x
  have hL0 : 0 < L G := by omega
  have low : ∀ x, V₀ x → 10 ≤ x ∧ x + 9 < n ∧ G + 10 ≤ x % L G ∧ x % L G + (G + 10) ≤ L G ∧ x ≠ top ∧ p x ≠ top ∧ p x ≠ x + 1 ∧ p x ≠ x - 1 := by
    rintro x ⟨h1, h2⟩
    unfold Raw at h2
    push Not at h2
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := h2
    have h3 := Int.mul_ediv_add_emod x (L G)
    have h4 : 0 ≤ L G * (x / L G) := mul_nonneg hL0.le (Int.ediv_nonneg h1.1 hL0.le)
    exact ⟨by linarith, a3, a1, a2, a4, a5, a6, a7⟩
  have hstep : ∀ x y, V₀ x → Step p x y → y ∈ Ico 0 n := by
    intro x y hx h
    have h1 := low x hx
    rw [mem_Ico]
    rcases h with h | h | h | h
    · omega
    · omega
    · rw [h]; exact (hp x).1 hx.1
    · exact (hp y).2 (by rw [h]; exact hx.1)
  have hGood : Good n H G (L G) p top V := by
    refine ⟨fun x y hx h => mem_Ico.1 (hstep x y hx.1.self h), fun x hx => hx.1.self.1, ?_, ?_, ?_, fun x hx => (low x hx.1.self).2.2.1, fun x hx => ?_⟩
    · intro x hx y hy
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := low y (hx.1 y hy)
      refine ⟨by omega, a2, ?_, a5, a6, a7, a8⟩
      have e1 : ∀ d : ℤ, -9 ≤ d → d ≤ 9 → (y + d) / H = y / L G / (k * μ G) := by
        intro d h1 h2
        have h3 : (y + d) / L G = y / L G := (div_block hL0).2 (by
          have := Int.mul_ediv_add_emod y (L G); constructor <;> linarith)
        rw [show H = L G * (k * μ G) by rw [hH]; change k * L G * μ G = _; ring, ← Int.ediv_ediv_of_nonneg hL0.le, h3]
      rw [sub_eq_add_neg, e1 (-9) (by omega) (by omega), e1 9 (by omega) (by omega)]
    · intro x hx
      have := hcyc x hx.1.self.1.1 hx.1.self.1.2 2 (by omega) (by omega)
      rwa [pow_two, Equiv.Perm.mul_apply] at this
    · intro x hx u hu h
      by_contra h1
      push Not at h1
      refine hx.2 ⟨u, hu, h1, ?_⟩
      have hH0 : 0 < H := by omega
      have h2 := (div_block hH0).1 h
      have h3 := (div_block hH0).1 (rfl : x / H = x / H)
      rw [abs_le]; constructor <;> linarith
    · have := (low x hx.1.self).2.2.2.1; linarith
  have hcnt : (b₀ : ℤ) * cnt (Ico 0 n) (fun x => ¬ V x) ≤ n := by
    have h1 := cnt_or (Ico 0 n) (fun x => ¬ V x) (fun x => ¬ Nb p V₀ 50 x) Med (fun x _ hx => by
      by_contra h; push Not at h; exact hx ⟨h.1, h.2⟩)
    have h2 := nb_count (Ico 0 n) hstep 50
    simp only [ncnt] at h2
    have h3 : cnt (Ico 0 n) (fun x => ¬ V₀ x) ≤ cnt (Ico 0 n) (Raw n (G + 10) (L G) p top) :=
      cnt_sub id (fun x h1 h2 => ⟨h1, by by_contra h; exact h2 ⟨mem_Ico.1 h1, h⟩⟩) (fun x _ _ y _ _ h => h)
    have h4 := raw_count n (G + 10) (24 * W) p top hn0 (by omega) (by omega)
    change (cnt (Ico 0 n) (Raw n (G + 10) (L G) p top) : ℤ) ≤ _ at h4
    have h5 : 8 * (W : ℤ) * cnt (Ico 0 n) (fun x => p x = x + 1 ∨ p x = x - 1) ≤ n := by
      have h6 : (cnt (Ico 0 n) (fun x => p x = x + 1 ∨ p x = x - 1) : ℚ) * (8 * W) ≤ n := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hlink; exact hlink
      have h7 : 8 * (W : ℚ) * cnt (Ico 0 n) (fun x => p x = x + 1 ∨ p x = x - 1) ≤ n := by linarith
      exact_mod_cast h7
    have h6 := Int.mul_ediv_self_le (x := n) (show (24 * W : ℤ) ≠ 0 by positivity)
    rw [Int.card_Ico, sub_zero, Int.toNat_of_nonneg hn0] at hmed
    change ((8 * b₀ : ℕ) : ℤ) * cnt (Ico 0 n) Med ≤ n at hmed
    push_cast at hmed
    have h7 : (b₀ : ℤ) * cnt (Ico 0 n) (fun x => ¬ Nb p V₀ 50 x) ≤ W * cnt (Ico 0 n) (Raw n (G + 10) (L G) p top) := by
      have := Nat.mul_le_mul_left b₀ (h2.trans (Nat.mul_le_mul_left _ h3))
      rw [← mul_assoc, ← hW] at this
      exact_mod_cast this
    have h8 := mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ W)
    have h9 : (b₀ : ℤ) * cnt (Ico 0 n) (fun x => ¬ V x) ≤ b₀ * (cnt (Ico 0 n) (fun x => ¬ Nb p V₀ 50 x) + cnt (Ico 0 n) Med) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (by positivity)
    have h10 : (W : ℤ) * (G + 10) ≤ W * H₁ := mul_le_mul_of_nonneg_left (by omega) (by omega)
    generalize (cnt (Ico 0 n) (Raw n (G + 10) (L G) p top) : ℤ) = r1 at *
    generalize (cnt (Ico 0 n) (fun x => p x = x + 1 ∨ p x = x - 1) : ℤ) = r2 at *
    nlinarith
  have hl : 0 < ((G + 10) * (8 * W)).toNat := by
    have : 0 < (G + 10) * (8 * (W : ℤ)) := by positivity
    omega
  obtain ⟨φ, hφ⟩ := main (l := ((G + 10) * (8 * W)).toNat) hR hGood hl (by
    rw [Int.toNat_of_nonneg (by positivity)]; change (G + 10) * (24 * W) = _; ring) (rfl : D G = k * L G) (le_max_left _ _ : (μ₀ : ℤ) ≤ μ G) hH
    (by linarith) hcnt
  refine ⟨φ, ?_⟩
  rw [cnt_ncard, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast hφ
end Pancake.Three
