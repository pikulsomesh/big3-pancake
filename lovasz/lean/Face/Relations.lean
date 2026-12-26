import Face.Main
import NoShort.LoopQuot
import Order4.Main

/-! From "no short extra relations" to the conditions (P1), (P2), (P3) of Theorem M
(`lovasz/FACE.md`, section 2). The triangle group is `NoShort.Tri m l`. -/

open Real

namespace NoShort.Data

variable {m l : ℕ} (d : Data m l)

/-- The angle between the edge `a` and the mirror of `c` is at most `π/m`. -/
lemma exists_angle (hm : 3 ≤ m) : ∃ r A : ℝ, d.x = r * cos A ∧ d.q = r * sin A ∧
    r ^ 2 = d.n₀ ^ 2 + 1 ∧ 0 ≤ A ∧ A ≤ π / m := by
  let N : ℂ := ⟨d.x, d.q⟩
  have h1 : ‖N‖ * cos N.arg = d.x := Complex.norm_mul_cos_arg N
  have h2 : ‖N‖ * sin N.arg = d.q := Complex.norm_mul_sin_arg N
  have h0 : 0 ≤ N.arg := Complex.arg_nonneg_iff.2 d.q0.le
  have hp := pi_pos
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h3 : N.arg < π / 2 :=
    (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl d.x0))).2
  refine ⟨‖N‖, N.arg, h1.symm, h2.symm, ?_, h0, ?_⟩
  · have h4 := sin_sq_add_cos_sq N.arg
    rw [d.hn, ← h1, ← h2]
    linear_combination (-‖N‖ ^ 2) * h4
  · by_contra h
    push Not at h
    have h4 : 0 < sin (N.arg - π / m) := sin_pos_of_pos_of_lt_pi (by linarith) (by
      have : 0 < π / m := by positivity
      linarith)
    have h5 : ‖N‖ * sin (N.arg - π / m) = -1 / 2 := by
      rw [sin_sub, ← d.hC, ← d.hS]
      linear_combination d.C * h2 - d.S * h1 - d.hx
    nlinarith [norm_nonneg N]

lemma cauchy (s t X Y : ℝ) : (s * X + t * Y) ^ 2 ≤ (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) := by
  nlinarith [sq_nonneg (s * Y - t * X)]

set_option maxHeartbeats 800000 in
/-- **The counting lemma for reflections.** If `a w` and `a c (bc)ⁱ w` are both not higher than `w`,
then the two edges are next to each other. -/
lemma near_refl (hm : 3 ≤ m) {w w' : W} (hw : InCone w) {i : ℕ} (hi : i < m)
    (h1' : w'.1 = w.1) (h2' : u w' = (starRingEnd ℂ) (d.ζ ^ i * u w))
    (h1 : (R d.na w).1 ≤ w.1) (h2 : (R d.na w').1 ≤ w.1) : i = 0 ∨ i + 1 = m := by
  by_contra hne
  push Not at hne
  have hn := d.n0
  have g : ∀ v : W, v.1 = w.1 → (R d.na v).1 ≤ w.1 → w.1 * d.n₀ ≤ v.2.1 * d.x + v.2.2 * d.q := by
    intro v hv h
    have : (R d.na v).1 = v.1 - 2 * B v d.na * d.n₀ := by simp [R, na]
    rw [this, hv] at h
    have h3 : 0 ≤ B v d.na := by
      by_contra h4; push Not at h4; nlinarith
    simp only [B, na] at h3
    rw [hv] at h3; linarith
  have g1 := g w rfl h1
  have g2 := g w' h1' h2
  have hre := congrArg Complex.re h2'
  have him := congrArg Complex.im h2'
  simp only [u, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im] at hre him
  have hz : d.ζ ^ i = Complex.exp ((i * (2 * π / m) : ℝ) * Complex.I) := by
    rw [d.ζ_eq hm, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : (d.ζ ^ i).re = cos (i * (2 * π / m)) := by rw [hz, Complex.exp_ofReal_mul_I_re]
  have e2 : (d.ζ ^ i).im = sin (i * (2 * π / m)) := by rw [hz, Complex.exp_ofReal_mul_I_im]
  rw [e1, e2] at hre him
  obtain ⟨r, A, a1, a2, a3, a4, a5⟩ := d.exists_angle hm
  set θ := (i : ℝ) * (2 * π / m) with hθ
  have hp := pi_pos
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- the angle between the two edges
  have hcos : cos (θ + 2 * A) ≤ d.C ^ 2 - d.S ^ 2 := by
    have h3 : d.C ^ 2 - d.S ^ 2 = cos (2 * π / m) := by
      rw [show 2 * π / m = 2 * (π / m) by ring, cos_two_mul, ← d.hC]; linear_combination -d.hSC
    rw [h3]
    have k1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.pos_of_ne_zero hne.1
    have k2 : (i : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : i + 2 ≤ m)
    have hpos : 0 < 2 * π / m := by positivity
    have e : (m : ℝ) * (2 * π / m) = 2 * π := by field_simp
    have e' : 2 * (π / m) = 2 * π / m := by ring
    have j1 : 2 * π / m ≤ θ + 2 * A := by rw [hθ]; nlinarith
    have j2 : θ + 2 * A ≤ 2 * π - 2 * π / m := by
      have : (i + 2) * (2 * π / m) ≤ m * (2 * π / m) := mul_le_mul_of_nonneg_right k2 hpos.le
      rw [hθ]; linarith
    by_cases h : θ + 2 * A ≤ π
    · exact cos_le_cos_of_nonneg_of_le_pi hpos.le h j1
    · rw [← cos_two_pi_sub]
      push Not at h
      exact cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith) (by linarith)
  have hex : cos θ * (d.x ^ 2 - d.q ^ 2) - 2 * sin θ * d.x * d.q = r ^ 2 * cos (θ + 2 * A) := by
    rw [cos_add, cos_two_mul, sin_two_mul, a1, a2]
    linear_combination (-(r ^ 2) * cos θ) * sin_sq_add_cos_sq A
  have hun := sin_sq_add_cos_sq θ
  obtain ⟨hw1, hw2⟩ := hw
  rw [hre, him] at g2
  set α := cos θ
  set β := sin θ
  set s := w.2.1
  set t := w.2.2
  set x := d.x
  set q := d.q
  set X := x * (1 + α) - q * β with hX
  set Y := q * (1 - α) - x * β with hY
  have g3 : 2 * (w.1 * d.n₀) ≤ s * X + t * Y := by rw [hX, hY]; linarith
  have g4 : (s * X + t * Y) ^ 2 ≤ (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) :=
    cauchy _ _ _ _
  have g5 : X ^ 2 + Y ^ 2 = 2 * (d.n₀ ^ 2 + 1) + 2 * (r ^ 2 * cos (θ + 2 * A)) := by
    rw [hX, hY, ← hex]
    linear_combination (x ^ 2 + q ^ 2) * hun - 2 * d.hn
  have g6 : X ^ 2 + Y ^ 2 ≤ 4 * d.n₀ ^ 2 := by
    have h3 : r ^ 2 * cos (θ + 2 * A) ≤ r ^ 2 * (d.C ^ 2 - d.S ^ 2) :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    have h4 := d.key
    have h5 : d.n₀ ^ 2 * (d.S ^ 2 + d.C ^ 2) = d.n₀ ^ 2 := by rw [d.hSC, mul_one]
    have h6 := d.hSC
    rw [a3] at h3 g5
    rw [g5]; nlinarith
  have g7 : (2 * (w.1 * d.n₀)) ^ 2 ≤ (s * X + t * Y) ^ 2 :=
    pow_le_pow_left₀ (by positivity) g3 2
  have g8 : (s ^ 2 + t ^ 2) * (X ^ 2 + Y ^ 2) ≤ (s ^ 2 + t ^ 2) * (4 * d.n₀ ^ 2) :=
    mul_le_mul_of_nonneg_left g6 (by positivity)
  have g9 : (s ^ 2 + t ^ 2) * (4 * d.n₀ ^ 2) < w.1 ^ 2 * (4 * d.n₀ ^ 2) :=
    mul_lt_mul_of_pos_right hw2 (by positivity)
  have e : (2 * (w.1 * d.n₀)) ^ 2 = w.1 ^ 2 * (4 * d.n₀ ^ 2) := by ring
  rw [e] at g7
  exact absurd (g7.trans (g4.trans g8)) (not_le.2 g9)

end NoShort.Data

namespace NoShort

section Tri
variable {m l : ℕ}

local notation "a'" => ta m l
local notation "b'" => tb m l
local notation "c'" => tc m l
local notation "DT" => Subgroup.closure {tb m l, tc m l}
local notation "ET" => Subgroup.closure {ta m l, tc m l}

/-- An element of `⟨a, c⟩` is a product with at most `l/2` letters `a`. -/
lemma Al_half (hl : 4 ≤ l) {x : Tri m l} (hx : x ∈ ET) : x ∈ Al m l (l / 2) := by
  have hpow : ∀ k, (a' * c') ^ k ∈ Al m l k := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact Al_D (Subgroup.one_mem _)
    | succ k ih =>
      rw [pow_succ]
      exact Al_mul ih (Al_mul Al_a (Al_D cD))
  have key : ∀ k < l, (a' * c') ^ k ∈ Al m l (l / 2) := by
    intro k hk
    by_cases h : k ≤ l / 2
    · exact Al_mono h (hpow k)
    · have h1 : (a' * c') ^ k = ((a' * c') ^ (l - k))⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_add, show k + (l - k) = l by omega]; exact tac
      rw [h1]
      exact Al_mono (by omega) (Al_inv (hpow (l - k)))
  obtain ⟨k, hk, rfl | rfl⟩ := (mem_dih ta2 tc2 (by omega) tac).1 hx
  · exact key k hk
  · exact Al_mul (key k hk) (Al_D cD)

variable (d : Data m l) (hm : 5 ≤ m) (hl : 4 ≤ l)
include d hm hl

/-- An edge between two points of the face `⟨a, c⟩` is an edge of the face. -/
lemma edge_face {x x' δ δ' : Tri m l} (hx : x ∈ ET) (hx' : x' ∈ ET) (hδ : δ ∈ DT) (hδ' : δ' ∈ DT)
    (h : x * δ * a' = x' * δ') : δ = 1 ∨ δ = c' := by
  have G := tri_geo d (show 3 ≤ m by omega) hl
  refine G.nearE (by omega) hx hδ ?_
  rw [h, G.hD hδ', G.hE x' hx']

/-- **A point outside the face `⟨a, c⟩` is on at most one triple that meets the face.** -/
lemma two_edges {x x' δ δ' ε : Tri m l} (hx : x ∈ ET) (hx' : x' ∈ ET) (hδ : δ ∈ DT) (hδ' : δ' ∈ DT)
    (hε : ε ∈ DT) (h : x * δ * a' * ε * a' = x' * δ') : (δ = 1 ∨ δ = c') ∨ ε = 1 ∨ ε = b' := by
  have hm3 : 3 ≤ m := by omega
  have G := tri_geo d hm3 hl
  by_contra hn
  push Not at hn
  obtain ⟨⟨n1, n2⟩, n3, n4⟩ := hn
  set w := x * δ * a' with hw
  have hwa : w * a' = x * δ := by rw [hw, mul_assoc, ta2, mul_one]
  have h1 : ht d hm3 hl (w * a') = ht d hm3 hl 1 := by rw [hwa, G.hD hδ, G.hE x hx]
  have h2 : ht d hm3 hl (w * ε * a') = ht d hm3 hl 1 := by rw [h, G.hD hδ', G.hE x' hx']
  have h0 : ht d hm3 hl 1 ≤ ht d hm3 hl w := by
    by_contra h3
    push Not at h3
    rcases G.nearE (by omega) hx hδ h3.le with h4 | h4
    exacts [n1 h4, n2 h4]
  obtain ⟨i, hi, rfl | rfl⟩ := (G.dih (by omega)).1 hε
  · have := G.near w i hi 0 (by omega) (by rw [h2]; exact h0) (by simpa using (h1.trans_le h0))
    rw [this, pow_zero] at n3
    exact n3 rfl
  · -- the two edges are next to each other
    have hinv : (c' * (b' * c') ^ i)⁻¹ = c' * (b' * c') ^ i := by
      have := HardCase.conj_zpow_right (tb2 (m := m) (l := l)) tc2 (i : ℤ)
      rw [zpow_natCast, zpow_neg, zpow_natCast] at this
      rw [mul_inv_rev, ← this, c_inv, mul_assoc, tc2, mul_one]
    set v := rho d hm3 hl w⁻¹ d.ξ with hv
    have e1 : ht d hm3 hl w = v.1 := rfl
    have e2 : ht d hm3 hl (w * a') = (R d.na v).1 := by
      unfold ht; rw [ht_mul d hm3 hl _ _ ta2, rho_a]; rfl
    set v' := rho d hm3 hl (c' * (b' * c') ^ i) v with hv'
    have e3 : ht d hm3 hl (w * (c' * (b' * c') ^ i) * a') = (R d.na v').1 := by
      unfold ht
      rw [ht_mul d hm3 hl _ _ ta2, rho_a, mul_inv_rev, hinv, map_mul]; rfl
    have e4 : v' = R Data.nc (rho d hm3 hl ((b' * c') ^ i) v) := by
      rw [hv', map_mul, rho_c]; rfl
    obtain ⟨r1, r2⟩ := rho_bc d hm3 hl i v
    rcases d.near_refl hm3 (cone_rho d hm3 hl w) hi (w' := v') (by rw [e4, Data.h_c, r2])
      (by rw [e4, Data.u_c, r1]) (by rw [← e1, ← e2, h1]; exact h0)
      (by rw [← e1, ← e3, h2]; exact h0) with h3 | h3
    · -- two faces with two common points
      rw [h3, pow_zero, mul_one] at h
      have aca : a' * c' * a' ∈ ET :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ aE cE) aE
      have h4 : δ * (a' * c' * a') = x⁻¹ * x' * δ' := by
        rw [mul_assoc x⁻¹, ← h, hw]; group
      have h5 : SP (δ * (a' * c' * a')) (x⁻¹ * x') := by
        unfold SP
        rw [h4, mul_inv_rev, inv_mul_cancel_right]
        exact Subgroup.inv_mem _ hδ'
      rcases two_faces d hm hl hδ aca (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hx')
        (fun h6 => aca_nD d hm hl (by
          have : a' * c' * a' = δ⁻¹ * (x⁻¹ * x' * δ') := by rw [← h4, inv_mul_cancel_left]
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hδ) (Subgroup.mul_mem _ h6 hδ'))) h5 with
        h7 | h7
      exacts [n1 h7, n2 h7]
    · apply n4
      rw [show i = m - 1 by omega, ← cb_pow hm, ← mul_assoc, tc2, one_mul]

end Tri

end NoShort
