import SquareNormal.Commute

/-! If `c` commutes with `t = (a * b) ^ 2`, the Cayley graph is bipartite and there is only one line, that is
`a ∈ ⟨b, c, t⟩`, we switch two `ab`-cycles of the same sign. This needs `(b * c) ^ 4 ∉ ⟨t⟩`. In the other case
`b * c` has order 4 or 8 and the theorem on powers of two applies to `b, c, a`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

lemma aux1 (x y : G) : x ^ (2 : ℤ) * y * (x ^ (2 : ℤ))⁻¹ = x * (x * y * x⁻¹) * x⁻¹ := by
  rw [zpow_two]; simp only [mul_inv_rev, mul_assoc]
lemma aux2 (x y : G) : x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by group
lemma aux3 (x y z : G) : x * z * y * (x * z)⁻¹ = x * (z * y * z⁻¹) * x⁻¹ := by group

namespace Setup
variable {a b c : G} (H : Setup a b c) {σ : G →* ℤˣ} (X : Sign a b c σ)
include H X

local notation "ρ" => b * c
local notation "t" => a * b * a * b

/-- The form of `a`, and the numbers that describe it. -/
lemma one_line [Fintype G] (haD : a ∈ D a b c) {s : ℕ} (s0 : 0 < s)
    (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) :
    ∃ m : ℤ, ∃ z ∈ Subgroup.zpowers t, a = b * ρ ^ m * z ∧ Even m ∧ ∃ h : ℕ, s = 2 * h ∧
      ∃ j : ℤ, m = h * (2 * j + 1) := by
  have σρ : σ ρ = 1 := by rw [map_mul, X.σb, X.σc]; decide
  have σt : σ t = 1 := by simp only [map_mul, X.σa, X.σb]; decide
  obtain ⟨m, z, hz, ham⟩ := H.D_form haD
  have σz : σ z = 1 := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [map_zpow, σt, one_zpow]
  have ham : a = b * ρ ^ m * z := by
    refine ham.resolve_left fun h => ?_
    have h1 := X.σa
    rw [h, map_mul, map_zpow, σρ, one_zpow, one_mul, σz] at h1
    exact absurd h1 (by decide)
  have hsm : ¬ (s : ℤ) ∣ m := by
    intro h
    have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ H.bE ((hs m).2 h)) (H.zE hz)
    rw [← ham] at h1
    exact H.aE h1
  -- `a * b` is a power of `ρ` modulo the powers of `t`
  have hρb : ∀ k : ℤ, ρ ^ k * b = b * ρ ^ (-k) := by
    intro k
    have h1 : b * ρ * b⁻¹ = ρ⁻¹ := by
      rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
    have h2 : b * ρ ^ (-k) * b⁻¹ = ρ ^ k := by rw [← conj_zpow, h1, inv_zpow, zpow_neg, inv_inv]
    rw [← h2, inv_mul_cancel_right]
  obtain ⟨z1, hz1, e1⟩ := H.z_swap hz b
  have hab : a * b = ρ ^ (-m) * z1 := by
    nth_rw 1 [ham]
    have := hρb (-m)
    rw [neg_neg] at this
    rw [mul_assoc, e1, ← mul_assoc, ← this, H.rbb]
  have h2m : (s : ℤ) ∣ 2 * m := by
    rw [← dvd_neg, ← hs]
    obtain ⟨z2, hz2, e2⟩ := H.z_swap hz1 (ρ ^ (-m))
    have h1 : t = ρ ^ (-(2 * m)) * (z2 * z1) := by
      calc t = (a * b) * (a * b) := by simp only [mul_assoc]
        _ = ρ ^ (-m) * (z1 * ρ ^ (-m)) * z1 := by rw [hab]; simp only [mul_assoc]
        _ = _ := by
          rw [e2, show -(2 * m) = -m + -m by ring, zpow_add]; simp only [mul_assoc]
    have h2 : ρ ^ (-(2 * m)) = t * (z2 * z1)⁻¹ := eq_mul_inv_of_mul_eq h1.symm
    rw [h2]
    exact H.zE (Subgroup.mul_mem _ (Subgroup.mem_zpowers _)
      (Subgroup.inv_mem _ (Subgroup.mul_mem _ hz2 hz1)))
  -- `m` is even, because `ρ` inverts `t` and `a * b` does not
  have hme : Even m := by
    by_contra hmo
    rw [Int.not_even_iff_odd] at hmo
    have h1 : ρ * t * ρ⁻¹ = t⁻¹ := by rw [aux3, X.ct, H.btb]
    have h2 : ∀ k : ℤ, ρ ^ (2 * k) * t * (ρ ^ (2 * k))⁻¹ = t := by
      have h3 : ρ ^ (2 : ℤ) * t * (ρ ^ (2 : ℤ))⁻¹ = t := by rw [aux1, h1, aux2, h1, inv_inv]
      have h4 : Commute (ρ ^ (2 : ℤ)) t := mul_inv_eq_iff_eq_mul.1 h3
      intro k
      rw [zpow_mul, mul_inv_eq_iff_eq_mul]
      exact (h4.zpow_left k).eq
    obtain ⟨k, hk⟩ := hmo
    have h3 : a * b * t * (a * b)⁻¹ = t := by group
    have hzt : z1 * t * z1⁻¹ = t := by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz1
      rw [((Commute.refl t).zpow_left i).eq, mul_inv_cancel_right]
    have key : ∀ y, a * b * y * (a * b)⁻¹ = ρ ^ (-m) * (z1 * y * z1⁻¹) * (ρ ^ (-m))⁻¹ := by
      intro y; rw [hab, aux3]
    have h4 : a * b * t * (a * b)⁻¹ = t⁻¹ := by
      rw [key, hzt, hk, show -(2 * k + 1) = 2 * (-k - 1) + 1 by ring, zpow_add_one, aux3, h1, aux2, h2]
    rw [h3] at h4
    exact H.t_ne_inv X h4
  refine ⟨m, z, hz, ham, hme, ?_⟩
  -- `s` divides `2 * m` but not `m`
  obtain ⟨q, hq⟩ := h2m
  rcases Nat.even_or_odd' s with ⟨h, rfl | rfl⟩
  · refine ⟨h, rfl, ?_⟩
    push_cast at hq hsm
    rcases Int.even_or_odd' q with ⟨j, rfl | rfl⟩
    · exact absurd ⟨j, by linarith⟩ hsm
    · exact ⟨j, by linarith⟩
  · exfalso
    push_cast at hq hsm
    rcases Int.even_or_odd' q with ⟨j, rfl | rfl⟩
    · exact hsm ⟨j, by linarith⟩
    · have : (2 : ℤ) * (m - (2 * h * j + h + j)) = 1 := by linarith
      omega

/-- `ρ ^ 2` commutes with `t`. -/
lemma ρ2_t : Commute (ρ ^ (2 : ℤ)) t := by
  have h1 : ρ * t * ρ⁻¹ = t⁻¹ := by rw [aux3, X.ct, H.btb]
  exact mul_inv_eq_iff_eq_mul.1 (by rw [aux1, h1, aux2, h1, inv_inv])

/-- The case `s = 4`: then `b * c` has order dividing 8, and the theorem on powers of two applies. -/
lemma ham_four [Fintype G] {s : ℕ} (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) (h4 : s = 4) {m : ℤ} {z : G}
    (hz : z ∈ Subgroup.zpowers t) (ham : a = b * ρ ^ m * z) : Ham a b c := by
  have hab : a ≠ b := fun h => H.aE (by rw [h]; exact Subgroup.subset_closure (by simp))
  have o2 : ∀ {x : G}, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun {x} h1 h2 =>
    orderOf_eq_prime (by rw [pow_two]; exact h1) h2
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  have h8 : ρ ^ 8 = 1 := by
    have h1 : c * ρ * c⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.rcc]
    have h2 : c * t ^ i₀ * c⁻¹ = t ^ i₀ := by rw [← conj_zpow, X.ct]
    rw [← hi₀, ← conj_zpow, h1, inv_zpow, h4] at h2
    have h3 : ρ ^ (8 : ℤ) = 1 := by
      calc ρ ^ (8 : ℤ) = ρ ^ ((4 : ℕ) : ℤ) * ρ ^ ((4 : ℕ) : ℤ) := by rw [← zpow_add]; norm_num
        _ = (ρ ^ ((4 : ℕ) : ℤ))⁻¹ * ρ ^ ((4 : ℕ) : ℤ) := by rw [h2]
        _ = 1 := inv_mul_cancel _
    exact_mod_cast h3
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one h8 : orderOf ρ ∣ 2 ^ 3)
  have hN : a * ρ ^ 2 * a ∈ Subgroup.zpowers (ρ ^ 2) := by
    have hbρ : b * ρ * b⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
    have h1 : Commute (ρ ^ (2 : ℤ)) z := by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      exact (H.ρ2_t X).zpow_right i
    have h2 : a * ρ ^ (2 : ℤ) * a⁻¹ = (ρ ^ (2 : ℤ))⁻¹ := by
      calc a * ρ ^ (2 : ℤ) * a⁻¹ = b * ρ ^ m * z * ρ ^ (2 : ℤ) * (b * ρ ^ m * z)⁻¹ := by rw [← ham]
        _ = b * ρ ^ m * (z * ρ ^ (2 : ℤ) * z⁻¹) * (b * ρ ^ m)⁻¹ := aux3 _ _ _
        _ = b * (ρ ^ m * ρ ^ (2 : ℤ) * (ρ ^ m)⁻¹) * b⁻¹ := by rw [← h1.eq, mul_inv_cancel_right, aux3]
        _ = b * ρ ^ (2 : ℤ) * b⁻¹ := by rw [← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]
        _ = _ := by rw [← conj_zpow, hbρ, inv_zpow]
    rw [H.ai] at h2
    rw [← zpow_ofNat, h2]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  have hset : ({b, c, a} : Set G) = {a, b, c} := by ext x; simp; tauto
  have := hamilton_power_of_two b c a (o2 H.bb H.b1) (o2 H.cc H.c1) (o2 H.aa H.a1) H.hbc hab.symm
    (by rw [hset]; exact H.gen) hk hN
  rwa [hset] at this

/-- The case `s ≥ 8`: two switched `ab`-cycles. -/
lemma ham_two [Fintype G] (haD : a ∈ D a b c) {s : ℕ}
    (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {m : ℤ} {z : G} (hz : z ∈ Subgroup.zpowers t)
    (ham : a = b * ρ ^ m * z) {h : ℕ} (hsh : s = 2 * h) (h4 : 4 ≤ h) {j : ℤ} (hm : m = h * (2 * j + 1)) :
    Ham a b c := by
  have nd : ∀ x : ℤ, 0 < x → x < s → ¬ (s : ℤ) ∣ x := fun x h0 h1 h2 => by
    have := Int.le_of_dvd h0 h2; omega
  have dm : ∀ x : ℤ, (s : ℤ) ∣ m + x ↔ (s : ℤ) ∣ h + x := by
    intro x
    have : m + x = (s : ℤ) * j + (h + x) := by rw [hm, hsh]; push_cast; ring
    rw [this, Int.dvd_add_right (dvd_mul_right _ _)]
  let g : ℕ → G := fun i => ρ ^ (2 * (i : ℤ))
  have mem1 : ∀ k l : ℤ, (ρ ^ k)⁻¹ * ρ ^ l ∈ E a b ↔ (s : ℤ) ∣ l - k := by
    intro k l; rw [← zpow_neg, ← zpow_add, hs, neg_add_eq_sub]
  have mem2 : ∀ k l : ℤ, (ρ ^ k * a)⁻¹ * ρ ^ l ∈ E a b ↔ (s : ℤ) ∣ h + (l - k) := by
    intro k l
    obtain ⟨z', hz', e⟩ := H.z_swap hz (ρ ^ (l - k))
    have : (ρ ^ k * a)⁻¹ * ρ ^ l = b * ρ ^ (m + (l - k)) * z' := by
      calc (ρ ^ k * a)⁻¹ * ρ ^ l = a⁻¹ * ρ ^ (l - k) := by
            rw [mul_inv_rev, mul_assoc, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
        _ = b * ρ ^ m * z * ρ ^ (l - k) := by rw [H.ai, ← ham]
        _ = _ := by rw [mul_assoc, e, ← mul_assoc, mul_assoc b, ← zpow_add]
    rw [this, H.E_r (H.zE hz'), Subgroup.mul_mem_cancel_left _ H.bE, hs, dm]
  have S : Simple a b (range 2) g := by
    intro i hi k hk hik
    rw [mem_range] at hi hk
    by_contra hne
    simp only [g, mem1, mem2] at hik
    have h1 : (i = 0 ∧ k = 1) ∨ (i = 1 ∧ k = 0) := by omega
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hik with h1 | h1
    · exact nd 2 (by norm_num) (by omega) (by simpa using h1)
    · exact nd (h + 2) (by omega) (by omega) (by simpa using h1)
    · refine nd 2 (by norm_num) (by omega) ?_
      have := dvd_neg.2 h1; simpa using this
    · exact nd (h - 2) (by omega) (by omega) (by simpa [sub_eq_add_neg] using h1)
  have T0 : ∀ l : ℤ, Tog a b (range 2) g (ρ ^ l) →
      (s : ℤ) ∣ l ∨ (s : ℤ) ∣ h + l ∨ (s : ℤ) ∣ l - 2 ∨ (s : ℤ) ∣ h + (l - 2) := by
    rintro l ⟨i, hi, hT⟩
    rw [mem_range] at hi
    simp only [g, mem1, mem2] at hT
    interval_cases i
    · rcases hT with h1 | h1
      exacts [Or.inl (by simpa using h1), Or.inr (Or.inl (by simpa using h1))]
    · rcases hT with h1 | h1
      exacts [Or.inr (Or.inr (Or.inl (by simpa using h1))), Or.inr (Or.inr (Or.inr (by simpa using h1)))]
  have T1 : ∀ l : ℤ, 0 < l → l ≠ 2 → l ≠ h → l ≠ h + 2 → l < s → ¬ Tog a b (range 2) g (ρ ^ l) := by
    intro l h0 h2 h3 h5 h6 hT
    have neg : ∀ x : ℤ, -s < x → x < s → x ≠ 0 → ¬ (s : ℤ) ∣ x := by
      intro x h7 h8 h9 h10
      rcases lt_or_gt_of_ne h9 with h11 | h11
      · exact nd (-x) (by omega) (by omega) (dvd_neg.2 h10)
      · exact nd x h11 h8 h10
    rcases T0 l hT with h7 | h7 | h7 | h7
    · exact nd l h0 h6 h7
    · refine neg (h + l - s) (by omega) (by omega) (by omega) ?_
      exact dvd_sub h7 (dvd_refl _)
    · exact neg _ (by omega) (by omega) (by omega) h7
    · refine neg (h + (l - 2) - s) (by omega) (by omega) (by omega) ?_
      exact dvd_sub h7 (dvd_refl _)
  have hDtop : D a b c = ⊤ := by
    refine top_unique ?_
    rw [← H.gen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [haD, H.bD, H.cD]
  have hn : Fintype.card (Line a b c) = 1 := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hDtop, Subgroup.index_top]
  obtain ⟨z1, hz1, e1⟩ : ∃ z1 ∈ Subgroup.zpowers t, a * b = ρ ^ (-m) * z1 := by
    obtain ⟨z1, hz1, e1⟩ := H.z_swap hz b
    refine ⟨z1, hz1, ?_⟩
    have hbρ : b * ρ * b⁻¹ = ρ⁻¹ := by rw [mul_inv_rev, H.bi, H.ci, ← mul_assoc, H.bb, one_mul]
    have h2 : b * ρ ^ m * b⁻¹ = ρ ^ (-m) := by rw [← conj_zpow, hbρ, inv_zpow, zpow_neg]
    nth_rw 1 [ham]
    rw [mul_assoc, e1, ← mul_assoc, ← h2, H.bi]
  refine H.ham_of_conn (range 2) g (H.conn (fun f hf ft => ?_) fun p hp hpo f hf ft => ?_)
  · -- one cycle modulo the powers of `t`
    obtain ⟨j1, j2, -⟩ := H.jumps S f hf ft
    have fz : ∀ y ∈ Subgroup.zpowers t, ∀ u, f (u * y) = f u := by
      intro y hy
      rw [Subgroup.zpowers_eq_closure] at hy
      induction hy using Subgroup.closure_induction with
      | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact ft
      | one => intro u; rw [mul_one]
      | mul x y _ _ h1 h2 => intro u; rw [← mul_assoc, h2, h1]
      | inv x _ h1 => intro u; rw [← h1, inv_mul_cancel_right]
    set F : ℤ → ZMod 2 := fun k => f (ρ ^ k) with hF
    have Fs : ∀ k q : ℤ, F (k + s * q) = F k := by
      intro k q
      simp only [hF]
      rw [zpow_add, zpow_mul]
      obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
      rw [hi₀]
      exact fz _ (Subgroup.zpow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) _) _
    have Fb : ∀ k : ℤ, f (ρ ^ k * b) = F (k + 1) := by
      intro k; simp only [hF]; rw [zpow_add_one, ← mul_assoc, hf.kc]
    have Fn : ∀ l : ℤ, 0 < l → l ≠ 2 → l ≠ h → l ≠ h + 2 → l < s → F (l + 1) = F l := by
      intro l h0 h2 h3 h5 h6
      rw [← Fb]; exact hf.kb _ (T1 l h0 h2 h3 h5 h6)
    have hgT : ∀ i, i < 2 → Tog a b (range 2) g (g i) := fun i hi => H.tog_g (mem_range.2 hi)
    -- crossing a switched cycle
    have cross : ∀ k : ℤ, Tog a b (range 2) g (ρ ^ k) →
        F (k + h) = F (k + 1) ∧ F (k + h + 1) - F (k + h) = F (k + 1) - F k := by
      intro k hk
      have e2 : ρ ^ k * a * b = ρ ^ (k - m) * z1 := by
        rw [mul_assoc, e1, ← mul_assoc, ← zpow_add, sub_eq_add_neg]
      have e3 : ∀ x : ℤ, F (k - m + x) = F (k + h + x) := by
        intro x
        have : k - m + x = k + h + x + s * (-(j + 1)) := by rw [hm, hsh]; push_cast; ring
        rw [this, Fs]
      have h1 : f (ρ ^ k * a * b) = f (ρ ^ k * b) := by
        have := j1 _ hk
        rwa [hf.ka _ hk, sub_left_inj] at this
      have h2 : F (k + h) = F (k + 1) := by
        have := e3 0
        rw [add_zero, add_zero] at this
        rw [← this, ← Fb, ← h1, e2, fz _ hz1]
      refine ⟨h2, ?_⟩
      have h3 : f (ρ ^ (k - m) * b) - f (ρ ^ (k - m)) = f (ρ ^ k * b) - f (ρ ^ k) := by
        have h4 := j2 _ (H.zE hz1) (ρ ^ (k - m))
        rw [← h4, ← e2, j2 b H.bE, j1 _ hk]
      have h5 := e3 0
      rw [add_zero, add_zero] at h5
      rw [Fb, Fb, e3 1] at h3
      rw [← h5]; exact h3
    have g0 : g 0 = ρ ^ (0 : ℤ) := by simp [g]
    have g1 : g 1 = ρ ^ (2 : ℤ) := by simp [g]
    obtain ⟨c1, c2⟩ := cross 0 (g0 ▸ hgT 0 (by norm_num))
    obtain ⟨c3, -⟩ := cross 2 (g1 ▸ hgT 1 (by norm_num))
    have run : ∀ n : ℕ, (n : ℤ) + 3 ≤ h → F (n + 3) = F 3 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        push_cast at hn ⊢
        rw [show (n : ℤ) + 1 + 3 = n + 3 + 1 by ring,
          Fn _ (by omega) (by omega) (by omega) (by omega) (by omega), ih (by omega)]
    have r1 : F h = F 3 := by
      have := run (h - 3) (by omega)
      rwa [show ((h - 3 : ℕ) : ℤ) + 3 = h by omega] at this
    have r2 : F 2 = F 1 := Fn 1 (by norm_num) (by norm_num) (by omega) (by omega) (by omega)
    have r3 : F (h + 1 + 1) = F (h + 1) := Fn (h + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [zero_add, zero_add] at c1 c2
    have q1 : F 3 = F 2 := by rw [← r1, c1, r2]
    have q2 : F 1 = F 0 := by
      have h1 : F (h + 1) = F 3 := by
        rw [← r3, show (h : ℤ) + 1 + 1 = 2 + h by ring, c3]; norm_num
      rw [h1, r1, sub_self] at c2
      exact (sub_eq_zero.1 c2.symm)
    have J0 : ∀ i ∈ range 2, f (g i * b) - f (g i) = 0 := by
      intro i hi
      rw [mem_range] at hi
      interval_cases i
      · rw [g0, Fb]; simp only [zero_add]; exact sub_eq_zero.2 q2
      · rw [g1, Fb]; exact sub_eq_zero.2 (by rw [show (2 : ℤ) + 1 = 3 by norm_num]; exact q1)
    have fD := H.const_line S f hf ft J0
    intro u v
    have := fD (u⁻¹ * v) (by rw [hDtop]; exact Subgroup.mem_top _) u
    rw [mul_inv_cancel_left] at this
    exact this.symm
  · by_cases hp2 : p = 2
    · subst hp2
      refine H.tree_two S ?_ hpo f hf ft
      rw [hn, card_range]; decide
    · have h1 := H.sum_eq_zero_mod X S hp hp2 hpo f hf ft
      have P0 : Plus a b σ (1 : G) := by unfold Plus; simp
      have P1 : Plus a b σ (ρ ^ (2 : ℤ)) := by
        have : ρ ^ (2 : ℤ) = 1 * b * c * b * c := by rw [zpow_two]; simp only [mul_assoc, one_mul]
        rw [this, H.plus_c X, H.plus_b X, H.plus_c X, H.plus_b X, not_not]; exact P0
      rw [sum_range_succ, sum_range_one] at h1
      simp only [g, Nat.cast_zero, mul_zero, zpow_zero, Nat.cast_one, mul_one, P0, P1, ite_true] at h1
      have h2 := Int.le_of_dvd (by norm_num) h1
      have h3 := hp.two_le
      omega

/-- The theorem if `a ∈ ⟨b, c, t⟩`. -/
theorem ham_of_mem [Fintype G] (haD : a ∈ D a b c) : Ham a b c := by
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨m, z, hz, ham, hme, h, hsh, j, hm⟩ := H.one_line X haD s0 hs
  have hhe : Even (h : ℤ) := by
    rw [hm, Int.even_mul] at hme
    exact hme.resolve_right (by rw [Int.not_even_iff_odd]; exact ⟨j, rfl⟩)
  rw [Int.even_coe_nat] at hhe
  obtain ⟨q, hq⟩ := hhe
  by_cases h4 : 4 ≤ h
  · exact H.ham_two X haD hs hz ham hsh h4 hm
  · exact H.ham_four X hs (by omega) hz ham

end Setup
end SquareNormal
