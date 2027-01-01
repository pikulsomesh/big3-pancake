import SquareNormal.Flat

/-! The fifth theorem for `a * b` of even order: `c` inverts `(a * b) ^ 2`, the order of `(a * b) ^ 2` is a power of an
odd prime, and `(a * c) ^ 2` is a power of `(a * b) ^ 2`. Nothing is assumed about the order of `b * c`. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Dih
variable {a b c t : G} {j i₀ : ℤ} {μ k : ℕ}

/-- If neither short word works for the prime `p = 2 i + 3`, the numbers have the form that the word with detours needs. -/
lemma numbers {i : ℕ} (hr : (2 * i + 3 : ℤ) ∣ 2 * i₀ + μ * (1 + j)) (h1 : (2 * i + 3 : ℤ) ∣ μ * (1 + j) - 1)
    (h2 : (2 * i + 3 : ℤ) ∣ (μ - 1) * (1 + j) + 1) :
    ∃ (m : ℕ) (j₁ i₁ : ℤ), j = 1 + (2 * i + 3) * j₁ ∧ i₀ = i + 1 + (2 * i + 3) * i₁ ∧ μ = i + 2 + (2 * i + 3) * m := by
  obtain ⟨j₁, hj⟩ : (2 * i + 3 : ℤ) ∣ j - 1 := by
    have := dvd_sub h1 h2
    rwa [show (μ : ℤ) * (1 + j) - 1 - ((μ - 1) * (1 + j) + 1) = j - 1 by ring] at this
  have hj' : j = 1 + (2 * i + 3) * j₁ := by linarith
  obtain ⟨q, hq⟩ : (2 * i + 3 : ℤ) ∣ 2 * μ - 1 := by
    have := dvd_sub h1 (Dvd.intro (μ * j₁) rfl : (2 * i + 3 : ℤ) ∣ (2 * i + 3) * (μ * j₁))
    rwa [hj', show (μ : ℤ) * (1 + (1 + (2 * i + 3) * j₁)) - 1 - (2 * i + 3) * (μ * j₁) = 2 * μ - 1 by ring] at this
  obtain ⟨r, hr⟩ : (2 * i + 3 : ℤ) ∣ 2 * i₀ + 1 := by
    have := dvd_sub hr h1
    rwa [show 2 * i₀ + μ * (1 + j) - (μ * (1 + j) - 1) = 2 * i₀ + 1 by ring] at this
  have odd : ∀ x y : ℤ, 2 * x + 1 = (2 * i + 3) * y → ∃ z, y = 2 * z + 1 := by
    intro x y h
    rcases Int.even_or_odd' y with ⟨z, hz | hz⟩
    · rw [hz] at h
      have : 2 * ((2 * i + 3) * z - x) = 1 := by linarith
      omega
    · exact ⟨z, hz⟩
  obtain ⟨m, rfl⟩ := odd (μ - 1) q (by linarith)
  obtain ⟨i₁, rfl⟩ := odd i₀ r hr
  have hm : (μ : ℤ) = i + 2 + (2 * i + 3) * m := by linarith
  have hm0 : 0 ≤ m := by
    by_contra h
    have : (2 * i + 3 : ℤ) * m ≤ (2 * i + 3) * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  refine ⟨m.toNat, j₁, i₁, hj', by linarith, ?_⟩
  have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0
  have h : (μ : ℤ) = ((i + 2 + (2 * i + 3) * m.toNat : ℕ) : ℤ) := by push_cast; rw [this]; exact hm
  exact_mod_cast h

/-- The order of `t` is a power of an odd prime. -/
theorem ham [Fintype G] (H : Dih a b c t j i₀ μ k) {p y : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hk : k = p ^ (y + 1)) :
    Ham a b c := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have cop : ∀ (x : ℤ) (n : ℕ), ¬ (p : ℤ) ∣ x → IsCoprime x ((p ^ n : ℕ) : ℤ) := by
    intro x n h
    rw [Nat.cast_pow]
    exact ((hpz.coprime_iff_not_dvd.2 h).symm).pow_right
  by_cases h1 : (p : ℤ) ∣ μ * (1 + j) - 1
  swap
  · exact H.ham_b (by rw [hk]; exact cop _ _ h1)
  by_cases h3 : (p : ℤ) ∣ (μ - 1) * (1 + j) + 1
  swap
  · exact H.ham_c (by rw [hk]; exact cop _ _ h3)
  obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 3 := by
    have h4 := hp.two_le
    rcases hp.eq_two_or_odd' with h5 | ⟨z, hz⟩
    · exact absurd h5 h2
    · exact ⟨z - 1, by omega⟩
  have hpk : ((2 * i + 3 : ℕ) : ℤ) ∣ k := by rw [hk, pow_succ]; push_cast; exact Dvd.intro_left _ rfl
  have hr : ((2 * i + 3 : ℕ) : ℤ) ∣ 2 * i₀ + μ * (1 + j) := by
    refine hpk.trans ?_
    rw [← H.o, orderOf_dvd_iff_zpow_eq_one]; exact H.rel
  push_cast at h1 h3 hr
  obtain ⟨m, j₁, i₁, hj, hi, hμ⟩ := numbers hr h1 h3
  have hK : k = (2 * i + 3) * (2 * i + 3) ^ y := by rw [hk, pow_succ]; ring
  -- the word with detours works if `p` does not divide `1 + j₁`, or if `k = p`
  have main : ∀ {a b c t : G} {j i₀ j₁ i₁ : ℤ}, Dih a b c t j i₀ μ k → j = 1 + (2 * i + 3) * j₁ →
      i₀ = i + 1 + (2 * i + 3) * i₁ → (y = 0 ∨ ¬ ((2 * i + 3 : ℕ) : ℤ) ∣ 1 + j₁) → Ham a b c := by
    intro a b c t j i₀ j₁ i₁ H hj hi h
    refine H.ham_detour hj hi hμ hK ?_
    rcases h with rfl | h
    · rw [pow_zero, Nat.cast_one]; exact isCoprime_one_right
    · refine cop _ _ fun h4 => h ?_
      have h5 := dvd_sub h4 (Dvd.intro (m * (2 + (2 * i + 3) * j₁)) rfl :
        ((2 * i + 3 : ℕ) : ℤ) ∣ ((2 * i + 3 : ℕ) : ℤ) * (m * (2 + (2 * i + 3) * j₁)))
      push_cast at h5 ⊢
      rwa [show 1 + j₁ + (2 * (i : ℤ) + 3) * m * (2 + (2 * i + 3) * j₁) - (2 * i + 3) * (m * (2 + (2 * i + 3) * j₁)) =
        1 + j₁ by ring] at h5
  by_cases h4 : y = 0 ∨ ¬ ((2 * i + 3 : ℕ) : ℤ) ∣ 1 + j₁
  · exact main H hj hi h4
  -- otherwise exchange `b` and `c`
  rw [not_or, not_not] at h4
  obtain ⟨hy, h4⟩ := h4
  obtain ⟨y, rfl⟩ : ∃ z, y = z + 1 := ⟨y - 1, by omega⟩
  have hjp : ¬ ((2 * i + 3 : ℕ) : ℤ) ∣ j := by
    intro h5
    have h6 : ((2 * i + 3 : ℕ) : ℤ) ∣ 1 := by
      have := dvd_sub h5 (Dvd.intro j₁ rfl : ((2 * i + 3 : ℕ) : ℤ) ∣ ((2 * i + 3 : ℕ) : ℤ) * j₁)
      push_cast at this ⊢
      rwa [hj, add_sub_cancel_right] at this
    have h7 := Int.le_of_dvd one_pos h6
    push_cast at h7; omega
  obtain ⟨u, v, huv⟩ := cop j (y + 1 + 1) hjp
  rw [← hk] at huv
  have hs := H.swap (j' := u) ⟨-v, by linarith⟩
  obtain ⟨z, hz⟩ : ((2 * i + 3 : ℕ) : ℤ) * ((2 * i + 3 : ℕ) : ℤ) ∣ k := by
    rw [hk, pow_succ, pow_succ]; push_cast; exact ⟨(2 * i + 3) ^ y, by ring⟩
  push_cast at hz
  -- `u` is `1 - p j₁` modulo `p ^ 2`
  have hu : u = 1 + (2 * i + 3) * (-(j₁ * u) - v * (2 * i + 3) * z) := by
    have h5 : u * (1 + (2 * i + 3) * j₁) + v * ((2 * i + 3) * (2 * i + 3) * z) = 1 := by rw [← hj, ← hz]; exact huv
    linear_combination h5
  have h6 : Ham a c b := by
    refine main hs hu (i₁ := (i + 1) * (-(j₁ * u) - v * (2 * i + 3) * z) + i₁ * u) ?_ (Or.inr fun h7 => ?_)
    · rw [hi]; linear_combination (i + 1 : ℤ) * hu
    · -- `p` would divide `2`
      have h8 : ((2 * i + 3 : ℕ) : ℤ) ∣ 2 := by
        obtain ⟨x, hx⟩ := h7
        obtain ⟨w, hw⟩ := h4
        push_cast at hx hw ⊢
        refine ⟨x + v * z + w * u - (-(j₁ * u) - v * (2 * i + 3) * z), ?_⟩
        linear_combination hx + u * hw - hu
      have h9 := Int.le_of_dvd two_pos h8
      push_cast at h9; omega
  unfold Ham at h6 ⊢
  rwa [Set.pair_comm c b] at h6

end Dih

/-- **Theorem.** Let a finite group be generated by three distinct involutions `a, b, c`. Let `c` invert
`t = (a * b) ^ 2`, let the order of `t` be a power of an odd prime, and let `(a * c) ^ 2` be a power of `t`. If `a * b`
has even order, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_invert_flat [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hac : a ≠ c)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (heven : Even (orderOf (a * b)))
    (hinv : c * (a * b) ^ 2 * c = ((a * b) ^ 2)⁻¹) {p y : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hk : orderOf ((a * b) ^ 2) = p ^ y) (hflat : (a * c) ^ 2 ∈ Subgroup.zpowers ((a * b) ^ 2)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have sq : ∀ {x : G}, orderOf x = 2 → x * x = 1 := fun {x} h => by
    rw [← pow_two, ← h, pow_orderOf_eq_one]
  have ne : ∀ {x : G}, orderOf x = 2 → x ≠ 1 := fun {x} h h1 => by
    rw [h1, orderOf_one] at h; omega
  have hN : c * (a * b) ^ 2 * c ∈ Subgroup.zpowers ((a * b) ^ 2) := by
    rw [hinv]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  by_cases hcE : c ∈ Subgroup.closure ({a, b} : Set G)
  · exact ham_of_mem (sq ha) (sq hb) (ne ha) (ne hb) hab hgen hcE
  rcases setup_or_ham ha hb hc hab hac hgen heven hN with H | h
  swap
  · exact h
  have et : (a * b) ^ 2 = a * b * a * b := by rw [pow_two]; simp only [mul_assoc]
  have h3 : orderOf ((a * b) ^ 2) * 2 = orderOf (a * b) := by
    rw [orderOf_pow, Nat.gcd_eq_right heven.two_dvd]; exact Nat.div_mul_cancel heven.two_dvd
  rcases y with _ | y
  · rw [pow_zero] at hk
    exact hamilton_power_of_two a b c ha hb hc hab hac hgen (m := 1) (by omega) hN
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hk3 : 3 ≤ orderOf ((a * b) ^ 2) := by
    rw [hk, pow_succ]; have := Nat.one_le_pow y p hp.pos; nlinarith
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (Subgroup.inv_mem _ hflat)
  rw [et] at hinv hk hk3 hj
  have hct : c * (a * b * a * b) * c⁻¹ = (a * b * a * b)⁻¹ := by rw [H.ci]; exact hinv
  have S : Str a b c (a * b * a * b) j := by
    refine ⟨H.aa, H.bb, H.cc, H.ata, H.btb, hct, ?_, ?_⟩
    · simp only [← mul_assoc]; rw [H.rbb, H.raa]
    · rw [zpow_neg, hj, inv_inv, pow_two]
      simp only [← mul_assoc]; rw [H.rcc, H.raa]
  obtain ⟨μ, μ0, hμ⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hμ
  have aD : a ∉ Subgroup.closure ({b, c, a * b * a * b} : Set G) := by
    intro h
    have hD : a ∈ D a b c := by
      refine (Subgroup.closure_le _).2 ?_ h
      rintro x (rfl | rfl | rfl)
      exacts [H.bD, H.cD, H.tD]
    obtain ⟨m, z, hz, h1⟩ := H.D_form hD
    have hNn : (Subgroup.zpowers (a * b * a * b)).Normal := ⟨fun z hz y => H.z_conj hz y⟩
    let π := QuotientGroup.mk' (Subgroup.zpowers (a * b * a * b))
    have πz : ∀ {z : G}, z ∈ Subgroup.zpowers (a * b * a * b) → π z = 1 := fun hz => (QuotientGroup.eq_one_iff _).2 hz
    have πe : ∀ {x y : G}, π x = π y → x⁻¹ * y ∈ Subgroup.zpowers (a * b * a * b) := fun h => QuotientGroup.eq.1 h
    have A : π a * π a = 1 := by rw [← map_mul, H.aa, map_one]
    have B : π b * π b = 1 := by rw [← map_mul, H.bb, map_one]
    have C : π c * π c = 1 := by rw [← map_mul, H.cc, map_one]
    have com : ∀ {x y : G ⧸ Subgroup.zpowers (a * b * a * b)}, x * x = 1 → y * y = 1 → x * y * x * y = 1 →
        Commute x y := by
      intro x y hx hy h
      have h2 : x * y = (x * y)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact h)
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy] at h2
      exact h2
    have cAB : Commute (π a) (π b) := com A B (by
      rw [← map_mul, ← map_mul, ← map_mul]; exact πz (Subgroup.mem_zpowers _))
    have cAC : Commute (π a) (π c) := com A C (by
      rw [← map_mul, ← map_mul, ← map_mul]
      rw [et, pow_two, ← mul_assoc] at hflat; exact πz hflat)
    rcases h1 with h1 | h1
    · -- `a` would commute with `t`
      obtain ⟨e, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have h2 : Commute a (a * b * a * b) := by
        have h3 : Commute ((b * c) ^ m * (a * b * a * b) ^ e) (a * b * a * b) := by
          refine Commute.mul_left ?_ ((Commute.refl _).zpow_left _)
          have := S.tρ m 1
          rwa [zpow_one] at this
        rwa [← h1] at h3
      have h3 := H.ata
      rw [h2.eq, mul_inv_cancel_right] at h3
      have h4 : (a * b * a * b) ^ 2 = 1 := by
        rw [pow_two]; nth_rw 1 [h3]; exact inv_mul_cancel _
      have h5 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h4)
      omega
    · have h2 := congrArg π h1
      rw [map_mul, map_mul, πz hz, mul_one, map_zpow] at h2
      have cAR : Commute (π a) (π (b * c)) := by rw [map_mul]; exact cAB.mul_right cAC
      have h3 : π (b * c) ^ m = π b * π a := by rw [h2, ← mul_assoc, B, one_mul]
      have h4 : Commute (π b) (π (b * c)) := by
        have h5 : Commute (π b * π a) (π (b * c)) := by rw [← h3]; exact (Commute.refl _).zpow_left _
        have h6 := h5.mul_left cAR
        rwa [mul_assoc (π b), A, mul_one] at h6
      have h5 : Commute (π b) (π c) := by
        have h6 : π c = π b * π (b * c) := by rw [map_mul, ← mul_assoc, B, one_mul]
        rw [h6]; exact (Commute.refl _).mul_right h4
      have h6 : π (b * c) * π (b * c) = 1 := by
        rw [map_mul]
        calc π b * π c * (π b * π c) = π b * (π c * π b) * π c := by simp only [mul_assoc]
          _ = 1 := by rw [← h5.eq, ← mul_assoc, B, one_mul, C]
      rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [zpow_mul, zpow_two, h6, one_zpow, mul_one] at h2
        have h7 := H.zE (πe h2.symm)
        have h8 := Subgroup.mul_mem _ H.bE h7
        rw [mul_inv_cancel_left] at h8
        exact H.aE h8
      · rw [zpow_add_one, zpow_mul, zpow_two, h6, one_zpow, one_mul, map_mul, ← mul_assoc, B, one_mul] at h2
        have ha' : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
        have hb' : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
        have h7 := Subgroup.zpowers_le.2 (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha' hb') ha') hb') (πe h2)
        have h8 := Subgroup.mul_mem _ ha' h7
        rw [mul_inv_cancel_left] at h8
        exact hcE h8
  have D : Dih a b c (a * b * a * b) j i₀ μ (orderOf (a * b * a * b)) :=
    ⟨S, hgen, ne ha, ne hb, ne hc, rfl, hk3, μ0, hi₀, fun n hn => (hμ n).1 (H.zE hn), aD⟩
  exact D.ham hp h2 hk

end SquareNormal

#print axioms SquareNormal.hamilton_invert_flat
