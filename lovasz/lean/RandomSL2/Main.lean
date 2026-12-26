import RandomSL2.Graph
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamilton cycles in Cayley graphs of `SL(2,p)` of large constant degree and logarithmic girth

Three published theorems are explicit hypotheses (`Published…`). Everything else is proved.
-/

set_option linter.unusedSectionVars false

namespace RandGen
open Finset Matrix SimpleGraph

/-- **Published** (Draganić, Montgomery, Munhá Correia, Pokrovskiy, Sudakov 2024, Theorem 1.5):
there is `C > 0` such that every `d`-regular graph on at least 3 vertices, all of whose eigenvalues
on functions of sum zero have absolute value at most `lam ≤ d / C`, is Hamiltonian. -/
def PublishedExpanderHamilton : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (X : SimpleGraph V)
    [DecidableRel X.Adj] (d : ℕ) (lam : ℝ), 3 ≤ Fintype.card V → 0 < d → X.IsRegularOfDegree d →
    (∀ (f : V → ℝ) (t : ℝ), f ≠ 0 → ∑ u, f u = 0 →
      (∀ u, (∑ v, if X.Adj u v then f v else 0) = t * f u) → |t| ≤ lam) →
    C * lam ≤ d → X.IsHamiltonian

/-- The `ℓ²` norm. -/
noncomputable def l2 {G : Type*} [Fintype G] (f : G → ℝ) : ℝ := Real.sqrt (∑ g, f g ^ 2)

/-- **Published** (Bourgain and Gamburd 2008, Proposition 2, `ℓ²` flattening in `SL(2,p)`). -/
def PublishedFlattening : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 3 / 4 → ∃ ε : ℝ, 0 < ε ∧ ∃ p₀ : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, p₀ ≤ p →
    ∀ ν : SL2 p → ℝ, (∀ g, 0 ≤ ν g) → ∑ g, ν g = 1 → (∀ g, ν g⁻¹ = ν g) →
      (∀ g, ν g < (p : ℝ) ^ (-γ)) → (p : ℝ) ^ (-(3 / 2) + γ) < l2 ν →
      (∀ H : Subgroup (SL2 p), H ≠ ⊤ → mass (conv ν ν) H 1 < (p : ℝ) ^ (-γ)) →
      l2 (conv ν ν) < (p : ℝ) ^ (-ε) * l2 ν

/-- **Published** (consequence of Dickson's list of the subgroups of `PSL(2,p)`): a proper subgroup
of `SL(2,p)`, `p ≥ 5`, is metabelian or has at most 120 elements. -/
def PublishedSubgroups : Prop :=
  ∀ p : ℕ, ∀ _ : Fact p.Prime, 5 ≤ p → ∀ H : Subgroup (SL2 p), H ≠ ⊤ →
    Metab H ∨ Nat.card H ≤ 120

section
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ} {x : Fin k → SL2 p}

/-- Iterated flattening: after at most `J` doublings the walk is almost flat. -/
lemma flatten_iter (hk : 0 < k) {γ ε : ℝ} (hγ : 0 < γ) {l J : ℕ}
    (hflat : ∀ ν : SL2 p → ℝ, (∀ g, 0 ≤ ν g) → ∑ g, ν g = 1 → (∀ g, ν g⁻¹ = ν g) →
      (∀ g, ν g < (p : ℝ) ^ (-γ)) → (p : ℝ) ^ (-(3 / 2) + γ) < l2 ν →
      (∀ H : Subgroup (SL2 p), H ≠ ⊤ → mass (conv ν ν) H 1 < (p : ℝ) ^ (-γ)) →
      l2 (conv ν ν) < (p : ℝ) ^ (-ε) * l2 ν)
    (hsup : ∀ n, l ≤ n → ∀ g, nu x n g < (p : ℝ) ^ (-γ))
    (hsub : ∀ n, l ≤ n → ∀ H : Subgroup (SL2 p), H ≠ ⊤ → mass (nu x n) H 1 < (p : ℝ) ^ (-γ))
    (hJ : 3 / 2 ≤ J * ε) :
    ∃ j ≤ J, l2 (nu x (2 ^ j * l)) ≤ (p : ℝ) ^ (-(3 / 2) + γ) := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.1.one_lt
  have hp0 : (0:ℝ) < p := by linarith
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ J, l2 (nu x (2 ^ j * l)) ≤ (p : ℝ) ^ (-(j * ε)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero]
      unfold l2
      rw [Real.sqrt_le_one]
      calc _ ≤ ∑ g, nu x (2 ^ 0 * l) g := by
            refine sum_le_sum fun g _ => ?_
            have h0 := nu_nonneg (x := x) (2 ^ 0 * l) g
            have h1 : nu x (2 ^ 0 * l) g ≤ 1 := by
              rw [← nu_sum (x := x) hk (2 ^ 0 * l)]
              exact single_le_sum (f := nu x (2 ^ 0 * l)) (fun g _ => nu_nonneg _ g) (mem_univ g)
            nlinarith
        _ = 1 := nu_sum hk _
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have hl : l ≤ 2 ^ j * l := Nat.le_mul_of_pos_left l (by positivity)
      have h2 : nu x (2 ^ (j + 1) * l) = conv (nu x (2 ^ j * l)) (nu x (2 ^ j * l)) := by
        rw [← nu_add]; congr 1; ring
      have h3 := hflat (nu x (2 ^ j * l)) (nu_nonneg _) (nu_sum hk _) (nu_inv _)
        (hsup _ hl) (hcon j (by omega)) (by
          intro H hH
          rw [← nu_add]
          exact hsub _ (by omega) H hH)
      rw [h2]
      calc _ ≤ (p : ℝ) ^ (-ε) * (p : ℝ) ^ (-(j * ε)) :=
            h3.le.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
        _ = _ := by rw [← Real.rpow_add hp0]; congr 1; push_cast; ring
  have h1 := key J le_rfl
  have h2 := hcon J le_rfl
  have h3 : (p : ℝ) ^ (-(J * ε)) ≤ (p : ℝ) ^ (-(3 / 2) + γ) :=
    Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
  linarith
end

set_option maxHeartbeats 2000000 in
/-- **Main theorem.** For every `τ > 0` there are `d₀` and `p₀` such that for all primes `p ≥ p₀`
and all `k` with `d₀ ≤ 2k` and `(2k)^400 ≤ p^τ`, the following holds. If no nontrivial reduced word
of length at most `M` in `x₁, …, x_k ∈ SL(2,p)` is trivial, where `M ≥ τ log p / log 2k`, then the
Cayley graph of `SL(2,p)` with generators `x₁^{±1}, …, x_k^{±1}` has a Hamilton cycle. -/
theorem hamilton_of_girth (hH : PublishedExpanderHamilton) (hB : PublishedFlattening)
    (hD : PublishedSubgroups) (τ : ℝ) (hτ : 0 < τ) :
    ∃ d₀ p₀ : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, p₀ ≤ p → ∀ k : ℕ, d₀ ≤ 2 * k →
      400 * Real.log (2 * k) ≤ τ * Real.log p →
      ∀ (x : Fin k → SL2 p) (M : ℕ), Girth x M →
        τ * Real.log p ≤ M * Real.log (2 * k) → (Cay x).IsHamiltonian := by
  classical
  obtain ⟨C, hC0, hC⟩ := hH
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  set δ := τ / 1600 with hδ
  have hδ0 : 0 < δ := by positivity
  set γ := min (δ / 2) (1 / 8) with hγ
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ δ / 2 := min_le_left _ _
  have hγ2 : γ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨ε, hε, pB, hflat⟩ := hB γ hγ0 (by linarith)
  obtain ⟨J, hJ⟩ := exists_nat_ge (3 / 2 / ε)
  have hJ' : 3 / 2 ≤ J * ε := (div_le_iff₀ hε).1 hJ
  -- thresholds
  obtain ⟨d₀, hd₀⟩ := exists_nat_ge (max 16 (Real.exp (2 ^ J * τ * Real.log C')))
  obtain ⟨p₁, hp₁⟩ := exists_nat_ge (max ((6521 : ℝ) ^ (1 / δ)) (max 5 ((8:ℝ) ^ (4 : ℕ))))
  refine ⟨d₀, max pB (p₁ + 1), ?_⟩
  intro p hpF hp k hk hkτ x M hM hMτ
  have := hpF
  have hppB : pB ≤ p := (le_max_left _ _).trans hp
  have hpp1 : (p₁ : ℝ) + 1 ≤ p := by exact_mod_cast (le_max_right _ _).trans hp
  have hp5 : (5 : ℝ) ≤ p := by
    have := (le_max_left (5:ℝ) _).trans ((le_max_right _ _).trans hp₁); linarith
  have hp5' : 5 ≤ p := by exact_mod_cast hp5
  have hp8 : (8:ℝ) ^ (4:ℕ) ≤ p := by
    have := (le_max_right (5:ℝ) ((8:ℝ) ^ (4:ℕ))).trans ((le_max_right _ _).trans hp₁); linarith
  have hpδ : (6521 : ℝ) < (p : ℝ) ^ δ := by
    have h1 : (6521 : ℝ) ^ (1 / δ) < p := by
      have := (le_max_left ((6521 : ℝ) ^ (1 / δ)) _).trans hp₁; linarith
    have h2 := Real.rpow_lt_rpow (by positivity) h1 hδ0
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ0.ne', Real.rpow_one] at h2
  have hp0 : (0:ℝ) < p := by linarith
  have hp1 : (1:ℝ) < p := by linarith
  have hlogp : 0 < Real.log p := Real.log_pos hp1
  have hd : max 16 (Real.exp (2 ^ J * τ * Real.log C')) ≤ (2 * k : ℝ) :=
    hd₀.trans (by exact_mod_cast hk)
  have hd16 : (16:ℝ) ≤ 2 * k := (le_max_left _ _).trans hd
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · norm_num at hd16
    · exact h
  have hdlog : 2 ^ J * τ * Real.log C' ≤ Real.log (2 * k) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (le_max_right _ _).trans hd
  set D := Real.log (2 * k) with hDdef
  have hD0 : 0 < D := Real.log_pos (by linarith)
  -- the length
  set L := τ * Real.log p / D with hL
  have hLD : L * D = τ * Real.log p := by rw [hL]; field_simp
  have hL400 : 400 ≤ L := by rw [hL, le_div_iff₀ hD0]; exact hkτ
  have hLM : L ≤ M := by rw [hL, div_le_iff₀ hD0]; exact hMτ
  set l := ⌊L / 100⌋₊ with hl
  have hl1 : (l : ℝ) ≤ L / 100 := Nat.floor_le (by linarith)
  have hl2 : L / 200 ≤ l := by
    have := Nat.lt_floor_add_one (L / 100); rw [← hl] at this; linarith
  have hlM : 40 * l ≤ M := by
    have : (40 * l : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hl0 : 0 < l := by
    have : (0:ℝ) < l := by linarith
    exact_mod_cast this
  have hM2 : 2 ≤ M := by omega
  have hlp : (l : ℝ) ≤ τ * Real.log p := by
    have hD1 : 1 ≤ D := by
      have h4 : Real.log 16 ≤ D := Real.log_le_log (by norm_num) hd16
      have h5 : Real.log 16 = 2 * Real.log 4 := by
        rw [show (16:ℝ) = 4 ^ (2:ℕ) by norm_num, Real.log_pow]; norm_num
      have h6 := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 4 by norm_num)
      norm_num at h6
      linarith
    have : L ≤ L * D := le_mul_of_one_le_right (by linarith) hD1
    linarith
  -- the basic decay
  set s := Real.sqrt (2 * k) with hs
  have hs2 : s ^ 2 = 2 * k := Real.sq_sqrt (by linarith)
  have hs4 : 4 ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < s := by linarith
  have hdecay : ∀ n : ℕ, (2 / s) ^ n ≤ Real.exp (-(D * n / 4)) := by
    intro n
    have h1 : Real.log (2 / s) ≤ -(D / 4) := by
      have h2 : Real.log s = D / 2 := by
        rw [hs, Real.log_sqrt (by linarith)]
      have h3 : Real.log 2 ≤ D / 4 := by
        have h4 : Real.log 16 ≤ D := Real.log_le_log (by norm_num) hd16
        have h5 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16:ℝ) = 2 ^ (4:ℕ) by norm_num, Real.log_pow]; norm_num
        linarith
      rw [Real.log_div (by norm_num) hs0.ne', h2]; linarith
    have h2 : (2 / s) = Real.exp (Real.log (2 / s)) := (Real.exp_log (by positivity)).symm
    rw [h2, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hrp : ∀ y : ℝ, (p : ℝ) ^ y = Real.exp (Real.log p * y) := fun y => Real.rpow_def_of_pos hp0 y
  have hdl : (2 / s) ^ l ≤ (p : ℝ) ^ (-(2 * δ)) := by
    refine (hdecay l).trans ?_
    rw [hrp]
    apply Real.exp_le_exp.2
    have : D * (L / 200) ≤ D * l := mul_le_mul_of_nonneg_left hl2 hD0.le
    rw [hδ]; nlinarith
  have hsup : ∀ n, l ≤ n → ∀ g, nu x n g < (p : ℝ) ^ (-γ) := by
    intro n hn g
    refine lt_of_le_of_lt (nu_sup_mono hk0 hn (fun g => nu_le hM (by linarith) hs2 (by omega) g) g) ?_
    refine lt_of_le_of_lt hdl ?_
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  have hsub : ∀ n, l ≤ n → ∀ H : Subgroup (SL2 p), H ≠ ⊤ →
      mass (nu x n) H 1 < (p : ℝ) ^ (-γ) := by
    intro n hn H hH
    have h1 := nu_subgroup hM (by linarith) hs2 (l := l + l) (by omega) H (hD p hpF hp5' H hH)
    refine lt_of_le_of_lt (mass_le_sqrt hk0 hn H h1) ?_
    rw [Real.sqrt_lt' (by positivity)]
    have h2 : (2 * ((l + l : ℕ) : ℝ) + 121) < (p : ℝ) ^ (2 * δ) := by
      have h3 : Real.log p ≤ (p : ℝ) ^ δ / δ := Real.log_le_rpow_div hp0.le hδ0
      have h4 : τ * Real.log p ≤ 1600 * (p : ℝ) ^ δ := by
        calc _ ≤ τ * ((p : ℝ) ^ δ / δ) := mul_le_mul_of_nonneg_left h3 hτ.le
          _ = _ := by rw [hδ]; field_simp
      have h5 : (p : ℝ) ^ (2 * δ) = (p : ℝ) ^ δ * (p : ℝ) ^ δ := by
        rw [← Real.rpow_add hp0]; congr 1; ring
      rw [h5]; push_cast
      nlinarith
    have h3 : (2 / s) ^ (l + l) ≤ (p : ℝ) ^ (-(4 * δ)) := by
      rw [pow_add]
      calc _ ≤ (p : ℝ) ^ (-(2 * δ)) * (p : ℝ) ^ (-(2 * δ)) :=
            mul_le_mul hdl hdl (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hp0]; congr 1; ring
    calc _ < (p : ℝ) ^ (2 * δ) * (2 / s) ^ (l + l) := by
          apply mul_lt_mul_of_pos_right h2; positivity
      _ ≤ (p : ℝ) ^ (2 * δ) * (p : ℝ) ^ (-(4 * δ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (p : ℝ) ^ (-(2 * δ)) := by rw [← Real.rpow_add hp0]; congr 1; ring
      _ ≤ (p : ℝ) ^ (-γ + -γ) := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
      _ = _ := by rw [Real.rpow_add hp0]; ring
  obtain ⟨j, hj, hjl⟩ := flatten_iter hk0 hγ0 (hflat p hpF hppB) hsup hsub hJ'
  set m := 2 ^ j * l with hm
  have hsq : ∑ g, nu x m g ^ 2 ≤ (p : ℝ) ^ (-3 + 2 * γ) := by
    have h0 : 0 ≤ ∑ g, nu x m g ^ 2 := by positivity
    have h1 : l2 (nu x m) ^ 2 = ∑ g, nu x m g ^ 2 := Real.sq_sqrt h0
    rw [← h1]
    calc _ ≤ ((p : ℝ) ^ (-(3 / 2) + γ)) ^ 2 := by
          have : 0 ≤ l2 (nu x m) := Real.sqrt_nonneg _
          gcongr
      _ = _ := by rw [pow_two, ← Real.rpow_add hp0]; congr 1; ring
  have hmL : (m : ℝ) ≤ 2 ^ J * (L / 100) := by
    rw [hm]; push_cast
    have : (2:ℝ) ^ j ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hj
    gcongr
  -- the eigenvalue bound
  have : DecidableRel (Cay x).Adj := Classical.decRel _
  have h2k0 : (0:ℝ) < 2 * k := by linarith
  have hgoal := hC (SL2 p) (Cay x) (2 * k) (2 * k / C') three_le_card (by omega)
    (cay_regular hM hM2) ?_ ?_
  · convert hgoal
  · intro f t hf0 hfs hf
    by_contra hcon
    push Not at hcon
    have h1 := eig_le hk0 hp5' t f hf0 hfs (fun u => by rw [← adj_sum hM hM2]; exact hf u) m
    have h2 : 1 / C' < |t| / (2 * k) := by
      rw [lt_div_iff₀ h2k0]
      calc _ = 2 * k / C' := by ring
        _ < _ := hcon
    have hC'0 : 0 < C' := by linarith
    have h3 : ((1 / C') ^ m) ^ 2 ≤ ((|t| / (2 * k)) ^ m) ^ 2 := by
      have : 0 < 1 / C' := by positivity
      gcongr
    have h4 : 8 * (p : ℝ) ^ 2 * ∑ g, nu x m g ^ 2 ≤ (p : ℝ) ^ (-(1 / 2) : ℝ) := by
      have e8 : (8:ℝ) ≤ (p : ℝ) ^ ((1:ℝ) / 4) := by
        have := Real.rpow_le_rpow (by positivity) hp8 (show (0:ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((4:ℕ):ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at this
      calc _ ≤ (p : ℝ) ^ ((1:ℝ) / 4) * (p : ℝ) ^ (2:ℝ) * (p : ℝ) ^ (-3 + 2 * γ) := by
            rw [Real.rpow_two]; gcongr
        _ = (p : ℝ) ^ (1 / 4 + 2 + (-3 + 2 * γ)) := by
            rw [← Real.rpow_add hp0, ← Real.rpow_add hp0]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have h5 : ((1 / C') ^ m) ^ 2 = Real.exp (-(2 * m * Real.log C')) := by
      rw [← pow_mul]
      nth_rw 1 [← Real.exp_log hC'0]
      rw [one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have h6 := h3.trans (h1.trans h4)
    rw [h5, hrp] at h6
    have h7 := Real.exp_le_exp.1 h6
    have hlC : 0 ≤ Real.log C' := Real.log_nonneg hC1
    have h8 : (m : ℝ) * Real.log C' * D ≤ 2 ^ J * (L / 100) * Real.log C' * D := by gcongr
    have h9 : 2 ^ J * (L / 100) * Real.log C' * D =
        (2 ^ J * τ * Real.log C') * Real.log p / 100 := by
      calc _ = 2 ^ J * Real.log C' / 100 * (L * D) := by ring
        _ = _ := by rw [hLD]; ring
    have h10 : (2 ^ J * τ * Real.log C') * Real.log p ≤ D * Real.log p := by gcongr
    have h11 : Real.log p / 2 * D ≤ 2 * (m * Real.log C') * D := by
      apply mul_le_mul_of_nonneg_right _ hD0.le; linarith
    have h12 : 0 < Real.log p * D := by positivity
    nlinarith
  · push_cast
    calc C * (2 * k / C') ≤ C' * (2 * k / C') := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _); positivity
      _ = _ := by field_simp

end RandGen

#print axioms RandGen.hamilton_of_girth
