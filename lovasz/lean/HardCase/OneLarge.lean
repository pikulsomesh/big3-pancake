import HardCase.MirrorsDense
import HardCase.PrimeCount

/-! Theorem G of `lovasz/UNIFORM.md`: reductions of three fixed reflections modulo the primes of degree
one of a number field. Only `|bc|` has to be large. -/

namespace HardCase

open Matrix MatrixGroups Finset
open Classical

/-! ### Reduction -/

section Map
variable {R R' : Type*} [CommRing R] [CommRing R'] (ψ : R →+* R')

/-- a map of rings, on triples -/
def tri3 (v : R × R × R) : R' × R' × R' := (ψ v.1, ψ v.2.1, ψ v.2.2)

lemma follow_map (β γ : R) (x : ℕ → Bool) (n : ℕ) :
    tri3 ψ (follow β γ x n) = follow (ψ β) (ψ γ) x n := by
  induction n with
  | zero => simp [follow, tri3]
  | succ n ih =>
    simp only [follow]
    rw [← ih]
    split_ifs <;> simp [tri3, stB, stC]

lemma cheb_map (β : R) (n : ℕ) : ψ (cheb β n) = cheb (ψ β) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [cheb]
    | 1 => simp [cheb]
    | n + 2 => rw [cheb, cheb, map_sub, map_mul, ih (n + 1) (by omega), ih n (by omega)]

variable {a b c : GL (Fin 2) R} {β γ : R}

/-- reduction of a matrix -/
abbrev rd (ψ : R →+* R') : GL (Fin 2) R →* GL (Fin 2) R' := GeneralLinearGroup.map ψ

lemma rd_val (g : GL (Fin 2) R) : (rd ψ g).1 = g.1.map ψ := rfl

lemma tr_map (m : Matrix (Fin 2) (Fin 2) R) : (m.map ψ).trace = ψ m.trace := by
  simp [trace_fin_two]
lemma det_map (m : Matrix (Fin 2) (Fin 2) R) : (m.map ψ).det = ψ m.det := by
  simp [det_fin_two]

lemma Mir.map (h : Mir a b c β γ) : Mir (rd ψ a) (rd ψ b) (rd ψ c) (ψ β) (ψ γ) where
  tA := by rw [rd_val, tr_map, h.tA, map_zero]
  tB := by rw [rd_val, tr_map, h.tB, map_zero]
  tC := by rw [rd_val, tr_map, h.tC, map_zero]
  dA := by rw [rd_val, det_map, h.dA, map_neg, map_one]
  dB := by rw [rd_val, det_map, h.dB, map_neg, map_one]
  dC := by rw [rd_val, det_map, h.dC, map_neg, map_one]
  ab := by rw [rd_val, rd_val, ← Matrix.map_mul, tr_map, h.ab, map_neg, map_one]
  bc := by rw [rd_val, rd_val, ← Matrix.map_mul, tr_map, h.bc, map_neg]
  ac := by rw [rd_val, rd_val, ← Matrix.map_mul, tr_map, h.ac, map_neg]

lemma kappa_map : (nn (rd ψ b) (rd ψ c) * (rd ψ a).1).trace = ψ (nn b c * a.1).trace := by
  rw [← tr_map, Matrix.map_mul, nn, nn, Matrix.map_sub _ (fun x y => map_sub ψ x y), Matrix.map_mul,
    Matrix.map_mul]
  rfl

end Map

/-- the sequence is positive for `β ≥ 2` -/
lemma cheb_pos {β : ℝ} (hβ : 2 ≤ β) (n : ℕ) : 0 < cheb β (n + 1) ∧ cheb β n ≤ cheb β (n + 1) := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    have e : cheb β (n + 1 + 1) = β * cheb β (n + 1) - cheb β n := rfl
    rw [e]
    constructor <;> nlinarith [ih.1, ih.2]

/-! ### Heights -/

section Height
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {M : ℝ} {β γ : K}

lemma follow_height (hN : ∀ c ∈ ({1, β, γ, γ * γ, β * γ} : Set K), IsIntegral ℤ ((N : K) * c) ∧
    ∀ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ ≤ M) (hM : 1 ≤ M) (x : ℕ → Bool) (n : ℕ) :
    Ht N (8 * M) 1 n (follow β γ x n).1 ∧ Ht N (8 * M) 1 n (follow β γ x n).2.1 ∧
      Ht N (8 * M) 1 n (follow β γ x n).2.2 := by
  have hM8 : (0 : ℝ) ≤ 8 * M := by linarith
  have st : ∀ c ∈ ({1, β, γ, γ * γ, β * γ} : Set K), ∀ {n : ℕ} {z : K}, Ht N (8 * M) 1 n z →
      Ht N (8 * M) (1 / 8) (n + 1) (c * z) := by
    intro c hc n z hz
    have := Ht.step (r := 1 / 8) (hN c hc).1 (fun τ => by
      have := (hN c hc).2 τ; linarith) (by linarith) hz
    rwa [mul_one] at this
  induction n with
  | zero =>
    have h0 : Ht N (8 * M) 1 0 (0 : K) := ⟨by simpa using isIntegral_zero, fun τ => by simp⟩
    exact ⟨⟨by simpa [follow] using isIntegral_one, fun τ => by simp [follow]⟩, h0, h0⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have o1 := st 1 (by simp) h1
    have o2 := st 1 (by simp) h2
    have o3 := st 1 (by simp) h3
    have b1 := st β (by simp) h1
    have b2 := st β (by simp) h2
    have b3 := st β (by simp) h3
    have g1 := st γ (by simp) h1
    have g3 := st γ (by simp) h3
    have gg1 := st (γ * γ) (by simp) h1
    have bg1 := st (β * γ) (by simp) h1
    simp only [follow]
    split_ifs
    · refine ⟨?_, ?_, ?_⟩
      · have := o2.mono (r := 1) (by norm_num) hM8
        simpa [stB] using this
      · have := ((o1.add o2).neg).mono (r := 1) (by norm_num) hM8
        simpa [stB] using this
      · have := (((o3.add g1).add b1).add b2).mono (r := 1) (by norm_num) hM8
        convert this using 1
        simp only [stB]; ring
    · refine ⟨?_, ?_, ?_⟩
      · have := ((o1.neg.add g3).add gg1).mono (r := 1) (by norm_num) hM8
        convert this using 1
        simp only [stC]; ring
      · have := (((o2.add o1).add b3).add bg1).mono (r := 1) (by norm_num) hM8
        convert this using 1
        simp only [stC]; ring
      · have := ((o3.add g1).neg).mono (r := 1) (by norm_num) hM8
        convert this using 1
        simp only [stC]; ring

lemma cheb_height (hN : ∀ c ∈ ({1, β, γ, γ * γ, β * γ} : Set K), IsIntegral ℤ ((N : K) * c) ∧
    ∀ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ ≤ M) (hM : 1 ≤ M) (n : ℕ) :
    Ht N (8 * M) 1 n (cheb β n) ∧ Ht N (8 * M) 1 (n + 1) (cheb β (n + 1)) := by
  have hM8 : (0 : ℝ) ≤ 8 * M := by linarith
  have st : ∀ c ∈ ({1, β, γ, γ * γ, β * γ} : Set K), ∀ {n : ℕ} {z : K}, Ht N (8 * M) 1 n z →
      Ht N (8 * M) (1 / 8) (n + 1) (c * z) := by
    intro c hc n z hz
    have := Ht.step (r := 1 / 8) (hN c hc).1 (fun τ => by
      have := (hN c hc).2 τ; linarith) (by linarith) hz
    rwa [mul_one] at this
  induction n with
  | zero =>
    refine ⟨⟨by simpa [cheb] using isIntegral_zero, fun τ => by simp [cheb]⟩,
      ⟨by simpa [cheb] using (hN 1 (by simp)).1, fun τ => by simp [cheb]; linarith⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := st β (by simp) ih.2
    have h2 := st 1 (by simp) ((st 1 (by simp) ih.1).mono (r := 1) (by norm_num) hM8)
    have := (h1.add h2.neg).mono (r := 1) (by norm_num) hM8
    convert this using 1
    simp only [cheb]; ring

end Height

/-! ### Modulo one prime -/

section Prime
variable {p : ℕ} [Fact p.Prime] {A B C : GL (Fin 2) (ZMod p)} {β γ : ZMod p}

lemma walk_gword (x : ℕ → PGL(2, ZMod p)) (n : ℕ) (hx : ∀ i < n, x i = cl B ∨ x i = cl C) :
    walk (cl A) x n = cl (gword A B C (fun i => decide (x i = cl B)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : cl (gword A B C (fun i => decide (x i = cl B)) (n + 1)) =
        cl (gword A B C (fun i => decide (x i = cl B)) n) * cl A *
          cl (if decide (x n = cl B) then B else C) := rfl
    rw [e, ← ih fun i hi => hx i (by omega), walk]
    congr 1
    by_cases h : x n = cl B
    · simp [h]
    · have hC := (hx n (by omega)).resolve_left h
      rw [ite_eq_right (by simpa using h), hC]

lemma Mir.ne (h : Mir A B C β γ) (g : Generic A B C β γ) :
    (cl A ≠ 1 ∧ cl B ≠ 1 ∧ cl C ≠ 1) ∧ cl A ≠ cl B ∧ cl A ≠ cl C ∧ cl B ≠ cl C := by
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  have one : ∀ X : GL (Fin 2) (ZMod p), X.1.trace = 0 → cl X ≠ 1 := by
    intro X hX h1
    rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at h1
    obtain ⟨u, rfl⟩ := h1
    have : (2 : ZMod p) * u.1 = 0 := by
      rw [← hX, trace_fin_two]; simp [GeneralLinearGroup.coe_scalar]; ring
    exact mul_ne_zero g.two u.ne_zero this
  have sc : ∀ X Y : GL (Fin 2) (ZMod p), cl X = cl Y → ∃ u : ZMod p, Y.1 = u • X.1 := by
    intro X Y hXY
    obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hXY
    refine ⟨u.1, ?_⟩
    rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar]
    ext i j; simp [Matrix.scalar_apply, mul_comm]
  have tB : (nn B C * B.1).trace = 0 := by
    rw [nn, sub_mul, trace_sub, mul_assoc C.1, hBB, mul_one, Matrix.trace_mul_comm (B.1 * C.1),
      ← mul_assoc, hBB, one_mul, sub_self]
  have tC : (nn B C * C.1).trace = 0 := by
    rw [nn, sub_mul, trace_sub, mul_assoc B.1, hCC, mul_one, Matrix.trace_mul_comm (C.1 * B.1),
      ← mul_assoc, hCC, one_mul, sub_self]
  refine ⟨⟨one _ h.tA, one _ h.tB, one _ h.tC⟩, fun e => ?_, fun e => ?_, fun e => ?_⟩
  · obtain ⟨u, hu⟩ := sc _ _ e.symm
    exact g.kap (by rw [hu, mul_smul_comm, trace_smul, tB, smul_zero])
  · obtain ⟨u, hu⟩ := sc _ _ e.symm
    exact g.kap (by rw [hu, mul_smul_comm, trace_smul, tC, smul_zero])
  · obtain ⟨u, hu⟩ := sc _ _ e
    exact g.kap (by rw [nn, hu]; simp)

lemma Mir.sq (h : Mir A B C β γ) : cl A ^ 2 = 1 ∧ cl B ^ 2 = 1 ∧ cl C ^ 2 = 1 := by
  have : ∀ X : GL (Fin 2) (ZMod p), X.1.trace = 0 → X.1.det = -1 → cl X ^ 2 = 1 := by
    intro X h1 h2
    have : X * X = 1 := Units.ext (sq_one h1 h2)
    rw [pow_two, ← map_mul, this, map_one]
  exact ⟨this _ h.tA h.dA, this _ h.tB h.dB, this _ h.tC h.dC⟩

lemma card_pgl : Nat.card PGL(2, ZMod p) ≤ p ^ 4 := by
  calc Nat.card PGL(2, ZMod p) ≤ Nat.card (GL (Fin 2) (ZMod p)) :=
        Nat.card_le_card_of_surjective _ ProjGenLinGroup.mk_surjective
    _ ≤ Nat.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
        Nat.card_le_card_of_injective (fun x => x.1) fun x y h => Units.ext h
    _ = p ^ 4 := by rw [Matrix, Nat.card_fun, Nat.card_fun]; simp [← pow_mul]

end Prime

/-! ### The theorem -/

/-- The reduction of the three reflections at a prime of degree one has a Hamilton cycle. -/
def Ham {R : Type} [CommRing R] (a b c : GL (Fin 2) R) (e : Place R) : Prop :=
  HamCay (cl' e.2 a) (cl' e.2 b) (cl' e.2 c)
where
  /-- the class of the reduction in `PGL(2, p)` -/
  cl' {p : ℕ} (ψ : R →+* ZMod p) (g : GL (Fin 2) R) : PGL(2, ZMod p) :=
    ProjGenLinGroup.mk (GeneralLinearGroup.map ψ g)

/-- **Theorem G** of `UNIFORM.md`. Let `K` be a number field with a real embedding `σ`, and let
`a, b, c` be 2 × 2 matrices of trace 0 and determinant -1 over `𝓞_K[1/N]` with `tr ab = -1`,
`tr bc = -β`, `tr ac = -γ`. Suppose `σ β > 2` and `σ γ ≥ 9/5`. Then the Cayley graph of the group that
`a, b, c` generate in `PGL(2, p)` has a Hamilton cycle for all primes of degree one, with at most
`C (log x)²` exceptions of norm up to `x`. A prime of degree one is a pair of a prime number `p` and a
homomorphism to `ℤ/p`. Assumed: the theorem of Salehi Golsefidy and Varjú.

In terms of mirrors: signs of the matrices do not matter in `PGL`, the mirrors of `a`, `b` meet at angle
`π/3`, those of `b`, `c` are disjoint (`β > 2`), and those of `a`, `c` are disjoint (`γ > 2`) or meet at
angle `π/n` (`γ = 2 cos (π/n)`, at least `9/5` for `n ≥ 7`, see `angle_bound`). -/
theorem theoremG (hSV : SalehiVarju) {K : Type} [Field K] [NumberField K] (σ : K →+* ℝ) {N₀ : ℕ}
    (hN₀ : 1 ≤ N₀) {a b c : GL (Fin 2) (SInt K N₀)} {β γ : SInt K N₀} (h : Mir a b c β γ)
    (hβ : 2 < σ β) (hγ : 9 / 5 ≤ σ γ) :
    ∃ C₀ : ℝ, ∀ x : ℝ, 2 ≤ x →
      {e : Place (SInt K N₀) | e.1.Prime ∧ e.1 ≤ x ∧ ¬ Ham a b c e}.Finite ∧
      ({e : Place (SInt K N₀) | e.1.Prime ∧ e.1 ≤ x ∧ ¬ Ham a b c e}.ncard : ℝ) ≤
        C₀ * Real.log x ^ 2 := by
  let s : SInt K N₀ →+* ℝ := σ.comp (SInt K N₀).subtype
  have sinj : Function.Injective s := σ.injective.comp Subtype.val_injective
  have hβ' : 2 < s β := hβ
  have hγ' : 9 / 5 ≤ s γ := hγ
  -- expansion
  obtain ⟨ε, hε, P₀, hexp⟩ := hSV K ((Complex.ofRealHom).comp σ) (SInt K N₀) 2 le_rfl (wset h.w h.v) wset_symm
    (h.dense _ (β' := s β) (γ' := s γ) rfl rfl hβ' (by linarith))
  -- heights
  obtain ⟨N, hN, M, hM, hht⟩ := exists_height N₀ hN₀ ({1, β, γ, γ * γ, β * γ} : Finset (SInt K N₀))
  have hht' : ∀ c ∈ ({1, (β : K), (γ : K), (γ : K) * γ, (β : K) * γ} : Set K),
      IsIntegral ℤ ((N : K) * c) ∧ ∀ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ ≤ M := by
    intro c hc
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact hht 1 (by simp)
    · exact hht β (by simp)
    · exact hht γ (by simp)
    · exact hht (γ * γ) (by simp)
    · exact hht (β * γ) (by simp)
  set D := Fintype.card (K →ₐ[ℚ] ℂ) with hD
  have : Nonempty (K →ₐ[ℚ] ℂ) :=
    ⟨{ (Complex.ofRealHom).comp σ with commutes' := fun r => by simp }⟩
  have hD0 : 0 < D := Fintype.card_pos
  set Λ := Real.log (N * (8 * M)) with hΛ
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNM : (8 : ℝ) ≤ N * (8 * M) := by nlinarith
  have hΛ0 : 0 < Λ := Real.log_pos (by linarith)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD0
  have hM8 : (1 : ℝ) ≤ 8 * M := by linarith
  -- the constant of the criterion
  obtain ⟨C, hC, hW⟩ := fast_mixing_ambient.{0} (ε := ε / 6) (by positivity)
    (c₀ := 1 / (8 * D * Λ)) (by positivity)
  set C₁ := 8 * C with hC₁
  have hC₁0 : 0 < C₁ := by linarith
  -- a fixed element whose zeros are harmless
  set P₁ := P₀ + ⌈Real.exp (Real.exp C / C₁)⌉₊ + 3 with hP₁
  set κ := (nn b c * a.1).trace with hκ
  have hκ0 : κ ≠ 0 := by
    intro h0
    have h1 := congrArg s h.kappa
    rw [← hκ, h0] at h1
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, map_zero] at h1
    nlinarith [mul_pos (by linarith : 0 < s β) (by linarith : 0 < s γ)]
  have hov : γ ^ 2 + β * γ + 1 ≠ 0 := by
    intro h0
    have h1 := congrArg s h0
    simp only [map_mul, map_add, map_pow, map_one, map_zero] at h1
    nlinarith [mul_pos (by linarith : 0 < s β) (by linarith : 0 < s γ)]
  set z₀ : SInt K N₀ := (P₁.factorial : SInt K N₀) * (κ * (γ ^ 2 + β * γ + 1)) with hz₀
  have hz₀0 : z₀ ≠ 0 := by
    refine mul_ne_zero ?_ (mul_ne_zero hκ0 hov)
    intro h0
    have h1 := congrArg s h0
    rw [map_natCast, map_zero] at h1
    exact P₁.factorial_ne_zero (by exact_mod_cast h1)
  obtain ⟨N', hN'1, M', hM', hz₀h⟩ := exists_height N₀ hN₀ {z₀}
  obtain ⟨z1, z2⟩ := hz₀h z₀ (by simp)
  obtain ⟨fin0, -⟩ := prime_count (n := 1) hN₀ hN'1 hM' (z := z₀)
    (fun h0 => hz₀0 (Subtype.ext h0)) ⟨by rwa [pow_one], fun τ => by simpa using z2 τ⟩
  set F₀ := {e : Place (SInt K N₀) | e.1.Prime ∧ e.2 z₀ = 0} with hF₀
  let F : ℕ → Set (Place (SInt K N₀)) := fun n => {e : Place (SInt K N₀) | e.1.Prime ∧ e.2 (cheb β n) = 0}
  have hcheb : ∀ n, 1 ≤ n → (cheb β n : SInt K N₀) ≠ 0 := by
    intro n hn h0
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := congrArg s h0
    rw [cheb_map, map_zero] at h1
    exact (cheb_pos hβ'.le n).1.ne' h1
  have hF : ∀ n, 1 ≤ n → (F n).Finite ∧ ((F n).ncard : ℝ) * Real.log 2 ≤ n * (D * Λ) := by
    intro n hn
    have h1 : Ht N (8 * M) 1 n ((cheb β n : SInt K N₀) : K) := by
      rw [show ((cheb β n : SInt K N₀) : K) = (SInt K N₀).subtype (cheb β n) from rfl, cheb_map]
      exact (cheb_height hht' hM n).1
    exact prime_count hN₀ hN hM8 (fun h0 => hcheb n hn (Subtype.ext h0)) h1
  -- the main step
  have main : ∀ e : Place (SInt K N₀), e.1.Prime → e ∉ F₀ →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C₁ * Real.log e.1 → e ∉ F n) → Ham a b c e := by
    rintro ⟨p, ψ⟩ hp h0 hn
    simp only at hp hn
    have : Fact p.Prime := ⟨hp⟩
    have hz : ψ z₀ ≠ 0 := fun h1 => h0 ⟨hp, h1⟩
    rw [hz₀, map_mul, map_mul, map_natCast] at hz
    have hpP : P₁ < p := by
      by_contra hc
      exact left_ne_zero_of_mul hz ((ZMod.natCast_eq_zero_iff _ _).2
        (Nat.dvd_factorial hp.pos (not_lt.1 hc)))
    have hκψ : ψ κ ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hz)
    have hovψ : ψ (γ ^ 2 + β * γ + 1) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hz)
    have hm := h.map ψ
    have g : Generic (rd ψ a) (rd ψ b) (rd ψ c) (ψ β) (ψ γ) := by
      refine ⟨?_, ?_, ?_⟩
      · have : ((2 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h2
          have := Nat.le_of_dvd (by norm_num) h2
          omega
        exact_mod_cast this
      · rw [kappa_map]; exact hκψ
      · simpa using hovψ
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
    obtain ⟨⟨n1, n2, n3⟩, n4, n5, n6⟩ := hm.ne g
    obtain ⟨s1, s2, s3⟩ := hm.sq
    set H := Subgroup.closure ({cl (rd ψ a), cl (rd ψ b), cl (rd ψ c)} : Set PGL(2, ZMod p)) with hH
    have : Finite PGL(2, ZMod p) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
    have hH0 : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
    have hHp : Real.log (Nat.card H) ≤ 4 * Real.log p := by
      have h1 : Nat.card H ≤ p ^ 4 := (Subgroup.card_le_card_group H).trans card_pgl
      have h2 : (4 : ℝ) * Real.log p = Real.log ((p : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
      rw [h2]
      exact Real.log_le_log hH0 (by exact_mod_cast h1)
    -- the order of `bc`
    set m := orderOf (cl (rd ψ b) * cl (rd ψ c)) with hm'
    have hm0 : 0 < m := orderOf_pos _
    have hmbig : C₁ * Real.log p < m := by
      by_contra hc
      refine hn m hm0 (not_lt.1 hc) ⟨hp, ?_⟩
      change ψ (cheb β m) = 0
      rw [cheb_map]
      exact hm.order g.kap (pow_orderOf_eq_one _)
    have hHm : (m : ℝ) ≤ Nat.card H := by
      have : m ≤ Nat.card H := by
        rw [hm', ← Nat.card_zpowers]
        refine Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le ?_)
        rw [Subgroup.zpowers_le]; exact Subgroup.mul_mem _ mb mc
      exact_mod_cast this
    have hw3 : (cl (rd ψ a) * cl (rd ψ b)) ^ 3 = 1 := by
      have e1 : cl (rd ψ a) * cl (rd ψ b) =
          (SpecialLinearGroup.toPGL.comp (SpecialLinearGroup.map (n := Fin 2) ψ)) h.w := by
        rw [← map_mul, ← map_mul]
        change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
        congr 1
        exact Units.ext rfl
      rw [e1, ← map_pow, h.w3, map_one]
    refine hW _ (cl (rd ψ a)) (cl (rd ψ b)) (cl (rd ψ c)) s1 s2 s3 n1 n2 n3 n4 n5 n6 hw3 ?_ ?_ ?_ ?_
    · rw [Real.le_log_iff_exp_le hH0]
      refine le_trans ?_ (hmbig.le.trans hHm)
      have h1 : Real.exp (Real.exp C / C₁) ≤ p := (Nat.le_ceil _).trans (by
        exact_mod_cast (by omega : ⌈Real.exp (Real.exp C / C₁)⌉₊ ≤ p))
      have h2 := (Real.le_log_iff_exp_le hp0).2 h1
      rw [div_le_iff₀ hC₁0] at h2
      linarith
    · have h1 := (hexp p hp (by omega) ψ).quot (SpecialLinearGroup.toPGL (n := Fin 2) (R := ZMod p))
        (k := 6) (card_image_le.trans (wset_card _ _)) (by norm_num)
      convert h1 using 1
      have e2 : cl (rd ψ a) * cl (rd ψ b) =
          SpecialLinearGroup.toPGL (SpecialLinearGroup.map (n := Fin 2) ψ h.w) := by
        rw [← map_mul, ← map_mul]
        change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
        congr 1
        exact Units.ext rfl
      have e3 : cl (rd ψ a) * cl (rd ψ c) =
          SpecialLinearGroup.toPGL (SpecialLinearGroup.map (n := Fin 2) ψ h.v) := by
        rw [← map_mul, ← map_mul]
        change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
        congr 1
        exact Units.ext rfl
      rw [tset_wset, e2, e3, ← wset_map SpecialLinearGroup.toPGL,
        ← wset_map (SpecialLinearGroup.map (n := Fin 2) ψ)]
      congr!
    · intro x n h1 h2 hx hmem
      rw [walk_gword x n hx.1] at hmem
      have h3 := hm.word g.kap _ n hmem
      set y : ℕ → Bool := fun i => decide (x i = cl (rd ψ b)) with hy
      have h4 : ψ (follow β γ y n).2.1 = 0 := by
        have := congrArg (fun v => v.2.1) (follow_map ψ β γ y n)
        exact this.trans h3
      have h5 : (follow β γ y n).2.1 ≠ 0 := by
        intro h0
        have h6 := congrArg (fun v => v.2.1) (follow_map s β γ y n)
        simp only [tri3, h0, map_zero] at h6
        refine follow_ne hβ'.le hγ' y n h1 (fun i hi hb => ?_) (fun i hi => ?_) h6.symm
        · have := hx.2.1 i hi (by simpa [hy] using hb)
          simp only [hy, this, decide_eq_false_iff_not]
          exact n6.symm
        · obtain ⟨j, hj, e⟩ := hx.2.2 i hi
          exact ⟨j, hj, by simp [hy, e]⟩
      have h7 : Ht N (8 * M) 1 n (((follow β γ y n).2.1 : SInt K N₀) : K) := by
        have h8 := congrArg (fun v => v.2.1) (follow_map (SInt K N₀).subtype β γ y n)
        have h9 := (follow_height hht' hM y n).2.1
        rw [show (((follow β γ y n).2.1 : SInt K N₀) : K) = _ from h8]
        exact h9
      have h8 := prime_le (e := (⟨p, ψ⟩ : Place (SInt K N₀))) hN (by linarith) h4
        (fun h0 => h5 (Subtype.ext h0)) h7
      have h9 := Real.log_le_log hp0 h8
      rw [Real.log_pow, Real.log_pow, ← hD, ← hΛ] at h9
      have h10 : (n : ℝ) ≤ 1 / (8 * D * Λ) * (4 * Real.log p) :=
        h2.trans (mul_le_mul_of_nonneg_left hHp (by positivity))
      have h11 : (D : ℝ) * (n * Λ) ≤ D * (1 / (8 * D * Λ) * (4 * Real.log p) * Λ) := by gcongr
      have h12 : (D : ℝ) * (1 / (8 * D * Λ) * (4 * Real.log p) * Λ) = Real.log p / 2 := by
        field_simp; norm_num
      linarith
    · have h1 : (Nat.card (Subgroup.closure {cl (rd ψ b), cl (rd ψ c)} ⊓
          (Subgroup.closure {cl (rd ψ b), cl (rd ψ c)}).map
            (MulAut.conj (cl (rd ψ a))).toMonoidHom : Subgroup PGL(2, ZMod p)) : ℝ) ≤ 4 := by
        exact_mod_cast hm.overlap g
      have h2 : (0 : ℝ) ≤ Real.log (Nat.card H) := Real.log_nonneg (by exact_mod_cast Nat.card_pos)
      calc _ ≤ C * (4 * Real.log p) * 4 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hHp (by linarith)) h1 (by positivity)
              (by positivity)
        _ = 2 * (C₁ * Real.log p) := by rw [hC₁]; ring
        _ ≤ _ := by linarith
  -- counting
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨F₀.ncard / Real.log 2 ^ 2 + C₁ ^ 2 * (D * Λ / Real.log 2), fun x hx => ?_⟩
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := by linarith
  set T := Finset.Icc 1 ⌊C₁ * Real.log x⌋₊ with hT
  have hTfin : (⋃ n ∈ T, F n).Finite := by
    refine Set.Finite.biUnion T.finite_toSet fun n hn => (hF n ?_).1
    exact (Finset.mem_Icc.1 (Finset.mem_coe.1 hn)).1
  have hsub : {e : Place (SInt K N₀) | e.1.Prime ∧ e.1 ≤ x ∧ ¬ Ham a b c e} ⊆ F₀ ∪ ⋃ n ∈ T, F n := by
    rintro e ⟨h1, h2, h3⟩
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    refine h3 (main e h1 hc.1 fun n hn hn' he => hc.2 ?_)
    refine Set.mem_iUnion₂.2 ⟨n, Finset.mem_Icc.2 ⟨hn, Nat.le_floor (hn'.trans ?_)⟩, he⟩
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h1.pos) h2) hC₁0.le
  refine ⟨(fin0.union hTfin).subset hsub, ?_⟩
  have h1 := (Set.ncard_le_ncard hsub (fin0.union hTfin)).trans (Set.ncard_union_le _ _)
  have h2 : (⋃ n ∈ T, F n).ncard ≤ ∑ n ∈ T, (F n).ncard := Finset.set_ncard_biUnion_le _ _
  have h3 : ∀ n ∈ T, ((F n).ncard : ℝ) ≤ C₁ * Real.log x * (D * Λ / Real.log 2) := by
    intro n hn
    obtain ⟨n1, n2⟩ := Finset.mem_Icc.1 hn
    have n3 : (n : ℝ) ≤ C₁ * Real.log x := (Nat.le_floor_iff (by positivity)).1 n2
    have h4 := (hF n n1).2
    rw [← le_div_iff₀ hl2] at h4
    refine h4.trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right n3 (by positivity)
  have h4 : (∑ n ∈ T, ((F n).ncard : ℝ)) ≤ (C₁ * Real.log x) * (C₁ * Real.log x * (D * Λ / Real.log 2)) := by
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hT, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have h5 : (F₀.ncard : ℝ) ≤ F₀.ncard / Real.log 2 ^ 2 * Real.log x ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    gcongr
  have h6 : ({e : Place (SInt K N₀) | e.1.Prime ∧ e.1 ≤ x ∧ ¬ Ham a b c e}.ncard : ℝ) ≤
      F₀.ncard + ∑ n ∈ T, ((F n).ncard : ℝ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
  calc _ ≤ _ := h6
    _ ≤ F₀.ncard / Real.log 2 ^ 2 * Real.log x ^ 2 +
        (C₁ * Real.log x) * (C₁ * Real.log x * (D * Λ / Real.log 2)) := add_le_add h5 h4
    _ = _ := by ring

/-- Mirrors that meet at angle `π/n` with `n ≥ 7` satisfy the hypothesis on `γ = 2 cos (π/n)` in
Theorem G. -/
theorem angle_bound {n : ℕ} (hn : 7 ≤ n) : 9 / 5 ≤ 2 * Real.cos (Real.pi / n) := by
  have hπ := Real.pi_pos
  have h1 : Real.cos (Real.pi / 7) ≤ Real.cos (Real.pi / n) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) ?_
    exact div_le_div_of_nonneg_left hπ.le (by norm_num) (by exact_mod_cast hn)
  have h3 : (86 / 100 : ℝ) ≤ Real.cos (Real.pi / 7) := by
    refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 7) (y := Real.pi / 6)
      (by positivity) (by linarith) (by linarith))
    rw [Real.cos_pi_div_six]
    have : (172 / 100 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have h4 : Real.cos (3 * (Real.pi / 7)) = -Real.cos (2 * (2 * (Real.pi / 7))) := by
    rw [← Real.cos_pi_sub]; congr 1; ring
  rw [Real.cos_three_mul, Real.cos_two_mul, Real.cos_two_mul] at h4
  set c := Real.cos (Real.pi / 7)
  have h5 : (c + 1) * (8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1) = 0 := by linear_combination h4
  have h6 : 8 * c ^ 3 - 4 * c ^ 2 - 4 * c + 1 = 0 :=
    (mul_eq_zero.1 h5).resolve_left (by linarith)
  by_contra hc
  have h7 : c < 9 / 10 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h7.le), mul_nonneg (mul_nonneg (sub_nonneg.2 h3)
    (sub_nonneg.2 h7.le)) (by linarith : (0 : ℝ) ≤ c)]

end HardCase
