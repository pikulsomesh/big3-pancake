import HardCase.OneLarge
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-! Theorem E of `lovasz/RANDOM_WALKS.md`, as a case of Theorem G. -/

namespace HardCase.ThmE

open HardCase Matrix MatrixGroups

/-- For the matrices `a = [[1/2, 3/4], [1, -1/2]]`, `b = [[1, 0], [0, -1]]`, `c = [[5, -12], [2, -5]]`
modulo `p`, the Cayley graph of the group that they generate in `PGL(2, p)` has a Hamilton cycle. -/
def Good (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b c : GL (Fin 2) (ZMod p), a.1 = !![1 / 2, 3 / 4; 1, -1 / 2] → b.1 = !![1, 0; 0, -1] →
    c.1 = !![5, -12; 2, -5] →
    HamCay (ProjGenLinGroup.mk a) (ProjGenLinGroup.mk b) (ProjGenLinGroup.mk c)

/-- the element `1/2` of `ℤ[1/2]` -/
def half : SInt ℚ 2 := ⟨1 / 2, 1, by
  have : ((2 : ℕ) : ℚ) ^ 1 * (1 / 2) = 1 := by norm_num
  rw [this]; exact isIntegral_one⟩

lemma two_half : 2 * half = 1 := Subtype.ext (by
  change (2 : ℚ) * (1 / 2) = 1
  norm_num)

/-- `a` over `ℤ[1/2]` -/
def aR : GL (Fin 2) (SInt ℚ 2) :=
  have h : (!![half, 3 * half * half; 1, -half] : Matrix (Fin 2) (Fin 2) (SInt ℚ 2)) *
      !![half, 3 * half * half; 1, -half] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    apply mat_ext <;> simp
    · linear_combination (2 * half + 1) * two_half
    · ring
    · linear_combination (2 * half + 1) * two_half
  ⟨_, _, h, h⟩
/-- `-b` over `ℤ[1/2]` -/
def bR : GL (Fin 2) (SInt ℚ 2) :=
  have h : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (SInt ℚ 2)) * !![-1, 0; 0, 1] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  ⟨_, _, h, h⟩
/-- `c` over `ℤ[1/2]` -/
def cR : GL (Fin 2) (SInt ℚ 2) :=
  have h : (!![5, -12; 2, -5] : Matrix (Fin 2) (Fin 2) (SInt ℚ 2)) * !![5, -12; 2, -5] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    apply mat_ext <;> simp <;> norm_num
  ⟨_, _, h, h⟩

lemma mir : Mir aR bR cR 10 (11 * half) where
  tA := by simp [aR, trace_fin_two]
  tB := by simp [bR, trace_fin_two]
  tC := by simp [cR, trace_fin_two]
  dA := by simp only [aR, det_fin_two_of]; linear_combination (-(2 * half + 1)) * two_half
  dB := by simp [bR, det_fin_two]
  dC := by simp only [cR, det_fin_two_of]; norm_num
  ab := by
    simp only [aR, bR, Matrix.mul_fin_two, trace_fin_two_of]; linear_combination (-1) * two_half
  bc := by simp only [bR, cR, Matrix.mul_fin_two, trace_fin_two_of]; norm_num
  ac := by
    simp only [aR, cR, Matrix.mul_fin_two, trace_fin_two_of]
    linear_combination (3 * half + 12) * two_half

/-- the elements of `ℤ[1/2]` modulo an odd prime -/
lemma cast_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : ℚ} {n : ℕ} {m : ℤ} (h : (2 : ℚ) ^ n * x = m) :
    (2 : ZMod p) ^ n * (x : ZMod p) = m := by
  have h1 : (2 : ℤ) ^ n * x.num = m * x.den := by
    have h2 : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    have h3 : (2 : ℚ) ^ n * x.num = m * x.den := by
      rw [← h, mul_assoc, Rat.mul_den_eq_num]
    exact_mod_cast h3
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
    exact_mod_cast this
  have h3 : (x.den : ZMod p) ≠ 0 := by
    have h4 : (x.den : ℤ) ∣ 2 ^ n := by
      have h5 : (x.den : ℤ) ∣ 2 ^ n * x.num := ⟨m, by rw [h1, mul_comm]⟩
      refine IsCoprime.dvd_of_dvd_mul_right ?_ h5
      rw [Int.isCoprime_iff_nat_coprime]
      simpa using x.reduced.symm
    obtain ⟨k, hk⟩ := h4
    intro h0
    have := congrArg (Int.cast : ℤ → ZMod p) hk
    push_cast at this
    rw [h0, zero_mul] at this
    exact pow_ne_zero n h2 this
  have h4 := congrArg (Int.cast : ℤ → ZMod p) h1
  push_cast at h4
  rw [Rat.cast_def, ← mul_div_assoc, h4, mul_div_assoc, div_self h3, mul_one]

/-- reduction modulo an odd prime -/
noncomputable def toZ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : SInt ℚ 2 →+* ZMod p :=
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
    exact_mod_cast this
  have ex : ∀ x : SInt ℚ 2, ∃ (n : ℕ) (m : ℤ), (2 : ℚ) ^ n * x = m := by
    rintro ⟨x, n, hn⟩
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 hn
    exact ⟨n, m, by simpa using hm.symm⟩
  { toFun := fun x => ((x : ℚ) : ZMod p)
    map_one' := by simp
    map_zero' := by simp
    map_mul' := fun x y => by
      obtain ⟨n, m, h⟩ := ex x
      obtain ⟨n', m', h'⟩ := ex y
      have h1 := cast_eq hp (x := (x : ℚ) * y) (n := n + n') (m := m * m') (by
        push_cast; rw [← h, ← h']; ring)
      have h3 := cast_eq hp h
      have h4 := cast_eq hp h'
      push_cast at h1
      rw [← h3, ← h4] at h1
      refine mul_left_cancel₀ (pow_ne_zero (n + n') h2) ?_
      change (2 : ZMod p) ^ (n + n') * (((x : ℚ) * y : ℚ) : ZMod p) = _
      rw [h1]; ring
    map_add' := fun x y => by
      obtain ⟨n, m, h⟩ := ex x
      obtain ⟨n', m', h'⟩ := ex y
      have h1 := cast_eq hp (x := (x : ℚ) + y) (n := n + n') (m := 2 ^ n' * m + 2 ^ n * m') (by
        push_cast; rw [← h, ← h']; ring)
      have h3 := cast_eq hp h
      have h4 := cast_eq hp h'
      push_cast at h1
      rw [← h3, ← h4] at h1
      refine mul_left_cancel₀ (pow_ne_zero (n + n') h2) ?_
      change (2 : ZMod p) ^ (n + n') * (((x : ℚ) + y : ℚ) : ZMod p) = _
      rw [h1]; ring }

lemma reduce {p : ℕ} [Fact p.Prime] {ψ : SInt ℚ 2 →+* ZMod p} {a b c : GL (Fin 2) (ZMod p)}
    (ha : a.1 = !![1 / 2, 3 / 4; 1, -1 / 2]) (hb : b.1 = !![1, 0; 0, -1])
    (hc : c.1 = !![5, -12; 2, -5]) :
    Ham.cl' ψ aR = ProjGenLinGroup.mk a ∧ Ham.cl' ψ bR = ProjGenLinGroup.mk b ∧
      Ham.cl' ψ cR = ProjGenLinGroup.mk c := by
  have m2 : ψ 2 = 2 := map_ofNat ψ 2
  have m3 : ψ 3 = 3 := map_ofNat ψ 3
  have m5 : ψ 5 = 5 := map_ofNat ψ 5
  have m12 : ψ 12 = 12 := map_ofNat ψ 12
  have h1 : 2 * ψ half = 1 := by
    have := congrArg ψ two_half
    rwa [map_mul, map_one, m2] at this
  have h2 : (2 : ZMod p) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have h3 : ψ half = 1 / 2 := by rw [eq_div_iff h2, mul_comm]; exact h1
  have e1 : Ham.cl' ψ aR = ProjGenLinGroup.mk a := by
    unfold Ham.cl'
    congr 1
    apply Units.ext
    rw [ha]
    apply mat_ext <;> simp [aR, h3, m3]
    · have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
      rw [h4]; field_simp
    · field_simp
  have e2 : Ham.cl' ψ bR = ProjGenLinGroup.mk b := by
    unfold Ham.cl'
    rw [ProjGenLinGroup.mk_eq_mk_iff]
    refine ⟨-1, Units.ext ?_⟩
    rw [Units.val_mul, hb]
    apply mat_ext <;> simp [bR, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar]
  have e3 : Ham.cl' ψ cR = ProjGenLinGroup.mk c := by
    unfold Ham.cl'
    congr 1
    apply Units.ext
    rw [hc]
    apply mat_ext <;> simp [cR, m2, m5, m12]
  exact ⟨e1, e2, e3⟩

lemma good_of {p : ℕ} [Fact p.Prime] {ψ : SInt ℚ 2 →+* ZMod p} (h : Ham aR bR cR ⟨p, ψ⟩) : Good p := by
  intro a b c ha hb hc
  obtain ⟨e1, e2, e3⟩ := reduce (ψ := ψ) ha hb hc
  unfold Ham at h
  rwa [e1, e2, e3] at h

/-- **Theorem E** of `RANDOM_WALKS.md`, for all primes and not only those in `𝒫`: the graph has a
Hamilton cycle for all primes with at most `C (log x)²` exceptions up to `x`. Assumed: the theorem of
Salehi Golsefidy and Varjú. -/
theorem theoremE (hSV : SalehiVarju) : ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x →
    ({p : ℕ | ∃ h : p.Prime, (p : ℝ) ≤ x ∧ ¬ @Good p ⟨h⟩}.ncard : ℝ) ≤ C * Real.log x ^ 2 := by
  obtain ⟨C, hC⟩ := theoremG hSV (Rat.castHom ℝ) (N₀ := 2) (by norm_num) mir
    (by change (2 : ℝ) < ((10 : ℚ) : ℝ); norm_num)
    (by change (9 / 5 : ℝ) ≤ ((11 * (1 / 2) : ℚ) : ℝ); norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C + 1 / Real.log 2 ^ 2, fun x hx => ?_⟩
  obtain ⟨hf, hc⟩ := hC x hx
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  set E := {e : Place (SInt ℚ 2) | e.1.Prime ∧ e.1 ≤ x ∧ ¬ Ham aR bR cR e} with hE
  have hsub : {p : ℕ | ∃ h : p.Prime, (p : ℝ) ≤ x ∧ ¬ @Good p ⟨h⟩} ⊆ insert 2 (Sigma.fst '' E) := by
    rintro p ⟨hp, h1, h2⟩
    by_cases h3 : p = 2
    · exact Or.inl h3
    · have : Fact p.Prime := ⟨hp⟩
      exact Or.inr ⟨⟨p, toZ p h3⟩, ⟨hp, h1, fun h4 => h2 (good_of h4)⟩, rfl⟩
  have h1 : {p : ℕ | ∃ h : p.Prime, (p : ℝ) ≤ x ∧ ¬ @Good p ⟨h⟩}.ncard ≤ E.ncard + 1 :=
    (Set.ncard_le_ncard hsub ((hf.image _).insert _)).trans ((Set.ncard_insert_le _ _).trans
      (Nat.add_le_add_right (Set.ncard_image_le hf) 1))
  have h2 : (1 : ℝ) ≤ 1 / Real.log 2 ^ 2 * Real.log x ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
    gcongr
  calc _ ≤ ((E.ncard + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ C * Real.log x ^ 2 + 1 / Real.log 2 ^ 2 * Real.log x ^ 2 := by push_cast; exact add_le_add hc h2
    _ = _ := by ring

/-! ### The hard case -/

/-- **Published theorem, assumed where it is used** (strong approximation: C. R. Matthews, L. N.
Vaserstein and B. Weisfeiler, 1984). A finite set of matrices in `SL_d` over a subring of `ℚ` that
generates a Zariski dense subgroup generates `SL_d(ℤ/p)` for all large primes `p`. -/
def StrongApproximation : Prop :=
  ∀ (τ : ℚ →+* ℂ) (R : Subring ℚ) (d : ℕ), 2 ≤ d → ∀ S : Finset (SpecialLinearGroup (Fin d) R),
    ZDense (τ.comp R.subtype) (Subgroup.closure (S : Set (SpecialLinearGroup (Fin d) R))) →
    ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p → ∀ ψ : R →+* ZMod p,
      (Subgroup.closure (S : Set (SpecialLinearGroup (Fin d) R))).map
        (SpecialLinearGroup.map (n := Fin d) ψ) = ⊤

/-- An element of determinant 1 whose discriminant is a nonzero square has order dividing `(p-1)/2`
in `PGL(2, p)`. -/
lemma split_order {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {g : GL (Fin 2) (ZMod p)} {r : ZMod p}
    (hd : g.1.det = 1) (hr : r ≠ 0) (h : g.1.trace ^ 2 - 4 = r ^ 2) :
    (ProjGenLinGroup.mk g) ^ ((p - 1) / 2) = 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have : ((2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h => hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h)
    exact_mod_cast this
  set t := g.1.trace with ht
  set u := (t + r) / 2 with hu
  set v := (t - r) / 2 with hv
  have huv : u * v = 1 := by
    rw [hu, hv]; field_simp; linear_combination h
  have hs : u + v = t := by rw [hu, hv]; field_simp; ring
  have hdiff : u - v = r := by rw [hu, hv]; field_simp; ring
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have hG : g.1 * g.1 = t • g.1 - 1 := by
    rw [det_fin_two] at hd
    rw [trace_fin_two] at ht
    apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
    · linear_combination -hd
    · ring
    · ring
    · linear_combination -hd
  have pw : ∀ n : ℕ, r • g.1 ^ n = (u ^ n - v ^ n) • g.1 + (v ^ n * u - u ^ n * v) • 1 := by
    intro n
    induction n with
    | zero => simp [hdiff]
    | succ n ih =>
      rw [pow_succ, ← smul_mul_assoc, ih, add_mul, smul_mul_assoc, hG, smul_mul_assoc, one_mul, smul_sub,
        smul_smul]
      have e1 : (u ^ (n + 1) - v ^ (n + 1)) = (u ^ n - v ^ n) * t + (v ^ n * u - u ^ n * v) := by
        rw [← hs]; ring
      have e2 : v ^ (n + 1) * u - u ^ (n + 1) * v = -(u ^ n - v ^ n) := by
        linear_combination (v ^ n - u ^ n) * huv
      rw [e1, e2, add_smul, neg_smul]; abel
  set k := (p - 1) / 2 with hk
  have hpk : k = p / 2 := by
    have : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp
    omega
  have huk := ZMod.pow_div_two_eq_neg_one_or_one p hu0
  rw [← hpk] at huk
  have hvk : v ^ k = u ^ k := by
    have h1 : u ^ k * v ^ k = 1 := by rw [← mul_pow, huv, one_pow]
    rcases huk with h2 | h2 <;> rw [h2] at h1 ⊢
    · simpa using h1
    · linear_combination -h1
  have h3 := pw k
  rw [hvk, sub_self, zero_smul, zero_add, ← mul_sub, hdiff, mul_comm, ← smul_smul] at h3
  have h4 : g.1 ^ k = u ^ k • 1 := smul_right_injective _ hr h3
  rw [← map_pow, ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
  intro z
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, h4]; simp

lemma card_pgl_eq {p : ℕ} [Fact p.Prime] : Nat.card PGL(2, ZMod p) = p * (p ^ 2 - 1) := by
  have h1 : Nat.card (GL (Fin 2) (ZMod p)) = (p ^ 2 - 1) * (p ^ 2 - p) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]; simp [ZMod.card]
  have h2 := (Subgroup.center (GL (Fin 2) (ZMod p))).card_eq_card_quotient_mul_card_subgroup
  have h3 : Nat.card (Subgroup.center (GL (Fin 2) (ZMod p))) = p - 1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar]
    have hinj : Function.Injective (GeneralLinearGroup.scalar (Fin 2) (R := ZMod p)) := by
      intro x y h
      have := congrArg (fun m : GL (Fin 2) (ZMod p) => m.1 0 0) h
      simp only [GeneralLinearGroup.coe_scalar] at this
      exact Units.ext (by simpa using this)
    have h4 := Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at h4
    exact h4.symm
  rw [h1, h3] at h2
  have hp := (Fact.out : p.Prime).two_le
  have h4 : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub, mul_one, pow_two]
  rw [h4, ← mul_assoc] at h2
  have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1) h2
  rw [mul_comm p, this]; rfl

/-- For all large primes `p ≡ 3 (mod 4)` with 6 and 105 squares modulo `p`, the graph of Theorem E is
in the hard case: the group is `PGL(2, p)`, `|bc|` and `|ac|` are odd, the determinants are not squares
(so the graph is bipartite), and 4 divides the order of the group. Assumed: strong approximation. The
condition `χ(345) = -1` of the text is not needed, as Theorem G allows `D ∩ aDa ≠ 1`. -/
theorem hard_case (hSA : StrongApproximation) : ∃ P₀ : ℕ, ∀ p : ℕ, ∀ _ : Fact p.Prime, P₀ ≤ p →
    p % 4 = 3 → IsSquare (6 : ZMod p) → IsSquare (105 : ZMod p) →
    ∀ a b c : GL (Fin 2) (ZMod p), a.1 = !![1 / 2, 3 / 4; 1, -1 / 2] → b.1 = !![1, 0; 0, -1] →
    c.1 = !![5, -12; 2, -5] →
    Subgroup.closure {ProjGenLinGroup.mk a, ProjGenLinGroup.mk b, ProjGenLinGroup.mk c} = ⊤ ∧
    Odd (orderOf (ProjGenLinGroup.mk b * ProjGenLinGroup.mk c)) ∧
    Odd (orderOf (ProjGenLinGroup.mk a * ProjGenLinGroup.mk c)) ∧
    (¬ IsSquare a.1.det ∧ ¬ IsSquare b.1.det ∧ ¬ IsSquare c.1.det) ∧
    4 ∣ Nat.card PGL(2, ZMod p) := by
  have hd := mir.dense ((algebraMap ℚ ℂ).comp (SInt ℚ 2).subtype) (β' := 10) (γ' := 11 / 2)
    (by rw [map_ofNat]; norm_num) (by
      rw [map_mul]
      have : ((algebraMap ℚ ℂ).comp (SInt ℚ 2).subtype) half = 1 / 2 := by
        change (algebraMap ℚ ℂ) (1 / 2) = 1 / 2
        simp
      rw [this]
      have : ((algebraMap ℚ ℂ).comp (SInt ℚ 2).subtype) 11 = 11 := map_ofNat _ 11
      rw [this]; push_cast; ring) (by norm_num) (by norm_num)
  obtain ⟨P₀, hP⟩ := hSA (algebraMap ℚ ℂ) (SInt ℚ 2) 2 le_rfl _ hd
  refine ⟨P₀ + 11, fun p hp hpP h4 h6 h105 a b c ha hb hc => ?_⟩
  have hp2 : p ≠ 2 := by omega
  have ne : ∀ q : ℕ, q.Prime → q < 11 → ((q : ℕ) : ZMod p) ≠ 0 := by
    intro q hq hq11 h0
    have := (Nat.prime_dvd_prime_iff_eq hp.out hq).1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
    omega
  have n2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast ne 2 (by norm_num) (by norm_num)
  have n3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast ne 3 (by norm_num) (by norm_num)
  have n5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast ne 5 (by norm_num) (by norm_num)
  have n7 : (7 : ZMod p) ≠ 0 := by exact_mod_cast ne 7 (by norm_num) (by norm_num)
  have n4 : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero n2 n2
  have hns : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have da : a.1.det = -1 := by rw [ha, det_fin_two_of]; field_simp; norm_num
  have db : b.1.det = -1 := by rw [hb, det_fin_two_of]; norm_num
  have dc : c.1.det = -1 := by rw [hc, det_fin_two_of]; norm_num
  have hodd : Odd ((p - 1) / 2) := by rw [Nat.odd_iff]; omega
  refine ⟨?_, ?_, ?_, ⟨by rwa [da], by rwa [db], by rwa [dc]⟩, ?_⟩
  · -- generation
    set ψ := toZ p hp2
    set H := Subgroup.closure {ProjGenLinGroup.mk a, ProjGenLinGroup.mk b, ProjGenLinGroup.mk c}
    obtain ⟨e1, e2, e3⟩ := reduce (ψ := ψ) ha hb hc
    let φ : SpecialLinearGroup (Fin 2) (SInt ℚ 2) →* PGL(2, ZMod p) :=
      SpecialLinearGroup.toPGL.comp (SpecialLinearGroup.map (n := Fin 2) ψ)
    have fw : φ mir.w = ProjGenLinGroup.mk a * ProjGenLinGroup.mk b := by
      rw [← e1, ← e2]; unfold Ham.cl'
      rw [← map_mul, ← map_mul]
      change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
      congr 1; exact Units.ext rfl
    have fv : φ mir.v = ProjGenLinGroup.mk a * ProjGenLinGroup.mk c := by
      rw [← e1, ← e3]; unfold Ham.cl'
      rw [← map_mul, ← map_mul]
      change ProjGenLinGroup.mk _ = ProjGenLinGroup.mk _
      congr 1; exact Units.ext rfl
    have ma : ProjGenLinGroup.mk a ∈ H := Subgroup.subset_closure (by simp)
    have mb : ProjGenLinGroup.mk b ∈ H := Subgroup.subset_closure (by simp)
    have mc : ProjGenLinGroup.mk c ∈ H := Subgroup.subset_closure (by simp)
    have hle : Subgroup.closure (wset mir.w mir.v : Set (SpecialLinearGroup (Fin 2) (SInt ℚ 2))) ≤
        H.comap φ := by
      have w1 : mir.w ∈ H.comap φ := by rw [Subgroup.mem_comap, fw]; exact H.mul_mem ma mb
      have v1 : mir.v ∈ H.comap φ := by rw [Subgroup.mem_comap, fv]; exact H.mul_mem ma mc
      have b1 : ∀ i, bl mir.w mir.v i ∈ H.comap φ := by
        intro i
        fin_cases i <;> simp only [bl] <;>
          repeat' first | exact w1 | exact v1 | apply Subgroup.mul_mem | apply Subgroup.pow_mem
      rw [Subgroup.closure_le]
      intro x hx
      simp only [wset, Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨⟨j, t⟩, -, rfl⟩ := hx
      have := (H.comap φ).mul_mem ((H.comap φ).inv_mem (b1 0)) (b1 j.succ)
      cases t
      · exact (H.comap φ).inv_mem this
      · exact this
    have hSL : ∀ g : SpecialLinearGroup (Fin 2) (ZMod p), SpecialLinearGroup.toPGL g ∈ H := by
      intro g
      have hg : g ∈ (Subgroup.closure (wset mir.w mir.v :
          Set (SpecialLinearGroup (Fin 2) (SInt ℚ 2)))).map (SpecialLinearGroup.map (n := Fin 2) ψ) := by
        rw [hP p hp.out (by omega) ψ]; exact Subgroup.mem_top _
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hg
      exact hle hy
    have hsq : ∀ g : GL (Fin 2) (ZMod p), IsSquare g.1.det → ProjGenLinGroup.mk g ∈ H := by
      rintro g ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        exact (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero (by rw [hr, mul_zero])
      have hdet : (r⁻¹ • g.1).det = 1 := by rw [det_smul, hr, Fintype.card_fin]; field_simp
      have := hSL ⟨r⁻¹ • g.1, hdet⟩
      convert this using 1
      change _ = ProjGenLinGroup.mk (SpecialLinearGroup.toGL ⟨r⁻¹ • g.1, hdet⟩)
      rw [ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), Units.ext ?_⟩
      have e : ∀ i j, (SpecialLinearGroup.toGL ⟨r⁻¹ • g.1, hdet⟩).1 i j = r⁻¹ * g.1 i j :=
        fun _ _ => rfl
      apply mat_ext <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar, e, mul_comm]
    rw [eq_top_iff]
    intro g _
    obtain ⟨g, rfl⟩ := ProjGenLinGroup.mk_surjective g
    have hg0 : g.1.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _ |>.1 g.isUnit).ne_zero
    by_cases hg : IsSquare g.1.det
    · exact hsq g hg
    · have h1 : IsSquare (b * g).1.det := by
        rw [Units.val_mul, det_mul, db]
        have q1 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hg
        have q2 := (quadraticChar_neg_one_iff_not_isSquare (F := ZMod p)).2 hns
        refine (quadraticChar_one_iff_isSquare (mul_ne_zero (neg_ne_zero.2 one_ne_zero) hg0)).1 ?_
        rw [map_mul, q1, q2]; norm_num
      have h2 := H.mul_mem (H.inv_mem mb) (hsq _ h1)
      rwa [map_mul, inv_mul_cancel_left] at h2
  · obtain ⟨r, hr⟩ := h6
    have hr0 : r ≠ 0 := by
      rintro rfl
      have : (2 : ZMod p) * 3 = 0 := by rw [mul_zero] at hr; rw [← hr]; norm_num
      exact mul_ne_zero n2 n3 this
    refine hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
    rw [← map_mul]
    refine split_order hp2 (r := 4 * r) ?_ (mul_ne_zero n4 hr0) ?_
    · rw [Units.val_mul, det_mul, db, dc]; norm_num
    · rw [Units.val_mul, hb, hc, Matrix.mul_fin_two, trace_fin_two_of]
      linear_combination 16 * hr
  · obtain ⟨r, hr⟩ := h105
    have hr0 : r ≠ 0 := by
      rintro rfl
      have : (3 : ZMod p) * (5 * 7) = 0 := by rw [mul_zero] at hr; rw [← hr]; norm_num
      exact mul_ne_zero n3 (mul_ne_zero n5 n7) this
    refine hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
    rw [← map_mul]
    refine split_order hp2 (r := r / 2) ?_ (div_ne_zero hr0 n2) ?_
    · rw [Units.val_mul, det_mul, da, dc]; norm_num
    · rw [Units.val_mul, ha, hc, Matrix.mul_fin_two, trace_fin_two_of]
      have h44 : (4 : ZMod p) = 2 * 2 := by norm_num
      have : (1 / 2 * 5 + 3 / 4 * 2 + (1 * -12 + -1 / 2 * -5) : ZMod p) = -11 / 2 := by
        rw [h44]; field_simp; norm_num
      rw [this]; field_simp; linear_combination hr
  · rw [card_pgl_eq]
    have h1 : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have := Nat.sq_sub_sq p 1
      simpa using this
    rw [h1]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (by omega) _) _

end HardCase.ThmE
