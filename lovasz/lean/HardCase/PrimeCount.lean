import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Counting the primes of degree one of a number field at which a given element vanishes. -/

namespace HardCase

open NumberField

variable (K : Type) [Field K]

/-- the ring `𝓞_K[1/N]` -/
def SInt (N : ℕ) : Subring K where
  carrier := {x | ∃ n : ℕ, IsIntegral ℤ ((N : K) ^ n * x)}
  zero_mem' := ⟨0, by simpa using isIntegral_zero⟩
  one_mem' := ⟨0, by simpa using isIntegral_one⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have hN : ∀ k : ℕ, IsIntegral ℤ ((N : K) ^ k) := fun k => (isIntegral_natCast (R := ℤ) _).pow k
    have : (N : K) ^ (n + m) * (x + y) = N ^ m * (N ^ n * x) + N ^ n * (N ^ m * y) := by ring
    rw [this]
    exact ((hN m).mul hn).add ((hN n).mul hm)
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : (N : K) ^ (n + m) * (x * y) = (N ^ n * x) * (N ^ m * y) := by ring
    rw [this]; exact hn.mul hm
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by simpa using hn.neg⟩

variable {K} [NumberField K]

/-- `z` has denominator dividing `Nⁿ` and conjugates of size at most `q Mⁿ` -/
def Ht (N : ℕ) (M q : ℝ) (n : ℕ) (z : K) : Prop :=
  IsIntegral ℤ ((N : K) ^ n * z) ∧ ∀ τ : K →ₐ[ℚ] ℂ, ‖τ z‖ ≤ q * M ^ n

variable {N : ℕ} {M q r : ℝ} {n : ℕ} {z y : K}

lemma Ht.add (h : Ht N M q n z) (h' : Ht N M r n y) : Ht N M (q + r) n (z + y) :=
  ⟨by rw [mul_add]; exact h.1.add h'.1, fun τ => by
    rw [map_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h.2 τ) (h'.2 τ))⟩

lemma Ht.neg (h : Ht N M q n z) : Ht N M q n (-z) :=
  ⟨by rw [mul_neg]; exact h.1.neg, fun τ => by rw [map_neg, norm_neg]; exact h.2 τ⟩

/-- multiplication by a fixed element, one step -/
lemma Ht.step {c : K} (hc : IsIntegral ℤ ((N : K) * c)) (hc' : ∀ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ ≤ r * M)
    (hr : 0 ≤ r * M) (h : Ht N M q n z) : Ht N M (r * q) (n + 1) (c * z) :=
  ⟨by
    have : (N : K) ^ (n + 1) * (c * z) = (N * c) * (N ^ n * z) := by ring
    rw [this]; exact hc.mul h.1, fun τ => by
    rw [map_mul, norm_mul]
    calc _ ≤ (r * M) * (q * M ^ n) := mul_le_mul (hc' τ) (h.2 τ) (norm_nonneg _) hr
      _ = _ := by ring⟩

lemma Ht.mono (h : Ht N M q n z) (hq : q ≤ r) (hM : 0 ≤ M) : Ht N M r n z :=
  ⟨h.1, fun τ => (h.2 τ).trans (mul_le_mul_of_nonneg_right hq (pow_nonneg hM n))⟩

/-- a common denominator and a common bound for finitely many elements -/
lemma exists_height (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (S : Finset (SInt K N₀)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ M : ℝ, 1 ≤ M ∧ ∀ c ∈ S, IsIntegral ℤ ((N : K) * c) ∧
      ∀ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, 1, le_rfl, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert c S _ ih =>
    obtain ⟨N, hN, M, hM, h⟩ := ih
    obtain ⟨k, hk⟩ := c.2
    refine ⟨N * N₀ ^ k, Nat.mul_pos hN (pow_pos hN₀ k), M + ∑ τ : K →ₐ[ℚ] ℂ, ‖τ c‖, ?_, ?_⟩
    · have : 0 ≤ ∑ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨?_, fun τ => ?_⟩
        · have : ((N * N₀ ^ k : ℕ) : K) * x = N * ((N₀ : K) ^ k * x) := by push_cast; ring
          rw [this]; exact (isIntegral_natCast (R := ℤ) _).mul hk
        · have := Finset.single_le_sum (f := fun τ : K →ₐ[ℚ] ℂ => ‖τ x‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_univ τ)
          linarith
      · obtain ⟨h1, h2⟩ := h x hx
        refine ⟨?_, fun τ => (h2 τ).trans ?_⟩
        · have : ((N * N₀ ^ k : ℕ) : K) * x = ((N₀ ^ k : ℕ) : K) * (N * x) := by push_cast; ring
          rw [this]; exact (isIntegral_natCast (R := ℤ) _).mul h1
        · have : 0 ≤ ∑ τ : K →ₐ[ℚ] ℂ, ‖τ c‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
          linarith

/-- integers lie in `𝓞_K[1/N]` -/
def intTo (N₀ : ℕ) : 𝓞 K →+* SInt K N₀ :=
  (algebraMap (𝓞 K) K).codRestrict (SInt K N₀) fun x => ⟨0, by
    rw [pow_zero, one_mul]; exact RingOfIntegers.isIntegral_coe x⟩

/-- an integral element as an element of `𝓞_K` -/
def mkO (x : K) (h : IsIntegral ℤ x) : 𝓞 K := ⟨x, h⟩
omit [NumberField K] in
lemma coe_mkO (x : K) (h : IsIntegral ℤ x) : algebraMap (𝓞 K) K (mkO x h) = x := rfl
omit [NumberField K] in
lemma coe_intTo (N₀ : ℕ) (x : 𝓞 K) : (intTo N₀ x : K) = algebraMap (𝓞 K) K x := rfl

/-- a prime of degree one: a prime number `p` and a homomorphism to `ℤ/p` -/
abbrev Place (R : Type) [CommRing R] := Σ p : ℕ, (R →+* ZMod p)

variable {N₀ : ℕ}

/-- the prime ideal -/
def Place.ideal (e : Place (SInt K N₀)) : Ideal (𝓞 K) := RingHom.ker (e.2.comp (intTo N₀))

omit [NumberField K] in
lemma Place.ideal_prime (e : Place (SInt K N₀)) (h : e.1.Prime) : e.ideal.IsPrime := by
  have : Fact e.1.Prime := ⟨h⟩
  exact RingHom.ker_isPrime _

lemma Place.absNorm (e : Place (SInt K N₀)) : Ideal.absNorm e.ideal = e.1 := by
  have hs : Function.Surjective (e.2.comp (intTo N₀)) := fun x => by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨m, by simp⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have := Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv
  rw [Nat.card_zmod] at this
  exact this

lemma Place.ideal_inj (hN : 1 ≤ N₀) {e e' : Place (SInt K N₀)} (h : e.1.Prime)
    (hi : e.ideal = e'.ideal) : e = e' := by
  have h1 : e.1 = e'.1 := by rw [← e.absNorm, ← e'.absNorm, hi]
  obtain ⟨p, φ⟩ := e
  obtain ⟨p', φ'⟩ := e'
  obtain rfl : p = p' := h1
  have : Fact p.Prime := ⟨h⟩
  have key : ∀ x : 𝓞 K, φ (intTo N₀ x) = φ' (intTo N₀ x) := by
    intro x
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (φ (intTo N₀ x))
    have h2 : x - (m : 𝓞 K) ∈ Place.ideal ⟨p, φ⟩ := by
      rw [Place.ideal, RingHom.mem_ker]; simp [hm]
    rw [hi, Place.ideal, RingHom.mem_ker] at h2
    simp only [RingHom.comp_apply, map_sub, map_intCast] at h2
    rw [← hm, sub_eq_zero.1 h2]
  congr 1
  ext x
  obtain ⟨k, hk⟩ := x.2
  have e1 : intTo N₀ (mkO _ hk) = (N₀ : SInt K N₀) ^ k * x := Subtype.ext (by
    rw [coe_intTo, coe_mkO]; simp)
  have h3 := key (mkO _ hk)
  rw [e1, map_mul, map_mul, map_pow, map_pow, map_natCast, map_natCast] at h3
  have hu : (N₀ : ZMod p) ≠ 0 := by
    have hi : (1 / (N₀ : K)) ∈ SInt K N₀ := ⟨1, by
      have : (N₀ : K) ≠ 0 := by exact_mod_cast (by omega : N₀ ≠ 0)
      rw [pow_one, mul_one_div_cancel this]; exact isIntegral_one⟩
    have : (N₀ : SInt K N₀) * ⟨_, hi⟩ = 1 := Subtype.ext (by
      have : (N₀ : K) ≠ 0 := by exact_mod_cast (by omega : N₀ ≠ 0)
      simp [this])
    intro h0
    have := congrArg φ this
    rw [map_mul, map_natCast, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ (pow_ne_zero k hu) h3

/-- the bound for the norm -/
lemma norm_le {z : K} (h : Ht N M 1 n z) (hM : 0 ≤ M) :
    (Ideal.absNorm (Ideal.span {(mkO _ h.1)}) : ℝ) ≤
      ((N * M) ^ n) ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
  rw [Ideal.absNorm_span_singleton]
  have e1 : ((Algebra.norm ℤ (mkO _ h.1)).natAbs : ℝ) =
      ‖(algebraMap ℚ ℂ) (Algebra.norm ℚ ((N : K) ^ n * z))‖ := by
    have := Algebra.coe_norm_int (mkO _ h.1)
    rw [show ((mkO _ h.1 : 𝓞 K) : K) = (N : K) ^ n * z from rfl] at this
    rw [← this]
    simp [Nat.cast_natAbs]
  rw [e1, Algebra.norm_eq_prod_embeddings ℚ ℂ, norm_prod]
  calc _ ≤ ∏ _τ : K →ₐ[ℚ] ℂ, (N * M) ^ n := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun τ _ => ?_
        have := h.2 τ
        rw [one_mul] at this
        rw [map_mul, norm_mul, mul_pow]
        refine mul_le_mul (le_of_eq ?_) this (norm_nonneg _) (by positivity)
        simp
    _ = _ := by simp

lemma mem_ideal {e : Place (SInt K N₀)} {z : SInt K N₀} (hz : e.2 z = 0) (h : Ht N M q n (z : K)) :
    Ideal.span {(mkO _ h.1)} ≤ e.ideal := by
  rw [Ideal.span_singleton_le_iff_mem, Place.ideal, RingHom.mem_ker]
  have : intTo N₀ (mkO _ h.1) = (N : SInt K N₀) ^ n * z := Subtype.ext (by
    rw [coe_intTo, coe_mkO]; simp)
  rw [RingHom.comp_apply, this, map_mul, hz, mul_zero]

lemma span_ne {z : K} (hz : z ≠ 0) (hN : 1 ≤ N) (h : Ht N M q n z) :
    Ideal.span {(mkO _ h.1)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  intro h0
  have h1 := congrArg (algebraMap (𝓞 K) K) h0
  rw [coe_mkO, map_zero] at h1
  have : (N : K) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact mul_ne_zero (pow_ne_zero n this) hz h1

/-- An element of small height vanishes only at small primes. -/
lemma prime_le (hN : 1 ≤ N) (hM : 0 ≤ M) {e : Place (SInt K N₀)} {z : SInt K N₀}
    (hz : e.2 z = 0) (h0 : (z : K) ≠ 0) (h : Ht N M 1 n (z : K)) :
    (e.1 : ℝ) ≤ ((N * M) ^ n) ^ Fintype.card (K →ₐ[ℚ] ℂ) := by
  refine le_trans ?_ (norm_le h hM)
  have h1 := Ideal.absNorm_dvd_absNorm_of_le (mem_ideal hz h)
  rw [Place.absNorm] at h1
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact span_ne h0 hN h)) h1

/-- And at few primes. -/
lemma prime_count (hN₀ : 1 ≤ N₀) (hN : 1 ≤ N) (hM : 1 ≤ M) {z : SInt K N₀} (h0 : (z : K) ≠ 0)
    (h : Ht N M 1 n (z : K)) :
    {e : Place (SInt K N₀) | e.1.Prime ∧ e.2 z = 0}.Finite ∧
      ({e : Place (SInt K N₀) | e.1.Prime ∧ e.2 z = 0}.ncard : ℝ) * Real.log 2 ≤
        n * (Fintype.card (K →ₐ[ℚ] ℂ) * Real.log (N * M)) := by
  classical
  set A := {e : Place (SInt K N₀) | e.1.Prime ∧ e.2 z = 0} with hA
  set I := Ideal.span {(mkO _ h.1)} with hI
  have hI0 : I ≠ ⊥ := span_ne h0 hN h
  have hIn : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hinj : Set.InjOn Place.ideal A := fun e he e' _ hh => Place.ideal_inj hN₀ he.1 hh
  have key : ∀ T : Finset (Place (SInt K N₀)), (T : Set _) ⊆ A → 2 ^ T.card ≤ Ideal.absNorm I := by
    intro T hT
    have h1 : ∏ P ∈ T.image Place.ideal, P ∣ I := by
      refine Finset.prod_primes_dvd _ (fun P hP => ?_) fun P hP => ?_
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hP
        refine Ideal.prime_of_isPrime ?_ (Place.ideal_prime e (hT he).1)
        intro hb
        have := e.absNorm
        rw [hb, Ideal.absNorm_bot] at this
        exact (hT he).1.ne_zero this.symm
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hP
        exact Ideal.dvd_iff_le.2 (mem_ideal (hT he).2 h)
    have h2 := Nat.le_of_dvd hIn (map_dvd Ideal.absNorm h1)
    refine le_trans ?_ h2
    rw [map_prod, Finset.prod_image (fun e he e' he' hh => hinj (hT he) (hT he') hh)]
    calc 2 ^ T.card = ∏ _e ∈ T, 2 := by simp
      _ ≤ _ := Finset.prod_le_prod fun e he => by rw [e.absNorm]; exact (hT he).1.two_le
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (Ideal.absNorm I)
    have := key T hT
    rw [hc] at this
    exact absurd this (not_le.2 Nat.lt_two_pow_self)
  refine ⟨hfin, ?_⟩
  have h3 := key hfin.toFinset (by simp)
  rw [← Set.ncard_eq_toFinset_card A hfin] at h3
  have h4 : ((2 : ℝ) ^ A.ncard) ≤ ((N * M) ^ n) ^ Fintype.card (K →ₐ[ℚ] ℂ) :=
    le_trans (by rw [← hI]; exact_mod_cast h3) (norm_le h (by linarith))
  have h5 := Real.log_le_log (by positivity) h4
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at h5
  linarith

end HardCase
