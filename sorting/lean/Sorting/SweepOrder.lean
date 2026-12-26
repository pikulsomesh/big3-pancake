import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The order of the sweeps does not matter

This is the first item of section 4 of `sorting/computer-tests/README.md`. `n + 1` pancakes stand in a line
at the places `0, …, n`; swapping at gap `i < n` exchanges the places `i` and `i + 1`. No swap is wasted: it
always puts the larger pancake in front of the smaller one, so no pair is swapped back. A left sweep uses
some gaps in decreasing order, a right sweep some gaps in increasing order.

Main result: `sweeps_perm`. What can be reached by a list of sweeps with given numbers of swaps does not
change when the sweeps are put in another order. The proof is the one of Fomin and Stanley: in the
nilCoxeter algebra the sweeps are products that commute, by the Yang-Baxter identity `ybe`.
-/

namespace Big3Sort
open Polynomial

/-! ## Definitions -/

/-- Which pancake is at which place. -/
abbrev Row := ℕ → ℕ

/-- Swap the pancakes at places `i` and `i + 1`. -/
def swapAt (i : ℕ) (σ : Row) : Row := fun x => σ (Equiv.swap i (i + 1) x)

/-- `Sweep L c σ τ`: going through the gaps `L` in order and swapping at `c` of them, never wasting a swap,
turns `σ` into `τ`. -/
def Sweep : List ℕ → ℕ → Row → Row → Prop
  | [], c, σ, τ => c = 0 ∧ σ = τ
  | i :: L, c, σ, τ => Sweep L c σ τ ∨ ∃ c', c = c' + 1 ∧ σ i < σ (i + 1) ∧ Sweep L c' (swapAt i σ) τ

/-- The gaps `n - 1, …, 0` for a left sweep, `0, …, n - 1` for a right sweep. -/
def gaps (n : ℕ) (left : Bool) : List ℕ := if left then (List.range n).reverse else List.range n

/-- Do the sweeps `l` one after the other; `(true, c)` is a left sweep with `c` swaps and `(false, c)` a
right sweep with `c` swaps. -/
def Sweeps (n : ℕ) : List (Bool × ℕ) → Row → Row → Prop
  | [], σ, τ => σ = τ
  | (d, c) :: l, σ, τ => ∃ ρ, Sweep (gaps n d) c σ ρ ∧ Sweeps n l ρ τ

/-! ## Products in a ring with the nilCoxeter relations -/

section ring
variable {S : Type*} [Ring S]

/-- The relations of the nilCoxeter algebra. -/
structure Nil (u : ℕ → S) : Prop where
  sq : ∀ i, u i * u i = 0
  far : ∀ i j, i + 2 ≤ j → u i * u j = u j * u i
  braid : ∀ i, u i * (u (i + 1) * u i) = u (i + 1) * (u i * u (i + 1))

/-- `x` commutes with everything. -/
def Cen (x : S) : Prop := ∀ s, s * x = x * s

theorem Cen.neg {x : S} (h : Cen x) : Cen (-x) := fun s => by simp [h s]
theorem Cen.add {x y : S} (h : Cen x) (h' : Cen y) : Cen (x + y) := fun s => by rw [mul_add, add_mul, h, h']

def hh (u : ℕ → S) (x : S) (i : ℕ) : S := 1 + x * u i

theorem hh_add {u : ℕ → S} (hu : Nil u) {x y : S} (hy : Cen y) (i : ℕ) :
    hh u x i * hh u y i = hh u (x + y) i := by
  have : x * u i * (y * u i) = 0 := by
    rw [mul_assoc, ← mul_assoc (u i), hy (u i), mul_assoc y, hu.sq, mul_zero, mul_zero]
  simp only [hh, mul_add, add_mul, mul_one, one_mul, this]; abel

theorem hh_neg {u : ℕ → S} (hu : Nil u) {x : S} (hx : Cen x) (i : ℕ) : hh u x i * hh u (-x) i = 1 := by
  rw [hh_add hu hx.neg]; simp [hh]

theorem hh_neg' {u : ℕ → S} (hu : Nil u) {x : S} (hx : Cen x) (i : ℕ) : hh u (-x) i * hh u x i = 1 := by
  rw [hh_add hu hx]; simp [hh]

theorem hh_far {u : ℕ → S} (hu : Nil u) {x y : S} (hx : Cen x) (hy : Cen y) {i j : ℕ} (hij : i + 2 ≤ j) :
    hh u x i * hh u y j = hh u y j * hh u x i := by
  have : x * u i * (y * u j) = y * u j * (x * u i) := by
    calc x * u i * (y * u j) = x * (u i * y) * u j := by noncomm_ring
      _ = x * y * (u i * u j) := by rw [hy]; noncomm_ring
      _ = y * x * (u j * u i) := by rw [hu.far i j hij, hy x]
      _ = y * (x * u j) * u i := by noncomm_ring
      _ = y * u j * (x * u i) := by rw [← hx]; noncomm_ring
  simp only [hh, mul_add, add_mul, mul_one, one_mul, this]; abel

/-- The Yang-Baxter identity. -/
theorem ybe {u : ℕ → S} (hu : Nil u) {a b : S} (ha : Cen a) (hb : Cen b) (i : ℕ) :
    hh u a i * hh u (a + b) (i + 1) * hh u b i = hh u b (i + 1) * hh u (a + b) i * hh u a (i + 1) := by
  have h1 := hu.sq i
  have h2 := hu.sq (i + 1)
  have h3 := hu.braid i
  unfold hh
  generalize u i = p at *
  generalize u (i + 1) = q at *
  have pa := ha p
  have qa := ha q
  have pb := hb p
  have qb := hb q
  have ab := hb a
  have l : ∀ {c s : S}, s * c = c * s → ∀ t, s * (c * t) = c * (s * t) := fun h t => by
    rw [← mul_assoc, h, mul_assoc]
  have h1' : ∀ t, p * (p * t) = 0 := fun t => by rw [← mul_assoc, h1, zero_mul]
  have h2' : ∀ t, q * (q * t) = 0 := fun t => by rw [← mul_assoc, h2, zero_mul]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_assoc, pa, qa, pb, qb, ab, l pa, l qa, l pb, l qb, l ab,
    h1, h2, h1', h2', h3, mul_zero, add_zero, zero_add]
  abel

/-- The product for a left sweep (the first factor to act stands on the right). -/
def prodL (u : ℕ → S) (x : S) : ℕ → S
  | 0 => 1
  | n + 1 => prodL u x n * hh u x n

/-- The product for a right sweep. -/
def prodR (u : ℕ → S) (x : S) : ℕ → S
  | 0 => 1
  | n + 1 => hh u x n * prodR u x n

theorem prodL_far {u : ℕ → S} (hu : Nil u) {x y : S} (hx : Cen x) (hy : Cen y) (j : ℕ) :
    ∀ n, n + 1 ≤ j → prodL u x n * hh u y j = hh u y j * prodL u x n
  | 0, _ => by simp [prodL]
  | n + 1, h => by
    rw [prodL, mul_assoc, hh_far hu hx hy (by omega), ← mul_assoc, prodL_far hu hx hy j n (by omega), mul_assoc]

/-- **Left sweeps commute.** -/
theorem prodL_comm {u : ℕ → S} (hu : Nil u) {x y : S} (hx : Cen x) (hy : Cen y) :
    ∀ n, prodL u x n * prodL u y n = prodL u y n * prodL u x n ∧
      prodL u x (n + 1) * prodL u y (n + 1) = prodL u y (n + 1) * prodL u x (n + 1)
  | 0 => by
    refine ⟨rfl, ?_⟩
    simp only [prodL, one_mul]
    rw [hh_add hu hy, hh_add hu hx, add_comm]
  | n + 1 => by
    obtain ⟨_, ih⟩ := prodL_comm hu hx hy n
    refine ⟨ih, ?_⟩
    set P := prodL u x n with hP
    set Q := prodL u y n with hQ
    have a1 : prodL u x (n + 1) = P * hh u x n := rfl
    have a2 : prodL u y (n + 1) = Q * hh u y n := rfl
    have a3 : prodL u x (n + 2) = P * hh u x n * hh u x (n + 1) := rfl
    have a4 : prodL u y (n + 2) = Q * hh u y n * hh u y (n + 1) := rfl
    have hz : Cen (x + -y) := hx.add hy.neg
    -- the induction hypothesis with the last factor removed
    have b1 : P * hh u x n * Q = Q * hh u y n * (P * hh u (x + -y) n) := by
      rw [a1, a2] at ih
      calc P * hh u x n * Q = P * hh u x n * (Q * hh u y n) * hh u (-y) n := by
            rw [mul_assoc (P * hh u x n), mul_assoc Q, hh_neg hu hy, mul_one]
        _ = Q * hh u y n * (P * hh u x n) * hh u (-y) n := by rw [ih]
        _ = Q * hh u y n * (P * hh u (x + -y) n) := by
            rw [mul_assoc (Q * hh u y n), mul_assoc P, hh_add hu hy.neg]
    -- the Yang-Baxter identity with the last factor moved
    have b2 : hh u (x + -y) n * hh u x (n + 1) * hh u y n * hh u y (n + 1) =
        hh u y (n + 1) * hh u x n * hh u x (n + 1) := by
      have := ybe hu hz hy n
      rw [show x + -y + y = x by abel] at this
      rw [this, mul_assoc, hh_add hu hy, show x + -y + y = x by abel]
    have c1 := prodL_far hu hx hy (n + 1) n le_rfl
    have c2 := prodL_far hu hy hx (n + 1) n le_rfl
    calc prodL u x (n + 2) * prodL u y (n + 2)
        = P * hh u x n * (hh u x (n + 1) * Q) * hh u y n * hh u y (n + 1) := by rw [a3, a4]; noncomm_ring
      _ = P * hh u x n * Q * (hh u x (n + 1) * hh u y n * hh u y (n + 1)) := by rw [← c2]; noncomm_ring
      _ = Q * hh u y n * P * (hh u (x + -y) n * hh u x (n + 1) * hh u y n * hh u y (n + 1)) := by
          rw [b1]; noncomm_ring
      _ = Q * hh u y n * (P * hh u y (n + 1)) * hh u x n * hh u x (n + 1) := by rw [b2]; noncomm_ring
      _ = prodL u y (n + 2) * prodL u x (n + 2) := by rw [c1, a3, a4]; noncomm_ring

/-- A right sweep is the inverse of a left sweep with the opposite sign. -/
theorem prodR_inv {u : ℕ → S} (hu : Nil u) {x : S} (hx : Cen x) :
    ∀ n, prodL u (-x) n * prodR u x n = 1 ∧ prodR u x n * prodL u (-x) n = 1
  | 0 => by simp [prodL, prodR]
  | n + 1 => by
    obtain ⟨a, b⟩ := prodR_inv hu hx n
    constructor
    · rw [prodL, prodR, mul_assoc, ← mul_assoc (hh u (-x) n), hh_neg' hu hx, one_mul, a]
    · rw [prodL, prodR, mul_assoc, ← mul_assoc (prodR u x n), b, one_mul, hh_neg hu hx]

theorem comm_of_inv {P Q Z : S} (h1 : P * Q = 1) (h2 : Q * P = 1) (h : Z * P = P * Z) : Z * Q = Q * Z := by
  calc Z * Q = Q * P * Z * Q := by rw [h2, one_mul]
    _ = Q * (Z * P) * Q := by rw [h]; noncomm_ring
    _ = Q * Z * (P * Q) := by noncomm_ring
    _ = Q * Z := by rw [h1, mul_one]

/-- The product for a sweep in direction `d`. -/
def prodS (u : ℕ → S) (x : S) (n : ℕ) (d : Bool) : S := if d then prodL u x n else prodR u x n

/-- **All sweeps commute.** -/
theorem prodS_comm {u : ℕ → S} (hu : Nil u) {x y : S} (hx : Cen x) (hy : Cen y) (n : ℕ) (d d' : Bool) :
    prodS u x n d * prodS u y n d' = prodS u y n d' * prodS u x n d := by
  have LL : ∀ {x y : S}, Cen x → Cen y → prodL u x n * prodL u y n = prodL u y n * prodL u x n :=
    fun hx hy => (prodL_comm hu hx hy n).1
  have LR : ∀ {x y : S}, Cen x → Cen y → prodL u x n * prodR u y n = prodR u y n * prodL u x n :=
    fun hx hy => comm_of_inv (prodR_inv hu hy n).1 (prodR_inv hu hy n).2 (LL hx hy.neg)
  have RR : prodR u x n * prodR u y n = prodR u y n * prodR u x n :=
    (comm_of_inv (prodR_inv hu hx n).1 (prodR_inv hu hx n).2 (LR hx.neg hy).symm).symm
  cases d <;> cases d' <;> simp only [prodS, Bool.false_eq_true, ite_true, ite_false]
  · exact RR
  · exact (LR hy hx).symm
  · exact LR hx hy
  · exact LL hx hy

theorem map_prodS {S' : Type*} [Ring S'] (φ : S →+* S') (u : ℕ → S) (x : S) (n : ℕ) (d : Bool) :
    φ (prodS u x n d) = prodS (fun i => φ (u i)) (φ x) n d := by
  have L : ∀ n, φ (prodL u x n) = prodL (fun i => φ (u i)) (φ x) n := by
    intro n
    induction n with
    | zero => simp [prodL]
    | succ n ih => simp [prodL, hh, ih]
  have R : ∀ n, φ (prodR u x n) = prodR (fun i => φ (u i)) (φ x) n := by
    intro n
    induction n with
    | zero => simp [prodR]
    | succ n ih => simp [prodR, hh, ih]
  cases d <;> simp [prodS, L, R]

/-- The generating polynomial of a sweep: the coefficient of `X ^ c` collects the sweeps with `c` swaps. -/
noncomputable def gen (u : ℕ → S) (n : ℕ) (d : Bool) : S[X] := prodS (fun i => C (u i)) X n d

theorem gen_coeff_comm {u : ℕ → S} (hu : Nil u) (n : ℕ) (d d' : Bool) (a b : ℕ) :
    (gen u n d).coeff a * (gen u n d').coeff b = (gen u n d').coeff b * (gen u n d).coeff a := by
  -- two commuting variables `x = C X` and `y = X` over `S[X]`
  have hu' : Nil (S := S[X][X]) (fun i => C (C (u i))) := by
    refine ⟨fun i => ?_, fun i j h => ?_, fun i => ?_⟩
    · rw [← C_mul, ← C_mul, hu.sq]; simp
    · rw [← C_mul, ← C_mul, hu.far i j h, C_mul, C_mul]
    · simp only [← C_mul]; rw [hu.braid]
  have hx : Cen (S := S[X][X]) (C X) := by
    intro s
    ext k : 1
    rw [coeff_mul_C, coeff_C_mul, ← X_mul]
  have hy : Cen (S := S[X][X]) X := fun s => (X_mul).symm
  have key := prodS_comm hu' hx hy n d d'
  have e1 : ∀ d, prodS (S := S[X][X]) (fun i => C (C (u i))) (C X) n d = C (gen u n d) := fun d =>
    (map_prodS (C : S[X] →+* S[X][X]) (fun i => C (u i)) X n d).symm
  have e2 : ∀ d, prodS (S := S[X][X]) (fun i => C (C (u i))) X n d = (gen u n d).map C := fun d => by
    have := map_prodS (mapRingHom (C : S →+* S[X])) (fun i => C (u i)) X n d
    simp only [coe_mapRingHom, map_C, map_X] at this
    exact this.symm
  rw [e1, e2] at key
  have := congrArg (fun f => (f.coeff b).coeff a) key
  simpa only [coeff_C_mul, coeff_mul_C, coeff_map] using this

end ring

/-! ## The swaps as linear maps -/

open Classical in
/-- The nilCoxeter generator: swap at gap `i` if that is not a wasted swap, else `0`. -/
noncomputable def U (i : ℕ) : Module.End ℤ (Row →₀ ℤ) :=
  Finsupp.lsum ℤ fun σ => if σ i < σ (i + 1) then Finsupp.lsingle (swapAt i σ) else 0

theorem U_single (i : ℕ) (σ : Row) :
    U i (Finsupp.single σ 1) = if σ i < σ (i + 1) then Finsupp.single (swapAt i σ) 1 else 0 := by
  classical
  simp only [U, Finsupp.lsum_single]; split_ifs <;> simp

theorem swapAt_left (i : ℕ) (σ : Row) : swapAt i σ i = σ (i + 1) := by simp [swapAt]
theorem swapAt_right (i : ℕ) (σ : Row) : swapAt i σ (i + 1) = σ i := by simp [swapAt]
theorem swapAt_other {i x : ℕ} (σ : Row) (h : x ≠ i) (h' : x ≠ i + 1) : swapAt i σ x = σ x := by
  simp [swapAt, Equiv.swap_apply_of_ne_of_ne h h']

theorem swapAt_eq (i : ℕ) (σ : Row) (x : ℕ) :
    swapAt i σ x = if x = i then σ (i + 1) else if x = i + 1 then σ i else σ x := by
  split_ifs with h h'
  · rw [h, swapAt_left]
  · rw [h', swapAt_right]
  · exact swapAt_other σ h h'

theorem nil_U : Nil U := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun i => ?_⟩ <;> refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_ <;>
    simp only [LinearMap.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  · rw [U_single]
    split_ifs with h
    · rw [U_single, swapAt_left, swapAt_right, ite_eq_right (by omega)]
    · simp
  · have e1 : swapAt j σ i = σ i := swapAt_other σ (by omega) (by omega)
    have e2 : swapAt j σ (i + 1) = σ (i + 1) := swapAt_other σ (by omega) (by omega)
    have e3 : swapAt i σ j = σ j := swapAt_other σ (by omega) (by omega)
    have e4 : swapAt i σ (j + 1) = σ (j + 1) := swapAt_other σ (by omega) (by omega)
    have e5 : swapAt i (swapAt j σ) = swapAt j (swapAt i σ) := by
      funext x; simp only [swapAt_eq]; split_ifs <;> first | rfl | omega
    rw [U_single, U_single]
    split_ifs with a b b <;> simp only [U_single, e1, e2, e3, e4, e5, a, b, ite_true, ite_false, map_zero]
  · have e1 : ∀ ρ : Row, swapAt i ρ (i + 1 + 1) = ρ (i + 1 + 1) := fun ρ => swapAt_other ρ (by omega) (by omega)
    have e2 : ∀ ρ : Row, swapAt (i + 1) ρ i = ρ i := fun ρ => swapAt_other ρ (by omega) (by omega)
    have e5 : swapAt i (swapAt (i + 1) (swapAt i σ)) = swapAt (i + 1) (swapAt i (swapAt (i + 1) σ)) := by
      funext x; simp only [swapAt_eq]; split_ifs <;> first | rfl | omega
    by_cases a : σ i < σ (i + 1) <;> by_cases b : σ (i + 1) < σ (i + 1 + 1) <;>
      by_cases c : σ i < σ (i + 1 + 1) <;>
      first
      | (exfalso; omega)
      | simp only [U_single, swapAt_left, swapAt_right, e1, e2, e5, a, b, c, ite_true, ite_false, map_zero]

/-! ## Reading off what can be reached -/

/-- All entries of the linear map are nonnegative. -/
def NN (f : Module.End ℤ (Row →₀ ℤ)) : Prop := ∀ σ τ, 0 ≤ f (Finsupp.single σ 1) τ

/-- `f` describes the relation `R`: the entry is positive exactly when `R` holds. -/
def Desc (f : Module.End ℤ (Row →₀ ℤ)) (R : Row → Row → Prop) : Prop :=
  NN f ∧ ∀ σ τ, 0 < f (Finsupp.single σ 1) τ ↔ R σ τ

theorem Desc.comp {f g R Q} (hf : Desc f R) (hg : Desc g Q) : Desc (g * f) fun σ τ => ∃ ρ, R σ ρ ∧ Q ρ τ := by
  have key : ∀ σ τ, (g * f) (Finsupp.single σ 1) τ =
      ∑ ρ ∈ (f (Finsupp.single σ 1)).support, f (Finsupp.single σ 1) ρ * g (Finsupp.single ρ 1) τ := by
    intro σ τ
    rw [Module.End.mul_apply]
    conv_lhs => rw [← Finsupp.sum_single (f (Finsupp.single σ 1))]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have nn : ∀ σ τ ρ, 0 ≤ f (Finsupp.single σ 1) ρ * g (Finsupp.single ρ 1) τ := fun σ τ ρ =>
    mul_nonneg (hf.1 _ _) (hg.1 _ _)
  refine ⟨fun σ τ => key σ τ ▸ Finset.sum_nonneg fun ρ _ => nn σ τ ρ, fun σ τ => ?_⟩
  rw [key, Finset.sum_pos_iff_of_nonneg fun ρ _ => nn σ τ ρ]
  constructor
  · rintro ⟨ρ, _, h⟩
    have h1 := hf.1 σ ρ
    have h2 := hg.1 ρ τ
    refine ⟨ρ, (hf.2 _ _).1 (lt_of_le_of_ne h1 ?_), (hg.2 _ _).1 (lt_of_le_of_ne h2 ?_)⟩ <;>
      · intro q; rw [← q] at h; simp at h
  · rintro ⟨ρ, h1, h2⟩
    have h1 := (hf.2 _ _).2 h1
    exact ⟨ρ, Finsupp.mem_support_iff.2 h1.ne', mul_pos h1 ((hg.2 _ _).2 h2)⟩

theorem desc_one : Desc 1 fun σ τ => σ = τ := by
  classical
  have : ∀ σ τ : Row, (1 : Module.End ℤ (Row →₀ ℤ)) (Finsupp.single σ 1) τ = if σ = τ then 1 else 0 := by
    intro σ τ; simp [Finsupp.single_apply]
  refine ⟨fun σ τ => ?_, fun σ τ => ?_⟩ <;> rw [this] <;> split_ifs with h <;> simp [h]

theorem desc_zero : Desc 0 fun _ _ => False := ⟨fun σ τ => by simp, fun σ τ => by simp⟩

theorem Desc.add {f g R Q} (hf : Desc f R) (hg : Desc g Q) : Desc (f + g) fun σ τ => R σ τ ∨ Q σ τ := by
  refine ⟨fun σ τ => add_nonneg (hf.1 σ τ) (hg.1 σ τ), fun σ τ => ?_⟩
  have a := hf.1 σ τ
  have b := hg.1 σ τ
  show _ ↔ (R σ τ ∨ Q σ τ)
  rw [← hf.2, ← hg.2, LinearMap.add_apply, Finsupp.add_apply]; omega

theorem Desc.congr {f R Q} (hf : Desc f R) (h : ∀ σ τ, R σ τ ↔ Q σ τ) : Desc f Q :=
  ⟨hf.1, fun σ τ => (hf.2 σ τ).trans (h σ τ)⟩

theorem desc_U (i : ℕ) : Desc (U i) fun σ τ => σ i < σ (i + 1) ∧ swapAt i σ = τ := by
  classical
  have : ∀ σ τ : Row, U i (Finsupp.single σ 1) τ = if σ i < σ (i + 1) ∧ swapAt i σ = τ then 1 else 0 := by
    intro σ τ
    rw [U_single]
    by_cases a : σ i < σ (i + 1) <;> simp [a, Finsupp.single_apply]
  refine ⟨fun σ τ => ?_, fun σ τ => ?_⟩ <;> rw [this] <;> split_ifs with h <;> simp [h]

/-- The product over a list of gaps, first gap on the right. -/
noncomputable def listProd : List ℕ → (Module.End ℤ (Row →₀ ℤ))[X]
  | [] => 1
  | i :: L => listProd L * (1 + X * C (U i))

theorem desc_list : ∀ (L : List ℕ) (c : ℕ), Desc ((listProd L).coeff c) (Sweep L c)
  | [], c => by
    rw [listProd, coeff_one]
    split_ifs with h
    · exact desc_one.congr fun σ τ => by simp [Sweep, h]
    · exact desc_zero.congr fun σ τ => by simp [Sweep, h]
  | i :: L, 0 => by
    have : (listProd (i :: L)).coeff 0 = (listProd L).coeff 0 := by
      rw [listProd, mul_add, mul_one, coeff_add, X_mul, ← mul_assoc]; simp
    rw [this]
    exact (desc_list L 0).congr fun σ τ => by simp [Sweep]
  | i :: L, c + 1 => by
    have : (listProd (i :: L)).coeff (c + 1) = (listProd L).coeff (c + 1) + (listProd L).coeff c * U i := by
      rw [listProd, mul_add, mul_one, coeff_add, X_mul, ← mul_assoc, coeff_mul_X, coeff_mul_C]
    rw [this]
    refine ((desc_list L (c + 1)).add ((desc_U i).comp (desc_list L c))).congr fun σ τ => ?_
    simp only [Sweep]
    constructor
    · rintro (h | ⟨ρ, ⟨h1, rfl⟩, h2⟩)
      · exact .inl h
      · exact .inr ⟨c, rfl, h1, h2⟩
    · rintro (h | ⟨c', h0, h1, h2⟩)
      · exact .inl h
      · obtain rfl : c = c' := by omega
        exact .inr ⟨_, ⟨h1, rfl⟩, h2⟩

theorem listProd_append (L L' : List ℕ) : listProd (L ++ L') = listProd L' * listProd L := by
  induction L with
  | nil => simp [listProd]
  | cons i L ih => simp [listProd, ih, mul_assoc]

theorem listProd_gaps (n : ℕ) (d : Bool) : listProd (gaps n d) = gen U n d := by
  have L : ∀ n, listProd (List.range n).reverse = prodL (fun i => C (U i)) X n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.reverse_append]; simp [listProd, prodL, hh, ih]
  have R : ∀ n, listProd (List.range n) = prodR (fun i => C (U i)) X n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, listProd_append]; simp [listProd, prodR, hh, ih]
  cases d <;> simp [gaps, gen, prodS, L, R]

theorem sweep_swap (n : ℕ) (a b : Bool × ℕ) (σ τ : Row) :
    (∃ ρ, Sweep (gaps n a.1) a.2 σ ρ ∧ Sweep (gaps n b.1) b.2 ρ τ) ↔
      ∃ ρ, Sweep (gaps n b.1) b.2 σ ρ ∧ Sweep (gaps n a.1) a.2 ρ τ := by
  have h1 := ((desc_list (gaps n a.1) a.2).comp (desc_list (gaps n b.1) b.2)).2 σ τ
  have h2 := ((desc_list (gaps n b.1) b.2).comp (desc_list (gaps n a.1) a.2)).2 σ τ
  refine h1.symm.trans (Iff.trans ?_ h2)
  rw [listProd_gaps, listProd_gaps, gen_coeff_comm nil_U]

/-- **The order of the sweeps does not matter.** If `l'` is a rearrangement of the list of sweeps `l`, each
with its direction and its number of swaps, then the same rows can be reached. In particular, whether `τ`
can be reached with `p` left and `q` right sweeps does not depend on their order. -/
theorem sweeps_perm (n : ℕ) {l l' : List (Bool × ℕ)} (h : l.Perm l') : ∀ σ τ, Sweeps n l σ τ ↔ Sweeps n l' σ τ := by
  induction h with
  | nil => intro σ τ; rfl
  | cons a _ ih => intro σ τ; simp only [Sweeps, ih]
  | swap a b l =>
    intro σ τ
    have := sweep_swap n a b σ
    simp only [Sweeps]
    constructor
    · rintro ⟨ρ, h1, ρ', h2, h3⟩
      obtain ⟨r, r1, r2⟩ := (this ρ').2 ⟨ρ, h1, h2⟩
      exact ⟨r, r1, ρ', r2, h3⟩
    · rintro ⟨ρ, h1, ρ', h2, h3⟩
      obtain ⟨r, r1, r2⟩ := (this ρ').1 ⟨ρ, h1, h2⟩
      exact ⟨r, r1, ρ', r2, h3⟩
  | trans _ _ ih1 ih2 => intro σ τ; rw [ih1, ih2]

end Big3Sort

#print axioms Big3Sort.sweeps_perm
