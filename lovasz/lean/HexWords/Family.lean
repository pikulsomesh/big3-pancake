import HexWords.Rings
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination

/-! Hamilton cycles in a family of groups of order `144 n²`. -/

namespace HexWords.Family

open Subgroup Equiv

/-- Permutations of the lattice modulo `n`, with a permutation of four letters. -/
abbrev H (n : ℕ) := Perm (ZMod n × ZMod n) × Perm (Fin 4)

variable {n : ℕ}

/-- Translation by `t` if `σ` is even, `v ↦ t - v` if `σ` is odd. -/
def nf (t : ZMod n × ZMod n) (σ : Perm (Fin 4)) : H n :=
  (if Perm.sign σ = 1 then Equiv.addLeft t else Equiv.subLeft t, σ)

/-- The reflection in the first root, and `(3 4)`. -/
def A (n : ℕ) : H n :=
  (Function.Involutive.toPerm (fun v => (-v.1 + v.2, v.2)) (fun v => by ext <;> simp),
    swap 2 3)

/-- The reflection in the second root, and `(1 3)`. -/
def B (n : ℕ) : H n :=
  (Function.Involutive.toPerm (fun v => (v.1, v.1 - v.2)) (fun v => by ext <;> simp),
    swap 0 2)

/-- The point reflection `v ↦ w - v`, and `(2 3)`. -/
def C (w : ZMod n × ZMod n) : H n := (Equiv.subLeft w, swap 1 2)

@[simp] lemma A_apply (v : ZMod n × ZMod n) : (A n).1 v = (-v.1 + v.2, v.2) := rfl
@[simp] lemma B_apply (v : ZMod n × ZMod n) : (B n).1 v = (v.1, v.1 - v.2) := rfl
@[simp] lemma C_apply (w v : ZMod n × ZMod n) : (C w).1 v = w - v := rfl
@[simp] lemma A_snd : (A n).2 = swap 2 3 := rfl
@[simp] lemma B_snd : (B n).2 = swap 0 2 := rfl
@[simp] lemma C_snd (w : ZMod n × ZMod n) : (C w).2 = swap 1 2 := rfl

@[simp] lemma nf_snd (t : ZMod n × ZMod n) (σ) : (nf t σ).2 = σ := rfl

lemma nf_even (t v : ZMod n × ZMod n) {σ} (h : Perm.sign σ = 1) : (nf t σ).1 v = t + v := by
  simp [nf, h]
lemma nf_odd (t v : ZMod n × ZMod n) {σ} (h : Perm.sign σ = -1) : (nf t σ).1 v = t - v := by
  simp [nf, h]

lemma nf_mul_even (t t' : ZMod n × ZMod n) {σ σ'} (h : Perm.sign σ = 1) :
    nf t σ * nf t' σ' = nf (t + t') (σ * σ') := by
  refine Prod.ext (Equiv.ext fun v => ?_) rfl
  rcases Int.units_eq_one_or (Perm.sign σ') with h' | h'
  · rw [nf_even _ _ (by simp [h, h'])]
    simp [nf_even _ _ h, nf_even _ _ h', add_assoc]
  · rw [nf_odd _ _ (by simp [h, h'])]
    simp only [Prod.fst_mul, Perm.mul_apply, nf_even _ _ h, nf_odd _ _ h']; abel

lemma nf_mul_odd (t t' : ZMod n × ZMod n) {σ σ'} (h : Perm.sign σ = -1) :
    nf t σ * nf t' σ' = nf (t - t') (σ * σ') := by
  refine Prod.ext (Equiv.ext fun v => ?_) rfl
  rcases Int.units_eq_one_or (Perm.sign σ') with h' | h'
  · rw [nf_odd _ _ (by simp [h, h'])]
    simp only [Prod.fst_mul, Perm.mul_apply, nf_odd _ _ h, nf_even _ _ h']; abel
  · rw [nf_even _ _ (by simp [h, h'])]
    simp only [Prod.fst_mul, Perm.mul_apply, nf_odd _ _ h, nf_odd _ _ h']; abel

lemma nf_one : (nf 0 1 : H n) = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) rfl
  rw [nf_even _ _ (by simp)]; simp

lemma nf_pow (t : ZMod n × ZMod n) {σ} (h : Perm.sign σ = 1) (i : ℕ) :
    nf t σ ^ i = nf (i • t) (σ ^ i) := by
  induction i with
  | zero => simp [nf_one]
  | succ i ih => rw [pow_succ, ih, nf_mul_even _ _ (by simp [h]), succ_nsmul, pow_succ]

lemma nf_inj {t t' : ZMod n × ZMod n} {σ σ'} (h : nf t σ = nf t' σ') : t = t' ∧ σ = σ' := by
  have h2 : σ = σ' := congrArg Prod.snd h
  subst h2
  refine ⟨?_, rfl⟩
  have h1 : (nf t σ).1 0 = (nf t' σ).1 0 := by rw [h]
  rcases Int.units_eq_one_or (Perm.sign σ) with h' | h'
  · simpa [nf_even _ _ h'] using h1
  · simpa [nf_odd _ _ h'] using h1

/-- The first or the second of the two reflections. -/
def P (n : ℕ) (t : Bool) : H n := if t then A n else B n

/-- Compares the permutations of four letters. -/
local macro "snd_tac" t:term : tactic => `(tactic|
  cases $t:term <;> simp only [turn, P, pow_succ, pow_zero, Prod.snd_mul, Prod.snd_one, A_snd,
    B_snd, C_snd, nf_snd, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    <;> decide)

variable (w : ZMod n × ZMod n)

/-- Data of the two rings: length of a turn, its permutation, the offset of the odd half,
the translation and the permutation of the whole ring word. -/
def len (t : Bool) : ZMod n := if t then 2 * w.1 - w.2 else 2 * w.2 - w.1
def rho (t : Bool) : Perm (Fin 4) :=
  if t then swap 0 1 * (swap 0 2 * swap 2 3 * swap 1 2 * swap 2 3 * swap 0 2)
  else swap 1 3 * (swap 2 3 * swap 0 2 * swap 1 2 * swap 0 2 * swap 2 3)
def off (t : Bool) : ZMod n × ZMod n := if t then (w.1, w.1 - w.2) else (-w.1 + w.2, w.2)
def odd (t : Bool) : Perm (Fin 4) := if t then swap 0 1 else swap 1 3
def shift (t : Bool) : ZMod n × ZMod n :=
  if t then (w.2 - 2 * w.1, -w.1 - w.2) else (-w.1 - w.2, w.1 - 2 * w.2)
def xi (t : Bool) : Perm (Fin 4) :=
  if t then swap 0 2 * swap 2 3 * swap 1 2 * swap 2 3 * swap 0 2 * swap 1 2
  else swap 2 3 * swap 0 2 * swap 1 2 * swap 0 2 * swap 2 3 * swap 1 2

lemma sign_rho (t) : Perm.sign (rho t) = 1 := by cases t <;> decide
lemma sign_odd (t) : Perm.sign (odd t) = -1 := by cases t <;> decide
lemma sign_xi (t) : Perm.sign (xi t) = 1 := by cases t <;> decide

lemma odd_eq (t : Bool) : P n (!t) * C w * P n (!t) = nf (off w t) (odd t) := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by snd_tac t)
  rw [nf_odd _ _ (sign_odd t)]
  cases t <;> ext <;> simp [P, off] <;> ring

lemma turn_eq (t : Bool) :
    turn (P n t) (P n (!t)) (C w) = nf (len w t, len w t) (rho t) := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by snd_tac t)
  rw [nf_even _ _ (sign_rho t)]
  cases t <;> ext <;> simp [turn, P, len] <;> ring

lemma shift_eq (t : Bool) :
    P n (!t) * P n t * C w * P n t * P n (!t) * C w = nf (shift w t) (xi t) := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by snd_tac t)
  rw [nf_even _ _ (sign_xi t)]
  cases t <;> ext <;> simp [P, shift] <;> ring

lemma sq_A : A n * A n = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by simp only [pow_succ, pow_zero, Prod.snd_mul, Prod.snd_one, A_snd, B_snd, C_snd]; decide)
  ext <;> simp
lemma sq_B : B n * B n = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by simp only [pow_succ, pow_zero, Prod.snd_mul, Prod.snd_one, A_snd, B_snd, C_snd]; decide)
  ext <;> simp
lemma sq_C : C w * C w = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by simp only [pow_succ, pow_zero, Prod.snd_mul, Prod.snd_one, A_snd, B_snd, C_snd]; decide)
  ext <;> simp
lemma cube_AB : (A n * B n) ^ 3 = 1 := by
  refine Prod.ext (Equiv.ext fun v => ?_) (by simp only [pow_succ, pow_zero, Prod.snd_mul, Prod.snd_one, A_snd, B_snd, C_snd]; decide)
  ext <;> simp [pow_succ]

lemma rho_all : ∀ (t : Bool) (κ : Perm (Fin 4)), Perm.sign κ = 1 → κ 2 = 2 →
    ∃ k < 3, κ = rho t ^ k := by decide

lemma rho_cube (t) : rho t ^ 3 = 1 := by cases t <;> decide

lemma rho_mod (t) (i : ℕ) : rho t ^ i = rho t ^ (i % 3) := by
  conv_lhs => rw [← Nat.div_add_mod i 3, pow_add, pow_mul, rho_cube, one_pow, one_mul]

lemma odd_two (t) : odd t 2 = 2 := by cases t <;> decide

lemma turn_order [NeZero n] (t : Bool) : turn (P n t) (P n (!t)) (C w) ^ (3 * n) = 1 := by
  rw [turn_eq, nf_pow _ (sign_rho t), pow_mul, rho_cube, one_pow, ← nf_one]
  congr 1
  ext <;> simp

/-- Going round the ring meets every even place on its line. -/
lemma ring_even [NeZero n] (h3 : Nat.Coprime n 3) (t : Bool) (hu : IsUnit (len w t))
    {τ s : ZMod n × ZMod n} {π σ : Perm (Fin 4)} (hπ : Perm.sign π = 1) (hσ : Perm.sign σ = 1)
    (h2 : π 2 = σ 2) (hf : s.1 - s.2 = τ.1 - τ.2) :
    ∃ i < 3 * n, nf s σ = nf τ π * turn (P n t) (P n (!t)) (C w) ^ i := by
  obtain ⟨k, hk, e⟩ := rho_all t (π⁻¹ * σ) (by simp [hπ, hσ])
    (by rw [Perm.mul_apply, ← h2]; simp)
  obtain ⟨u, hu⟩ := hu
  let m := ((s.1 - τ.1) * (u⁻¹ : (ZMod n)ˣ)).val
  let i := Nat.chineseRemainder h3 m k
  have him : ((i : ℕ) : ZMod n) = (s.1 - τ.1) * (u⁻¹ : (ZMod n)ˣ) := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 i.2.1]; simp [m]
  have hik : (i : ℕ) % 3 = k := by have := i.2.2; rw [Nat.ModEq, Nat.mod_eq_of_lt hk] at this; exact this
  refine ⟨i, ?_, ?_⟩
  · have := Nat.chineseRemainder_lt_mul h3 m k (NeZero.ne n) (by norm_num)
    rw [mul_comm]; exact this
  · rw [turn_eq, nf_pow _ (sign_rho t), nf_mul_even _ _ hπ, rho_mod, hik, ← e, mul_inv_cancel_left]
    have key : ((i : ℕ) : ZMod n) * len w t = s.1 - τ.1 := by
      rw [him, ← hu, mul_assoc, Units.inv_mul, mul_one]
    congr 1
    ext
    · simp [key]
    · have : ((i : ℕ) • (len w t, len w t)).2 = s.1 - τ.1 := by simp [key]
      rw [Prod.snd_add, this]; linear_combination -hf

/-- One of the hexagons of the ring. -/
lemma ring_place [NeZero n] (h3 : Nat.Coprime n 3) (t : Bool) (hu : IsUnit (len w t))
    {τ s : ZMod n × ZMod n} {π σ : Perm (Fin 4)} (hπ : Perm.sign π = 1) (h2 : π 2 = σ 2)
    (hf : s.1 - s.2 = τ.1 - τ.2 +
      if Perm.sign σ = 1 then 0 else (off w t).1 - (off w t).2) :
    ∃ i < 3 * n, nf s σ = nf τ π * turn (P n t) (P n (!t)) (C w) ^ i ∨
      nf s σ = nf τ π * turn (P n t) (P n (!t)) (C w) ^ i * (P n (!t) * C w * P n (!t)) := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · obtain ⟨i, hi, e⟩ := ring_even w h3 t hu (τ := τ) (s := s) hπ h h2 (by simpa [h] using hf)
    exact ⟨i, hi, Or.inl e⟩
  · have hs : Perm.sign (σ * (odd t)⁻¹) = 1 := by simp [h, sign_odd]
    have ho : (odd t)⁻¹ 2 = 2 := by rw [Perm.inv_eq_iff_eq, odd_two]
    obtain ⟨i, hi, e⟩ := ring_even w h3 t hu (τ := τ) (s := s - off w t) (σ := σ * (odd t)⁻¹) hπ hs
      (by rw [Perm.mul_apply, ho, h2]) (by
        simp [h] at hf
        simp only [Prod.fst_sub, Prod.snd_sub]; linear_combination hf)
    refine ⟨i, hi, Or.inr ?_⟩
    rw [← e, odd_eq, nf_mul_even _ _ hs]; simp

end HexWords.Family
