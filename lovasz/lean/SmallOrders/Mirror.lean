import SmallOrders.Roots
import NoShort.TheoremI

/-! The triangle group and three mirrors given by matrices.

`Mir A B C β γ` says that three 2 × 2 matrices are reflections with given traces. If `cheb β m = 0` and
`cheb γ l = 0`, their classes in `PGL₂` satisfy the relations of `Tri m l` (`rels_pgl`). Over the reals,
for the angles `π/3`, `π/m` and `π/l` or no angle (`l = 0`, `γ ≥ 2`), there are no other relations
(`faithful`). -/

namespace SmallOrders

open Matrix MatrixGroups HardCase NoShort

/-! ### Powers of a product of two reflections -/

section Ring
variable {R : Type*} [CommRing R]

lemma pow_T {T : Matrix (Fin 2) (Fin 2) R} {β : R} (h : T * T = β • T - 1) (n : ℕ) :
    T ^ (n + 1) = cheb β (n + 1) • T - cheb β n • 1 := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [pow_succ, ih, sub_mul, smul_mul_assoc, h, smul_mul_assoc, one_mul]
    have : cheb β (n + 1 + 1) = β * cheb β (n + 1) - cheb β n := rfl
    rw [this]; module

lemma sum_two {Y Z : Matrix (Fin 2) (Fin 2) R} (hY : Y.trace = 0) (hZ : Z.trace = 0) :
    Y * Z + Z * Y = (Y * Z).trace • 1 := by
  rw [trace_fin_two] at hY hZ
  have eY : Y 1 1 = - Y 0 0 := by linear_combination hY
  have eZ : Z 1 1 = - Z 0 0 := by linear_combination hZ
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, eY, eZ] <;> ring

/-- `YZY` for two reflections -/
lemma yzy {Y Z : Matrix (Fin 2) (Fin 2) R} (hY : Y.trace = 0) (dY : Y.det = -1) (hZ : Z.trace = 0) :
    Y * Z * Y = (Y * Z).trace • Y - Z := by
  have h1 : Y * Z = (Y * Z).trace • 1 - Z * Y := by rw [← sum_two hY hZ]; abel
  rw [h1, sub_mul, smul_mul_assoc, one_mul, mul_assoc, sq_one hY dY, mul_one, ← h1]

lemma pow_scalar {Y Z : Matrix (Fin 2) (Fin 2) R} (hY : Y.trace = 0) (dY : Y.det = -1)
    (hZ : Z.trace = 0) (dZ : Z.det = -1) {β : R} (h : (Y * Z).trace = -β) {m : ℕ}
    (hm : cheb β m = 0) : ∃ s : R, (Y * Z) ^ m = s • 1 := by
  rcases m with _ | m
  · exact ⟨1, by simp⟩
  set T := -(Y * Z) with hT
  have h1 : T * T = β • T - 1 := by
    have h2 := yzy hY dY hZ
    calc T * T = Y * Z * Y * Z := by rw [hT]; simp only [neg_mul_neg, mul_assoc]
      _ = _ := by rw [h2, h, sub_mul, sq_one hZ dZ, hT, smul_mul_assoc, neg_smul, smul_neg]
  have h2 := pow_T h1 m
  rw [hm, zero_smul, zero_sub] at h2
  have h3 : Y * Z = (-1 : R) • T := by rw [hT]; simp
  exact ⟨(-1) ^ (m + 1) * -cheb β m, by rw [h3, smul_pow, h2, ← neg_smul, smul_smul]⟩

end Ring

/-! ### The relations in `PGL₂` -/

section Field
variable {F : Type} [Field F]

lemma cl_one_iff {g : GL (Fin 2) F} : cl g = 1 ↔ ∃ s : F, g.1 = s • 1 := by
  rw [cl, ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.1, ?_⟩
    rw [GeneralLinearGroup.coe_scalar]; ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, diagonal_apply]
  · rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      rintro rfl
      have h1 : g.1.det ≠ 0 := (Matrix.isUnits_det_units g).ne_zero
      rw [hs, zero_smul] at h1
      exact h1 (by simp [det_fin_two])
    refine ⟨Units.mk0 s hs0, Units.ext ?_⟩
    rw [GeneralLinearGroup.coe_scalar, hs]; ext i j
    simp [Matrix.scalar_apply, Matrix.one_apply, diagonal_apply]

variable {A B C : GL (Fin 2) F} {β γ : F}

lemma cheb_one : cheb (1 : F) 3 = 0 := by simp [cheb]

lemma rels_pgl (h : Mir A B C β γ) {m l : ℕ} (hm : cheb β m = 0) (hl : cheb γ l = 0) :
    cl A ^ 2 = 1 ∧ cl B ^ 2 = 1 ∧ cl C ^ 2 = 1 ∧ (cl A * cl B) ^ 3 = 1 ∧ (cl B * cl C) ^ m = 1 ∧
      (cl A * cl C) ^ l = 1 := by
  have sq : ∀ X : GL (Fin 2) F, X.1.trace = 0 → X.1.det = -1 → cl X ^ 2 = 1 := fun X h1 h2 => by
    rw [← map_pow, cl_one_iff]
    exact ⟨1, by rw [Units.val_pow_eq_pow_val, pow_two, sq_one h1 h2, one_smul]⟩
  have pw : ∀ (Y Z : GL (Fin 2) F) (n : ℕ), (∃ s : F, (Y.1 * Z.1) ^ n = s • 1) → (cl Y * cl Z) ^ n = 1 := by
    rintro Y Z n ⟨s, hs⟩
    rw [← map_mul, ← map_pow, cl_one_iff]
    exact ⟨s, by rw [Units.val_pow_eq_pow_val, Units.val_mul, hs]⟩
  exact ⟨sq _ h.tA h.dA, sq _ h.tB h.dB, sq _ h.tC h.dC,
    pw _ _ _ (pow_scalar h.tA h.dA h.tB h.dB h.ab cheb_one),
    pw _ _ _ (pow_scalar h.tB h.dB h.tC h.dC h.bc hm), pw _ _ _ (pow_scalar h.tA h.dA h.tC h.dC h.ac hl)⟩

end Field

/-! ### The action on matrices -/

section Real

abbrev Mt := Matrix (Fin 2) (Fin 2) ℝ

/-- `X ↦ - Y X Y` -/
def rfl' (Y : Mt) : Module.End ℝ Mt where
  toFun X := -(Y * X * Y)
  map_add' X X' := by rw [mul_add, add_mul, neg_add]
  map_smul' r X := by simp

lemma rfl_sq {Y : Mt} (h : Y * Y = 1) : rfl' Y * rfl' Y = 1 := by
  apply LinearMap.ext; intro X
  change -(Y * -(Y * X * Y) * Y) = X
  calc _ = (Y * Y) * X * (Y * Y) := by simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = X := by rw [h, one_mul, mul_one]

/-- `X ↦ - Y X Y` as a unit -/
def rfu (Y : Mt) (h : Y * Y = 1) : (Module.End ℝ Mt)ˣ := ⟨rfl' Y, rfl' Y, rfl_sq h, rfl_sq h⟩

lemma rfu_pow {Y Z : Mt} (hY : Y * Y = 1) (hZ : Z * Z = 1) (n : ℕ) (X : Mt) :
    ((rfu Y hY * rfu Z hZ) ^ n).1 X = (Y * Z) ^ n * X * (Z * Y) ^ n := by
  induction n generalizing X with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, Module.End.mul_apply, ih]
    have : (rfu Y hY * rfu Z hZ).1 X = Y * Z * X * (Z * Y) := by
      change -(Y * -(Z * X * Z) * Y) = _
      simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    rw [this, pow_succ, pow_succ']; simp only [mul_assoc]

lemma rfu_one {Y Z : Mt} (hY : Y * Y = 1) (hZ : Z * Z = 1) {n : ℕ} (h : ∃ s : ℝ, (Y * Z) ^ n = s • 1) :
    (rfu Y hY * rfu Z hZ) ^ n = 1 := by
  obtain ⟨s, hs⟩ := h
  have h1 : (Z * Y) ^ n * (Y * Z) ^ n = 1 := by
    clear hs
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ]
      calc _ = Z * Y * ((Z * Y) ^ n * (Y * Z) ^ n) * (Y * Z) := by simp only [mul_assoc]
        _ = Z * (Y * Y) * Z := by rw [ih]; simp only [mul_assoc, one_mul]
        _ = 1 := by rw [hY, mul_one, hZ]
  refine Units.ext (LinearMap.ext fun X => ?_)
  rw [rfu_pow, hs, smul_mul_assoc, one_mul, smul_mul_assoc, ← mul_smul_comm]
  have h2 : s • (Z * Y) ^ n = 1 := by rw [← h1, hs]; simp
  rw [h2, mul_one]; rfl

variable {A B C : GL (Fin 2) ℝ} {β γ : ℝ} {m l : ℕ}

/-- The action of the triangle group on matrices. -/
lemma exists_rep (h : Mir A B C β γ) (hm : cheb β m = 0) (hl : cheb γ l = 0) :
    ∃ ρ : Tri m l →* Module.End ℝ Mt, ∀ i, ρ (ge m l i) = rfl' (![A.1, B.1, C.1] i) := by
  have hA := sq_one h.tA h.dA
  have hB := sq_one h.tB h.dB
  have hC := sq_one h.tC h.dC
  let F : Fin 3 → (Module.End ℝ Mt)ˣ := ![rfu A.1 hA, rfu B.1 hB, rfu C.1 hC]
  have hr : ∀ r ∈ rels m l, FreeGroup.lift F r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    have sq : ∀ (Y : Mt) (hY : Y * Y = 1), rfu Y hY ^ 2 = 1 := fun Y hY => by
      rw [pow_two]; exact Units.ext (rfl_sq hY)
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    · exact sq _ hA
    · exact sq _ hB
    · exact sq _ hC
    · exact rfu_one hA hB (pow_scalar h.tA h.dA h.tB h.dB h.ab cheb_one)
    · exact rfu_one hB hC (pow_scalar h.tB h.dB h.tC h.dC h.bc hm)
    · exact rfu_one hA hC (pow_scalar h.tA h.dA h.tC h.dC h.ac hl)
  refine ⟨(Units.coeHom _).comp (PresentedGroup.toGroup hr), fun i => ?_⟩
  have h1 : ge m l i = PresentedGroup.of i := by rcases fin3 i with rfl | rfl | rfl <;> rfl
  rw [h1, MonoidHom.comp_apply, PresentedGroup.toGroup.of hr]
  rcases fin3 i with rfl | rfl | rfl <;> rfl

/-- The coefficients. -/
def cf (β γ : ℝ) (i j : Fin 3) : ℝ := !![0, 1, γ; 1, 0, β; γ, β, 0] i j

lemma cox (h : Mir A B C β γ) (pm : ∀ k, (m = 0 ∨ k ≤ m) → 0 ≤ cheb β k)
    (pl : ∀ k, (l = 0 ∨ k ≤ l) → 0 ≤ cheb γ k) {ρ : Tri m l →* Module.End ℝ Mt}
    (hρ : ∀ i, ρ (ge m l i) = rfl' (![A.1, B.1, C.1] i)) :
    Cox (ge m l) (od m l) (cf β γ) ρ (![A.1, B.1, C.1]) (sgn m l) where
  sq i := by rcases fin3 i with rfl | rfl | rfl; exacts [ta2, tb2, tc2]
  gen g := by
    induction g using tri_induction with
    | ha => exact ⟨[0], by simp [ge]⟩
    | hb => exact ⟨[1], by simp [ge]⟩
    | hc => exact ⟨[2], by simp [ge]⟩
    | h1 => exact ⟨[], by simp⟩
    | hmul x y hx hy =>
      obtain ⟨L, rfl⟩ := hx
      obtain ⟨L', rfl⟩ := hy
      exact ⟨L ++ L', by simp⟩
  rel i j hij := by
    have sw : ∀ {x y : Tri m l} {k : ℕ}, x * x = 1 → y * y = 1 → (x * y) ^ k = 1 → (y * x) ^ k = 1 := by
      intro x y k hx hy h
      have : y * x = (x * y)⁻¹ := by
        rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_left hy]
      rw [this, inv_pow, h, inv_one]
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl
    exacts [absurd rfl hij, tab, tac, sw ta2 tb2 tab, absurd rfl hij, tbc, sw ta2 tc2 tac,
      sw tb2 tc2 tbc, absurd rfl hij]
  neg i := by
    rw [hρ]
    have key : ∀ Y : Mt, Y * Y = 1 → rfl' Y Y = -Y := fun Y hY => by
      change -(Y * Y * Y) = _; rw [hY, one_mul]
    rcases fin3 i with rfl | rfl | rfl
    exacts [key _ (sq_one h.tA h.dA), key _ (sq_one h.tB h.dB), key _ (sq_one h.tC h.dC)]
  act i j hij := by
    rw [hρ]
    have key : ∀ (Y Z : Mt) (r : ℝ), Y.trace = 0 → Y.det = -1 → Z.trace = 0 → (Y * Z).trace = -r →
        rfl' Y Z = Z + r • Y := fun Y Z r h1 h2 h3 h4 => by
      change -(Y * Z * Y) = _; rw [yzy h1 h2 h3, h4]; module
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact key _ _ _ h.tA h.dA h.tB h.ab
    · exact key _ _ _ h.tA h.dA h.tC h.ac
    · exact key _ _ _ h.tB h.dB h.tA ((trace_mul_comm _ _).trans h.ab)
    · exact absurd rfl hij
    · exact key _ _ _ h.tB h.dB h.tC h.bc
    · exact key _ _ _ h.tC h.dC h.tA ((trace_mul_comm _ _).trans h.ac)
    · exact key _ _ _ h.tC h.dC h.tB ((trace_mul_comm _ _).trans h.bc)
    · exact absurd rfl hij
  symm i j := by
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;> rfl
  symm' i j := by
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl <;> rfl
  coef i j hij k hk := by
    have k3 : ∀ k : ℕ, (3 = 0 ∨ k ≤ 3) → 0 ≤ cheb (1 : ℝ) k := fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp [cheb]
    rcases fin3 i with rfl | rfl | rfl <;> rcases fin3 j with rfl | rfl | rfl
    exacts [absurd rfl hij, k3 k hk, pl k hk, k3 k hk, absurd rfl hij, pm k hk, pl k hk, pm k hk,
      absurd rfl hij]
  par i := by rcases fin3 i with rfl | rfl | rfl <;> exact sgn_gen _

lemma mir_ind (h : Mir A B C β γ) (hβ : β ^ 2 ≠ 4) (hk : β ^ 2 + γ ^ 2 + β * γ ≠ 3) :
    LinearIndependent ℝ ![A.1, B.1, C.1] := by
  have hBB := sq_one h.tB h.dB
  have hCC := sq_one h.tC h.dC
  have tB : (nn B C * B.1).trace = 0 := by
    rw [nn, sub_mul, trace_sub, mul_assoc C.1, hBB, mul_one, Matrix.trace_mul_comm (B.1 * C.1),
      ← mul_assoc, hBB, one_mul, sub_self]
  have tC : (nn B C * C.1).trace = 0 := by
    rw [nn, sub_mul, trace_sub, mul_assoc B.1, hCC, mul_one, Matrix.trace_mul_comm (C.1 * B.1),
      ← mul_assoc, hCC, one_mul, sub_self]
  have hκ : (nn B C * A.1).trace ≠ 0 := by
    intro h0
    have := h.kappa
    rw [h0] at this
    exact hk (by linarith)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  change g 0 • A.1 + g 1 • B.1 + g 2 • C.1 = 0 at hg
  have e0 : g 0 = 0 := by
    have := congrArg (fun X => (nn B C * X).trace) hg
    simp only [mul_add, mul_smul_comm, trace_add, trace_smul, tB, tC, smul_zero, add_zero, mul_zero,
      trace_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hκ
  rw [e0, zero_smul, zero_add] at hg
  have h1 := congrArg (fun X => (B.1 * X).trace) hg
  have h2 := congrArg (fun X => (C.1 * X).trace) hg
  have hcb : (C.1 * B.1).trace = -β := (trace_mul_comm _ _).trans h.bc
  simp only [mul_add, mul_smul_comm, trace_add, trace_smul, hBB, hCC, h.bc, hcb, mul_zero,
    trace_zero, smul_eq_mul, trace_one, Fintype.card_fin, Nat.cast_ofNat] at h1 h2
  have e1 : g 1 = 0 := by
    have : g 1 * (4 - β ^ 2) = 0 := by linear_combination 2 * h1 + β * h2
    exact (mul_eq_zero.1 this).resolve_right (fun h => hβ (by linarith))
  have e2 : g 2 = 0 := by rw [e1] at h2; linarith
  intro i
  rcases fin3 i with rfl | rfl | rfl
  exacts [e0, e1, e2]

lemma rep_val (h : Mir A B C β γ) {ρ : Tri m l →* Module.End ℝ Mt}
    (hρ : ∀ i, ρ (ge m l i) = rfl' (![A.1, B.1, C.1] i)) (L : List (Fin 3)) (X : Mt) :
    ρ (val (ta m l) (tb m l) (tc m l) L) X = (-1 : ℝ) ^ L.length • ((val A B C L).1 * X * (val A B C L)⁻¹.1) := by
  have inv : ∀ i, (![A, B, C] i)⁻¹ = ![A, B, C] i := fun i => by
    rcases fin3 i with rfl | rfl | rfl
    exacts [inv_self h.tA h.dA, inv_self h.tB h.dB, inv_self h.tC h.dC]
  have e : ∀ i, (![A, B, C] i).1 = ![A.1, B.1, C.1] i := fun i => by
    rcases fin3 i with rfl | rfl | rfl <;> rfl
  have e' : ∀ i, ![ta m l, tb m l, tc m l] i = ge m l i := fun i => rfl
  induction L with
  | nil => simp [val]
  | cons i L ih =>
    have h1 : ∀ {G : Type} [Group G] (a b c : G), val a b c (i :: L) = ![a, b, c] i * val a b c L := fun a b c => by
      simp [val]
    have h2 : val (ta m l) (tb m l) (tc m l) (i :: L) = ge m l i * val (ta m l) (tb m l) (tc m l) L := by
      simp [val, ge]
    rw [h2, h1, map_mul, Module.End.mul_apply, ih, hρ, _root_.mul_inv_rev, inv, Units.val_mul, Units.val_mul, e]
    change -(_ * _ * _) = _
    simp only [mul_smul_comm, smul_mul_assoc, List.length_cons, pow_succ, mul_assoc]
    simp

/-- **There are no other relations.** If a word in the three mirrors is a scalar matrix, it is 1 in the
triangle group. -/
theorem faithful (h : Mir A B C β γ) (hm : cheb β m = 0) (hl : cheb γ l = 0)
    (pm : ∀ k, (m = 0 ∨ k ≤ m) → 0 ≤ cheb β k) (pl : ∀ k, (l = 0 ∨ k ≤ l) → 0 ≤ cheb γ k)
    (hβ : β ^ 2 ≠ 4) (hk : β ^ 2 + γ ^ 2 + β * γ ≠ 3) (L : List (Fin 3)) {s : ℝ}
    (hL : (val A B C L).1 = s • 1) : val (ta m l) (tb m l) (tc m l) L = 1 := by
  obtain ⟨ρ, hρ⟩ := exists_rep h hm hl
  have X := cox h pm pl hρ
  have hdet : ∀ L : List (Fin 3), (val A B C L).1.det = (-1) ^ L.length := by
    intro L
    induction L with
    | nil => simp [val]
    | cons i L ih =>
      have h1 : val A B C (i :: L) = ![A, B, C] i * val A B C L := by simp [val]
      have h2 : (![A, B, C] i).1.det = -1 := by
        rcases fin3 i with rfl | rfl | rfl
        exacts [h.dA, h.dB, h.dC]
      rw [h1, Units.val_mul, det_mul, h2, ih, List.length_cons, pow_succ]; ring
  have h1 : (-1 : ℝ) ^ L.length = 1 := by
    rcases neg_one_pow_eq_or ℝ L.length with h1 | h1
    · exact h1
    · have h2 := hdet L
      rw [hL, h1, det_smul, det_one, Fintype.card_fin] at h2
      nlinarith [sq_nonneg s]
  refine X.eq_one (mir_ind h hβ hk) _ fun i => ?_
  have h2 : ∀ Y : Mt, ρ (val (ta m l) (tb m l) (tc m l) L) Y = Y := by
    intro Y
    rw [rep_val h hρ, h1, one_smul]
    have h3 : (val A B C L).1 * Y = Y * (val A B C L).1 := by rw [hL]; simp
    rw [h3, mul_assoc, ← Units.val_mul, mul_inv_cancel]; simp
  rw [h2]
  exact NoShort.Cox.pos_α i

end Real

end SmallOrders
