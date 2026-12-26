import HardCase.FewBad
import HardCase.PairGap

/-! Involutions of `PGL(2, F)` as matrices of trace 0, and what the conditions of `FewBad.lean` give in
the group. -/

namespace HardCase

open Matrix MatrixGroups Finset
open Classical

/-! ### A normal form for words in three involutions -/

section NF

/-- left multiplication by `a` -/
def la : Fin 6 → Fin 6 := ![1, 0, 3, 2, 5, 4]
/-- left multiplication by `b` -/
def lb : Fin 6 → Fin 6 := ![2, 4, 0, 5, 1, 3]

/-- left multiplication by a letter: 0 is `a`, 1 is `b`, 2 is `c` -/
def ml (l : Fin 3) (w : Fin 6 × List (Fin 6)) : Fin 6 × List (Fin 6) :=
  if l = 0 then (la w.1, w.2) else if l = 1 then (lb w.1, w.2) else
    if w.1 = 0 then match w.2 with
      | [] => (0, [0])
      | s :: L => (s, L)
    else (0, w.1 :: w.2)

/-- the normal form -/
def nf (l : List (Fin 3)) : Fin 6 × List (Fin 6) := l.foldr ml (0, [])

variable {Q : Type*} [Group Q] {a b c : Q}

lemma nf_val (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (h3 : (a * b) ^ 3 = 1)
    (l : List (Fin 3)) : nfv a b c (nf l) = (l.map ![a, b, c]).prod := by
  have hbab : b * (a * b) = a * b * a := by
    have h4 : a * b * a * (b * a * b) = 1 := by rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    have h5 : (a * b * a)⁻¹ = a * b * a := by
      rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb, mul_assoc]
    rw [← mul_assoc, ← inv_eq_of_mul_eq_one_right h4, h5]
  have aa : ∀ z, a * (a * z) = z := fun z => by rw [← mul_assoc, ha, one_mul]
  have bb : ∀ z, b * (b * z) = z := fun z => by rw [← mul_assoc, hb, one_mul]
  have cc : ∀ z, c * (c * z) = z := fun z => by rw [← mul_assoc, hc, one_mul]
  have ea : ∀ i, a * sy a b i = sy a b (la i) := by
    intro i; fin_cases i <;> simp [sy, la, mul_assoc, ha, aa]
  have eb : ∀ i, b * sy a b i = sy a b (lb i) := by
    intro i
    fin_cases i
    · simp [sy, lb]
    · simp [sy, lb]
    · simpa [sy, lb] using hb
    · simpa [sy, lb] using hbab
    · simp [sy, lb, bb]
    · change b * (a * b * a) = a * b
      rw [← hbab, bb]
  have step : ∀ (i : Fin 3) (w : Fin 6 × List (Fin 6)), nfv a b c (ml i w) = ![a, b, c] i * nfv a b c w := by
    rintro i ⟨s, L⟩
    fin_cases i
    · change sy a b (la s) * _ = a * (sy a b s * _)
      rw [← mul_assoc, ea]; rfl
    · change sy a b (lb s) * _ = b * (sy a b s * _)
      rw [← mul_assoc, eb]; rfl
    · by_cases h0 : s = 0
      · subst h0
        cases L with
        | nil => simp [ml, nfv, sy]
        | cons r L => simp [ml, nfv, sy, mul_assoc, cc]
      · have : ml 2 (s, L) = (0, s :: L) := by simp [ml, h0]
        change nfv a b c (ml 2 (s, L)) = c * nfv a b c (s, L)
        rw [this]; simp [nfv, sy, mul_assoc]
  induction l with
  | nil => simp [nf, nfv, sy]
  | cons i l ih =>
    change nfv a b c (ml i (nf l)) = _
    rw [step, ih, List.map_cons, List.prod_cons]

end NF

section PGL
variable {F : Type} [Field F]

lemma cl_one_iff {g : GL (Fin 2) F} : cl g = 1 ↔ ∃ s : F, g.1 = s • 1 := by
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.1, by rw [GeneralLinearGroup.coe_scalar]; ext i j; simp [Matrix.scalar_apply, Matrix.one_apply,
      Matrix.diagonal_apply]⟩
  · rintro ⟨s, hs⟩
    have h0 : s ≠ 0 := by
      rintro rfl
      have := (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
      rw [hs] at this
      simp at this
    refine ⟨Units.mk0 s h0, Units.ext ?_⟩
    rw [hs, GeneralLinearGroup.coe_scalar]; ext i j; simp [Matrix.scalar_apply, Matrix.one_apply,
      Matrix.diagonal_apply]

lemma det_ne (g : GL (Fin 2) F) : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

/-- an involution has trace 0 -/
lemma tr_zero {g : GL (Fin 2) F} (h2 : cl g ^ 2 = 1) (h1 : cl g ≠ 1) : g.1.trace = 0 := by
  by_contra h
  rw [← map_pow] at h2
  obtain ⟨s, hs⟩ := cl_one_iff.1 h2
  apply h1
  rw [cl_one_iff]
  have h3 := cayley g.1
  have h4 : g.1 * g.1 = s • 1 := by rw [← hs, pow_two]; rfl
  rw [h4] at h3
  refine ⟨g.1.trace⁻¹ * (s + g.1.det), ?_⟩
  have h5 : g.1.trace • g.1 = (s + g.1.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    rw [add_smul, h3, neg_smul, neg_add_cancel_right]
  rw [mul_smul, ← h5, smul_smul, inv_mul_cancel₀ h, one_smul]

lemma two_of {A B : GL (Fin 2) F} (c2 : (2 : F) ≠ 0) (c3 : (3 : F) ≠ 0) (a2 : cl A ^ 2 = 1) (a1 : cl A ≠ 1)
    (b2 : cl B ^ 2 = 1) (b1 : cl B ≠ 1) (h3 : (cl A * cl B) ^ 3 = 1) (hab : cl A ≠ cl B) : Two A.1 B.1 := by
  refine ⟨tr_zero a2 a1, tr_zero b2 b1, det_ne A, det_ne B, ?_, c2, c3⟩
  rw [← map_mul, ← map_pow] at h3
  obtain ⟨s, hs⟩ := cl_one_iff.1 h3
  set M := A.1 * B.1 with hM
  have h4 : M * M * M = s • 1 := by
    rw [← hs]; simp only [pow_succ, pow_zero, one_mul]; rfl
  have h5 := cayley M
  rw [← det_mul, ← hM]
  by_contra hne
  have h6 : M * M * M = (M.trace ^ 2 - M.det) • M + (-(M.trace * M.det)) • 1 := by
    calc M * M * M = (M.trace • M + (-M.det) • 1) * M := by rw [← h5]
      _ = M.trace • (M * M) + (-M.det) • M := by rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul]
      _ = _ := by rw [h5]; module
  have hne' : M.trace ^ 2 - M.det ≠ 0 := sub_ne_zero.2 hne
  apply hab
  have h7 : cl (A * B) = 1 := by
    rw [cl_one_iff]
    refine ⟨(M.trace ^ 2 - M.det)⁻¹ * (s + M.trace * M.det), ?_⟩
    have h8 : (M.trace ^ 2 - M.det) • M = (s + M.trace * M.det) • (1 : Matrix (Fin 2) (Fin 2) F) := by
      rw [add_smul, ← h4, h6]; module
    change M = _
    rw [mul_smul, ← h8, smul_smul, inv_mul_cancel₀ hne', one_smul]
  have h7' : cl A * cl B = 1 := h7
  have h8 : (cl A)⁻¹ = cl A := inv_eq_of_mul_eq_one_right (by rw [← pow_two, a2])
  rw [← inv_eq_of_mul_eq_one_right h7', h8]

/-- `tr²/det` does not change under conjugation in `PGL` -/
lemma inv_conj {G G' : GL (Fin 2) F} (z : PGL(2, F)) (h : cl G = z * cl G' * z⁻¹) :
    G.1.trace ^ 2 * G'.1.det = G'.1.trace ^ 2 * G.1.det := by
  obtain ⟨z, rfl⟩ := ProjGenLinGroup.mk_surjective z
  have h1 : cl (z * G' * z⁻¹) = cl G := by rw [h]; rfl
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h1
  have h2 : G.1 = u.1 • (z.1 * G'.1 * (z⁻¹).1) := by
    rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar]
    ext i j; simp [Matrix.scalar_apply, mul_comm]
  have h3 : (z⁻¹).1 * z.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
  have h4 : (z.1 * G'.1 * (z⁻¹).1).trace = G'.1.trace := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, h3, one_mul]
  have h5 : (z.1 * G'.1 * (z⁻¹).1).det = G'.1.det := by
    have := congrArg Matrix.det h3
    rw [det_mul, det_one] at this
    rw [det_mul, det_mul]; linear_combination G'.1.det * this
  rw [h2, trace_smul, det_smul, h4, h5]; simp; ring

/-- the subgroup of classes with square determinant -/
lemma mem_range_of_square {g : GL (Fin 2) F} (h : IsSquare g.1.det) :
    cl g ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range := by
  obtain ⟨r, hr⟩ := h
  have hr0 : r ≠ 0 := by rintro rfl; exact det_ne g (by rw [hr, mul_zero])
  have hdet : (r⁻¹ • g.1).det = 1 := by rw [det_smul, hr, Fintype.card_fin]; field_simp
  refine ⟨QuotientGroup.mk ⟨r⁻¹ • g.1, hdet⟩, ?_⟩
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL ⟨r⁻¹ • g.1, hdet⟩) = _
  symm
  rw [ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨Units.mk0 r⁻¹ (inv_ne_zero hr0), Units.ext ?_⟩
  have e : ∀ i j, (SpecialLinearGroup.toGL ⟨r⁻¹ • g.1, hdet⟩).1 i j = r⁻¹ * g.1 i j := fun _ _ => rfl
  apply mat_ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.coe_scalar, e, mul_comm]

lemma index_two [Finite F] (u v : PGL(2, F))
    (hu : u ∉ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range)
    (hv : v ∉ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range) :
    u⁻¹ * v ∈ (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)).range := by
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨u, rfl⟩ := ProjGenLinGroup.mk_surjective u
  obtain ⟨v, rfl⟩ := ProjGenLinGroup.mk_surjective v
  have h1 : ¬ IsSquare u.1.det := fun h => hu (mem_range_of_square h)
  have h2 : ¬ IsSquare v.1.det := fun h => hv (mem_range_of_square h)
  rw [← map_inv, ← map_mul]
  apply mem_range_of_square
  have h3 : IsSquare (u.1.det * v.1.det) := by
    have q1 := (quadraticChar_neg_one_iff_not_isSquare (F := F)).2 h1
    have q2 := (quadraticChar_neg_one_iff_not_isSquare (F := F)).2 h2
    refine (quadraticChar_one_iff_isSquare (mul_ne_zero (det_ne u) (det_ne v))).1 ?_
    rw [map_mul, q1, q2]; norm_num
  obtain ⟨r, hr⟩ := h3
  have h4 : (u⁻¹).1.det * u.1.det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel]; simp
  refine ⟨(u⁻¹).1.det * r, ?_⟩
  rw [Units.val_mul, det_mul]
  linear_combination ((u⁻¹).1.det) ^ 2 * hr - (u⁻¹).1.det * v.1.det * h4

/-- the group `⟨b, c⟩` keeps `bc - cb` up to sign -/
lemma dih_le' {B C : GL (Fin 2) F} (tB : B.1.trace = 0) (tC : C.1.trace = 0) :
    Subgroup.closure {cl B, cl C} ≤ (nor (co B.1 C.1)).map ProjGenLinGroup.mk := by
  refine (Subgroup.closure_le _).2 ?_
  have hB := sq_scalar tB
  have hC := sq_scalar tC
  rintro _ (rfl | rfl)
  · refine ⟨B, Or.inr ?_, rfl⟩
    simp only [co, mul_sub, sub_mul, ← mul_assoc, hB]
    simp only [mul_assoc, hB]; simp [sub_eq_add_neg]
  · refine ⟨C, Or.inr ?_, rfl⟩
    simp only [co, mul_sub, sub_mul, ← mul_assoc, hC]
    simp only [mul_assoc, hC]; simp

lemma overlap_four [Finite F] {A B C : GL (Fin 2) F} (tA : A.1.trace = 0) (tB : B.1.trace = 0)
    (tC : C.1.trace = 0) (hnc : co B.1 C.1 * (A.1 * co B.1 C.1 * A.1) ≠ A.1 * co B.1 C.1 * A.1 * co B.1 C.1) :
    Nat.card (Subgroup.closure {cl B, cl C} ⊓
      (Subgroup.closure {cl B, cl C}).map (MulAut.conj (cl A)).toMonoidHom : Subgroup PGL(2, F)) ≤ 4 := by
  set N := co B.1 C.1 with hN
  set I := (Subgroup.closure {cl B, cl C} ⊓
      (Subgroup.closure {cl B, cl C}).map (MulAut.conj (cl A)).toMonoidHom : Subgroup PGL(2, F))
  have hAA := sq_scalar tA
  have dA := det_ne A
  have lift : ∀ y : I, ∃ k : GL (Fin 2) F, cl k = y.1 ∧ k ∈ nor N ∧ A⁻¹ * k * A ∈ nor N := by
    rintro ⟨y, h1, z, h2, h3⟩
    obtain ⟨k, rfl⟩ := ProjGenLinGroup.mk_surjective y
    refine ⟨k, rfl, mem_nor (dih_le' tB tC h1), mem_nor (dih_le' tB tC ?_)⟩
    have h4 : cl A * z * (cl A)⁻¹ = cl k := h3
    have h7 : cl (A⁻¹ * k * A) = z := by
      have h8 : cl (A⁻¹ * k * A) = (cl A)⁻¹ * cl k * cl A := rfl
      rw [h8, ← h4]; group
    rw [h7]; exact h2
  choose f hf1 hf2 hf3 using lift
  let s : I → Bool × Bool := fun y =>
    (decide ((f y).1 * N = N * (f y).1), decide ((A⁻¹ * f y * A).1 * N = N * (A⁻¹ * f y * A).1))
  have aux : ∀ x y : GL (Fin 2) F, x ∈ nor N → y ∈ nor N →
      (x.1 * N = N * x.1 ↔ y.1 * N = N * y.1) → (x⁻¹ * y).1 * N = N * (x⁻¹ * y).1 := by
    intro x y hx hy hs
    have h1 : (x⁻¹).1 * x.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel]; rfl
    have h2 : x.1 * (x⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have key : ∀ ε : F, ε * ε = 1 → x.1 * N = ε • (N * x.1) → y.1 * N = ε • (N * y.1) →
        (x⁻¹ * y).1 * N = N * (x⁻¹ * y).1 := by
      intro ε hε ex ey
      have ex' : (x⁻¹).1 * N = ε • (N * (x⁻¹).1) := by
        calc _ = (x⁻¹).1 * (N * x.1) * (x⁻¹).1 := by simp only [mul_assoc, h2, mul_one]
          _ = (x⁻¹).1 * (ε • (x.1 * N)) * (x⁻¹).1 := by rw [ex, smul_smul, hε, one_smul]
          _ = _ := by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h1, one_mul]
      rw [Units.val_mul, mul_assoc, ey, mul_smul_comm, ← mul_assoc, ex', smul_mul_assoc, smul_smul, hε,
        one_smul, mul_assoc]
    by_cases hc : x.1 * N = N * x.1
    · exact key 1 (one_mul 1) (by rw [one_smul]; exact hc) (by rw [one_smul]; exact hs.1 hc)
    · exact key (-1) (by norm_num) (by rw [neg_one_smul]; exact hx.resolve_left hc)
        (by rw [neg_one_smul]; exact hy.resolve_left fun h => hc (hs.2 h))
  have hinj : Function.Injective s := by
    intro x y hxy
    simp only [s, Prod.mk.injEq, decide_eq_decide] at hxy
    have h1 := aux _ _ (hf2 x) (hf2 y) hxy.1
    have h2 := aux _ _ (hf3 x) (hf3 y) hxy.2
    have e : (A⁻¹ * f x * A)⁻¹ * (A⁻¹ * f y * A) = A⁻¹ * ((f x)⁻¹ * f y) * A := by group
    rw [e] at h2
    set k := (f x)⁻¹ * f y with hk
    have i1 : A.1 * (A⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel]; rfl
    have h3 : k.1 * (A.1 * N * A.1) = A.1 * N * A.1 * k.1 := by
      have h4 : (A⁻¹).1 * k.1 * A.1 * N = N * ((A⁻¹).1 * k.1 * A.1) := h2
      have h5 : (A⁻¹).1 = (-A.1.det)⁻¹ • A.1 := by
        have : A.1 * ((-A.1.det)⁻¹ • A.1) = 1 := by
          rw [mul_smul_comm, hAA, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 dA), one_smul]
        calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * ((-A.1.det)⁻¹ • A.1)) := by rw [this, mul_one]
          _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel]; simp
      calc k.1 * (A.1 * N * A.1) = A.1 * ((A⁻¹).1 * k.1 * A.1 * N) * A.1 := by
            simp only [← mul_assoc, i1, one_mul]
        _ = A.1 * N * (A⁻¹).1 * k.1 * (A.1 * A.1) := by rw [h4]; simp only [mul_assoc]
        _ = _ := by
          rw [h5, hAA]
          simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul,
            mul_inv_cancel₀ (neg_ne_zero.2 dA), one_smul]
    obtain ⟨r, hr⟩ := scalar_of h1 h3 hnc
    have h4 : cl k = 1 := cl_one_iff.2 ⟨r, hr⟩
    have h5 : cl k = (cl (f x))⁻¹ * cl (f y) := by rw [← map_inv, ← map_mul]
    rw [h5, inv_mul_eq_one, hf1, hf1] at h4
    exact Subtype.ext h4
  calc Nat.card I ≤ Nat.card (Bool × Bool) := Nat.card_le_card_of_injective s hinj
    _ = 4 := by simp

end PGL

end HardCase
