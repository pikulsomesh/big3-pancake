import Pgl2.Family

/-! Lemma 3 of `lovasz/pgl2/PGL2.md`: if `a` and `bc` fix a common line, the three involutions have a normal form. -/

namespace Pgl2

universe v

open scoped MatrixGroups

variable {F : Type v} [Field F]

/-- The element of `PGL(2, F)` with the matrix `(p q; r t)`. -/
noncomputable def el (p q r t : F) (h : p * t - q * r ≠ 0) : PGL(2, F) :=
  Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero !![p, q; r, t]
    (by rwa [Matrix.det_fin_two_of]))

local notation "ι" => MonoidHom.id PGL(2, F)

lemma el_Mt {p q r t : F} (h : p * t - q * r ≠ 0) : Mt (MonoidHom.id PGL(2, F)) (el p q r t h) p q r t :=
  ⟨_, rfl, rfl⟩

lemma Mt.eq_el {g : PGL(2, F)} {p q r t : F} (h : Mt (MonoidHom.id PGL(2, F)) g p q r t) : g = el p q r t h.det :=
  h.eq Function.injective_id (el_Mt _)

/-- The line of `v` is fixed by the class `g`. -/
def Fixes (g : PGL(2, F)) (v : Fin 2 → F) : Prop :=
  ∃ H : GL (Fin 2) F, Matrix.ProjGenLinGroup.mk H = g ∧ ∃ l : F, (H : Mat F).mulVec v = l • v

/-- conjugation by `(x y; z w)` of determinant `1` -/
lemma Mt.conj {g : PGL(2, F)} {p q r t : F} (h : Mt (MonoidHom.id PGL(2, F)) g p q r t) {x y z w : F}
    (hd : x * w - y * z ≠ 0) :
    Mt (MonoidHom.id PGL(2, F)) (el x y z w hd * g * (el x y z w hd)⁻¹)
      ((x * p + y * r) * w - (x * q + y * t) * z) (-(x * p + y * r) * y + (x * q + y * t) * x)
      ((z * p + w * r) * w - (z * q + w * t) * z) (-(z * p + w * r) * y + (z * q + w * t) * x) := by
  have hd' : w * x - (-y) * (-z) ≠ 0 := by convert hd using 1; ring
  have h1 : (el x y z w hd)⁻¹ = el w (-y) (-z) x hd' := by
    rw [inv_eq_iff_mul_eq_one]
    refine (((el_Mt hd).mul (el_Mt hd')).smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (k := (x * w - y * z)⁻¹)
      (inv_ne_zero hd) ?_ (by ring) (by ring) ?_).eq Function.injective_id (.one _)
    · rw [show x * w + y * -z = x * w - y * z by ring, inv_mul_cancel₀ hd]
    · rw [show z * -y + w * x = x * w - y * z by ring, inv_mul_cancel₀ hd]
  rw [h1]
  exact (((el_Mt hd).mul h).mul (el_Mt hd')).congr (by ring) (by ring) (by ring) (by ring)

/-- An involution has trace `0`. -/
lemma Mt.trace {g : PGL(2, F)} {p q r t : F} (h : Mt (MonoidHom.id PGL(2, F)) g p q r t) (h2 : g * g = 1) (h1 : g ≠ 1) :
    t = -p := by
  have h3 := h.mul h
  rw [h2] at h3
  obtain ⟨k, k0, e1, e2, e3, e4⟩ := (Mt.one (MonoidHom.id PGL(2, F))).conv h3
  by_contra hne
  have h4 : p + t ≠ 0 := fun h => hne (by linear_combination h)
  have q0 : q = 0 := (mul_eq_zero.1 (show q * (p + t) = 0 by linear_combination e2)).resolve_right h4
  have r0 : r = 0 := (mul_eq_zero.1 (show r * (p + t) = 0 by linear_combination e3)).resolve_right h4
  have pt : p = t := by
    have h5 : (p - t) * (p + t) = 0 := by linear_combination e1 - e4
    exact sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right h4)
  have hd := h.det
  have p0 : p ≠ 0 := by rintro rfl; apply hd; rw [q0]; ring
  refine h1 ((h.smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (inv_ne_zero p0) ?_ ?_ ?_ ?_).eq
    Function.injective_id (.one _))
  · rw [inv_mul_cancel₀ p0]
  · rw [q0, mul_zero]
  · rw [r0, mul_zero]
  · rw [← pt, inv_mul_cancel₀ p0]

/-- The order of a diagonal matrix. -/
lemma Mt.order {g : PGL(2, F)} {s : F} (h : Mt (MonoidHom.id PGL(2, F)) g 1 0 0 s) : orderOf g = orderOf s := by
  have h1 : ∀ i : ℕ, Mt (MonoidHom.id PGL(2, F)) (g ^ i) 1 0 0 (s ^ i) := by
    intro i
    induction i with
    | zero => simpa using Mt.one (MonoidHom.id PGL(2, F))
    | succ i ih => rw [pow_succ]; exact (ih.mul h).congr (by ring) (by ring) (by ring) (by ring)
  refine orderOf_eq_orderOf_iff.2 fun i => ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have h3 := h1 i
    rw [h2] at h3
    obtain ⟨k, -, e1, -, -, e2⟩ := (Mt.one _).conv h3
    rw [e2, ← e1]
  · exact ((h1 i).congr rfl rfl rfl h2.symm).eq Function.injective_id (.one _)

/-- The conclusion of Lemma 3. -/
def HasForm (a b c : PGL(2, F)) : Prop :=
  ∃ (P : PGL(2, F)) (s : F), Mt (MonoidHom.id PGL(2, F)) (P * a * P⁻¹) 1 0 1 (-1) ∧
    Mt (MonoidHom.id PGL(2, F)) (P * b * P⁻¹) 0 1 1 0 ∧ Mt (MonoidHom.id PGL(2, F)) (P * c * P⁻¹) 0 s 1 0

lemma HasForm.of_conj {a b c : PGL(2, F)} (Q : PGL(2, F)) (h : HasForm (Q * a * Q⁻¹) (Q * b * Q⁻¹) (Q * c * Q⁻¹)) :
    HasForm a b c := by
  obtain ⟨P, s, h1, h2, h3⟩ := h
  refine ⟨P * Q, s, ?_, ?_, ?_⟩
  · convert h1 using 1; group
  · convert h2 using 1; group
  · convert h3 using 1; group

/-- What is assumed about the three involutions. -/
structure Hyp (a b c : PGL(2, F)) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  c2 : c * c = 1
  a1 : a ≠ 1
  b1 : b ≠ 1
  c1 : c ≠ 1
  ab : a ≠ b
  bc : b ≠ c
  h3 : (a * b) ^ 3 = 1
  free : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1

lemma Hyp.conj {a b c : PGL(2, F)} (H : Hyp a b c) (Q : PGL(2, F)) :
    Hyp (Q * a * Q⁻¹) (Q * b * Q⁻¹) (Q * c * Q⁻¹) := by
  have e : ∀ x y, Q * x * Q⁻¹ * (Q * y * Q⁻¹) = Q * (x * y) * Q⁻¹ := fun x y => by group
  have e1 : ∀ x, x * x = 1 → Q * x * Q⁻¹ * (Q * x * Q⁻¹) = 1 := fun x h => by rw [e, h]; group
  have e2 : ∀ x y, Q * x * Q⁻¹ = Q * y * Q⁻¹ → x = y := fun x y h => by simpa using h
  have e3 : ∀ x, x ≠ 1 → Q * x * Q⁻¹ ≠ 1 := fun x h h' => h (e2 x 1 (by rw [h']; group))
  have hcl : Subgroup.closure {Q * b * Q⁻¹, Q * c * Q⁻¹} =
      (Subgroup.closure {b, c}).map (MulAut.conj Q).toMonoidHom := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  refine ⟨e1 _ H.a2, e1 _ H.b2, e1 _ H.c2, e3 _ H.a1, e3 _ H.b1, e3 _ H.c1, fun h => H.ab (e2 _ _ h),
    fun h => H.bc (e2 _ _ h), ?_, ?_⟩
  · rw [e, conj_pow, H.h3]; group
  · rw [hcl]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have h1 : a * x * a = y := by
      apply e2
      change Q * y * Q⁻¹ = Q * a * Q⁻¹ * (Q * x * Q⁻¹) * (Q * a * Q⁻¹) at h
      rw [h]; group
    have h2 := H.free x hx (h1 ▸ hy)
    rw [h2]; exact map_one _

/-- The case in which `b` exchanges the lines of the two basis vectors. -/
lemma form_of_swap {a b c : PGL(2, F)} (H : Hyp a b c) {x y z β u v w : F}
    (ha : Mt (MonoidHom.id PGL(2, F)) a x 0 y z) (hb : Mt (MonoidHom.id PGL(2, F)) b 0 β 1 0)
    (hu : Mt (MonoidHom.id PGL(2, F)) (b * c) u 0 v w) : HasForm a b c := by
  have β0 : β ≠ 0 := by have := hb.det; intro h; apply this; rw [h]; ring
  have hc : Mt (MonoidHom.id PGL(2, F)) c (β * v) (β * w) u 0 := by
    have h1 := hb.mul hu
    rw [← mul_assoc, H.b2, one_mul] at h1
    exact h1.congr (by ring) (by ring) (by ring) (by ring)
  have v0 : v = 0 := by
    have := hc.trace H.c2 H.c1
    exact (mul_eq_zero.1 (neg_eq_zero.1 this.symm)).resolve_left β0
  have u0 : u ≠ 0 := by have := hc.det; intro h; apply this; rw [h, v0]; ring
  have z1 := ha.trace H.a2 H.a1
  have x0 : x ≠ 0 := by have := ha.det; intro h; apply this; rw [h]; ring
  set γ := y / x with hγ
  have ha' : Mt (MonoidHom.id PGL(2, F)) a 1 0 γ (-1) :=
    ha.smul (inv_ne_zero x0) (by field_simp) (by ring) (by rw [hγ]; field_simp) (by rw [z1]; field_simp)
  -- `(ab)³ = 1`
  have hg : γ * γ * β = 1 := by
    have h1 := ha'.mul hb
    have h2 := (h1.mul h1).mul h1
    rw [show a * b * (a * b) * (a * b) = 1 by rw [← H.h3, pow_succ, pow_two]] at h2
    obtain ⟨k, -, e1, e2, e3, e4⟩ := (Mt.one (MonoidHom.id PGL(2, F))).conv h2
    have : β * (γ * γ * β - 1) = 0 := by
      apply mul_left_cancel₀ β0
      linear_combination e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left β0)
  have γ0 : γ ≠ 0 := by rintro h; rw [h] at hg; simp at hg
  have hd : γ * 1 - 0 * 0 ≠ 0 := by simpa using γ0
  refine ⟨el γ 0 0 1 hd, γ * γ * (β * w / u), ?_, ?_, ?_⟩
  · exact (ha'.conj hd).smul (inv_ne_zero γ0) (by field_simp; ring) (by ring) (by field_simp; ring) (by field_simp; ring)
  · exact (hb.conj hd).smul one_ne_zero (by ring) (by linear_combination -hg) (by ring) (by ring)
  · exact (hc.conj hd).smul (inv_ne_zero u0) (by rw [v0]; ring) (by field_simp; ring) (by field_simp; ring) (by ring)

/-- `a` and `bc` have lower triangular matrices. -/
lemma form_of_tri {a b c : PGL(2, F)} (H : Hyp a b c) {x y z u v w : F}
    (ha : Mt (MonoidHom.id PGL(2, F)) a x 0 y z)
    (hu : Mt (MonoidHom.id PGL(2, F)) (b * c) u 0 v w) : HasForm a b c := by
  obtain ⟨p, q, r, t, hb⟩ := exists_Mt (MonoidHom.id PGL(2, F)) b
  have ht := hb.trace H.b2 H.b1
  by_cases hq : q = 0
  · -- then `bc` and `a(bc)a` are translations, against `D ∩ aDa = 1`
    exfalso
    have p0 : p ≠ 0 := by have := hb.det; intro h; apply this; rw [hq, h]; ring
    have x0 : x ≠ 0 := by have := ha.det; intro h; apply this; rw [h]; ring
    have hc := hb.mul hu
    rw [← mul_assoc, H.b2, one_mul] at hc
    have h1 := hc.trace H.c2 H.c1
    rw [hq, ht] at h1
    have hw : w = u := by
      have : p * (w - u) = 0 := by linear_combination -h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left p0)
    have u0 : u ≠ 0 := by have := hu.det; intro h; apply this; rw [h]; ring
    have h2 := (ha.mul hu).mul ha
    have h3 : a * (b * c) * a * (b * c) = 1 := by
      refine ((h2.mul hu).smul (p' := 1) (q' := 0) (r' := 0) (t' := 1) (k := (x * x * u * u)⁻¹)
        (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero x0 x0) u0) u0)) ?_ ?_ ?_ ?_).eq Function.injective_id (.one _)
      all_goals rw [ha.trace H.a2 H.a1, hw]
      all_goals field_simp
      all_goals ring
    have hm : b * c ∈ Subgroup.closure ({b, c} : Set PGL(2, F)) :=
      Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    have h4 := H.free (b * c) hm (by rw [eq_inv_of_mul_eq_one_left h3]; exact Subgroup.inv_mem _ hm)
    exact H.bc ((eq_inv_of_mul_eq_one_left h4).trans (inv_eq_of_mul_eq_one_left H.c2))
  · have hd : (1 : F) * 1 - 0 * (p / q) ≠ 0 := by simp
    refine HasForm.of_conj (el 1 0 (p / q) 1 hd) ?_
    set Q := el 1 0 (p / q) 1 hd
    have h1 := hb.conj hd
    set r' := ((p / q * p + 1 * r) * 1 - (p / q * q + 1 * t) * (p / q)) with hr'
    have h2 : Mt (MonoidHom.id PGL(2, F)) (Q * b * Q⁻¹) 0 q r' 0 :=
      h1.congr (by field_simp; ring) (by ring) hr' (by rw [ht]; field_simp; ring)
    have r0 : r' ≠ 0 := by have := h2.det; intro h; apply this; rw [h]; ring
    have h3 := hu.conj hd
    rw [show Q * (b * c) * Q⁻¹ = Q * b * Q⁻¹ * (Q * c * Q⁻¹) by group] at h3
    exact form_of_swap (H.conj Q) ((ha.conj hd).congr rfl (by ring) rfl rfl)
      (h2.smul (p' := 0) (q' := r'⁻¹ * q) (r' := 1) (t' := 0) (inv_ne_zero r0) (by ring) rfl
        (by rw [inv_mul_cancel₀ r0]) (by ring)) (h3.congr rfl (by ring) rfl rfl)

/-- **Lemma 3** of `lovasz/pgl2/PGL2.md`. Let `a, b, c` be involutions of `PGL(2, F)` with `a ≠ b ≠ c`, `(ab)³ = 1` and
`D ∩ aDa = 1`, `D = ⟨b, c⟩`. If `a` and `bc` fix a common line, then after a change of basis `a, b, c` have the
matrices `(1 0; 1 -1)`, `(0 1; 1 0)`, `(0 s; 1 0)`, and the order of `s` is the order of `bc`. -/
theorem normal_form (a b c : PGL(2, F)) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hbc : b ≠ c) (h3 : (a * b) ^ 3 = 1)
    (hfree : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (v : Fin 2 → F) (hv : v ≠ 0) (hav : Fixes a v) (huv : Fixes (b * c) v) :
    ∃ (P : PGL(2, F)) (s : F) (hs : s ≠ 0), orderOf s = orderOf (b * c) ∧
      P * a * P⁻¹ = el 1 0 1 (-1) (by simp) ∧ P * b * P⁻¹ = el 0 1 1 0 (by simp) ∧
      P * c * P⁻¹ = el 0 s 1 0 (by simpa using hs) := by
  have sq : ∀ {x : PGL(2, F)}, orderOf x = 2 → x * x = 1 ∧ x ≠ 1 := fun {x} h =>
    ⟨by have := pow_orderOf_eq_one x; rwa [h, pow_two] at this, by rintro rfl; simp at h⟩
  have H : Hyp a b c := ⟨(sq ha).1, (sq hb).1, (sq hc).1, (sq ha).2, (sq hb).2, (sq hc).2, hab, hbc, h3, hfree⟩
  have key : HasForm a b c := by
    -- change the basis so that the line is the one of the second basis vector
    obtain ⟨x, y, z, w, hd, h1, h2⟩ : ∃ x y z w : F, x * w - y * z ≠ 0 ∧ x * v 0 + y * v 1 = 0 ∧
        z * v 0 + w * v 1 ≠ 0 := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by ext i; fin_cases i <;> simp [h0, h1])
        exact ⟨1, 0, 0, 1, by simp, by simp [h0], by simpa [h0] using h1⟩
      · exact ⟨v 1, -v 0, 1, 0, by simpa using h0, by ring, by simpa using h0⟩
    have tri : ∀ g, Fixes g v → ∃ p r t, Mt (MonoidHom.id PGL(2, F)) (el x y z w hd * g * (el x y z w hd)⁻¹) p 0 r t := by
      rintro g ⟨K, rfl, l, hl⟩
      have e0 := congrFun hl 0
      have e1 := congrFun hl 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e0 e1
      have hK : Mt (MonoidHom.id PGL(2, F)) (Matrix.ProjGenLinGroup.mk K) (K.1 0 0) (K.1 0 1) (K.1 1 0) (K.1 1 1) :=
        ⟨K, by ext i j; fin_cases i <;> fin_cases j <;> rfl, rfl⟩
      refine ⟨_, _, _, (hK.conj hd).congr rfl ?_ rfl rfl⟩
      -- the vector `(-y, x)` is proportional to `v`
      set n := z * v 0 + w * v 1 with hn
      set d := x * w - y * z with hdd
      have f0 : d * v 0 = -y * n := by rw [hdd, hn]; linear_combination w * h1
      have f1 : d * v 1 = x * n := by rw [hdd, hn]; linear_combination -z * h1
      symm
      refine (mul_eq_zero.1 (?_ : n * _ = 0)).resolve_left h2
      linear_combination (-(x * K.1 0 0 + y * K.1 1 0)) * f0 - (x * K.1 0 1 + y * K.1 1 1) * f1 + d * x * e0 + d * y * e1 + d * l * h1
    obtain ⟨p, r, t, h4⟩ := tri a hav
    obtain ⟨p', r', t', h5⟩ := tri (b * c) huv
    refine HasForm.of_conj (el x y z w hd) (form_of_tri (H.conj _) (u := p') (v := r') (w := t') h4 ?_)
    convert h5 using 1; group
  obtain ⟨P, s, h1, h2, h4⟩ := key
  have s0 : s ≠ 0 := by have := h4.det; simpa using this
  refine ⟨P, s, s0, ?_, h1.eq_el, h2.eq_el, h4.eq_el⟩
  have h5 := (h2.mul h4).congr (p' := 1) (q' := 0) (r' := 0) (t' := s) (by ring) (by ring) (by ring) (by ring)
  rw [show P * b * P⁻¹ * (P * c * P⁻¹) = P * (b * c) * P⁻¹ by group] at h5
  rw [← h5.order]
  exact (MulEquiv.orderOf_eq (MulAut.conj P) (b * c))

end Pgl2
#print axioms Pgl2.normal_form
