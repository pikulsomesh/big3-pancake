import HardCase.Involutions

/-! What a choice of `c` outside of a few exceptions gives, for Theorem W4 of `lovasz/WIDER.md`. -/

namespace HardCase.W4

open HardCase Matrix MatrixGroups Finset
open Classical

/-- the inclusion of `PSL(2, F)` in `PGL(2, F)` -/
abbrev inc (F : Type) [Field F] : PSL(2, F) →* PGL(2, F) := ProjectiveSpecialLinearGroup.toPGL

/-- **Published theorem, assumed where it is used** (O. Becker and E. Breuillard, *Uniform expansion in
finite groups of Lie type*, arXiv 2608.00755, a 2026 preprint, Theorem 1.2 for `PSL₂`). For every `δ > 0`
there is `ε > 0` such that for every finite field with `q > 3` elements all generating pairs of
`PSL(2, q)` give `ε`-expanders, except those in at most `C q^δ` classes under conjugation. -/
def BeckerBreuillard : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ (F : Type) [Field F] [Fintype F], 3 < Fintype.card F →
    ∃ T : Finset (PSL(2, F) × PSL(2, F)), (T.card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ δ ∧
      ∀ x y : PSL(2, F), Subgroup.closure {x, y} = ⊤ →
        PairExpands x y ε ∨ ∃ g, (g * x * g⁻¹, g * y * g⁻¹) ∈ T

/-- the commutator -/
def cmt {Q : Type*} [Group Q] (x y : Q) : Q := x * y * x⁻¹ * y⁻¹

/-- **Classical theorem, assumed where it is used** (Dickson, 1901, in characteristic not 2 or 3). A
proper subgroup of `PSL(2, q)` has order at most 60, or is metabelian, or is conjugate in `PGL(2, q)` to a
subgroup of `PGL(2, q₁)` for a proper subfield. -/
def Dickson : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 → ∀ H : Subgroup PSL(2, F), H ≠ ⊤ →
    Nat.card H ≤ 60 ∨ (∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, ∀ w ∈ H, Commute (cmt x y) (cmt z w)) ∨
    ∃ L : Subfield F, L ≠ ⊤ ∧ ∃ g : PGL(2, F), ∀ h ∈ H, ∃ m : GL (Fin 2) L,
      inc F h = g * ProjGenLinGroup.mk (GeneralLinearGroup.map L.subtype m) * g⁻¹

/-! ### Words -/

section Group
variable {Q : Type*} [Group Q] {a b c : Q}

/-- the word of `U₂⁻¹U₃`, conjugated -/
def wX : List (Fin 3) := [1, 2, 0, 1, 2, 0]
/-- the word of `U₂⁻¹U₄`, conjugated -/
def wY : List (Fin 3) := [1, 2, 0, 2, 0, 1, 2, 0, 2, 0]
/-- the commutator of `[x, y]` and `[x, y⁻¹]` -/
def wM : List (Fin 3) :=
  let P := wX ++ wY ++ wX.reverse ++ wY.reverse
  let P' := wX ++ wY.reverse ++ wX.reverse ++ wY
  P ++ P' ++ P.reverse ++ P'.reverse

lemma wM_ok : (nf wM).2 ≠ [] ∧ (∀ i ∈ (nf wM).2.dropLast, i ≠ 0) ∧ (nf wM).2.length ≤ 128 := by
  decide +kernel

lemma block_words (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    (a * c) ^ 3 * ((block a b c 1)⁻¹ * block a b c 2) * ((a * c) ^ 3)⁻¹ = (wX.map ![a, b, c]).prod ∧
    (a * c) ^ 3 * ((block a b c 1)⁻¹ * block a b c 3) * ((a * c) ^ 3)⁻¹ = (wY.map ![a, b, c]).prod := by
  obtain ⟨-, e1, e2, e3⟩ := block_eq a b c
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  rw [e1, e2, e3]
  have aa : ∀ y, a * (a * y) = y := fun y => by rw [← mul_assoc, ha, one_mul]
  have k1 : ∀ w C : Q, C ^ 3 * ((w * C * w * C ^ 3)⁻¹ * (w * C ^ 2 * w * C ^ 2)) * (C ^ 3)⁻¹ =
      w⁻¹ * C * w * C⁻¹ := by intro w C; group
  have k2 : ∀ w C : Q, C ^ 3 * ((w * C * w * C ^ 3)⁻¹ * (w * C ^ 3 * w * C)) * (C ^ 3)⁻¹ =
      w⁻¹ * C ^ 2 * w * (C ^ 2)⁻¹ := by intro w C; group
  rw [k1, k2]
  constructor <;> simp [wX, wY, mul_assoc, ia, ib, ic, aa, pow_two]

lemma rev_prod (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (l : List (Fin 3)) :
    (l.reverse.map ![a, b, c]).prod = ((l.map ![a, b, c]).prod)⁻¹ := by
  have hi : ∀ i, (![a, b, c] i)⁻¹ = ![a, b, c] i := by
    intro i
    fin_cases i
    · exact inv_eq_of_mul_eq_one_right ha
    · exact inv_eq_of_mul_eq_one_right hb
    · exact inv_eq_of_mul_eq_one_right hc
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons (l := l), List.prod_cons (l := l.map _),
      _root_.mul_inv_rev, hi]; simp

lemma wM_prod (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (h : Commute (cmt (wX.map ![a, b, c]).prod (wY.map ![a, b, c]).prod)
      (cmt (wX.map ![a, b, c]).prod ((wY.map ![a, b, c]).prod)⁻¹)) : (wM.map ![a, b, c]).prod = 1 := by
  have r := rev_prod ha hb hc
  have e : (wM.map ![a, b, c]).prod = (cmt (wX.map ![a, b, c]).prod (wY.map ![a, b, c]).prod) *
      (cmt (wX.map ![a, b, c]).prod ((wY.map ![a, b, c]).prod)⁻¹) *
      (cmt (wX.map ![a, b, c]).prod (wY.map ![a, b, c]).prod)⁻¹ *
      (cmt (wX.map ![a, b, c]).prod ((wY.map ![a, b, c]).prod)⁻¹)⁻¹ := by
    unfold wM
    simp only [List.map_append, List.prod_append, r, cmt, _root_.mul_inv_rev, inv_inv,
      mul_assoc]
  rw [e, h.eq]; group

end Group

/-! ### The conditions -/

section Fine
variable {F : Type} [Field F]

/-- the conditions on the coordinates of `c` -/
structure Fine (a b : Matrix (Fin 2) (Fin 2) F) (R Y : ℕ) (T : Finset F) (x : Fin 3 → F) : Prop where
  p1 : ∀ n, 1 ≤ n → n ≤ R → ∀ y : ℕ → Bool, (∀ i, i + 1 < n → y i = true → y (i + 1) = false) →
    ¬ (gw a b (cm x) y n * co b (cm x) = co b (cm x) * gw a b (cm x) y n ∨
      gw a b (cm x) y n * co b (cm x) = -(co b (cm x) * gw a b (cm x) y n))
  p2 : ∀ j < Y, ¬ ∃ s : F, nfv a b (cm x) (2, List.replicate j 2 ++ [0]) = s • 1
  p3 : co b (cm x) * (a * co b (cm x) * a) ≠ a * co b (cm x) * a * co b (cm x)
  p4 : ∀ j < 120, ¬ ∃ s : F, nfv a b (cm x) (0, List.replicate (j + 1) 3) = s • 1
  p5 : ¬ ∃ s : F, nfv a b (cm x) (nf wM) = s • 1
  p6 : ∀ τ ∈ T, (cm x * (a * b) * (cm x * (a * b))).trace ^ 2 ≠
    τ * (cm x * (a * b) * (cm x * (a * b))).det

lemma nfv_scalar {A B C : GL (Fin 2) F} {w : Fin 6 × List (Fin 6)} (h : nfv (cl A) (cl B) (cl C) w = 1) :
    ∃ s : F, nfv A.1 B.1 C.1 w = s • 1 := by
  have h1 : cl (nfv A B C w) = 1 := by
    rw [← h]; exact nfv_map (ProjGenLinGroup.mk (n := Fin 2) (R := F)) A B C w
  obtain ⟨s, hs⟩ := cl_one_iff.1 h1
  exact ⟨s, by rw [← hs]; exact (nfv_map (Units.coeHom (Matrix (Fin 2) (Fin 2) F)) A B C w).symm⟩

/-- the square of the trace of an element of `PSL(2, F)` -/
noncomputable def ts (x : PSL(2, F)) : F := (Quotient.out x).1.trace ^ 2

lemma tr_rel {x : PSL(2, F)} {G : GL (Fin 2) F} (z : PGL(2, F)) (h : inc F x = z * cl G * z⁻¹) :
    G.1.trace ^ 2 = ts x * G.1.det := by
  have h1 : inc F x = cl (SpecialLinearGroup.toGL (Quotient.out x)) := by
    conv_lhs => rw [← Quotient.out_eq x]
    rfl
  rw [h1] at h
  have h2 := inv_conj z h
  have h3 : (SpecialLinearGroup.toGL (Quotient.out x)).1.det = 1 := (Quotient.out x).2
  rw [h3, mul_one] at h2
  exact h2.symm

variable [Fintype F]

lemma facts (hD : Dickson) {ε : ℝ} (hε : 0 < ε) {T₀ : Finset (PSL(2, F) × PSL(2, F))}
    (hT₀ : ∀ x y : PSL(2, F), Subgroup.closure {x, y} = ⊤ →
        PairExpands x y ε ∨ ∃ g, (g * x * g⁻¹, g * y * g⁻¹) ∈ T₀)
    {R Y : ℕ} {T : Finset F} (hT : ∀ z ∈ T₀, ts z.1 ∈ T) (hL : ∀ L : Subfield F, L ≠ ⊤ → ∀ τ ∈ L, τ ∈ T)
    {A B C : GL (Fin 2) F} (h : Two A.1 B.1) (a2 : cl A ^ 2 = 1) (b2 : cl B ^ 2 = 1) (c2 : cl C ^ 2 = 1)
    (h3 : (cl A * cl B) ^ 3 = 1) {x : Fin 3 → F} (hx : C.1 = cm x) (hf : Fine A.1 B.1 R Y T x) :
    (inc F).range ≤ Subgroup.closure {cl A, cl B, cl C} ∧
    CayExpands (tset (cl A) (cl B) (cl C)) (ε / (16 + ε)) ∧
    NoShort (cl B) (cl C) (cl A) (Subgroup.closure {cl B, cl C}) R ∧
    Y < orderOf (cl B * cl C) ∧
    Nat.card (Subgroup.closure {cl B, cl C} ⊓
      (Subgroup.closure {cl B, cl C}).map (MulAut.conj (cl A)).toMonoidHom : Subgroup PGL(2, F)) ≤ 4 ∧
    cl A ≠ cl C ∧ cl B ≠ cl C := by
  have hfin : Finite PGL(2, F) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  have a2' : cl A * cl A = 1 := by rw [← pow_two, a2]
  have b2' : cl B * cl B = 1 := by rw [← pow_two, b2]
  have c2' : cl C * cl C = 1 := by rw [← pow_two, c2]
  have tC : C.1.trace = 0 := by rw [hx, trace_fin_two]; simp [cm]
  -- powers of `c a b`
  have pw : ∀ j < 120, (cl C * (cl A * cl B)) ^ (j + 1) ≠ 1 := by
    intro j hj h1
    have h4 : nfv (cl A) (cl B) (cl C) (0, List.replicate (j + 1) 3) = 1 := by
      rw [← h1]; simp [nfv, sy, List.map_replicate, List.prod_replicate]
    have := nfv_scalar h4
    rw [hx] at this
    exact hf.p4 j hj this
  have hac : cl A ≠ cl C := by
    intro e
    apply pw 1 (by norm_num)
    rw [← e, ← mul_assoc, a2', one_mul, b2]
  have hbc : cl B ≠ cl C := by
    intro e
    apply pw 1 (by norm_num)
    rw [← e, pow_two]
    calc cl B * (cl A * cl B) * (cl B * (cl A * cl B)) = cl B * cl A * (cl B * cl B) * cl A * cl B := by
          simp only [mul_assoc]
      _ = 1 := by rw [b2', mul_one, mul_assoc (cl B), a2', mul_one, b2']
  -- the two elements of `PSL`
  have lift : ∀ i : Fin 4, i ≠ 0 → ∃ y : PSL(2, F), inc F y =
      (block (cl A) (cl B) (cl C) 1)⁻¹ * block (cl A) (cl B) (cl C) i := by
    intro i hi
    set G := (block A B C 1)⁻¹ * block A B C i with hG
    have dm : ∀ i, GeneralLinearGroup.det (block A B C i) = block (GeneralLinearGroup.det A)
        (GeneralLinearGroup.det B) (GeneralLinearGroup.det C) i := fun i =>
      block_map _ i
    have h4 : GeneralLinearGroup.det G = 1 := by
      rw [hG, map_mul, map_inv, inv_mul_eq_one, dm, dm]
      obtain ⟨-, e1, e2, e3⟩ := block_eq (GeneralLinearGroup.det A) (GeneralLinearGroup.det B)
        (GeneralLinearGroup.det C)
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · change block _ _ _ 1 = block _ _ _ 2
        rw [e1, e2]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · change block _ _ _ 1 = block _ _ _ 3
        rw [e1, e3]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h5 : G.1.det = 1 := by
      have := congrArg Units.val h4
      simpa using this
    refine ⟨QuotientGroup.mk ⟨G.1, h5⟩, ?_⟩
    have h6 : inc F (QuotientGroup.mk ⟨G.1, h5⟩) = cl G := by
      change ProjGenLinGroup.mk _ = _
      congr 1; exact Units.ext rfl
    have h7 : ∀ i, cl (block A B C i) = block (cl A) (cl B) (cl C) i := fun i =>
      block_map _ i
    rw [h6, hG, ← h7, ← h7]; rfl
  obtain ⟨u, hu⟩ := lift 2 (by decide)
  obtain ⟨v, hv⟩ := lift 3 (by decide)
  obtain ⟨w1, w2⟩ := block_words a2' b2' c2'
  rw [← hu] at w1
  rw [← hv] at w2
  set z := (cl A * cl C) ^ 3 with hz
  -- `u` is conjugate to `(c a b)²`
  have hconj : inc F u = (z⁻¹ * cl B) * cl (C * (A * B) * (C * (A * B))) * (z⁻¹ * cl B)⁻¹ := by
    have e1 : inc F u = z⁻¹ * (wX.map ![cl A, cl B, cl C]).prod * z := by rw [← w1]; group
    have e2 : (wX.map ![cl A, cl B, cl C]).prod = cl B * (cl C * (cl A * cl B) * (cl C * (cl A * cl B))) *
        (cl B)⁻¹ := by
      rw [inv_eq_of_mul_eq_one_right b2']
      simp [wX, mul_assoc, b2']
    have e3 : cl (C * (A * B) * (C * (A * B))) = cl C * (cl A * cl B) * (cl C * (cl A * cl B)) := rfl
    rw [e1, e2, e3]; group
  have htu : ∀ y : PSL(2, F), (∃ g, inc F y = g * inc F u * g⁻¹) →
      (cm x * (A.1 * B.1) * (cm x * (A.1 * B.1))).trace ^ 2 =
        ts y * (cm x * (A.1 * B.1) * (cm x * (A.1 * B.1))).det := by
    rintro y ⟨g, hg⟩
    have := tr_rel (x := y) (G := C * (A * B) * (C * (A * B))) (g * (z⁻¹ * cl B)) (by
      rw [hg, hconj]; group)
    rw [← hx]; exact this
  -- generation
  have hgen : Subgroup.closure {u, v} = ⊤ := by
    by_contra hne
    set H := Subgroup.closure {u, v} with hH
    have uH : u ∈ H := Subgroup.subset_closure (by simp)
    have vH : v ∈ H := Subgroup.subset_closure (by simp)
    rcases hD F h.c2 h.c3 H hne with h4 | h4 | ⟨L, hLt, g, hg⟩
    · have h5 : orderOf u ≤ 60 := (Nat.le_of_dvd Nat.card_pos (H.orderOf_dvd_natCard uH)).trans h4
      have h6 : 0 < orderOf u := orderOf_pos u
      have h7 : inc F u ^ orderOf u = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
      rw [hconj, conj_pow, conj_eq_one_iff] at h7
      apply pw (2 * orderOf u - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), pow_mul, pow_two]
      exact h7
    · have h5 := (h4 u uH v vH u uH v⁻¹ (H.inv_mem vH)).map (inc F)
      have h6 := h5.map (MulAut.conj z).toMonoidHom
      simp only [cmt, map_mul, map_inv] at h6
      have e1 : (MulAut.conj z).toMonoidHom (inc F u) = (wX.map ![cl A, cl B, cl C]).prod := w1
      have e2 : (MulAut.conj z).toMonoidHom (inc F v) = (wY.map ![cl A, cl B, cl C]).prod := w2
      rw [e1, e2] at h6
      have h7 := wM_prod a2' b2' c2' (by simpa only [cmt] using h6)
      rw [← nf_val a2' b2' c2' h3] at h7
      have h8 := nfv_scalar h7
      rw [hx] at h8
      exact hf.p5 h8
    · obtain ⟨m, hm⟩ := hg u uH
      have h5 := tr_rel (x := u) g hm
      have h6 : ts u ∈ L := by
        have h7 : ts u = L.subtype (m.1.trace ^ 2 / m.1.det) := by
          have h8 : (GeneralLinearGroup.map L.subtype m).1.trace = L.subtype m.1.trace := by
            rw [trace_fin_two, trace_fin_two, map_add]; rfl
          have h9 : (GeneralLinearGroup.map L.subtype m).1.det = L.subtype m.1.det := by
            rw [det_fin_two, det_fin_two, map_sub, map_mul, map_mul]; rfl
          have h10 := det_ne (GeneralLinearGroup.map L.subtype m)
          rw [h8, h9] at h5
          rw [h9] at h10
          rw [map_div₀, map_pow, h5, mul_div_cancel_right₀ _ h10]
        rw [h7]; exact (m.1.trace ^ 2 / m.1.det).2
      exact hf.p6 _ (hL L hLt _ h6) (htu u ⟨1, by simp⟩)
  -- expansion of the pair
  have hexp : PairExpands u v ε := by
    refine (hT₀ u v hgen).resolve_right ?_
    rintro ⟨g, hg⟩
    exact hf.p6 _ (hT _ hg) (htu _ ⟨inc F g, by rw [map_mul, map_mul, map_inv]⟩)
  have st : ∀ j : Fin 3, (block (cl A) (cl B) (cl C) 0)⁻¹ * block (cl A) (cl B) (cl C) j.succ ∈
      tset (cl A) (cl B) (cl C) := fun j => mem_image.2 ⟨(j, true), mem_univ _, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hac, hbc⟩
  · rw [MonoidHom.range_eq_map, ← hgen, MonoidHom.map_closure, Subgroup.closure_le]
    have hw : ∀ i, block (cl A) (cl B) (cl C) i ∈ Subgroup.closure {cl A, cl B, cl C} := by
      intro i
      have m1 := ma (a := cl A) (b := cl B) (c := cl C)
      have m2 := mb (a := cl A) (b := cl B) (c := cl C)
      have m3 := mc (a := cl A) (b := cl B) (c := cl C)
      obtain ⟨e0, e1, e2, e3⟩ := block_eq (cl A) (cl B) (cl C)
      fin_cases i
      · change block _ _ _ 0 ∈ _
        rw [e0]; exact mul_mem (mul_mem m1 m2) (pow_mem (mul_mem m1 m3) _)
      · change block _ _ _ 1 ∈ _
        rw [e1]
        exact mul_mem (mul_mem (mul_mem (mul_mem m1 m2) (mul_mem m1 m3)) (mul_mem m1 m2))
          (pow_mem (mul_mem m1 m3) _)
      · change block _ _ _ 2 ∈ _
        rw [e2]
        exact mul_mem (mul_mem (mul_mem (mul_mem m1 m2) (pow_mem (mul_mem m1 m3) _)) (mul_mem m1 m2))
          (pow_mem (mul_mem m1 m3) _)
      · change block _ _ _ 3 ∈ _
        rw [e3]
        exact mul_mem (mul_mem (mul_mem (mul_mem m1 m2) (pow_mem (mul_mem m1 m3) _)) (mul_mem m1 m2))
          (mul_mem m1 m3)
    rintro _ ⟨g, hg, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · rw [hu]; exact mul_mem (inv_mem (hw _)) (hw _)
    · rw [hv]; exact mul_mem (inv_mem (hw _)) (hw _)
  · refine expands_of_pair (inc F) ProjectiveSpecialLinearGroup.toPGL_injective hε hexp hgen
      (fun u v => index_two u v) (fun s hs => tset_symm s hs) (st 0) (st 1) (st 2) ?_ ?_
    · rw [hu]; simp [mul_assoc]
    · rw [hv]; simp [mul_assoc]
  · intro y n hn hnR hy hmem
    set y' : ℕ → Bool := fun i => decide (y i = cl B) with hy'
    have e : ∀ k ≤ n, walk (cl A) y k = cl (gw A B C y' k) := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [walk, ih (by omega), gw]
        have h5 : y k = cl (if y' k then B else C) := by
          by_cases h6 : y k = cl B
          · simp [hy', h6]
          · simp only [hy', h6, decide_false, Bool.false_eq_true, ite_false]
            exact (hy.1 k (by omega)).resolve_left h6
        rw [h5]
        simp only [mul_assoc]; rfl
    rw [e n le_rfl] at hmem
    have h5 := mem_nor (dih_le' h.tb tC hmem)
    have h6 : (gw A B C y' n).1 = gw A.1 B.1 C.1 y' n :=
      gw_map (Units.coeHom (Matrix (Fin 2) (Fin 2) F)) A B C y' n
    refine hf.p1 n hn (by exact_mod_cast hnR) y' (fun i hi hb => ?_) ?_
    · have := hy.2.1 i hi (by simpa [hy'] using hb)
      simp only [hy', this, decide_eq_false_iff_not]
      exact hbc.symm
    · rw [← hx, ← h6]; exact h5
  · by_contra hc
    set m := orderOf (cl B * cl C) with hm
    have h0 : 0 < m := orderOf_pos _
    refine hf.p2 (m - 1) (by omega) ?_
    rw [← hx]
    apply nfv_scalar
    have h5 : ∀ j, nfv (cl A) (cl B) (cl C) (2, List.replicate j 2 ++ [0]) = (cl B * cl C) ^ (j + 1) := by
      intro j
      simp only [nfv, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]
      simp only [sy, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change cl B * ((cl C * cl B) ^ j * (cl C * 1)) = _
      rw [mul_one]
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', pow_succ', ← ih]; simp only [mul_assoc]
    rw [h5, Nat.sub_add_cancel h0]
    exact pow_orderOf_eq_one _
  · exact overlap_four h.ta h.tb tC (by rw [hx]; exact hf.p3)

end Fine

end HardCase.W4
