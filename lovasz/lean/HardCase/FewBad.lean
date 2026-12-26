import HardCase.NilPoint

/-! Counting the matrices `c` that satisfy an algebraic condition. -/

namespace HardCase

open Matrix MatrixGroups Finset MvPolynomial
open Classical

variable {F : Type} [Field F]

/-- matrices of polynomials in the coordinates of `c` -/
abbrev PM (F : Type) [Field F] := Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 3) F)

/-- evaluation -/
noncomputable def ev (x : Fin 3 → F) : PM F →+* Matrix (Fin 2) (Fin 2) F := (MvPolynomial.eval x).mapMatrix

/-- all entries have degree at most `d` -/
def Dg (d : ℕ) (W : PM F) : Prop := ∀ i j, (W i j).totalDegree ≤ d

/-- a constant matrix -/
noncomputable def kM (a : Matrix (Fin 2) (Fin 2) F) : PM F := a.map MvPolynomial.C

/-- the variable matrix -/
noncomputable def cX (F : Type) [Field F] : PM F := cm fun i => MvPolynomial.X i

lemma ev_kM (x : Fin 3 → F) (a : Matrix (Fin 2) (Fin 2) F) : ev x (kM a) = a := by
  ext i j; simp [ev, kM]

lemma ev_cX (x : Fin 3 → F) : ev x (cX F) = cm x := by
  apply mat_ext <;> simp [ev, cX, cm]

lemma Dg.mono {d d' : ℕ} {W : PM F} (h : Dg d W) (hd : d ≤ d') : Dg d' W := fun i j => (h i j).trans hd

lemma Dg.mul {d d' : ℕ} {W W' : PM F} (h : Dg d W) (h' : Dg d' W') : Dg (d + d') (W * W') := by
  intro i j
  rw [Matrix.mul_apply]
  refine totalDegree_finsetSum_le fun k _ => ?_
  exact (totalDegree_mul _ _).trans (add_le_add (h i k) (h' k j))

lemma Dg.sub {d : ℕ} {W W' : PM F} (h : Dg d W) (h' : Dg d W') : Dg d (W - W') := by
  intro i j
  rw [Matrix.sub_apply]
  exact (totalDegree_sub _ _).trans (max_le (h i j) (h' i j))

lemma dg_kM (a : Matrix (Fin 2) (Fin 2) F) : Dg 0 (kM a) := by
  intro i j; simp [kM]

lemma dg_cX : Dg 1 (cX F) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [cX, cm]

lemma dg_one : Dg 0 (1 : PM F) := by
  intro i j
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma dg_sy (a b : Matrix (Fin 2) (Fin 2) F) (i : Fin 6) : Dg 0 (sy (kM a) (kM b) i) := by
  have ha := dg_kM a
  have hb := dg_kM b
  fin_cases i
  · exact dg_one
  · exact ha
  · exact hb
  · exact ha.mul hb
  · exact hb.mul ha
  · exact (ha.mul hb).mul ha

lemma dg_nfv (a b : Matrix (Fin 2) (Fin 2) F) (w : Fin 6 × List (Fin 6)) :
    Dg w.2.length (nfv (kM a) (kM b) (cX F) w) := by
  obtain ⟨s, L⟩ := w
  have h : Dg L.length (L.map fun i => cX F * sy (kM a) (kM b) i).prod := by
    induction L with
    | nil => exact dg_one
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      exact ((dg_cX.mul (dg_sy a b i)).mul ih).mono (by omega)
  exact ((dg_sy a b s).mul h).mono (by simp)

lemma dg_gw (a b : Matrix (Fin 2) (Fin 2) F) (x : ℕ → Bool) (n : ℕ) :
    Dg n (gw (kM a) (kM b) (cX F) x n) := by
  induction n with
  | zero => exact dg_one
  | succ n ih =>
    rw [gw]
    split_ifs
    · exact (ih.mul ((dg_kM a).mul (dg_kM b))).mono (by omega)
    · exact (ih.mul ((dg_kM a).mul dg_cX)).mono (by omega)

lemma dg_co (b : Matrix (Fin 2) (Fin 2) F) : Dg 1 (co (kM b) (cX F)) :=
  (((dg_kM b).mul dg_cX).mono (by omega)).sub ((dg_cX.mul (dg_kM b)).mono (by omega))

section Count
variable [Fintype F]

/-- a nonzero polynomial of degree `d` in three variables has at most `d q²` zeros -/
lemma zeros_le {p : MvPolynomial (Fin 3) F} (hp : p ≠ 0) {d : ℕ} (hd : p.totalDegree ≤ d) :
    (univ.filter fun x : Fin 3 → F => MvPolynomial.eval x p = 0).card ≤ d * Fintype.card F ^ 2 := by
  have h := schwartz_zippel_totalDegree hp (univ : Finset F)
  rw [Fintype.piFinset_univ, card_univ] at h
  have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (by positivity) hq] at h
  have h1 : ((univ.filter fun x : Fin 3 → F => MvPolynomial.eval x p = 0).card : ℚ≥0) ≤
      p.totalDegree * (Fintype.card F : ℚ≥0) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hq
    calc _ ≤ _ := h
      _ = _ := by ring
  have h2 : (univ.filter fun x : Fin 3 → F => MvPolynomial.eval x p = 0).card ≤
      p.totalDegree * Fintype.card F ^ 2 := by exact_mod_cast h1
  exact h2.trans (Nat.mul_le_mul_right _ hd)

/-- a set on which a polynomial vanishes that does not vanish at one point -/
lemma few_of {S : Finset (Fin 3 → F)} (p : MvPolynomial (Fin 3) F) {d : ℕ} (hd : p.totalDegree ≤ d)
    (x₀ : Fin 3 → F) (h₀ : MvPolynomial.eval x₀ p ≠ 0) (hS : ∀ x ∈ S, MvPolynomial.eval x p = 0) :
    S.card ≤ d * Fintype.card F ^ 2 :=
  (card_le_card fun x hx => mem_filter.2 ⟨mem_univ _, hS x hx⟩).trans
    (zeros_le (by rintro rfl; exact h₀ (map_zero _)) hd)

lemma few_eq {S : Finset (Fin 3 → F)} {W W' : PM F} {d : ℕ} (h : Dg d W) (h' : Dg d W') (x₀ : Fin 3 → F)
    (h₀ : ev x₀ W ≠ ev x₀ W') (hS : ∀ x ∈ S, ev x W = ev x W') : S.card ≤ d * Fintype.card F ^ 2 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, ev x₀ W i j ≠ ev x₀ W' i j := by
    by_contra hc
    push Not at hc
    exact h₀ (Matrix.ext hc)
  refine few_of (W i j - W' i j) (h.sub h' i j) x₀ ?_ fun x hx => ?_
  · rw [map_sub]; exact sub_ne_zero.2 hij
  · rw [map_sub]; exact sub_eq_zero.2 (congrFun (congrFun (hS x hx) i) j)

lemma few_scalar {S : Finset (Fin 3 → F)} {W : PM F} {d : ℕ} (h : Dg d W) (x₀ : Fin 3 → F)
    (h₀ : ∀ s : F, ev x₀ W ≠ s • 1) (hS : ∀ x ∈ S, ∃ s : F, ev x W = s • 1) :
    S.card ≤ d * Fintype.card F ^ 2 := by
  have v : ∀ x i j, ev x W i j = MvPolynomial.eval x (W i j) := fun _ _ _ => rfl
  by_cases h1 : ev x₀ W 0 1 = 0
  · by_cases h2 : ev x₀ W 1 0 = 0
    · by_cases h3 : ev x₀ W 0 0 = ev x₀ W 1 1
      · exact absurd (by apply mat_ext <;> simp [h1, h2, h3]) (h₀ (ev x₀ W 0 0))
      · refine few_of (W 0 0 - W 1 1) ((totalDegree_sub _ _).trans (max_le (h _ _) (h _ _))) x₀ ?_
          fun x hx => ?_
        · rw [map_sub]; exact sub_ne_zero.2 h3
        · obtain ⟨s, hs⟩ := hS x hx
          rw [map_sub, ← v, ← v, hs]; simp
    · refine few_of (W 1 0) (h _ _) x₀ h2 fun x hx => ?_
      obtain ⟨s, hs⟩ := hS x hx
      rw [← v, hs]; simp
  · refine few_of (W 0 1) (h _ _) x₀ h1 fun x hx => ?_
    obtain ⟨s, hs⟩ := hS x hx
    rw [← v, hs]; simp

variable {a b : Matrix (Fin 2) (Fin 2) F}

omit [Fintype F] in
lemma ev_nfv (x : Fin 3 → F) (w : Fin 6 × List (Fin 6)) :
    ev x (nfv (kM a) (kM b) (cX F) w) = nfv a b (cm x) w := by
  have := nfv_map (ev x).toMonoidHom (kM a) (kM b) (cX F) w
  simpa [ev_kM, ev_cX] using this

omit [Fintype F] in
lemma ev_gw (x : Fin 3 → F) (y : ℕ → Bool) (n : ℕ) :
    ev x (gw (kM a) (kM b) (cX F) y n) = gw a b (cm x) y n := by
  have := gw_map (ev x).toMonoidHom (kM a) (kM b) (cX F) y n
  simpa [ev_kM, ev_cX] using this

omit [Fintype F] in
lemma ev_co (x : Fin 3 → F) : ev x (co (kM b) (cX F)) = co b (cm x) := by
  simp [co, ev_kM, ev_cX]

/-- a reduced word that contains `c` is scalar for few `c` -/
lemma Two.few_nfv (h : Two a b) (hq : 8 < Fintype.card F) (w : Fin 6 × List (Fin 6)) (hL : w.2 ≠ [])
    (hi : ∀ i ∈ w.2.dropLast, i ≠ 0) :
    (univ.filter fun x : Fin 3 → F => ∃ s : F, nfv a b (cm x) w = s • 1).card ≤
      w.2.length * Fintype.card F ^ 2 := by
  obtain ⟨t, ht⟩ := h.exists_ok hq
  refine few_scalar (dg_nfv a b w) (nu t) (fun s => ?_) fun x hx => ?_
  · rw [ev_nfv]; exact h.nfv_nil ht w hL hi s
  · obtain ⟨s, hs⟩ := (mem_filter.1 hx).2
    exact ⟨s, by rw [ev_nfv, hs]⟩

/-- a good word keeps `bc - cb` up to sign for few `c` -/
lemma Two.few_gw (h : Two a b) (hq : 8 < Fintype.card F) {y : ℕ → Bool} {n : ℕ} (hn : 1 ≤ n)
    (hy : ∀ i, i + 1 < n → y i = true → y (i + 1) = false) :
    (univ.filter fun x : Fin 3 → F => gw a b (cm x) y n * co b (cm x) = co b (cm x) * gw a b (cm x) y n ∨
      gw a b (cm x) y n * co b (cm x) = -(co b (cm x) * gw a b (cm x) y n)).card ≤
      2 * (n + 1) * Fintype.card F ^ 2 := by
  obtain ⟨t, ht⟩ := h.exists_ok hq
  have d1 := (dg_gw a b y n).mul (dg_co b)
  have d2 := ((dg_co b).mul (dg_gw a b y n)).mono (by omega : 1 + n ≤ n + 1)
  have key : ∀ ε : F, ε = 1 ∨ ε = -1 → (univ.filter fun x : Fin 3 → F =>
      gw a b (cm x) y n * co b (cm x) = ε • (co b (cm x) * gw a b (cm x) y n)).card ≤
      (n + 1) * Fintype.card F ^ 2 := by
    intro ε hε
    refine few_eq d1 (W' := kM (ε • 1) * (co (kM b) (cX F) * gw (kM a) (kM b) (cX F) y n)) ?_ (nu t) ?_ ?_
    · exact ((dg_kM _).mul d2).mono (by omega)
    · rw [map_mul, map_mul, map_mul, ev_gw, ev_co, ev_kM, smul_mul_assoc, one_mul]
      exact h.gw_nil ht hn hy hε
    · intro x hx
      rw [map_mul, map_mul, map_mul, ev_gw, ev_co, ev_kM, smul_mul_assoc, one_mul]
      exact (mem_filter.1 hx).2
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  simp only [one_smul, neg_one_smul] at k1 k2
  linarith

lemma Two.few_co (h : Two a b) (hq : 8 < Fintype.card F) :
    (univ.filter fun x : Fin 3 → F => co b (cm x) * (a * co b (cm x) * a) =
      a * co b (cm x) * a * co b (cm x)).card ≤ 2 * Fintype.card F ^ 2 := by
  obtain ⟨t, ht⟩ := h.exists_ok hq
  have d := ((dg_kM a).mul (dg_co b)).mul (dg_kM a)
  refine few_eq ((dg_co b).mul d) (d.mul (dg_co b)) (nu t) ?_ fun x hx => ?_
  · simp only [map_mul, ev_co, ev_kM]; exact h.co_nil ht
  · simp only [map_mul, ev_co, ev_kM]; exact (mem_filter.1 hx).2

omit [Fintype F] in
lemma tr_nil (t : F) (M : Matrix (Fin 2) (Fin 2) F) : (cm (nu t) * M).trace = fo t M := by
  rw [trace_fin_two]; simp [cm, nu, fo, Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- a value of `tr²/det` at `(c a b)²` belongs to few `c` -/
lemma Two.few_trace (h : Two a b) (hq : 8 < Fintype.card F) (τ : F) :
    (univ.filter fun x : Fin 3 → F => (cm x * (a * b) * (cm x * (a * b))).trace ^ 2 =
      τ * (cm x * (a * b) * (cm x * (a * b))).det).card ≤ 4 * Fintype.card F ^ 2 := by
  obtain ⟨t, ht⟩ := h.exists_ok hq
  set W : PM F := cX F * (kM a * kM b) * (cX F * (kM a * kM b)) with hW
  have eW : ∀ x, ev x W = cm x * (a * b) * (cm x * (a * b)) := by
    intro x; simp only [hW, map_mul, ev_kM, ev_cX]
  have dW : Dg 2 W := by
    have := dg_cX.mul ((dg_kM a).mul (dg_kM b))
    exact this.mul this
  have v : ∀ x i j, MvPolynomial.eval x (W i j) = (cm x * (a * b) * (cm x * (a * b))) i j := by
    intro x i j; rw [← eW]; rfl
  have dm : ∀ {p p' : MvPolynomial (Fin 3) F}, p.totalDegree ≤ 2 → p'.totalDegree ≤ 2 →
      (p * p').totalDegree ≤ 4 := fun h1 h2 => (totalDegree_mul _ _).trans (add_le_add h1 h2)
  have dt : (W 0 0 + W 1 1).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le (dW _ _) (dW _ _))
  have e : ∀ x, MvPolynomial.eval x ((W 0 0 + W 1 1) * (W 0 0 + W 1 1) -
      MvPolynomial.C τ * (W 0 0 * W 1 1 - W 0 1 * W 1 0)) = (cm x * (a * b) * (cm x * (a * b))).trace ^ 2 -
      τ * (cm x * (a * b) * (cm x * (a * b))).det := by
    intro x
    rw [trace_fin_two, det_fin_two]
    simp only [map_sub, map_mul, map_add, v, eval_C]; ring
  refine few_of (d := 4) (x₀ := nu t) (hd := ?_) (h₀ := ?_) (hS := ?_) (p := (W 0 0 + W 1 1) * (W 0 0 + W 1 1) -
      MvPolynomial.C τ * (W 0 0 * W 1 1 - W 0 1 * W 1 0))
  · refine (totalDegree_sub _ _).trans (max_le (dm dt dt) ((totalDegree_mul _ _).trans ?_))
    rw [totalDegree_C, zero_add]
    exact (totalDegree_sub _ _).trans (max_le (dm (dW _ _) (dW _ _)) (dm (dW _ _) (dW _ _)))
  · rw [e]
    have hn : (cm (nu t)).det = 0 := by rw [cm, det_fin_two_of]; simp [nu]; ring
    rw [det_mul, det_mul, hn, ← mul_assoc, mid, smul_mul_assoc, trace_smul, tr_nil]
    have h3 : fo t (a * b) ≠ 0 := ht 3 (by decide)
    simpa using h3
  · intro x hx
    rw [e, (mem_filter.1 hx).2, sub_self]

end Count

end HardCase
