import HardCase.FineChoice
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Theorem W4 of `lovasz/WIDER.md`: almost all generators `c` of `PGL(2, q)`. -/

namespace HardCase.W4

open HardCase Matrix MatrixGroups Finset
open Classical

/-! ### Counting -/

section Count
variable {F : Type} [Field F] [Fintype F] {a b : Matrix (Fin 2) (Fin 2) F}

lemma gw_congr {M : Type*} [Monoid M] (a b c : M) {y y' : ℕ → Bool} {n : ℕ} (h : ∀ i < n, y i = y' i) :
    gw a b c y n = gw a b c y' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gw, gw, ih fun i hi => h i (by omega), h n (by omega)]

/-- a finite word, continued -/
def ext {n : ℕ} (y : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then y ⟨i, h⟩ else false

lemma few_bad (h : Two a b) (hq : 8 < Fintype.card F) (R Y : ℕ) (T : Finset F) :
    (univ.filter fun x => ¬ Fine a b R Y T x).card ≤
      (8 ^ (R + 1) + Y * Y + 14530 + 4 * T.card) * Fintype.card F ^ 2 := by
  set q := Fintype.card F with hqd
  let S₁ : Finset (Fin 3 → F) := (Icc 1 R).biUnion fun n => (univ : Finset (Fin n → Bool)).biUnion fun y =>
    if ∀ i, i + 1 < n → ext y i = true → ext y (i + 1) = false then
      univ.filter fun x : Fin 3 → F =>
        gw a b (cm x) (ext y) n * co b (cm x) = co b (cm x) * gw a b (cm x) (ext y) n ∨
        gw a b (cm x) (ext y) n * co b (cm x) = -(co b (cm x) * gw a b (cm x) (ext y) n) else ∅
  let S₂ : Finset (Fin 3 → F) := (range Y).biUnion fun j => univ.filter fun x : Fin 3 → F =>
    ∃ s : F, nfv a b (cm x) (2, List.replicate j 2 ++ [0]) = s • 1
  let S₃ : Finset (Fin 3 → F) := univ.filter fun x : Fin 3 → F =>
    co b (cm x) * (a * co b (cm x) * a) = a * co b (cm x) * a * co b (cm x)
  let S₄ : Finset (Fin 3 → F) := (range 120).biUnion fun j => univ.filter fun x : Fin 3 → F =>
    ∃ s : F, nfv a b (cm x) (0, List.replicate (j + 1) 3) = s • 1
  let S₅ : Finset (Fin 3 → F) := univ.filter fun x : Fin 3 → F => ∃ s : F, nfv a b (cm x) (nf wM) = s • 1
  let S₆ : Finset (Fin 3 → F) := T.biUnion fun τ => univ.filter fun x : Fin 3 → F =>
    (cm x * (a * b) * (cm x * (a * b))).trace ^ 2 = τ * (cm x * (a * b) * (cm x * (a * b))).det
  have c1 : S₁.card ≤ 8 ^ (R + 1) * q ^ 2 := by
    have h1 : ∀ n ∈ Icc 1 R, ((univ : Finset (Fin n → Bool)).biUnion fun y =>
        if ∀ i, i + 1 < n → ext y i = true → ext y (i + 1) = false then
          univ.filter fun x : Fin 3 → F =>
            gw a b (cm x) (ext y) n * co b (cm x) = co b (cm x) * gw a b (cm x) (ext y) n ∨
            gw a b (cm x) (ext y) n * co b (cm x) = -(co b (cm x) * gw a b (cm x) (ext y) n)
          else ∅).card ≤ 2 ^ R * (2 * (R + 1) * q ^ 2) := by
      intro n hn
      obtain ⟨n1, n2⟩ := mem_Icc.1 hn
      refine (card_biUnion_le_card_mul _ _ (2 * (R + 1) * q ^ 2) fun y _ => ?_).trans ?_
      · split_ifs with hy
        · exact (h.few_gw hq n1 hy).trans (Nat.mul_le_mul_right _ (by omega))
        · simp
      · refine Nat.mul_le_mul_right _ ?_
        rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        exact Nat.pow_le_pow_right (by norm_num) n2
    refine (card_biUnion_le_card_mul _ _ _ h1).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h2 : R + 1 ≤ 2 ^ R := Nat.lt_two_pow_self
    have h3 : 8 ^ (R + 1) = 8 * (2 ^ R * 2 ^ R * 2 ^ R) := by
      rw [← mul_pow, ← mul_pow, pow_succ]; ring
    have h4 : R * (2 ^ R * (2 * (R + 1))) ≤ 8 ^ (R + 1) := by
      rw [h3]
      calc R * (2 ^ R * (2 * (R + 1))) ≤ 2 ^ R * (2 ^ R * (2 * 2 ^ R)) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * (2 ^ R * 2 ^ R * 2 ^ R) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
    calc _ = R * (2 ^ R * (2 * (R + 1))) * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h4
  have c2 : S₂.card ≤ Y * Y * q ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ (Y * q ^ 2) fun j hj => ?_).trans (by rw [card_range, mul_assoc])
    refine (h.few_nfv hq _ (by simp) ?_).trans ?_
    · intro i hi
      simp only [List.dropLast_concat] at hi
      rw [List.eq_of_mem_replicate hi]; decide
    · refine Nat.mul_le_mul_right _ ?_
      have := mem_range.1 hj
      simp; omega
  have c3 : S₃.card ≤ 2 * q ^ 2 := h.few_co hq
  have c4 : S₄.card ≤ 14400 * q ^ 2 := by
    refine (card_biUnion_le_card_mul _ _ (120 * q ^ 2) fun j hj => ?_).trans (by rw [card_range]; omega)
    refine (h.few_nfv hq _ (by simp) ?_).trans ?_
    · intro i hi
      rw [List.eq_of_mem_replicate (List.mem_of_mem_dropLast hi)]; decide
    · refine Nat.mul_le_mul_right _ ?_
      have := mem_range.1 hj
      simp; omega
  have c5 : S₅.card ≤ 128 * q ^ 2 :=
    (h.few_nfv hq _ wM_ok.1 wM_ok.2.1).trans (Nat.mul_le_mul_right _ wM_ok.2.2)
  have c6 : S₆.card ≤ 4 * T.card * q ^ 2 :=
    (card_biUnion_le_card_mul _ _ (4 * q ^ 2) fun τ _ => h.few_trace hq τ).trans (le_of_eq (by ring))
  have hsub : (univ.filter fun x => ¬ Fine a b R Y T x) ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄ ∪ S₅ ∪ S₆ := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := hc
    refine hx ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n h1 h2 y hy hbad
      apply n1
      have e : ∀ i < n, y i = ext (fun i : Fin n => y i) i := fun i hi => by simp [ext, hi]
      refine mem_biUnion.2 ⟨n, mem_Icc.2 ⟨h1, h2⟩, mem_biUnion.2 ⟨fun i => y i, mem_univ _, ?_⟩⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true ?_)]
      · refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [← gw_congr a b (cm x) e]; exact hbad
      · intro i hi h3
        rw [← e _ (by omega)] at h3
        rw [← e _ hi]; exact hy i hi h3
    · intro j hj hbad
      exact n2 (mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨mem_univ _, hbad⟩⟩)
    · intro hbad; exact n3 (mem_filter.2 ⟨mem_univ _, hbad⟩)
    · intro j hj hbad
      exact n4 (mem_biUnion.2 ⟨j, mem_range.2 hj, mem_filter.2 ⟨mem_univ _, hbad⟩⟩)
    · intro hbad; exact n5 (mem_filter.2 ⟨mem_univ _, hbad⟩)
    · intro τ hτ hbad
      exact n6 (mem_biUnion.2 ⟨τ, hτ, mem_filter.2 ⟨mem_univ _, hbad⟩⟩)
  have u := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)) _))
  refine u.trans ?_
  calc _ ≤ 8 ^ (R + 1) * q ^ 2 + Y * Y * q ^ 2 + 2 * q ^ 2 + 14400 * q ^ 2 + 128 * q ^ 2 +
      4 * T.card * q ^ 2 := by omega
    _ = _ := by ring

/-- the elements of proper subfields -/
noncomputable def subs (F : Type) [Field F] [Fintype F] : Finset F :=
  univ.filter fun τ => ∃ L : Subfield F, L ≠ ⊤ ∧ τ ∈ L

lemma sub_card {L : Subfield F} (hL : L ≠ ⊤) : Fintype.card L ^ 2 ∣ Fintype.card F := by
  have h1 : Fintype.card F = Fintype.card L ^ Module.finrank L F := Module.card_eq_pow_finrank
  have h2 : 2 ≤ Module.finrank L F := by
    by_contra hc
    have h3 : 0 < Module.finrank L F := Module.finrank_pos
    have h4 : Module.finrank L F = 1 := by omega
    rw [h4, pow_one] at h1
    apply hL
    have h5 : Function.Surjective (Subtype.val : L → F) :=
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨Subtype.val_injective, h1.symm⟩).2
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := h5 x
    exact y.2
  rw [h1]; exact pow_dvd_pow _ h2

lemma subs_prime (h : (Fintype.card F).Prime) : (subs F).card = 0 := by
  rw [card_eq_zero, subs, filter_eq_empty_iff]
  rintro τ - ⟨L, hL, -⟩
  have h1 := sub_card hL
  have h2 : 1 < Fintype.card L := Fintype.one_lt_card
  have h3 : Fintype.card L ∣ Fintype.card F := (dvd_pow_self _ two_ne_zero).trans h1
  rcases (Nat.dvd_prime h).1 h3 with h4 | h4
  · omega
  · rw [h4] at h1
    have := Nat.le_of_dvd h.pos h1
    have := h.one_lt
    nlinarith

lemma subs_le : (subs F).card ≤ (Nat.log 2 (Fintype.card F) + 1) * Nat.sqrt (Fintype.card F) := by
  set q := Fintype.card F with hq
  obtain ⟨p, hp⟩ := CharP.exists F
  let S : ℕ → Finset F := fun i => if 2 ≤ p ^ i ∧ (p ^ i) ^ 2 ≤ q then univ.filter fun τ => τ ^ p ^ i = τ else ∅
  have h1 : subs F ⊆ (range (Nat.log 2 q + 1)).biUnion S := by
    intro τ hτ
    obtain ⟨L, hL, hτL⟩ := (mem_filter.1 hτ).2
    have : CharP L p := (algebraMap L F).charP Subtype.val_injective p
    obtain ⟨n, hpp, hn⟩ := FiniteField.card L p
    have h2 := Nat.le_of_dvd Fintype.card_pos (sub_card hL)
    have h3 : 1 < Fintype.card L := Fintype.one_lt_card
    have h4 : (⟨τ, hτL⟩ : L) ^ Fintype.card L = ⟨τ, hτL⟩ := FiniteField.pow_card _
    have h5 : τ ^ Fintype.card L = τ := congrArg Subtype.val h4
    rw [hn] at h2 h3 h5
    refine mem_biUnion.2 ⟨n, mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
    · refine Nat.le_log_of_pow_le (by norm_num) ?_
      refine (Nat.pow_le_pow_left hpp.two_le _).trans (le_trans ?_ h2)
      exact Nat.le_self_pow two_ne_zero _
    · simp only [S]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h3, h2⟩)]
      exact mem_filter.2 ⟨mem_univ _, h5⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ (Nat.sqrt q) fun i _ => ?_).trans
    (by rw [card_range]))
  simp only [S]
  split_ifs with h2
  · have h3 : (univ.filter fun τ : F => τ ^ p ^ i = τ) ⊆
        (Polynomial.X ^ p ^ i - Polynomial.X : Polynomial F).roots.toFinset := by
      intro τ hτ
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero F (by omega))]
      simp [Polynomial.IsRoot, (mem_filter.1 hτ).2]
    refine (card_le_card h3).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_))
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq F (by omega)]
    exact Nat.le_sqrt'.2 h2.2
  · simp

lemma card_pgl_le : Nat.card PGL(2, F) ≤ Fintype.card F ^ 4 := by
  calc Nat.card PGL(2, F) ≤ Nat.card (GL (Fin 2) F) :=
        Nat.card_le_card_of_surjective _ ProjGenLinGroup.mk_surjective
    _ ≤ Nat.card (Matrix (Fin 2) (Fin 2) F) :=
        Nat.card_le_card_of_injective (fun x => x.1) fun x y h => Units.ext h
    _ = _ := by rw [Matrix, Nat.card_fun, Nat.card_fun]; simp [← pow_mul]

/-- From classes `c` to coordinates: each class has `q - 1` matrices. -/
lemma classes_le (P : PGL(2, F) → Prop) (N : ℕ) (B : Finset (Fin 3 → F)) (hB : B.card ≤ N * Fintype.card F ^ 2)
    (h : ∀ c, P c → c ^ 2 = 1 ∧ c ≠ 1 ∧ ∀ (C : GL (Fin 2) F) (x : Fin 3 → F), cl C = c → C.1 = cm x → x ∈ B) :
    {c : PGL(2, F) | P c}.ncard ≤ 2 * N * Fintype.card F := by
  have hfin : Finite PGL(2, F) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  set q := Fintype.card F with hq
  have rep : ∀ c : PGL(2, F), ∃ C : GL (Fin 2) F, cl C = c := ProjGenLinGroup.mk_surjective
  choose r hr using rep
  let co3 : PGL(2, F) → Fin 3 → F := fun c => ![(r c).1 0 0, (r c).1 0 1, (r c).1 1 0]
  have hco : ∀ c, P c → (r c).1 = cm (co3 c) := by
    intro c hc
    obtain ⟨h1, h2, -⟩ := h c hc
    have h3 : (r c).1.trace = 0 := tr_zero (by rw [hr]; exact h1) (by rw [hr]; exact h2)
    rw [trace_fin_two] at h3
    apply mat_ext <;> simp [cm, co3]
    linear_combination h3
  let sc : Fˣ → GL (Fin 2) F → GL (Fin 2) F := fun u C => C * GeneralLinearGroup.scalar (Fin 2) u
  have hsc : ∀ u c, P c → (sc u (r c)).1 = cm (fun i => u.1 * co3 c i) := by
    intro u c hc
    change (r c).1 * (GeneralLinearGroup.scalar (Fin 2) u).1 = _
    rw [hco c hc, GeneralLinearGroup.coe_scalar]
    apply mat_ext <;> simp [cm, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hsc2 : ∀ u c, cl (sc u (r c)) = c := by
    intro u c
    conv_rhs => rw [← hr c]
    exact (ProjGenLinGroup.mk_eq_mk_iff.2 ⟨u, rfl⟩).symm
  set S : Finset PGL(2, F) := univ.filter P with hS
  have key : (S ×ˢ (univ : Finset Fˣ)).card ≤ B.card := by
    refine card_le_card_of_injOn (fun y => fun i => y.2.1 * co3 y.1 i) ?_ ?_
    · rintro ⟨c, u⟩ hy
      have hc := (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).1).2
      exact mem_coe.2 ((h c hc).2.2 (sc u (r c)) _ (hsc2 u c) (hsc u c hc))
    · rintro ⟨c, u⟩ hy ⟨c', u'⟩ hy' e
      have hc := (mem_filter.1 (mem_product.1 (mem_coe.1 hy)).1).2
      have hc' := (mem_filter.1 (mem_product.1 (mem_coe.1 hy')).1).2
      simp only at e
      have e1 : sc u (r c) = sc u' (r c') := Units.ext (by rw [hsc u c hc, hsc u' c' hc', e])
      have e2 : c = c' := by rw [← hsc2 u c, e1, hsc2]
      subst e2
      have e3 : GeneralLinearGroup.scalar (Fin 2) u = GeneralLinearGroup.scalar (Fin 2) u' :=
        mul_left_cancel e1
      have e4 := congrArg (fun m : GL (Fin 2) F => m.1 0 0) e3
      simp only [GeneralLinearGroup.coe_scalar] at e4
      have e5 : u = u' := Units.ext (by simpa using e4)
      rw [e5]
  rw [card_product, card_univ, Fintype.card_units] at key
  have h1 : {c : PGL(2, F) | P c}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [hS]
  rw [h1]
  have h2 : 1 < q := Fintype.one_lt_card
  have h3 : S.card * (q - 1) ≤ N * q ^ 2 := key.trans hB
  have h4 : q ≤ 2 * (q - 1) := by omega
  have h5 : S.card * q ≤ 2 * N * q * q := by
    calc S.card * q ≤ S.card * (2 * (q - 1)) := Nat.mul_le_mul_left _ h4
      _ = 2 * (S.card * (q - 1)) := by ring
      _ ≤ 2 * (N * q ^ 2) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h5 (by omega)

omit [Fintype F] in
lemma det_cm (x : Fin 3 → F) : (cm x).det = -(x 0 * x 0 + x 1 * x 2) := by
  rw [cm, det_fin_two_of]; ring

lemma nil_card : (univ.filter fun x : Fin 3 → F => (cm x).det = 0).card = Fintype.card F ^ 2 := by
  let e : F × F → Fin 3 → F := fun y => if y.1 = 0 then ![0, 0, y.2] else ![y.1 * y.2, y.1, -(y.1 * y.2 ^ 2)]
  have h : (univ.filter fun x : Fin 3 → F => (cm x).det = 0) = (univ : Finset (F × F)).image e := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image, det_cm, neg_eq_zero]
    constructor
    · intro h
      by_cases h1 : x 1 = 0
      · have h0 : x 0 = 0 := by rw [h1, zero_mul, add_zero] at h; exact mul_self_eq_zero.1 h
        refine ⟨(0, x 2), ?_⟩
        funext i; fin_cases i <;> simp [e, h0, h1]
      · refine ⟨(x 1, x 0 / x 1), ?_⟩
        funext i
        fin_cases i
        · simp only [e, h1, ite_false]; change x 1 * (x 0 / x 1) = x 0; field_simp
        · simp [e, h1]
        · simp only [e, h1, ite_false]; change -(x 1 * (x 0 / x 1) ^ 2) = x 2
          field_simp; linear_combination -h
    · rintro ⟨⟨u, v⟩, rfl⟩
      by_cases h1 : u = 0
      · simp [e, h1]
      · simp [e, h1]; ring
  have hinj : Function.Injective e := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    by_cases hu : u = 0 <;> by_cases hu' : u' = 0 <;> simp [e, hu, hu'] at h0 h1 h2 ⊢
    · exact h2
    · exact absurd h1.symm hu'
    · subst h1; exact ⟨rfl, mul_left_cancel₀ hu h0⟩
  rw [h, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, pow_two]

/-- There are `q²` involutions in `PGL(2, q)`, so the exceptions in `almost_all` are few. -/
theorem involutions_card (c2 : (2 : F) ≠ 0) :
    {c : PGL(2, F) | c ^ 2 = 1 ∧ c ≠ 1}.ncard = Fintype.card F ^ 2 := by
  have hfin : Finite PGL(2, F) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  have : Fintype PGL(2, F) := Fintype.ofFinite _
  set q := Fintype.card F with hq
  set S : Finset PGL(2, F) := univ.filter fun c => c ^ 2 = 1 ∧ c ≠ 1 with hS
  set X : Finset (Fin 3 → F) := univ.filter fun x => (cm x).det ≠ 0 with hX
  have hXc : X.card + q ^ 2 = q ^ 3 := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 3 → F))) fun x => (cm x).det = 0
    rw [nil_card, card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    rw [add_comm]; exact h1
  let g : (Fin 3 → F) → PGL(2, F) := fun x => if hx : (cm x).det ≠ 0 then
    cl (GeneralLinearGroup.mkOfDetNeZero (cm x) hx) else 1
  have hg : ∀ x (hx : (cm x).det ≠ 0), g x = cl (GeneralLinearGroup.mkOfDetNeZero (cm x) hx) :=
    fun x hx => by simp only [g]; exact dite_eq_left hx
  have maps : ∀ x ∈ X, g x ∈ S := by
    intro x hx
    have hx := (mem_filter.1 hx).2
    have ht : (cm x).trace = 0 := by rw [trace_fin_two]; simp [cm]
    rw [hg x hx]
    refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
    · rw [← map_pow]
      refine cl_one_iff.2 ⟨-(cm x).det, ?_⟩
      rw [← sq_scalar ht, pow_two]; rfl
    · intro h1
      obtain ⟨s, hs⟩ := cl_one_iff.1 h1
      have hs : cm x = s • 1 := hs
      rw [hs, trace_fin_two] at ht
      have h3 : 2 * s = 0 := by rw [← ht]; simp; ring
      rw [hs, (mul_eq_zero.1 h3).resolve_left c2] at hx
      simp at hx
  have fib : ∀ c ∈ S, (X.filter fun x => g x = c).card = q - 1 := by
    intro c hc
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
    obtain ⟨C, rfl⟩ := ProjGenLinGroup.mk_surjective c
    have h3 := tr_zero h1 h2
    set y : Fin 3 → F := ![C.1 0 0, C.1 0 1, C.1 1 0] with hy
    have hCy : C.1 = cm y := by
      rw [trace_fin_two] at h3
      apply mat_ext <;> simp [cm, y]
      linear_combination h3
    have hd : (cm y).det ≠ 0 := by rw [← hCy]; exact det_ne C
    have hy0 : y ≠ 0 := by
      intro h0
      apply hd; rw [det_cm, h0]; simp
    have hcm : ∀ u : Fˣ, cm (fun i => u.1 * y i) = u.1 • cm y := by
      intro u; apply mat_ext <;> simp [cm]
    have e : (X.filter fun x => g x = cl C) = (univ : Finset Fˣ).image fun u i => u.1 * y i := by
      ext x
      simp only [mem_filter, mem_image, mem_univ, true_and, hX]
      constructor
      · rintro ⟨hx, h4⟩
        rw [hg x hx] at h4
        obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 h4.symm
        refine ⟨u, ?_⟩
        have h5 : cm x = u.1 • cm y := by
          have : cm x = C.1 * (GeneralLinearGroup.scalar (Fin 2) u).1 := (congrArg Units.val hu).symm
          rw [this, hCy, GeneralLinearGroup.coe_scalar]
          ext i j; simp [Matrix.scalar_apply, mul_comm]
        rw [← hcm] at h5
        funext i
        fin_cases i
        · exact (congrFun (congrFun h5 0) 0).symm
        · exact (congrFun (congrFun h5 0) 1).symm
        · exact (congrFun (congrFun h5 1) 0).symm
      · rintro ⟨u, rfl⟩
        have hx : (cm fun i => u.1 * y i).det ≠ 0 := by
          rw [hcm, det_smul]; exact mul_ne_zero (pow_ne_zero _ u.ne_zero) hd
        refine ⟨hx, ?_⟩
        rw [hg _ hx]
        symm
        refine ProjGenLinGroup.mk_eq_mk_iff.2 ⟨u, Units.ext ?_⟩
        change C.1 * (GeneralLinearGroup.scalar (Fin 2) u).1 = cm fun i => u.1 * y i
        rw [hcm, hCy, GeneralLinearGroup.coe_scalar]
        ext i j; simp [Matrix.scalar_apply, mul_comm]
    rw [e, card_image_of_injective, card_univ, Fintype.card_units]
    intro u u' h4
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    exact Units.ext (mul_right_cancel₀ hi (congrFun h4 i))
  have h1 := card_eq_sum_card_fiberwise maps
  rw [sum_congr rfl fib, sum_const, smul_eq_mul] at h1
  have h2 : 1 < q := Fintype.one_lt_card
  have h3 : {c : PGL(2, F) | c ^ 2 = 1 ∧ c ≠ 1}.ncard = S.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext c; simp [hS]
  rw [h3]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h2
  have h4 : q - 1 = r + 1 := by omega
  rw [h1, h4] at hXc
  refine Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + 1) ?_
  have h5 : q ^ 3 = q ^ 2 * (r + 1) + q ^ 2 := by rw [hr]; ring
  omega

end Count

/-! ### The theorem -/

/-- The involution `c` is exceptional for `a`, `b`: the group is not `PSL(2, q)` or `PGL(2, q)`, or the
graph has no Hamilton cycle. -/
def Exceptional {F : Type} [Field F] (a b c : PGL(2, F)) : Prop :=
  c ^ 2 = 1 ∧ c ≠ 1 ∧ ¬ ((Subgroup.closure {a, b, c} = ⊤ ∨ Subgroup.closure {a, b, c} = (inc F).range) ∧
    HamCay a b c)

/-- **Theorem W4** of `WIDER.md`. Let `F` be a finite field with `q` elements, of characteristic not 2 or
3, and let `a, b ∈ PGL(2, q)` be distinct involutions with `(ab)³ = 1`. For all but `C q^(3/2 + ε)` of the
involutions `c` the group `⟨a, b, c⟩` is `PSL(2, q)` or `PGL(2, q)` and the Cayley graph has a Hamilton
cycle. If `q` is prime there are at most `C q^(1 + ε)` exceptions. Assumed: the theorem of Becker and
Breuillard, and Dickson's list of subgroups. -/
theorem almost_all (hBB : BeckerBreuillard) (hD : Dickson) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → (3 : F) ≠ 0 →
      ∀ a b : PGL(2, F), a ^ 2 = 1 → a ≠ 1 → b ^ 2 = 1 → b ≠ 1 → a ≠ b → (a * b) ^ 3 = 1 →
      ({c | Exceptional a b c}.ncard : ℝ) ≤ K * (Fintype.card F : ℝ) ^ (3 / 2 + ε) ∧
      ((Fintype.card F).Prime →
        ({c | Exceptional a b c}.ncard : ℝ) ≤ K * (Fintype.card F : ℝ) ^ (1 + ε)) := by
  obtain ⟨ε₁, hε₁, C₁, hBB⟩ := hBB ε hε
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c₀ := ε / (4 * Real.log 8) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨C, hC, hW⟩ := fast_mixing_ambient.{0} (ε := ε₁ / (16 + ε₁)) (by positivity) hc₀0
  set q₀ : ℕ := ⌈Real.exp (Real.exp C)⌉₊ + 9 with hq₀
  set K₁ := (8 * C * (2 / ε) + 1) ^ 2 with hK₁
  set K₂ := 1 / ε / Real.log 2 + 1 with hK₂
  have hK₂0 : 0 < K₂ := by positivity
  set M := 8 + K₁ + 14530 + 4 * |C₁| + 4 * K₂ with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(q₀ : ℝ) ^ 4 + 2 * M, ?_⟩
  intro F _ _ c2 c3 a b a2 a1 b2 b1 hab h3
  have hfin : Finite PGL(2, F) := Finite.of_surjective _ ProjGenLinGroup.mk_surjective
  set q := Fintype.card F with hq
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hq0 : (0 : ℝ) < q := by linarith
  -- small fields
  by_cases hsmall : q < q₀
  · have h1 : ({c | Exceptional a b c}.ncard : ℝ) ≤ (q₀ : ℝ) ^ 4 := by
      have h2 : {c | Exceptional a b c}.ncard ≤ Nat.card PGL(2, F) := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have h3 := h2.trans (card_pgl_le.trans (Nat.pow_le_pow_left hsmall.le 4))
      exact_mod_cast h3
    have h2 : ∀ s : ℝ, 0 ≤ s → ({c | Exceptional a b c}.ncard : ℝ) ≤ ((q₀ : ℝ) ^ 4 + 2 * M) * (q : ℝ) ^ s := by
      intro s hs
      have h4 : (1 : ℝ) ≤ (q : ℝ) ^ s := Real.one_le_rpow hq1.le hs
      have h5 : (0 : ℝ) ≤ (q₀ : ℝ) ^ 4 := by positivity
      nlinarith
    exact ⟨h2 _ (by linarith), fun _ => h2 _ (by linarith)⟩
  push Not at hsmall
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective a
  obtain ⟨B, rfl⟩ := ProjGenLinGroup.mk_surjective b
  have h := two_of c2 c3 a2 a1 b2 b1 h3 hab
  obtain ⟨T₀, hT₀, hexp⟩ := hBB F (by omega)
  set L := Real.log q with hL
  have hL0 : 0 < L := Real.log_pos hq1
  have hLbig : Real.exp C ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hq0]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (by omega : ⌈Real.exp (Real.exp C)⌉₊ ≤ q)
  set R := ⌊c₀ * (4 * L)⌋₊ with hR
  set Y := ⌈8 * C * L⌉₊ with hY
  set T : Finset F := (T₀.image fun z => ts z.1) ∪ subs F with hT
  have hTc : T.card ≤ T₀.card + (subs F).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  set N := 8 ^ (R + 1) + Y * Y + 14530 + 4 * T.card with hN
  -- counting
  have count : {c | Exceptional (cl A) (cl B) c}.ncard ≤ 2 * N * q := by
    refine classes_le _ N (univ.filter fun x => ¬ Fine A.1 B.1 R Y T x) (few_bad h (by omega) R Y T) ?_
    rintro _ ⟨e1, e2, e3⟩
    refine ⟨e1, e2, ?_⟩
    rintro D x rfl hDx
    refine mem_filter.2 ⟨mem_univ _, fun hf => e3 ?_⟩
    have t1 : ∀ z ∈ T₀, ts z.1 ∈ T := fun z hz =>
      mem_union_left _ (mem_image_of_mem (fun z : PSL(2, F) × PSL(2, F) => ts z.1) hz)
    have t2 : ∀ L : Subfield F, L ≠ ⊤ → ∀ τ ∈ L, τ ∈ T := fun L hL τ hτ =>
      mem_union_right _ (mem_filter.2 ⟨mem_univ _, L, hL, hτ⟩)
    obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := facts hD hε₁ hexp t1 t2 h a2 b2 e1 h3 hDx hf
    refine ⟨?_, ?_⟩
    · by_cases hle : Subgroup.closure {cl A, cl B, cl D} ≤ (inc F).range
      · exact Or.inr (le_antisymm hle f1)
      · left
        obtain ⟨g, hg, hg'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
        rw [eq_top_iff]
        intro u _
        by_cases hu : u ∈ (inc F).range
        · exact f1 hu
        · have := Subgroup.mul_mem _ hg (f1 (index_two g u hg' hu))
          rwa [mul_inv_cancel_left] at this
    · set H := Subgroup.closure ({cl A, cl B, cl D} : Set PGL(2, F)) with hH
      have hH0 : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
      have hHp : Real.log (Nat.card H) ≤ 4 * L := by
        have h1 : Nat.card H ≤ q ^ 4 := (Subgroup.card_le_card_group H).trans card_pgl_le
        have h2 : (4 : ℝ) * L = Real.log ((q : ℝ) ^ 4) := by rw [Real.log_pow, hL]; norm_num
        rw [h2]
        exact Real.log_le_log hH0 (by exact_mod_cast h1)
      have hm : 8 * C * L ≤ orderOf (cl B * cl D) :=
        (Nat.le_ceil _).trans (by exact_mod_cast f4.le)
      have hHm : (orderOf (cl B * cl D) : ℝ) ≤ Nat.card H := by
        have : orderOf (cl B * cl D) ≤ Nat.card H := by
          rw [← Nat.card_zpowers]
          refine Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le ?_)
          rw [Subgroup.zpowers_le]; exact Subgroup.mul_mem _ mb mc
        exact_mod_cast this
      refine hW _ (cl A) (cl B) (cl D) a2 b2 e1 a1 b1 e2 hab f6 f7 h3 ?_ f2 ?_ ?_
      · rw [Real.le_log_iff_exp_le hH0]
        refine le_trans ?_ (hm.trans hHm)
        nlinarith
      · intro y n hn hnR hy
        refine f3 y n hn ?_ hy
        have h1 : (n : ℝ) ≤ c₀ * (4 * L) := hnR.trans (mul_le_mul_of_nonneg_left hHp hc₀0.le)
        exact_mod_cast Nat.le_floor h1
      · have h1 : (Nat.card (Subgroup.closure {cl B, cl D} ⊓
            (Subgroup.closure {cl B, cl D}).map (MulAut.conj (cl A)).toMonoidHom :
              Subgroup PGL(2, F)) : ℝ) ≤ 4 := by exact_mod_cast f5
        calc _ ≤ C * (4 * L) * 4 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hHp (by linarith)) h1 (by positivity)
                (by positivity)
          _ = 2 * (8 * C * L) := by ring
          _ ≤ _ := by linarith
  -- estimates
  set E := (q : ℝ) ^ ε with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow hq1.le hε.le
  have n1 : ((8 : ℝ) ^ (R + 1)) ≤ 8 * E := by
    have h1 : (R : ℝ) ≤ c₀ * (4 * L) := Nat.floor_le (by positivity)
    have h2 : (8 : ℝ) ^ R ≤ E := by
      rw [hE, Real.rpow_def_of_pos hq0, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      calc Real.log 8 * R ≤ Real.log 8 * (c₀ * (4 * L)) := mul_le_mul_of_nonneg_left h1 hl8.le
        _ = L * ε := by rw [hc₀]; field_simp
    rw [pow_succ]; linarith
  have n2 : ((Y * Y : ℕ) : ℝ) ≤ K₁ * E := by
    set E' := (q : ℝ) ^ (ε / 2) with hE'
    have h0 : E' ^ 2 = E := by
      rw [hE', hE, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; congr 1; push_cast; ring
    have h1 : L ≤ 2 / ε * E' := by
      have := Real.log_le_rpow_div hq0.le (half_pos hε)
      calc L ≤ E' / (ε / 2) := this
        _ = _ := by field_simp
    have h2 : 1 ≤ E' := Real.one_le_rpow hq1.le (half_pos hε).le
    have h3 : (Y : ℝ) ≤ (8 * C * (2 / ε) + 1) * E' := by
      have h4 : (Y : ℝ) < 8 * C * L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h5 : 8 * C * L ≤ 8 * C * (2 / ε * E') := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    push_cast
    calc (Y : ℝ) * Y ≤ ((8 * C * (2 / ε) + 1) * E') * ((8 * C * (2 / ε) + 1) * E') :=
          mul_self_le_mul_self (Nat.cast_nonneg _) h3
      _ = _ := by rw [hK₁, ← h0]; ring
  have n3 : (T₀.card : ℝ) ≤ |C₁| * E := hT₀.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
  have total : ∀ s : ℝ, 0 ≤ s → ((subs F).card : ℝ) ≤ K₂ * (E * (q : ℝ) ^ s) →
      ({c | Exceptional (cl A) (cl B) c}.ncard : ℝ) ≤ ((q₀ : ℝ) ^ 4 + 2 * M) * (q : ℝ) ^ (1 + s + ε) := by
    intro s hs h1
    have h2 : 1 ≤ (q : ℝ) ^ s := Real.one_le_rpow hq1.le hs
    set G := E * (q : ℝ) ^ s with hG
    have h4 : E ≤ G := le_mul_of_one_le_right (by linarith) h2
    have h5 : (N : ℝ) ≤ M * G := by
      have h6 : (T.card : ℝ) ≤ T₀.card + (subs F).card := by exact_mod_cast hTc
      have h7 : (N : ℝ) = 8 ^ (R + 1) + ((Y * Y : ℕ) : ℝ) + 14530 + 4 * T.card := by
        rw [hN]; push_cast; ring
      have h8 : K₁ * E ≤ K₁ * G := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h9 : |C₁| * E ≤ |C₁| * G := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      rw [h7, hM]
      nlinarith
    have h6 : ({c | Exceptional (cl A) (cl B) c}.ncard : ℝ) ≤ 2 * N * q := by exact_mod_cast count
    have h7 : (q : ℝ) ^ (1 + s + ε) = q * G := by
      rw [Real.rpow_add hq0, Real.rpow_add hq0, Real.rpow_one]; ring
    have h8 : (0 : ℝ) ≤ (q₀ : ℝ) ^ 4 * (q * G) := by positivity
    rw [h7]
    calc _ ≤ 2 * N * (q : ℝ) := h6
      _ ≤ 2 * (M * G) * q := by gcongr
      _ ≤ _ := by linarith
  constructor
  · have := total (1 / 2) (by norm_num) (by
      have h1 : ((subs F).card : ℝ) ≤ (Nat.log 2 q + 1) * Nat.sqrt q := by exact_mod_cast subs_le (F := F)
      have h2 : (Nat.sqrt q : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
      have h3 : (Nat.log 2 q : ℝ) + 1 ≤ K₂ * E := by
        have h4 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ L := by
          rw [← Real.log_pow]
          refine Real.log_le_log (by positivity) ?_
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
        have h5 : L ≤ E / ε := Real.log_le_rpow_div hq0.le hε
        have h6 : (Nat.log 2 q : ℝ) ≤ E / ε / Real.log 2 := by
          rw [le_div_iff₀ hl2]; linarith
        have h7 : E / ε / Real.log 2 = 1 / ε / Real.log 2 * E := by ring
        rw [hK₂, add_mul, one_mul, ← h7]; linarith
      calc _ ≤ _ := h1
        _ ≤ K₂ * E * (q : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul h3 h2 (by positivity) (by positivity)
        _ = _ := by ring)
    convert this using 3; ring
  · intro hp
    have := total 0 le_rfl (by
      rw [subs_prime hp, Nat.cast_zero]
      have : 0 < E := by linarith
      positivity)
    convert this using 3; ring

end HardCase.W4
