import RandomSL2.Main
import Mathlib.Algebra.Polynomial.Roots

/-! Random generators of `SL(2,p)` have logarithmic girth: an elementary count. -/

set_option linter.unusedSectionVars false

namespace RandGen
open Finset Matrix Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

abbrev Vec (p : ℕ) := Fin 2 → ZMod p

/-- The area form. -/
def om (a b : Vec p) : ZMod p := a 0 * b 1 - a 1 * b 0

/-- The direction belonging to the index `j`. -/
def dirv (j : Fin k) : Vec p := ![1, (j.1 : ZMod p)]

/-- The transvection `1 + t · v ⊗ ω(v, ·)` with `v = (1, c)`. -/
def sh (c t : ZMod p) : SL2 p := ⟨!![1 - t * c, t; -(t * c ^ 2), 1 + t * c], by
  rw [det_fin_two_of]; ring⟩

lemma sh_val (c t : ZMod p) : ((sh c t : SL2 p) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
    !![1 - t * c, t; -(t * c ^ 2), 1 + t * c] := rfl

/-- The moved tuple. -/
def move (y : Fin k → SL2 p) (t : ZMod p) : Fin k → SL2 p := fun j => y j * sh (j.1 : ZMod p) t

/-- `y_j v_j`. -/
def img (y : Fin k → SL2 p) (j : Fin k) : Vec p := (y j : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ dirv j

def outv (y : Fin k → SL2 p) (a : Lt k) : Vec p := cond a.2 (img y a.1) (dirv a.1)
def inv' (y : Fin k → SL2 p) (a : Lt k) : Vec p := cond a.2 (dirv a.1) (img y a.1)
def sgn (a : Lt k) : ZMod p := cond a.2 1 (-1)

lemma gen_move (y : Fin k → SL2 p) (t : ZMod p) (a : Lt k) (u : Vec p) (i : Fin 2) :
    ((gen (move y t) a : SL2 p).1 *ᵥ u) i =
      ((gen y a : SL2 p).1 *ᵥ u) i + t * (sgn a * outv y a i * om (inv' y a) u) := by
  rcases a with ⟨j, _ | _⟩
  · have e : gen (move y t) (j, false) = (sh (j.1 : ZMod p) t)⁻¹ * (y j)⁻¹ := by
      simp [gen, move]
    rw [e]
    simp only [gen, sgn, outv, inv', Bool.cond_false, img]
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, sh_val]
    fin_cases i <;>
    · simp [adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, mul_apply, om, dirv]
      ring
  · simp only [gen, move, sgn, outv, inv', Bool.cond_true, img]
    rw [SpecialLinearGroup.coe_mul, sh_val]
    fin_cases i <;>
    · simp [mulVec, dotProduct, Fin.sum_univ_two, mul_apply, om, dirv]
      ring

/-- First vector met by the word. -/
def hd (y : Fin k → SL2 p) (u : Vec p) : List (Lt k) → Vec p
  | [] => u
  | a :: _ => outv y a

/-- No degenerate consecutive pair. -/
def Ok (y : Fin k → SL2 p) (u : Vec p) : List (Lt k) → Prop
  | [] => True
  | a :: L => om (inv' y a) (hd y u L) ≠ 0 ∧ Ok y u L

/-- The product of a word is a polynomial in `t` with nonzero leading coefficient. -/
lemma word_poly (y : Fin k → SL2 p) (u : Vec p) (L : List (Lt k)) (h : Ok y u L) :
    ∃ q : Fin 2 → (ZMod p)[X],
      (∀ t i, (q i).eval t = (((L.map (gen (move y t))).prod : SL2 p).1 *ᵥ u) i) ∧
      (∀ i n, L.length < n → (q i).coeff n = 0) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ ∀ i, (q i).coeff L.length = c * hd y u L i := by
  induction L with
  | nil =>
    refine ⟨fun i => C (u i), by simp, ?_, 1, one_ne_zero, by simp [hd]⟩
    intro i n hn
    rw [coeff_C]; simp at hn; simp [hn.ne']
  | cons a L ih =>
    obtain ⟨q, h1, h2, c, hc, h3⟩ := ih h.2
    refine ⟨fun i => ∑ j, C ((gen y a : SL2 p).1 i j) * q j +
      X * (C (sgn a * outv y a i * inv' y a 0) * q 1 - C (sgn a * outv y a i * inv' y a 1) * q 0),
      ?_, ?_, sgn a * c * om (inv' y a) (hd y u L), ?_, ?_⟩
    · intro t i
      rw [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, gen_move]
      simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_X, eval_sub, h1, om]
      simp only [mulVec, dotProduct]
      ring
    · intro i n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
      simp only [List.length_cons] at hn
      simp only [coeff_add, finsetSum_coeff, coeff_X_mul, coeff_sub, coeff_C_mul,
        h2 _ m (by omega), h2 _ (m + 1) (by omega), mul_zero, sum_const_zero, sub_zero, add_zero]
    · refine mul_ne_zero (mul_ne_zero ?_ hc) h.1
      rcases a with ⟨j, _ | _⟩ <;> simp [sgn]
    · intro i
      simp only [List.length_cons, coeff_add, finsetSum_coeff, coeff_C_mul,
        h2 _ (L.length + 1) (by omega), mul_zero, sum_const_zero, coeff_X_mul, coeff_sub, h3, hd, om]
      ring

lemma exists_om_ne {a : Vec p} (ha : a ≠ 0) : ∃ u, om a u ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply ha
  have h1 := hcon ![1, 0]
  have h2 := hcon ![0, 1]
  simp [om] at h1 h2
  funext i; fin_cases i
  · exact h2
  · exact h1

lemma om_swap (a b : Vec p) : om a b = - om b a := by unfold om; ring

/-- At most `|L|` values of `t` make a nondegenerate word trivial. -/
lemma roots_le (y : Fin k → SL2 p) (u : Vec p) (L : List (Lt k)) (hL : L ≠ []) (h : Ok y u L)
    (hv : hd y u L ≠ 0) :
    (univ.filter fun t : ZMod p => (L.map (gen (move y t))).prod = 1).card ≤ L.length := by
  classical
  obtain ⟨q, h1, h2, c, hc, h3⟩ := word_poly y u L h
  obtain ⟨i, hi⟩ : ∃ i, hd y u L i ≠ 0 := by
    by_contra hcon; push Not at hcon; exact hv (funext hcon)
  have hlen : 0 < L.length := List.length_pos_iff.2 hL
  set r := q i - C (u i) with hr
  have hcoef : r.coeff L.length ≠ 0 := by
    rw [hr, coeff_sub, coeff_C, h3]
    simp [hlen.ne', hc, hi]
  have hr0 : r ≠ 0 := by rintro h0; rw [h0] at hcoef; simp at hcoef
  have hdeg : r.natDegree ≤ L.length := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [hr, coeff_sub, coeff_C, h2 i n hn]
    simp [show n ≠ 0 by omega]
  calc _ ≤ r.roots.toFinset.card := by
        apply card_le_card
        intro t ht
        rw [mem_filter] at ht
        rw [Multiset.mem_toFinset, mem_roots hr0, IsRoot.def, hr, eval_sub, eval_C, h1, ht.2]
        simp
    _ ≤ r.roots.card := Multiset.toFinset_card_le _
    _ ≤ r.natDegree := card_roots' r
    _ ≤ _ := hdeg

/-- The good tuples. -/
def Good (y : Fin k → SL2 p) : Prop :=
  (∀ i j : Fin k, om (dirv i) (img y j) ≠ 0) ∧ ∀ j l, j ≠ l → om (img y j) (img y l) ≠ 0

lemma om_dirv (hkp : k ≤ p) {j l : Fin k} (h : j ≠ l) : om (dirv j : Vec p) (dirv l) ≠ 0 := by
  simp only [om, dirv]
  simp only [cons_val_zero, cons_val_one, one_mul, mul_one]
  intro h0
  apply h
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (sub_eq_zero.1 h0)
  rw [Nat.mod_eq_of_lt (by have := l.2; omega), Nat.mod_eq_of_lt (by have := j.2; omega)] at h1
  exact Fin.ext h1.symm

lemma pair_ok (hkp : k ≤ p) {y : Fin k → SL2 p} (hy : Good y) {a b : Lt k}
    (h : a.1 = b.1 → a.2 = b.2) : om (inv' y a) (outv y b) ≠ 0 := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> simp [inv', outv] at h ⊢
  · rw [om_swap]; exact neg_ne_zero.2 (hy.1 j i)
  · exact hy.2 i j h
  · exact om_dirv hkp h
  · exact hy.1 i j

lemma dirv_ne (j : Fin k) : (dirv j : Vec p) ≠ 0 := by
  intro h; have := congrFun h 0; simp [dirv] at this

lemma mulVec_ne (g : SL2 p) {v : Vec p} (hv : v ≠ 0) : g.1 *ᵥ v ≠ 0 := by
  intro h
  apply hv
  have h1 : (g⁻¹ * g : SL2 p).1 *ᵥ v = 0 := by
    rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h, mulVec_zero]
  rw [inv_mul_cancel, SpecialLinearGroup.coe_one, one_mulVec] at h1
  exact h1

lemma img_ne (y : Fin k → SL2 p) (j : Fin k) : img y j ≠ 0 := mulVec_ne _ (dirv_ne j)

lemma outv_ne (y : Fin k → SL2 p) (a : Lt k) : outv y a ≠ 0 := by
  rcases a with ⟨j, _ | _⟩
  · exact dirv_ne j
  · exact img_ne y j

lemma inv'_ne (y : Fin k → SL2 p) (a : Lt k) : inv' y a ≠ 0 := by
  rcases a with ⟨j, _ | _⟩
  · exact img_ne y j
  · exact dirv_ne j

/-- A reduced word is nondegenerate for a good tuple. -/
lemma ok_of_reduced (hkp : k ≤ p) {y : Fin k → SL2 p} (hy : Good y) (L : List (Lt k))
    (hL : FreeGroup.IsReduced L) : ∃ u, u ≠ 0 ∧ Ok y u L := by
  induction L with
  | nil => exact ⟨![1, 0], by intro h; have := congrFun h 0; simp at this, trivial⟩
  | cons a L ih =>
    cases L with
    | nil =>
      obtain ⟨u, hu⟩ := exists_om_ne (inv'_ne y a)
      exact ⟨u, by rintro rfl; simp [om] at hu, hu, trivial⟩
    | cons b L =>
      obtain ⟨h1, h2⟩ := List.isChain_cons_cons.1 hL
      obtain ⟨u, hu0, hu⟩ := ih h2
      exact ⟨u, hu0, pair_ok hkp hy h1, hu⟩

lemma lift_eq_prod (x : Fin k → SL2 p) (w : FreeGroup (Fin k)) :
    FreeGroup.lift x w = (w.toWord.map (gen x)).prod := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w), FreeGroup.lift_mk]
  rfl

open Classical in
/-- For a good tuple few of the moved tuples have a short relation. -/
lemma good_count (hkp : k ≤ p) (M : ℕ) {y : Fin k → SL2 p} (hy : Good y) :
    (univ.filter fun t : ZMod p => ¬ Girth (move y t) M).card ≤ M * (M * (2 * k) ^ M) := by
  let bad : List (Lt k) → Finset (ZMod p) := fun L =>
    if L ≠ [] ∧ FreeGroup.IsReduced L then
      univ.filter fun t : ZMod p => (L.map (gen (move y t))).prod = 1 else ∅
  have hbad : ∀ L, (bad L).card ≤ L.length := by
    intro L
    by_cases h : L ≠ [] ∧ FreeGroup.IsReduced L
    · simp only [bad, h, ite_true, and_self, not_false_eq_true, ne_eq]
      obtain ⟨u, hu0, hu⟩ := ok_of_reduced hkp hy L h.2
      refine roots_le y u L h.1 hu ?_
      cases L with
      | nil => exact hu0
      | cons a L => exact outv_ne y a
    · simp [bad, h]
  have hsub : (univ.filter fun t : ZMod p => ¬ Girth (move y t) M) ⊆
      (Icc 1 M).biUnion fun n => (univ : Finset (Fin n → Lt k)).biUnion fun f =>
        bad (List.ofFn f) := by
    intro t ht
    rw [mem_filter] at ht
    have h1 := ht.2
    unfold Girth at h1
    push Not at h1
    obtain ⟨w, hw1, hwM, hw⟩ := h1
    have hne : w.toWord ≠ [] := by
      intro h; exact hw1 (FreeGroup.toWord_eq_nil_iff.1 h)
    simp only [mem_biUnion, mem_Icc, mem_univ, true_and]
    refine ⟨w.toWord.length, ⟨List.length_pos_iff.2 hne, hwM⟩, w.toWord.get, ?_⟩
    rw [List.ofFn_get]
    simp only [bad]
    rw [ite_eq_left ⟨hne, FreeGroup.isReduced_toWord⟩, mem_filter]
    exact ⟨mem_univ _, by rw [← lift_eq_prod]; exact hw⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    refine (sum_le_sum (g := fun _ => 0) fun n hn => ?_).trans (by simp)
    rw [mem_Icc] at hn
    have : IsEmpty (Fin n → Lt 0) := ⟨fun f => (f ⟨0, by omega⟩).1.elim0⟩
    simp
  calc _ ≤ ∑ _n ∈ Icc 1 M, M * (2 * k) ^ M := by
        refine sum_le_sum fun n hn => ?_
        rw [mem_Icc] at hn
        refine card_biUnion_le.trans ?_
        calc _ ≤ ∑ _f : Fin n → Lt k, n := sum_le_sum fun f _ => by
              simpa using hbad (List.ofFn f)
          _ = (2 * k) ^ n * n := by simp [mul_comm]
          _ ≤ (2 * k) ^ M * M := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hn.2) hn.2
          _ = _ := mul_comm _ _
    _ = _ := by simp

lemma om_sh (a z : Vec p) (c s : ZMod p) :
    om a ((sh c s : SL2 p).1 *ᵥ z) = om a z + s * (om ![1, c] z * om a ![1, c]) := by
  rw [sh_val]
  simp [om, mulVec, dotProduct, Fin.sum_univ_two]; ring

open Classical in
/-- One degenerate pair is rare. -/
lemma count_bad (j : Fin k) (a : (Fin k → SL2 p) → Vec p) (ha : ∀ y, a y ≠ 0)
    (hind : ∀ y g, a (Function.update y j g) = a y) :
    p * (univ.filter fun y : Fin k → SL2 p => om (a y) (img y j) = 0).card ≤
      Fintype.card (Fin k → SL2 p) := by
  let c : Vec p → ZMod p := fun b => if om b ![1, 0] ≠ 0 then 0 else 1
  have hc : ∀ b : Vec p, b ≠ 0 → om b ![1, c b] ≠ 0 := by
    intro b hb
    by_cases h : om b ![1, 0] ≠ 0
    · simp [c, h]
    · push Not at h
      simp only [c, h, ne_eq, not_true_eq_false, ite_false]
      intro h1
      apply hb
      simp [om] at h h1
      funext i; fin_cases i
      · simpa [h] using h1
      · exact h
  let φ : ZMod p × {y : Fin k → SL2 p // om (a y) (img y j) = 0} → (Fin k → SL2 p) :=
    fun q => Function.update q.2.1 j (sh (c (a q.2.1)) q.1 * q.2.1 j)
  have himg : ∀ q, om (a q.2.1) (img (φ q) j) =
      q.1 * (om ![1, c (a q.2.1)] (img q.2.1 j) * om (a q.2.1) ![1, c (a q.2.1)]) := by
    intro q
    have : img (φ q) j = (sh (c (a q.2.1)) q.1 : SL2 p).1 *ᵥ img q.2.1 j := by
      simp only [img, φ, Function.update_self]
      rw [SpecialLinearGroup.coe_mul, mulVec_mulVec]
    rw [this, om_sh, q.2.2, zero_add]
  have hnz : ∀ q : ZMod p × {y : Fin k → SL2 p // om (a y) (img y j) = 0},
      om ![1, c (a q.2.1)] (img q.2.1 j) ≠ 0 := by
    rintro ⟨s, y, hy⟩ h0
    have h1 := hc _ (ha y)
    apply img_ne y j
    simp only at h0
    have h2 : om (a y) (img y j) = 0 := hy
    generalize a y = b at *
    generalize img y j = z at *
    generalize c b = e at *
    simp only [om, cons_val_zero, cons_val_one, one_mul, mul_one] at h0 h1 h2
    have h3 : z 0 = 0 := by
      apply mul_left_cancel₀ h1
      linear_combination h2 - b 0 * h0
    funext i; fin_cases i
    · exact h3
    · simp [h3] at h0; exact h0
  have hinj : Function.Injective φ := by
    intro q r h
    have ea : a q.2.1 = a r.2.1 := by
      have := congrArg a h
      simpa [φ, hind] using this
    have hs : q.1 = r.1 := by
      have h1 := himg q; have h2 := himg r
      -- the image under `sh` of the first coordinate determines `s`
      have h3 : ∀ t : ZMod p × {y : Fin k → SL2 p // om (a y) (img y j) = 0},
          om ![1, c (a t.2.1)] (img (φ t) j) = om ![1, c (a t.2.1)] (img t.2.1 j) := by
        intro t
        have : img (φ t) j = (sh (c (a t.2.1)) t.1 : SL2 p).1 *ᵥ img t.2.1 j := by
          simp only [img, φ, Function.update_self]
          rw [SpecialLinearGroup.coe_mul, mulVec_mulVec]
        rw [this, om_sh]
        simp [om]
      rw [← h3 q] at h1; rw [← h3 r, ← h, ← ea] at h2
      rw [h1] at h2
      refine mul_right_cancel₀ (mul_ne_zero ?_ (hc _ (ha q.2.1))) h2
      rw [h3 q]; exact hnz q
    have hy : q.2.1 = r.2.1 := by
      funext i
      by_cases hi : i = j
      · subst hi
        have := congrFun h i
        simp only [φ, Function.update_self, ← ea, hs] at this
        exact mul_left_cancel this
      · have := congrFun h i
        simpa [φ, hi] using this
    exact Prod.ext hs (Subtype.ext hy)
  have := Fintype.card_le_of_injective φ hinj
  rw [Fintype.card_prod, ZMod.card, Fintype.card_subtype] at this
  exact this

open Classical in
lemma not_good_count (p k : ℕ) [Fact p.Prime] :
    p * (univ.filter fun y : Fin k → SL2 p => ¬ Good y).card ≤
      2 * k ^ 2 * Fintype.card (Fin k → SL2 p) := by
  set N := Fintype.card (Fin k → SL2 p)
  let A : Fin k × Fin k → Finset (Fin k → SL2 p) := fun q =>
    univ.filter fun y => om (dirv q.1) (img y q.2) = 0
  let B : Fin k × Fin k → Finset (Fin k → SL2 p) := fun q =>
    if q.1 = q.2 then ∅ else univ.filter fun y => om (img y q.1) (img y q.2) = 0
  have hA : ∀ q, p * (A q).card ≤ N := fun q =>
    count_bad q.2 (fun _ => dirv q.1) (fun _ => dirv_ne _) (fun _ _ => rfl)
  have hB : ∀ q, p * (B q).card ≤ N := by
    intro q
    by_cases h : q.1 = q.2
    · simp [B, h]
    · simp only [B, h, ite_false]
      refine count_bad q.2 (fun y => img y q.1) (fun y => img_ne y _) (fun y g => ?_)
      simp [img, h]
  have hsub : (univ.filter fun y : Fin k → SL2 p => ¬ Good y) ⊆ univ.biUnion A ∪ univ.biUnion B := by
    intro y hy
    rw [mem_filter] at hy
    have h := hy.2
    unfold Good at h
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_contra hcon
    push Not at hcon
    refine h ⟨fun i j h0 => hcon.1 (i, j) (by simp [A, h0]), fun i j hij h0 => ?_⟩
    exact hcon.2 (i, j) (by simp [B, hij, h0])
  calc _ ≤ p * (∑ q, (A q).card + ∑ q, (B q).card) := by
        apply Nat.mul_le_mul_left
        exact (card_le_card hsub).trans ((card_union_le _ _).trans
          (Nat.add_le_add card_biUnion_le card_biUnion_le))
    _ = ∑ q, p * (A q).card + ∑ q, p * (B q).card := by rw [mul_add, mul_sum, mul_sum]
    _ ≤ ∑ _q : Fin k × Fin k, N + ∑ _q : Fin k × Fin k, N :=
        Nat.add_le_add (sum_le_sum fun q _ => hA q) (sum_le_sum fun q _ => hB q)
    _ = _ := by simp; ring

open Classical in
/-- **Girth of random generators.** The proportion of `k`-tuples in `SL(2,p)` with a nontrivial
relation of length at most `M` is at most `(2k² + M²(2k)^M)/p`. -/
theorem girth_count (p k M : ℕ) [Fact p.Prime] (hkp : k ≤ p) :
    p * (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card ≤
      (2 * k ^ 2 + M * (M * (2 * k) ^ M)) * Fintype.card (Fin k → SL2 p) := by
  set N := Fintype.card (Fin k → SL2 p)
  have hmove : ∀ t : ZMod p, (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card =
      (univ.filter fun y : Fin k → SL2 p => ¬ Girth (move y t) M).card := by
    intro t
    let e : (Fin k → SL2 p) ≃ (Fin k → SL2 p) :=
      Equiv.piCongrRight fun j => Equiv.mulRight (sh (j.1 : ZMod p) t)
    symm
    refine card_equiv e fun y => ?_
    simp only [mem_filter, mem_univ, true_and]
    rfl
  have h1 : p * (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card =
      ∑ y : Fin k → SL2 p, (univ.filter fun t : ZMod p => ¬ Girth (move y t) M).card := by
    have : ∑ t : ZMod p, (univ.filter fun y : Fin k → SL2 p => ¬ Girth (move y t) M).card =
        p * (univ.filter fun x : Fin k → SL2 p => ¬ Girth x M).card := by
      simp only [← hmove, sum_const, card_univ, ZMod.card, smul_eq_mul]
    rw [← this]
    simp only [card_filter]
    rw [sum_comm]
  rw [h1]
  have h2 : ∀ y : Fin k → SL2 p, (univ.filter fun t : ZMod p => ¬ Girth (move y t) M).card ≤
      (if ¬ Good y then p else 0) + M * (M * (2 * k) ^ M) := by
    intro y
    by_cases hy : Good y
    · simpa [hy] using good_count hkp M hy
    · simp only [hy, not_false_eq_true, ite_true]
      have := card_le_univ (univ.filter fun t : ZMod p => ¬ Girth (move y t) M)
      rw [ZMod.card] at this
      omega
  refine (sum_le_sum fun y _ => h2 y).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, card_univ]
  have := not_good_count p k
  nlinarith

end RandGen
