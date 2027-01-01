import StraightOdd.Zero
import Straight.CountColour

/-! The count for the colours of the triples (`SHORT_ABAC.md`, section 8, Lemma 4). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (tc comp join_eq lone sum_tc)
open ExplodeSharp (pw)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}
  {C : Type*} [Fintype C]

lemma py_congr {g m : ℚ} {I J : T → Prop} {y : V} (h : ∀ t, y ∈ τ t → (I t ↔ J t)) :
    py τ w u g m I y = py τ w u g m J y := by
  have : (univ.filter fun t => y ∈ τ t ∧ ¬ I t) = univ.filter fun t => y ∈ τ t ∧ ¬ J t :=
    filter_congr fun t _ => and_congr_right fun ht => not_congr (h t ht)
  rw [py, py, this]

/-- What a vertex pays in all colours together. -/
lemma py_sum (H : SysO τ w n u) (p : T → C) {g m : ℚ} (hm : m * (2 * n - 2) = n - g) (y : V) :
    ∑ c, py τ w u g m (fun t => p t = c) y = n * Fintype.card C - n + if w y = 2 then g else 0 := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 : ∀ c, ((univ.filter fun t => y ∈ τ t ∧ ¬ p t = c).card : ℚ) =
      (univ.filter fun t => y ∈ τ t).card - tc τ p c y := fun c => by
    have := card_filter_add_card_filter_not (s := univ.filter fun t => y ∈ τ t) fun t => p t = c
    rw [filter_filter, filter_filter] at this
    rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast this
  have h2 : ∑ c, (tc τ p c y : ℚ) = (univ.filter fun t => y ∈ τ t).card := by exact_mod_cast sum_tc p y
  have h3 := H.deg y
  generalize (univ.filter fun t => y ∈ τ t).card = D at *
  have hs : ∑ c : C, (((D : ℚ) - tc τ p c y) / u) = (Fintype.card C * D - D) / u := by
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h2]
  simp only [py, h1]
  rcases H.w12 y with h | h
  · simp only [h, ite_true]
    rw [hs, ite_eq_right (by norm_num)]
    rw [h] at h3
    have h3' : (D : ℚ) = u * n := by exact_mod_cast (by simpa using h3 : D = u * n)
    rw [h3']; field_simp; ring
  · simp only [h, ite_true]
    rw [h] at h3
    have h3' : (D : ℚ) + 2 * u = u * (n * 2) := by exact_mod_cast (by simpa using h3 : D + 2 * u = u * (n * 2))
    have h4 : (D : ℚ) = u * (2 * n - 2) := by linarith
    simp only [show ((2 : ℕ) = 1) = False by simp, ite_false]
    rw [sum_add_distrib, sum_const, ← mul_sum, hs, card_univ, nsmul_eq_mul, h4]
    have h5 : ((Fintype.card C : ℚ) * (u * (2 * n - 2)) - u * (2 * n - 2)) / u =
        Fintype.card C * (2 * n - 2) - (2 * n - 2) := by field_simp
    rw [h5]
    linear_combination (Fintype.card C - 1 : ℚ) * hm

/-- **Lemma 4.** If the ranks of the colours, each rounded down to an even number, add up to at most
`|V| - 2`, then the triples of one colour connect all vertices. -/
theorem colour_one (H : SysO τ w n u) (p : T → C)
    (h : ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V) :
    ∃ c, classes (joinS τ {t | p t = c}) = 1 := by
  have hn5 : (5 : ℚ) ≤ n := by exact_mod_cast H.hn
  let g : ℚ := 19 / 10
  let m : ℚ := (n - g) / (2 * n - 2)
  have hm : m * (2 * n - 2) = n - g := div_mul_cancel₀ _ (by linarith)
  let I := Σ c, Quotient (joinS τ {t | p t = c})
  let K : I → Finset V := fun i => comp τ p i.1 i.2
  have mK : ∀ c q x, x ∈ comp τ p c q ↔ Quotient.mk (joinS τ {t | p t = c}) x = q := fun c q x => by simp [comp]
  let Py : I → ℚ := fun i => ∑ y ∈ K i, py τ w u g m (fun t => p t = i.1) y
  have Kpos : ∀ i, 0 < (K i).card := fun ⟨c, q⟩ => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have Kc : ∀ c, ∑ q : Quotient (joinS τ {t | p t = c}), (comp τ p c q).card = Fintype.card V := fun c => by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Quotient.mk (joinS τ {t | p t = c})) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
    rfl
  have hw : ∑ i, wt (K i).card + 2 ≤ Fintype.card V := by
    refine le_trans (Nat.add_le_add_right ?_ 2) h
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun c _ => ?_
    have e1 : ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) + classes (joinS τ {t | p t = c}) =
        Fintype.card V := by
      rw [← Kc c, classes, Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by have := Kpos ⟨c, q⟩; change 0 < (comp τ p c q).card at this; omega
    have e2 : ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card =
        2 * ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) / 2 := by rw [mul_sum]; rfl
    have e3 : ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card ≤
        ∑ q : Quotient (joinS τ {t | p t = c}), ((comp τ p c q).card - 1) :=
      sum_le_sum fun q _ => by unfold wt; omega
    change ∑ q : Quotient (joinS τ {t | p t = c}), wt (comp τ p c q).card ≤ _
    omega
  have hK : ∑ i, ((K i).card : ℚ) = Fintype.card C * Fintype.card V := by
    have : ∑ i, (K i).card = Fintype.card C * Fintype.card V := by
      rw [Fintype.sum_sigma, sum_congr rfl fun c _ => Kc c, sum_const, card_univ, smul_eq_mul]
    exact_mod_cast this
  -- all payments
  have hP : ∑ i, Py i = n * ∑ i, ((K i).card : ℚ) - n * Fintype.card V + n * g := by
    have e1 : ∑ i, Py i = ∑ y, ∑ c, py τ w u g m (fun t => p t = c) y := by
      rw [Fintype.sum_sigma, sum_comm (s := (univ : Finset V))]
      exact sum_congr rfl fun c _ =>
        sum_fiberwise univ (Quotient.mk (joinS τ {t | p t = c})) (py τ w u g m fun t => p t = c)
    have h2 : ((univ.filter fun y => w y = 2).card : ℚ) = n := by exact_mod_cast H.two
    rw [e1, sum_congr rfl fun y _ => py_sum H p hm y, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← sum_filter, sum_const, nsmul_eq_mul, h2, hK]
    ring
  by_cases hex : ∃ i, K i = univ
  · obtain ⟨⟨c, q⟩, hi⟩ := hex
    refine ⟨c, ?_⟩
    rw [classes, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨q⟩⟩
    have key : ∀ a, a = q := fun a => by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep a
      exact (mK c q x).1 (by change x ∈ K ⟨c, q⟩; rw [hi]; exact mem_univ _)
    rw [key a, key b]
  exfalso
  push Not at hex
  have hneed : ∀ i, (n : ℚ) * ((K i).card - wt (K i).card) ≤ Py i := by
    rintro ⟨c, q⟩
    set A := K ⟨c, q⟩ with hA
    have cl : ∀ t, p t = c → ∀ y ∈ τ t, y ∈ A → τ t ⊆ A := by
      rintro t rfl y hy hyA x hx
      rw [hA]; change x ∈ comp τ p (p t) q
      have h1 : Quotient.mk (joinS τ {s | p s = p t}) y = q := (mK _ _ y).1 hyA
      exact (mK _ _ x).2 (h1 ▸ join_eq p hx hy)
    have hpos : 0 < A.card := Kpos ⟨c, q⟩
    have hpy : Py ⟨c, q⟩ = ∑ y ∈ A, py τ w u g m (fun t => p t = c ∧ τ t ⊆ A) y := by
      refine sum_congr rfl fun y hy => ?_
      exact py_congr fun t ht => ⟨fun h => ⟨h, cl t h y ht hy⟩, fun h => h.1⟩
    rcases (by omega : A.card = 1 ∨ A.card = 2 ∨ 3 ≤ A.card) with h1 | h1 | h1
    · -- one vertex
      obtain ⟨y, hy⟩ := card_eq_one.1 h1
      have h5 : ∀ t, ¬ (y ∈ τ t ∧ p t = c) := fun t ⟨h6, h7⟩ => by
        have := card_le_card (cl t h7 y h6 (by rw [hy]; simp))
        rw [H.card3] at this; omega
      have h7 : Py ⟨c, q⟩ = py τ w u g m (fun _ => False) y := by
        change ∑ y ∈ A, py τ w u g m (fun t => p t = c) y = _
        rw [hy, sum_singleton]
        exact py_congr fun t ht => ⟨fun h => h5 t ⟨ht, h⟩, False.elim⟩
      have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
      have h8 := H.deg y
      have h9 : py τ w u g m (fun _ => False) y = n := by
        unfold py
        simp only [not_false_eq_true, and_true]
        rcases H.w12 y with h | h
        · rw [ite_eq_left h]; rw [h] at h8
          have : ((univ.filter fun t => y ∈ τ t).card : ℚ) = u * n := by
            exact_mod_cast (by simpa using h8 : (univ.filter fun t => y ∈ τ t).card = u * n)
          rw [this]; field_simp
        · rw [ite_eq_right (by omega)]; rw [h] at h8
          have h10 : ((univ.filter fun t => y ∈ τ t).card : ℚ) + 2 * u = u * (n * 2) := by
            exact_mod_cast (by simpa using h8 : (univ.filter fun t => y ∈ τ t).card + 2 * u = u * (n * 2))
          have h11 : ((univ.filter fun t => y ∈ τ t).card : ℚ) / u = 2 * n - 2 := by
            rw [div_eq_iff hu.ne']; linarith
          rw [h11]; linarith
      rw [h7, h9, h1]; norm_num [wt]
    · -- two vertices
      obtain ⟨x, y, hxy, hA2⟩ := card_eq_two.1 h1
      have hx : x ∈ A := by rw [hA2]; simp
      have hy : y ∈ A := by rw [hA2]; simp
      obtain ⟨t, ht⟩ := card_pos.1 (lone p (((mK c q x).1 hx).trans ((mK c q y).1 hy).symm) hxy).1
      obtain ⟨-, h3, h4⟩ := mem_filter.1 ht
      have := card_le_card (cl t h4 x h3 hx)
      rw [H.card3] at this; omega
    · rw [hpy]
      refine le_trans (le_of_eq ?_) (set_pay H A (fun t => p t = c ∧ τ t ⊆ A) (fun t ht => ht.2) h1 (hex ⟨c, q⟩)
        (g := g) (m := m) (by norm_num [g]) (fun _ => Or.inl le_rfl) hm)
      split_ifs with h2
      · have : A.card = wt A.card + 1 := by unfold wt; omega
        have : (A.card : ℚ) = wt A.card + 1 := by exact_mod_cast this
        rw [this]; ring
      · have : A.card = wt A.card + 2 := by unfold wt; omega
        have : (A.card : ℚ) = wt A.card + 2 := by exact_mod_cast this
        rw [this]; ring
  have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => hneed i
  rw [← mul_sum, sum_sub_distrib] at h1
  change _ ≤ ∑ i, Py i at h1
  rw [hP] at h1
  have hw' : (∑ i, (wt (K i).card : ℚ)) + 2 ≤ Fintype.card V := by exact_mod_cast hw
  have := mul_le_mul_of_nonneg_left hw' (show (0 : ℚ) ≤ n by linarith)
  have hg : (n : ℚ) * g < n * 2 := by simp only [g]; linarith
  linarith

end StraightOdd
