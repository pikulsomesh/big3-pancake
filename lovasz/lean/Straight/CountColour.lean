import ExplodeSharp.Count

/-! The count for the colours of the triples (`PROOF_DRAFT.md`, section 3, Lemma 4). -/

namespace Straight.Count

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ExplodeSharp (SysS)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}
  {C : Type*} [Fintype C] (p : T → C)

/-- The triples of colour `c` at `y`. -/
noncomputable def tc (τ : T → Finset V) (p : T → C) (c : C) (y : V) : ℕ :=
  (univ.filter fun t => y ∈ τ t ∧ p t = c).card

/-- The component of `y` in colour `c`. -/
noncomputable def comp (τ : T → Finset V) (p : T → C) (c : C) (q : Quotient (joinS τ {t | p t = c})) : Finset V :=
  univ.filter fun x => Quotient.mk (joinS τ {t | p t = c}) x = q

/-- The payment of `y` in colour `c`. -/
noncomputable def py (τ : T → Finset V) (w : V → ℕ) (n u : ℕ) (p : T → C) (c : C) (y : V) : ℚ :=
  if tc τ p c y = 0 then n else (((univ.filter fun t => y ∈ τ t).card : ℚ) - tc τ p c y) / (u * w y)

lemma join_eq {t : T} {x y : V} (hx : x ∈ τ t) (hy : y ∈ τ t) :
    Quotient.mk (joinS τ {s | p s = p t}) x = Quotient.mk (joinS τ {s | p s = p t}) y :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨t, rfl, hx, hy⟩)

lemma lone {c : C} {x y : V} (h : Quotient.mk (joinS τ {t | p t = c}) x = Quotient.mk (joinS τ {t | p t = c}) y)
    (hxy : x ≠ y) : 0 < tc τ p c x ∧ 0 < tc τ p c y := by
  have h : Relation.EqvGen (fun x y => ∃ t ∈ {t | p t = c}, x ∈ τ t ∧ y ∈ τ t) x y := Quotient.exact h
  have key : ∀ a b, Relation.EqvGen (fun x y => ∃ t ∈ {t | p t = c}, x ∈ τ t ∧ y ∈ τ t) a b →
      a = b ∨ (0 < tc τ p c a ∧ 0 < tc τ p c b) := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨t, ht, h1, h2⟩ := h
      exact Or.inr ⟨card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, h1, ht⟩⟩,
        card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, h2, ht⟩⟩⟩
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.imp Eq.symm And.symm
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | h1
      · exact ih2
      · rcases ih2 with rfl | h2
        · exact Or.inr h1
        · exact Or.inr ⟨h1.1, h2.2⟩
  exact (key x y h).resolve_left hxy

lemma tc_le (c : C) (y : V) : tc τ p c y ≤ (univ.filter fun t => y ∈ τ t).card :=
  card_le_card fun _ ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩

lemma sum_tc (y : V) : ∑ c, tc τ p c y = (univ.filter fun t => y ∈ τ t).card := by
  rw [card_eq_sum_card_fiberwise (f := p) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
  exact sum_congr rfl fun c _ => by rw [tc, filter_filter]

section
variable (H : SysS τ w n u)
include H

lemma wpos (y : V) : 0 < w y := by rcases H.w12 y with h | h <;> omega

/-- The degree, in units and per point. -/
lemma deg_div (y : V) : (n : ℚ) - 1 ≤ ((univ.filter fun t => y ∈ τ t).card : ℚ) / (u * w y) ∧
    ((univ.filter fun t => y ∈ τ t).card : ℚ) / (u * w y) ≤ n := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h := H.deg y
  have h1 : 0 < (u * w y : ℚ) := mul_pos hu (by exact_mod_cast wpos H y)
  rw [le_div_iff₀ h1, div_le_iff₀ h1]
  rcases H.w12 y with h' | h' <;> rw [h'] at h ⊢ <;> norm_num at h
  · have : ((univ.filter fun t => y ∈ τ t).card : ℚ) = u * n := by exact_mod_cast h
    rw [this]; push_cast; constructor <;> nlinarith
  · have : ((univ.filter fun t => y ∈ τ t).card : ℚ) + 2 * u = u * (n * 2) := by exact_mod_cast h
    push_cast; constructor <;> nlinarith

lemma deg_pos (y : V) : 0 < (univ.filter fun t => y ∈ τ t).card := by
  have h := (deg_div H y).1
  have hn : (6 : ℚ) ≤ n := by exact_mod_cast H.hn
  by_contra h'
  rw [Nat.eq_zero_of_not_pos h'] at h
  have h2 : (n : ℚ) ≤ 1 := by simpa using h
  linarith

lemma py_nonneg (c : C) (y : V) : 0 ≤ py τ w n u p c y := by
  unfold py; split_ifs
  · positivity
  · have : (tc τ p c y : ℚ) ≤ (univ.filter fun t => y ∈ τ t).card := by exact_mod_cast tc_le p c y
    exact div_nonneg (by linarith) (by positivity)

/-- What a vertex pays. -/
lemma py_sum (y : V) : ∑ c, py τ w n u p c y ≤ n * Fintype.card C - n := by
  obtain ⟨-, h1⟩ := deg_div H y
  have hd := deg_pos H y
  set d := (univ.filter fun t => y ∈ τ t).card with hdd
  have h2 : ∀ c, py τ w n u p c y ≤ n - (tc τ p c y : ℚ) / d * n := by
    intro c
    unfold py; split_ifs with h
    · rw [h]; simp
    · have h3 : (tc τ p c y : ℚ) ≤ d := by exact_mod_cast tc_le p c y
      have h4 : (0 : ℚ) < d := by exact_mod_cast hd
      have e : ((d : ℚ) - tc τ p c y) / (u * w y) = (1 - tc τ p c y / d) * (d / (u * w y)) := by
        field_simp
      have h5 : (tc τ p c y : ℚ) / d ≤ 1 := (div_le_one h4).2 h3
      rw [e]
      have := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 1 - tc τ p c y / d by linarith)
      linarith
  refine (sum_le_sum fun c _ => h2 c).trans ?_
  have h3 : ∑ c, (tc τ p c y : ℚ) = d := by exact_mod_cast sum_tc p y
  rw [sum_sub_distrib, sum_const, ← sum_mul, ← sum_div, h3, div_self (by exact_mod_cast hd.ne'), card_univ,
    nsmul_eq_mul]
  linarith

/-- Few triples of one colour lie in a light component. -/
lemma tc_light {c : C} {A : Finset V} {y : V} (hy : y ∈ A) (hA : ∀ t, p t = c → y ∈ τ t → τ t ⊆ A) :
    2 * tc τ p c y + u * (w y * w y) ≤ u * (w y * ∑ x ∈ A, w x) := by
  have h1 : 2 * tc τ p c y ≤ ∑ x ∈ A.erase y, (univ.filter fun t => y ∈ τ t ∧ x ∈ τ t).card := by
    simp only [tc, card_filter]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun t _ => ?_
    by_cases ht : y ∈ τ t ∧ p t = c
    swap
    · rw [ite_eq_right ht]; exact Nat.zero_le _
    rw [ite_eq_left ht]
    simp only [ht.1, true_and]
    rw [← card_filter]
    have : (τ t).erase y ⊆ (A.erase y).filter fun x => x ∈ τ t := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_erase.1 hx
      exact mem_filter.2 ⟨mem_erase.2 ⟨h1, hA t ht.2 ht.1 h2⟩, h2⟩
    have := card_le_card this
    rw [card_erase_of_mem ht.1, H.card3] at this
    omega
  rw [← add_sum_erase A w hy, mul_add, mul_add, add_comm, mul_sum, mul_sum]
  exact Nat.add_le_add_left (h1.trans (sum_le_sum fun x hx => H.cod y x (ne_of_mem_erase hx).symm)) _

/-- A component with enough weight outside gets `2n`. -/
lemma comp_ge (hn : 14 ≤ n) {c : C} (q : Quotient (joinS τ {t | p t = c})) (h2 : 2 ≤ (comp τ p c q).card)
    (ho : 2 * n ≤ 3 * ∑ x ∈ (comp τ p c q)ᶜ, w x) : (2 * n : ℚ) ≤ ∑ y ∈ comp τ p c q, py τ w n u p c y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
  set A := comp τ p c q with hA
  have mA : ∀ x, x ∈ A ↔ Quotient.mk (joinS τ {t | p t = c}) x = q := fun x => by simp [hA, comp]
  have cl : ∀ t, p t = c → ∀ y ∈ τ t, y ∈ A → τ t ⊆ A := by
    rintro t rfl y hy hyA x hx
    rw [mA, ← (mA y).1 hyA]; exact join_eq p hx hy
  have pos : ∀ y ∈ A, 0 < tc τ p c y := fun y hy => by
    obtain ⟨x, hx, hne⟩ := exists_mem_ne (show 1 < A.card by omega) y
    exact (lone p (((mA y).1 hy).trans ((mA x).1 hx).symm) hne.symm).1
  have val : ∀ y ∈ A, py τ w n u p c y = (((univ.filter fun t => y ∈ τ t).card : ℚ) - tc τ p c y) / (u * w y) :=
    fun y hy => by rw [py, ite_eq_right (pos y hy).ne']
  by_cases hi : 2 * n ≤ 3 * ∑ x ∈ A, w x
  · -- a cut
    have h1 := H.cut A hi ho
    have h3 : (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card ≤
        ∑ y ∈ A, ((univ.filter fun t => y ∈ τ t).card - tc τ p c y) := by
      have e : ∀ y, (univ.filter fun t => y ∈ τ t).card - tc τ p c y = (univ.filter fun t => y ∈ τ t ∧ p t ≠ c).card := by
        intro y
        have := card_filter_add_card_filter_not (s := univ.filter fun t => y ∈ τ t) fun t => p t = c
        rw [filter_filter, filter_filter] at this
        unfold tc
        refine Nat.sub_eq_of_eq_add ?_
        rw [add_comm, ← this]
      simp only [e]
      refine (card_le_card fun t ht => ?_).trans card_biUnion_le
      obtain ⟨-, ⟨x, hx, hxA⟩, y, hy, hyA⟩ := mem_filter.1 ht
      exact mem_biUnion.2 ⟨x, hxA, mem_filter.2 ⟨mem_univ _, hx, fun h => hyA (cl t h x hx hxA hy)⟩⟩
    have h4 : ∑ y ∈ A, (((univ.filter fun t => y ∈ τ t).card : ℚ) - tc τ p c y) / (2 * u) ≤
        ∑ y ∈ A, py τ w n u p c y := by
      refine sum_le_sum fun y hy => ?_
      rw [val y hy]
      have : (tc τ p c y : ℚ) ≤ (univ.filter fun t => y ∈ τ t).card := by exact_mod_cast tc_le p c y
      refine div_le_div_of_nonneg_left (by linarith) (mul_pos hu (by exact_mod_cast wpos H y)) ?_
      have : (w y : ℚ) ≤ 2 := by exact_mod_cast (by rcases H.w12 y with h | h <;> omega : w y ≤ 2)
      nlinarith
    refine le_trans ?_ h4
    rw [← sum_div, le_div_iff₀ (by linarith)]
    have h5 : (((univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card : ℕ) : ℚ) ≤
        ∑ y ∈ A, (((univ.filter fun t => y ∈ τ t).card : ℚ) - tc τ p c y) := by
      have h6 : (((univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card : ℕ) : ℚ) ≤
        ((∑ y ∈ A, ((univ.filter fun t => y ∈ τ t).card - tc τ p c y) : ℕ) : ℚ) := by exact_mod_cast h3
      rw [Nat.cast_sum] at h6
      refine h6.trans (le_of_eq (sum_congr rfl fun y _ => Nat.cast_sub (tc_le p c y)))
    have h1' : (u * (4 * n * n) : ℚ) ≤ 9 * ((univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card : ℕ) +
        9 * (u * n) := by exact_mod_cast h1
    have h7 : (u * n : ℚ) * 14 ≤ u * n * n := mul_le_mul_of_nonneg_left hn' (by positivity)
    nlinarith
  · -- a light component
    push Not at hi
    have h3 : 3 ≤ A.card := by
      obtain ⟨y, hy⟩ := card_pos.1 (show 0 < A.card by omega)
      obtain ⟨t, ht⟩ := card_pos.1 (pos y hy)
      obtain ⟨-, h3, h4⟩ := mem_filter.1 ht
      rw [← H.card3 t]; exact card_le_card (cl t h4 y h3 hy)
    have h4 : ∀ y ∈ A, (2 * n / 3 : ℚ) ≤ py τ w n u p c y := by
      intro y hy
      rw [val y hy]
      have h5 := tc_light p H hy fun t h h' => cl t h y h' hy
      have h6 := H.deg y
      have hi' : (3 * (∑ x ∈ A, w x : ℕ) : ℚ) ≤ 2 * n := by exact_mod_cast hi.le
      generalize ∑ x ∈ A, w x = W at *
      generalize (univ.filter fun t => y ∈ τ t).card = D at *
      generalize tc τ p c y = S at *
      have h7 : (u * (3 * W) : ℚ) ≤ u * (2 * n) := mul_le_mul_of_nonneg_left hi' hu.le
      rw [le_div_iff₀ (mul_pos hu (by exact_mod_cast wpos H y))]
      rcases H.w12 y with h | h <;> rw [h] at h5 h6 ⊢ <;> norm_num at h5 h6
      · have h5' : (2 * S + u : ℚ) ≤ u * W := by exact_mod_cast h5
        have h6' : (D : ℚ) = u * n := by exact_mod_cast h6
        push_cast; nlinarith
      · have h5' : (2 * S + u * 4 : ℚ) ≤ u * (2 * W) := by exact_mod_cast h5
        have h6' : (D + 2 * u : ℚ) = u * (n * 2) := by exact_mod_cast h6
        push_cast; nlinarith
    have h5 := card_nsmul_le_sum A _ _ h4
    have h6 : (3 : ℚ) ≤ A.card := by exact_mod_cast h3
    rw [nsmul_eq_mul] at h5
    have := mul_le_mul_of_nonneg_right h6 (show (0 : ℚ) ≤ 2 * n / 3 by positivity)
    linarith

/-- Two components with little weight outside get `4n` together. -/
lemma comp_two (hn : 14 ≤ n) {c c' : C} (q : Quotient (joinS τ {t | p t = c})) (q' : Quotient (joinS τ {t | p t = c'}))
    (hc : c ≠ c') (h2 : 2 ≤ (comp τ p c q).card) (h2' : 2 ≤ (comp τ p c' q').card)
    (ho : 3 * ∑ x ∈ (comp τ p c q)ᶜ, w x < 2 * n) (ho' : 3 * ∑ x ∈ (comp τ p c' q')ᶜ, w x < 2 * n) :
    (4 * n : ℚ) ≤ ∑ y ∈ comp τ p c q, py τ w n u p c y + ∑ y ∈ comp τ p c' q', py τ w n u p c' y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
  have pos : ∀ (c : C) (q : Quotient (joinS τ {t | p t = c})), 2 ≤ (comp τ p c q).card →
      ∀ y ∈ comp τ p c q, 0 < tc τ p c y := fun c q h2 y hy => by
    obtain ⟨x, hx, hne⟩ := exists_mem_ne (show 1 < (comp τ p c q).card by omega) y
    exact (lone p (((mem_filter.1 hy).2).trans ((mem_filter.1 hx).2).symm) hne.symm).1
  have p1 := pos c q h2
  have p2 := pos c' q' h2'
  set A := comp τ p c q
  set B := comp τ p c' q'
  have h1 : n < 3 * (A ∩ B).card := by
    have h3 : ∑ y ∈ A ∩ B, w y ≤ 2 * (A ∩ B).card := by
      rw [mul_comm, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y _ => by rcases H.w12 y with h | h <;> omega
    have k1 := sum_add_sum_compl (A ∩ B) w
    rw [compl_inter] at k1
    have k2 := sum_union_inter (s₁ := Aᶜ) (s₂ := Bᶜ) (f := w)
    have := H.tot
    omega
  have h3 : ∀ y ∈ A ∩ B, (n - 1 : ℚ) ≤ py τ w n u p c y + py τ w n u p c' y := by
    intro y hy
    obtain ⟨hA, hB⟩ := mem_inter.1 hy
    rw [py, py, ite_eq_right (p1 y hA).ne', ite_eq_right (p2 y hB).ne', ← add_div]
    refine (deg_div H y).1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have h4 : tc τ p c y + tc τ p c' y ≤ (univ.filter fun t => y ∈ τ t).card := by
      rw [← sum_tc p y, ← sum_pair (f := fun c => tc τ p c y) hc]
      exact sum_le_sum_of_subset (subset_univ _)
    have h4' : (tc τ p c y + tc τ p c' y : ℚ) ≤ (univ.filter fun t => y ∈ τ t).card := by exact_mod_cast h4
    linarith
  have h4 := card_nsmul_le_sum _ _ _ h3
  rw [sum_add_distrib, nsmul_eq_mul] at h4
  have h5 := sum_le_sum_of_subset_of_nonneg (f := py τ w n u p c) (inter_subset_left : A ∩ B ⊆ A)
    fun y _ _ => py_nonneg p H c y
  have h6 := sum_le_sum_of_subset_of_nonneg (f := py τ w n u p c') (inter_subset_right : A ∩ B ⊆ B)
    fun y _ _ => py_nonneg p H c' y
  have h1' : (n + 1 : ℚ) ≤ 3 * (A ∩ B).card := by exact_mod_cast h1
  nlinarith

/-- **Lemma 4.** If the ranks of the colours, each rounded down to an even number, add up to at most
`|V| - 2`, then the triples of one colour connect all vertices. -/
theorem colour_one (hn : 14 ≤ n)
    (h : ∑ c, 2 * ((Fintype.card V - classes (joinS τ {t | p t = c})) / 2) + 2 ≤ Fintype.card V) :
    ∃ c, classes (joinS τ {t | p t = c}) = 1 := by
  have hn' : (14 : ℚ) ≤ n := by exact_mod_cast hn
  let I := Σ c, Quotient (joinS τ {t | p t = c})
  let K : I → Finset V := fun i => comp τ p i.1 i.2
  let Py : I → ℚ := fun i => ∑ y ∈ K i, py τ w n u p i.1 y
  have Kpos : ∀ i, 0 < (K i).card := fun ⟨c, q⟩ => by
    obtain ⟨x, hx⟩ := Quotient.exists_rep q
    exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
  have Kc : ∀ c, ∑ q : Quotient (joinS τ {t | p t = c}), (comp τ p c q).card = Fintype.card V := fun c => by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Quotient.mk (joinS τ {t | p t = c})) (t := univ)
      fun _ _ => mem_coe.2 (mem_univ _)]
    rfl
  -- the weights of the components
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
  have hP : ∑ i, Py i ≤ n * ∑ i, ((K i).card : ℚ) - n * ∑ i, (wt (K i).card : ℚ) - 2 * n := by
    have e1 : ∑ i, Py i = ∑ y, ∑ c, py τ w n u p c y := by
      rw [Fintype.sum_sigma, sum_comm (s := (univ : Finset V))]
      exact sum_congr rfl fun c _ => 
        sum_fiberwise univ (Quotient.mk (joinS τ {t | p t = c})) (py τ w n u p c)
    have e2 := sum_le_sum fun y (_ : y ∈ (univ : Finset V)) => py_sum p H y
    rw [sum_const, card_univ, nsmul_eq_mul, ← e1] at e2
    have hw' : (∑ i, (wt (K i).card : ℚ)) + 2 ≤ Fintype.card V := by exact_mod_cast hw
    have := mul_le_mul_of_nonneg_left hw' (show (0 : ℚ) ≤ n by linarith)
    rw [hK]; linarith
  have hd : ∀ i, ((K i).card : ℚ) ≤ wt (K i).card + 2 := fun i => by
    exact_mod_cast (by unfold wt; omega : (K i).card ≤ wt (K i).card + 2)
  have P0 : ∀ i, 0 ≤ Py i := fun i => sum_nonneg fun y _ => py_nonneg p H i.1 y
  let Bad : I → Prop := fun i => Py i < n * ((K i).card - wt (K i).card)
  have hbad : ∀ i, Bad i → Py i < 2 * n ∧ 2 ≤ (K i).card ∧ 3 * ∑ x ∈ (K i)ᶜ, w x < 2 * n := by
    intro i hi
    have h1 : Py i < 2 * n := by
      refine lt_of_lt_of_le hi ?_
      have := mul_le_mul_of_nonneg_left (hd i) (show (0 : ℚ) ≤ n by linarith)
      linarith
    have h2 : 2 ≤ (K i).card := by
      by_contra h2
      have h3 : (K i).card = 1 := by have := Kpos i; omega
      obtain ⟨y, hy⟩ := card_eq_one.1 h3
      have h4 : Py i = n := by
        have h5 : tc τ p i.1 y = 0 := by
          by_contra h5
          obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero h5)
          obtain ⟨-, h6, h7⟩ := mem_filter.1 ht
          have h8 : τ t ⊆ K i := fun x hx => by
            have hyK : y ∈ K i := by rw [hy]; simp
            have h9 := (mem_filter.1 hyK).2
            refine mem_filter.2 ⟨mem_univ _, ?_⟩
            obtain ⟨c, q⟩ := i
            subst h7
            exact (join_eq p hx h6).trans h9
          have := card_le_card h8
          rw [H.card3] at this; omega
        change ∑ y ∈ K i, _ = _
        rw [hy, sum_singleton, py, ite_eq_left h5]
      have h5 : Py i < n * ((K i).card - wt (K i).card) := hi
      rw [h4, h3] at h5
      norm_num [wt] at h5
    refine ⟨h1, h2, ?_⟩
    by_contra h3
    exact absurd (comp_ge p H hn i.2 h2 (not_lt.1 h3)) (not_le.2 h1)
  -- exactly one bad component
  obtain ⟨i, hi⟩ : ∃ i, Bad i := by
    by_contra hno
    push Not at hno
    have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => not_lt.1 (hno i)
    rw [← mul_sum, sum_sub_distrib] at h1
    linarith
  obtain ⟨i1, i2, i3⟩ := hbad i hi
  have huniq : ∀ j, Bad j → j = i := by
    intro j hj
    obtain ⟨j1, j2, j3⟩ := hbad j hj
    by_contra hne
    by_cases hc : j.1 = i.1
    · obtain ⟨c, q⟩ := i
      obtain ⟨c', q'⟩ := j
      change c' = c at hc
      subst hc
      have hq : q' ≠ q := fun h => hne (by rw [h])
      have h1 : Disjoint (K ⟨c', q⟩) (K ⟨c', q'⟩) := by
        rw [disjoint_left]; intro x h1 h2
        exact hq ((mem_filter.1 h2).2.symm.trans (mem_filter.1 h1).2)
      have h2 : K ⟨c', q⟩ ⊆ (K ⟨c', q'⟩)ᶜ := fun x hx => mem_compl.2 (disjoint_left.1 h1 hx)
      have h3 := sum_le_sum_of_subset (f := w) h2
      have h4 := sum_add_sum_compl (K ⟨c', q⟩) w
      have h5 := H.tot
      omega
    · have := comp_two p H hn j.2 i.2 hc j2 i2 j3 i3
      change (4 * n : ℚ) ≤ Py j + Py i at this
      linarith
  have hz : Py i = 0 := by
    refine le_antisymm ?_ (P0 i)
    have h1 : ∀ j ∈ univ.erase i, (n : ℚ) * ((K j).card - wt (K j).card) ≤ Py j := fun j hj =>
      not_lt.1 fun h => ne_of_mem_erase hj (huniq j h)
    have h2 := sum_le_sum h1
    rw [← mul_sum, sum_sub_distrib] at h2
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun i => ((K i).card : ℚ)) (mem_univ i),
      ← add_sum_erase _ (fun i => (wt (K i).card : ℚ)) (mem_univ i)] at hP
    have := mul_le_mul_of_nonneg_left (hd i) (show (0 : ℚ) ≤ n by linarith)
    linarith
  obtain ⟨c, q⟩ := i
  refine ⟨c, ?_⟩
  have mK : ∀ x, x ∈ K ⟨c, q⟩ ↔ Quotient.mk (joinS τ {t | p t = c}) x = q := fun x => by simp [K, comp]
  -- all triples at this component have its colour
  have col : ∀ y ∈ K ⟨c, q⟩, ∀ t, y ∈ τ t → p t = c := by
    intro y hy t ht
    have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => py_nonneg p H c y).1 hz y hy
    rw [py] at h1
    split_ifs at h1 with h2
    · linarith
    rw [div_eq_zero_iff] at h1
    have h3 : (u * w y : ℚ) ≠ 0 := by
      have := H.upos; have := wpos H y; positivity
    have h4 := h1.resolve_right h3
    have h5 : tc τ p c y = (univ.filter fun t => y ∈ τ t).card := by
      have : ((univ.filter fun t => y ∈ τ t).card : ℚ) = tc τ p c y := by linarith
      exact_mod_cast this.symm
    have h6 := eq_of_subset_of_card_le (s := univ.filter fun t => y ∈ τ t ∧ p t = c) (t := univ.filter fun t => y ∈ τ t)
      (fun _ ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩) h5.ge
    have h7 : t ∈ univ.filter fun t => y ∈ τ t := mem_filter.2 ⟨mem_univ _, ht⟩
    rw [← h6] at h7
    exact (mem_filter.1 h7).2.2
  have cl : ∀ t, ∀ y ∈ τ t, y ∈ K ⟨c, q⟩ → ∀ x ∈ τ t, x ∈ K ⟨c, q⟩ := by
    intro t y hy hyK x hx
    obtain rfl := col y hyK t hy
    rw [mK, ← (mK y).1 hyK]; exact join_eq p hx hy
  have all : ∀ x, x ∈ K ⟨c, q⟩ := by
    intro x
    by_contra hx
    have h1 := tc_light (fun _ : T => ()) H (c := ()) (mem_compl.2 hx) fun t _ hxt z hz =>
      mem_compl.2 fun h => hx (cl t z hz h x hxt)
    have h2 := sum_tc (τ := τ) (fun _ : T => ()) x
    rw [Fintype.sum_unique] at h2
    change tc τ (fun _ : T => ()) () x = _ at h2
    rw [h2] at h1
    have h3 := H.deg x
    have hu := H.upos
    change 3 * ∑ x ∈ (K ⟨c, q⟩)ᶜ, w x < 2 * n at i3
    generalize ∑ x ∈ (K ⟨c, q⟩)ᶜ, w x = W at *
    generalize (univ.filter fun t => x ∈ τ t).card = D at *
    rcases H.w12 x with h | h <;> rw [h] at h1 h3 <;> norm_num at h1 h3
    · have : u * (2 * n + 1) ≤ u * W := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hu
      omega
    · have : u * (4 * n) ≤ u * (2 * W) := by nlinarith
      have := Nat.le_of_mul_le_mul_left this hu
      omega
  rw [classes, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨q⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  exact ((mK x).1 (all x)).trans ((mK y).1 (all y)).symm

end

end Straight.Count
