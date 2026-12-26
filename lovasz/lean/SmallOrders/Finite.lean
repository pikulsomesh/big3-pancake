import Face.Corollary
import NoShort.TheoremR

/-! Both orders finite, of any parity: no short extra relations gives a Hamilton cycle. An odd order is
Theorem R, two even orders are Theorem M (`Face`), whose hypothesis about long words with few letters `a` is
reduced to short words here. -/

open Classical

namespace SmallOrders

open NoShort

universe u

/-- `k` divides every exponent that kills an element -/
lemma order_eq {G : Type*} [Group G] {x : G} {k : ℕ} (hk : 0 < k) (h1 : x ^ k = 1)
    (h2 : ∀ i, i < k → x ^ i = 1 → i = 0) : orderOf x = k := by
  have h3 := Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one h1)
  rcases h3.lt_or_eq with h | h
  · have := h2 _ h (pow_orderOf_eq_one x)
    rw [orderOf_eq_zero_iff'] at this
    exact absurd h1 (this k hk)
  · exact h

/-- A word with few letters `a` can be shortened in the triangle group. -/
lemma shorten {m l : ℕ} (hm : 3 ≤ m) (hl : 4 ≤ l) (L : List (Fin 3)) :
    ∃ L' : List (Fin 3), L'.length ≤ 2 * m * (L.count 0 + 1) ∧
      val (ta m l) (tb m l) (tc m l) L' = val (ta m l) (tb m l) (tc m l) L := by
  obtain ⟨d⟩ := exists_data hm hl
  have E := tri_geo d hm hl
  suffices h : ∃ δ ∈ Subgroup.closure {tb m l, tc m l}, ∃ L' : List (Fin 3), L'.length ≤ 2 * m * L.count 0 ∧
      δ * val (ta m l) (tb m l) (tc m l) L' = val (ta m l) (tb m l) (tc m l) L by
    obtain ⟨δ, hδ, L', h1, h2⟩ := h
    obtain ⟨M, h3, rfl⟩ := E.word_D (by omega) hδ
    refine ⟨M ++ L', ?_, by rw [val_append, h2]⟩
    rw [List.length_append, mul_add]; omega
  induction L with
  | nil => exact ⟨1, Subgroup.one_mem _, [], by simp, by simp⟩
  | cons i L ih =>
    obtain ⟨δ, hδ, L', h1, h2⟩ := ih
    have hc : ∀ i, val (ta m l) (tb m l) (tc m l) (i :: L) = ![ta m l, tb m l, tc m l] i *
        val (ta m l) (tb m l) (tc m l) L := fun i => by simp [val]
    rcases fin3 i with rfl | rfl | rfl
    · obtain ⟨M, h3, h4⟩ := E.word_D (by omega) hδ
      refine ⟨1, Subgroup.one_mem _, 0 :: (M ++ L'), ?_, ?_⟩
      · rw [List.count_cons_self, List.length_cons, List.length_append, mul_add]; omega
      · have : val (ta m l) (tb m l) (tc m l) (0 :: (M ++ L')) = ta m l *
          val (ta m l) (tb m l) (tc m l) (M ++ L') := by simp [val]
        rw [this, val_append, h4, h2, hc, one_mul]; rfl
    · refine ⟨tb m l * δ, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hδ, L', ?_, ?_⟩
      · rwa [List.count_cons_of_ne (by decide)]
      · rw [hc, mul_assoc, h2]; rfl
    · refine ⟨tc m l * δ, Subgroup.mul_mem _ (Subgroup.subset_closure (by simp)) hδ, L', ?_, ?_⟩
      · rwa [List.count_cons_of_ne (by decide)]
      · rw [hc, mul_assoc, h2]; rfl

/-- What short words say about the orders. -/
lemma orders {m l : ℕ} (hm : 3 ≤ m) (hl : 4 ≤ l) {G : Type u} [Group G] {a b c : G}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hbc : (b * c) ^ m = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * m → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    (orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf c = 2) ∧ (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧
      orderOf (b * c) = m := by
  obtain ⟨d⟩ := exists_data hm hl
  have E := tri_geo d hm hl
  have w1 : ∀ i j : Fin 3, ∀ k, 2 * k ≤ 2 * m → (![a, b, c] i * ![a, b, c] j) ^ k = 1 →
      (![ta m l, tb m l, tc m l] i * ![ta m l, tb m l, tc m l] j) ^ k = 1 := by
    intro i j k hk h
    have e' : ∀ (x y z : Tri m l), val x y z (List.replicate k [i, j]).flatten =
        (![x, y, z] i * ![x, y, z] j) ^ k := fun x y z => by rw [val_pow]; simp [val]
    have := hshort (List.replicate k [i, j]).flatten (by simp; omega) (by rw [val_pow]; simpa [val] using h)
    rwa [e'] at this
  have w0 : ∀ i : Fin 3, ![a, b, c] i = 1 → ![ta m l, tb m l, tc m l] i = 1 := by
    intro i h
    have := hshort [i] (by simp; omega) (by simpa [val] using h)
    simpa [val] using this
  have hc0 : tc m l ≠ 1 := fun h => E.bc_c 0 (by rw [h]; simp)
  have haD : ta m l ∉ Subgroup.closure {tb m l, tc m l} := fun h => by
    have h1 := E.ac_ord 1 (by rw [pow_one]; exact Subgroup.mul_mem _ h (Subgroup.subset_closure (by simp)))
    have := Nat.le_of_dvd one_pos h1; omega
  have hbD : tb m l ∈ Subgroup.closure {tb m l, tc m l} := Subgroup.subset_closure (by simp)
  have hcD : tc m l ∈ Subgroup.closure {tb m l, tc m l} := Subgroup.subset_closure (by simp)
  have hbc' : tb m l * tc m l ≠ 1 := fun h => by
    have := Nat.le_of_dvd one_pos (E.bc_ord 1 (by rw [pow_one, h])); omega
  have hb0 : tb m l ≠ 1 := fun h => by
    have := Nat.le_of_dvd two_pos (E.bc_ord 2 (by rw [h, one_mul, pow_two, E.c2])); omega
  have two : ∀ x : G, x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h1 h2 => orderOf_eq_prime h1 h2
  have ne : ∀ {x y : G}, y ^ 2 = 1 → x = y → (x * y) ^ 1 = 1 := fun h e => by
    rw [e, pow_one, ← pow_two, h]
  refine ⟨⟨two a ha fun h => haD ?_, two b hb fun h => hb0 (w0 1 h), two c hc fun h => hc0 (w0 2 h)⟩,
    ⟨fun h => haD ?_, fun h => haD ?_, fun h => hbc' ?_⟩, ?_⟩
  · have : ta m l = 1 := w0 0 h
    rw [this]; exact Subgroup.one_mem _
  · have h1 : (ta m l * tb m l) ^ 1 = 1 := w1 0 1 1 (by omega) (ne hb h)
    rw [pow_one] at h1
    rw [eq_inv_of_mul_eq_one_left h1]; exact Subgroup.inv_mem _ hbD
  · have h1 : (ta m l * tc m l) ^ 1 = 1 := w1 0 2 1 (by omega) (ne hc h)
    rw [pow_one] at h1
    rw [eq_inv_of_mul_eq_one_left h1]; exact Subgroup.inv_mem _ hcD
  · have h1 : (tb m l * tc m l) ^ 1 = 1 := w1 1 2 1 (by omega) (ne hc h)
    rwa [pow_one] at h1
  · refine order_eq (by omega) hbc fun i hi h => ?_
    have h1 : (tb m l * tc m l) ^ i = 1 := w1 1 2 i (by omega) h
    exact Nat.eq_zero_of_dvd_of_lt (E.bc_ord i h1) hi

lemma even_words {m l : ℕ} (hl : 4 ≤ l) (hlm : l ≤ m) (he : Even l)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * m * (l + 1) → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨⟨oa, ob, oc⟩, ⟨n1, n2, n3⟩, o1⟩ := orders (by omega) hl ha hb hc hbc
    (fun L hL h => hshort L (hL.trans (by nlinarith)) h)
  have o2 : orderOf (a * c) = l := by
    obtain ⟨d⟩ := exists_data (show 3 ≤ m by omega) hl
    have E := tri_geo d (show 3 ≤ m by omega) hl
    refine order_eq (by omega) hac fun i hi h => ?_
    have h1 := hshort (List.replicate i [0, 2]).flatten (by simp; nlinarith) (by
      rw [val_pow, show val a b c [0, 2] = a * c by simp [val]]; exact h)
    rw [val_pow, show val (ta m l) (tb m l) (tc m l) [0, 2] = ta m l * tc m l by simp [val]] at h1
    exact Nat.eq_zero_of_dvd_of_lt (E.ac_ord i (by rw [h1]; exact Subgroup.one_mem _)) hi
  obtain ⟨f, fa, fb, fc⟩ := exists_hom (m := m) (l := l) ha hb hc hab hbc hac
  refine FaceRelations.hamilton_of_relations a b c oa ob oc n1 n2 n3 hgen hab (by rwa [o2])
    (by rwa [o2]) (by rwa [o1, o2]) l (Or.inl o2.symm) fun L hL h => ?_
  rw [o1, o2]
  obtain ⟨L', h1, h2⟩ := shorten (m := m) (l := l) (by omega) hl L
  rw [← h2]
  refine hshort L' (h1.trans (Nat.mul_le_mul_left _ (by omega))) ?_
  rw [← fa, ← fb, ← fc, ← val_map, h2, val_map, fa, fb, fc, h]

/-- **Both orders finite, any parity.** Let `m, l ≥ 4` and let `G` be a finite group generated by `a`, `b`,
`c` with `a² = b² = c² = (ab)³ = (bc)ᵐ = (ac)ˡ = 1`. If every word of length at most
`2 (m + l) (256 (m + l) + 17)` that is 1 in `G` is a consequence of these relations, then the Cayley graph
of `G` has a Hamilton cycle. -/
theorem finite_words (m l : ℕ) (hm : 4 ≤ m) (hl : 4 ≤ l)
    {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1)
    (hab : (a * b) ^ 3 = 1) (hbc : (b * c) ^ m = 1) (hac : (a * c) ^ l = 1)
    (hshort : ∀ L : List (Fin 3), L.length ≤ 2 * (m + l) * (256 * (m + l) + 17) → val a b c L = 1 →
      val (ta m l) (tb m l) (tc m l) L = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hodd : Odd m ∨ Odd l
  · exact theoremR_words m l hm hl hodd a b c hgen ha hb hc hab hbc hac hshort
  rw [not_or, Nat.not_odd_iff_even, Nat.not_odd_iff_even] at hodd
  have hle : ∀ x y : ℕ, 2 * x * (y + 1) ≤ 2 * (x + y) * (256 * (x + y) + 17) := by
    intro x y
    exact Nat.mul_le_mul (by omega) (by omega)
  rcases le_total l m with hlm | hlm
  · exact even_words hl hlm hodd.2 a b c hgen ha hb hc hab hbc hac
      fun L hL h => hshort L (hL.trans (hle m l)) h
  · rw [Set.insert_comm] at hgen ⊢
    have hba : ∀ {K : Type _} [Group K] {x y : K}, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 3 = 1 →
        (y * x) ^ 3 = 1 := by
      intro K _ x y hx hy h
      have : y * x = (x * y)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by rwa [← pow_two]),
          inv_eq_of_mul_eq_one_left (by rwa [← pow_two])]
      rw [this, inv_pow, h, inv_one]
    have hba' : ∀ {x y : Tri l m}, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 3 = 1 →
        (y * x) ^ 3 = 1 := by
      intro x y hx hy h
      have : y * x = (x * y)⁻¹ := by
        rw [mul_inv_rev, inv_eq_of_mul_eq_one_left (by rwa [← pow_two]),
          inv_eq_of_mul_eq_one_left (by rwa [← pow_two])]
      rw [this, inv_pow, h, inv_one]
    refine even_words hm hlm hodd.1 b a c hgen hb ha hc (hba ha hb hab) hac hbc fun L hL h => ?_
    have h1 := hshort (L.map (Equiv.swap 0 1)) (by
      rw [List.length_map]; exact hL.trans ((hle l m).trans (by rw [add_comm l m]))) (by rwa [val_swap])
    rw [val_swap] at h1
    obtain ⟨φ, e1, e2, e3⟩ := exists_hom (m := m) (l := l) (a := tb l m) (b := ta l m) (c := tc l m)
      (by rw [pow_two]; exact tb2) (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tc2)
      (hba' (by rw [pow_two]; exact ta2) (by rw [pow_two]; exact tb2) tab) tac tbc
    have h2 := congrArg φ h1
    rwa [val_map, e1, e2, e3, map_one] at h2

end SmallOrders
