import EvenRefl.Arcs
import EvenRefl.Greedy

/-! The choice of the free places. There are `4N` slots, `N = min(n, |cb| - n)`: two for each cycle
through `D` and its neighbours. The place of a slot may be moved along the cycle to another
neighbour of `D`, or along an interval. The first is used for small `N`, the second for large `N`. -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open ReflDense (Sol)
open ShortChains (Common)
open EvenOverlap (s_mem)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- The slots: the kind of the interval, its number, and the first or second place. -/
abbrev Slot := Bool × ℕ × Bool

/-- The slots for the cycles with numbers below `N`. -/
def slots (N : ℕ) : Finset Slot := univ ×ˢ range N ×ˢ univ

lemma slots_card (N : ℕ) : (slots N).card = 4 * N := by
  simp only [slots, card_product, card_univ, Fintype.card_bool, card_range]; ring

lemma mem_slots {N : ℕ} {o : Slot} : o ∈ slots N ↔ o.2.1 < N := by simp [slots]

/-- A choice of places: all are free, their points are different, and no point has many neighbours
among them. -/
def Chosen (a b c : G) (D : Subgroup G) (r : G) (n N : ℕ) (f : Slot → G) : Prop :=
  (∀ o ∈ slots N, ∃ k j : ℤ, 0 < j ∧ j < len b c n o.1 ∧ ¬ Sol (c * b) (a * r) j ∧
    ¬ Sol (c * b) (a * r) (len b c n o.1 - j) ∧ f o = place a b c o.1 (o.2.1 + N * k) j) ∧
  (∀ o ∈ slots N, ∀ o' ∈ slots N, ∀ s s',
    ((nb a b (f o) s : G) : G ⧸ D) = (nb a b (f o') s' : G) → o = o' ∧ s = s') ∧
  ∀ p : G ⧸ D, 4000 * {q | BagTree.Nb a D p q ∧ ∃ o ∈ slots N, ∃ s,
    q = ((nb a b (f o) s : G) : G ⧸ D)}.ncard ≤ orderOf (c * b)

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) {J N : ℕ} (hJ : Common a D J)
include H xa xb xc E hJ

lemma one_le_J : 1 ≤ J := by
  have := card_sols H xa xb xc E hJ {(n : ℤ)} (fun z hz => by
    rw [mem_singleton.1 hz]; exact E.tri_n H) (fun z hz z' hz' _ => by
    rw [mem_singleton.1 hz, mem_singleton.1 hz'])
  simpa using this

/-- `1` and `3` are not both solutions if `J` is less than `|cb| / 8`. -/
lemma not_both (h : J < orderOf (c * b) / 8) : ¬ (Sol (c * b) (a * r) 1 ∧ Sol (c * b) (a * r) 3) := by
  rintro ⟨h1, h3⟩
  have h2 := card_sols H xa xb xc E hJ ((range (orderOf (c * b) / 8)).image fun k : ℕ => (1 + 8 * k : ℤ))
    (fun z hz => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 hz
      exact sol_eight (E.xx H) h1 h3 k)
    (fun z hz z' hz' e => by
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
      obtain ⟨k', hk', rfl⟩ := mem_image.1 hz'
      rw [mem_range] at hk hk'
      exact zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e)
  rw [card_image_of_injective _ fun x y h => by simpa using h, card_range] at h2
  omega

omit hJ in
lemma nb_ne (e : G) : ((nb a b e false : G) : G ⧸ D) ≠ (nb a b e true : G) := by
  simp only [nb, Bool.false_eq_true, ite_false, ite_true]
  intro h
  have h1 := QuotientGroup.eq.1 h
  rw [show (e * a)⁻¹ * (e * b * a) = a⁻¹ * b * a by group, EvenOverlap.ia H, H.braid] at h1
  have h2 := D.mul_mem (D.mul_mem H.b_mem h1) H.b_mem
  rw [show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], H.b2, one_mul,
    mul_one] at h2
  exact H.a_notMem h2

omit hJ in
lemma nN (hN : N = min n (orderOf (c * b) - n)) (t : Bool) : N ≤ len b c n t := by
  have := E.nm
  unfold len
  cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- Small `N`: one place for each kind, moved to other neighbours of `D`. -/
lemma choice_far (hN : N = min n (orderOf (c * b) - n)) (h2 : 2 ≤ N)
    (h9 : 9 * N ^ 2 * J ≤ orderOf (c * b)) (h4 : 32000 * N ≤ orderOf (c * b)) :
    ∃ f, Chosen a b c D r n N f := by
  have hJ1 := one_le_J H xa xb xc E hJ
  set m := orderOf (c * b) with hm
  have h36 : 9 * 4 * J ≤ 9 * N ^ 2 * J :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by nlinarith))
  have h13 := not_both H xa xb xc E hJ (by rw [← hm]; omega)
  have hr : ∀ z w : ℤ, a * r * (c * b) ^ z * (a * r) = (c * b) ^ w → (c * b) ^ z = 1 := fun z w h => by
    rw [E.conj_a H] at h
    have h3 := E.rot H xa xb xc (-z) (by rw [h]; exact s_mem H w)
    rwa [zpow_neg, inv_eq_one] at h3
  have ex : ∀ t, ∃ j : ℕ, 0 < j ∧ j < len b c n t ∧ ¬ Sol (c * b) (a * r) j ∧
      ¬ Sol (c * b) (a * r) (len b c n t - j) := fun t => by
    have hn := E.nm
    have n1 : ∀ z : ℤ, z ≠ 0 → -(m : ℤ) < z → z < 2 * m → z ≠ m → ¬ (m : ℤ) ∣ z := by
      rintro z z0 z1 z2 z3 ⟨k, rfl⟩
      have q1 : -1 < k := by by_contra h; push Not at h; nlinarith
      have q2 : k < 2 := by by_contra h; push Not at h; nlinarith
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · exact z0 (mul_zero _)
      · exact z3 (mul_one _)
    have hL : (len b c n t : ℤ) = N ∨ (len b c n t : ℤ) = m - N := by
      rw [nm_len H xa xb xc E]; cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
    refine exists_free (E.xx H) hr (n1 _ ?_ ?_ ?_ ?_) (n1 _ ?_ ?_ ?_ ?_) (n1 _ ?_ ?_ ?_ ?_)
      (h2.trans (nN H xa xb xc E hN t)) (sol_len H xa xb xc E t) h13 <;> omega
  choose j j0 j1 j2 j3 using ex
  let z : Slot → ℕ → Bool → G ⧸ D := fun o k s =>
    ((nb a b (place a b c o.1 (o.2.1 + N * (k : ℤ)) (j o.1)) s : G) : G ⧸ D)
  have hz : ∀ o k s, z o k s ≠ ((1 : G) : G ⧸ D) := fun o k s =>
    (place_outer H xa xb xc E (by exact_mod_cast j0 _) (by exact_mod_cast j1 _) (j2 _) (j3 _) s).1
  obtain ⟨g, h1, h3⟩ := greedy_far (z := z) (C := fun _ => range (m / N)) (J := J) (slots N) (fun _ => 0)
    (fun o _ k _ => nb_ne H xa xb xc E _) (fun o ho o' _ k' _ s' => by
      rw [mem_slots] at ho
      refine le_trans ?_ (hJ _ _ (hz o' k' s').symm)
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn
        (fun k : ℕ => (((c * b) ^ ((o.2.1 : ℤ) + N * (k : ℤ)) * a : G) : G ⧸ D)) ?_ ?_ (Set.toFinite _)
      · intro k hk
        obtain ⟨-, s, hs⟩ := mem_filter.1 (mem_coe.1 hk)
        refine ⟨nb_S H xa xb xc E _, ?_⟩
        rw [← hs]
        refine nb_symm H ?_
        rw [← place_point H xa xb xc E o.1 _ (j o.1)]
        exact nb_nb H xa xb xc E _ s
      · intro k hk k2 hk2 h
        have q := mem_range.1 (mem_filter.1 (mem_coe.1 hk)).1
        have q2 := mem_range.1 (mem_filter.1 (mem_coe.1 hk2)).1
        have e := pa_inj H xa xb xc E (u := 1) (z := (o.2.1 : ℤ) + N * (k : ℤ))
          (z' := (o.2.1 : ℤ) + N * (k2 : ℤ)) (by simpa only [one_mul] using h)
        have b1 : ∀ k : ℕ, k < m / N → o.2.1 + N * k < m := fun k hk => by
          have : N * (k + 1) ≤ N * (m / N) := Nat.mul_le_mul_left _ hk
          have := Nat.mul_div_le m N
          nlinarith
        have := b1 k q; have := b1 k2 q2
        have e2 := zpow_ne' H xa xb xc E (by positivity) (by rw [← hm]; exact_mod_cast b1 k q) (by positivity)
          (by rw [← hm]; exact_mod_cast b1 k2 q2) e
        have e3 : N * k = N * k2 := by exact_mod_cast add_left_cancel e2
        exact Nat.eq_of_mul_eq_mul_left (by omega) e3)
    (fun o _ => by
      rw [slots_card, card_range, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
      nlinarith [Nat.mul_le_mul_left (N * N) hJ1, Nat.mul_le_mul h2 (le_refl N)])
  refine ⟨fun o => place a b c o.1 (o.2.1 + N * (g o : ℤ)) (j o.1), fun o _ => ⟨g o, j o.1,
    by exact_mod_cast j0 _, by exact_mod_cast j1 _, j2 _, j3 _, rfl⟩, h3, fun p => ?_⟩
  refine le_trans (Nat.mul_le_mul_left _ (?_ : _ ≤ 8 * N)) (by omega)
  refine le_trans ?_ ((used_card z g (slots N)).trans (by rw [slots_card]; omega))
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun q hq => mem_coe.2 (mem_used.2 hq.2)) (Set.toFinite _)

/-- Large `N`: the places are moved along the intervals. -/
lemma choice_near (hN : N = min n (orderOf (c * b) - n)) (h9 : 10 ^ 9 * J ≤ N) :
    ∃ f, Chosen a b c D r n N f := by
  have hJ1 := one_le_J H xa xb xc E hJ
  have hnm := E.nm
  have h2N : 2 * N ≤ orderOf (c * b) := by omega
  let z : Slot → ℕ → Bool → G ⧸ D := fun o j s =>
    ((nb a b (place a b c o.1 (o.2.1 : ℤ) (j : ℤ)) s : G) : G ⧸ D)
  let C : Slot → Finset ℕ := fun o => (range (len b c n o.1)).filter fun j => 0 < j ∧
    ¬ Sol (c * b) (a * r) j ∧ ¬ Sol (c * b) (a * r) (len b c n o.1 - j)
  have lm : ∀ t, len b c n t < orderOf (c * b) := fun t => by
    have := E.n0
    unfold len; cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hC : ∀ o, N ≤ (C o).card + 2 * J + 1 := by
    intro o
    have c0 := lm o.1
    set L := len b c n o.1 with hL
    have k1 := card_sols H xa xb xc E hJ (((range L).filter fun j : ℕ => Sol (c * b) (a * r) j).image
      fun j : ℕ => (j : ℤ)) (fun z hz => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        exact (mem_filter.1 hk).2) (fun z hz z' hz' e => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        obtain ⟨k', hk', rfl⟩ := mem_image.1 hz'
        have := mem_range.1 (mem_filter.1 hk).1
        have := mem_range.1 (mem_filter.1 hk').1
        exact zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e)
    have k2 := card_sols H xa xb xc E hJ (((range L).filter fun j : ℕ =>
      Sol (c * b) (a * r) ((L : ℤ) - j)).image fun j : ℕ => (L : ℤ) - j) (fun z hz => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        exact (mem_filter.1 hk).2) (fun z hz z' hz' e => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hz
        obtain ⟨k', hk', rfl⟩ := mem_image.1 hz'
        have := mem_range.1 (mem_filter.1 hk).1
        have := mem_range.1 (mem_filter.1 hk').1
        exact zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e)
    rw [card_image_of_injective _ fun x y h => by simpa using h] at k1 k2
    have k3 : range L ⊆ C o ∪ (((range L).filter fun j : ℕ => Sol (c * b) (a * r) j) ∪
        (((range L).filter fun j : ℕ => Sol (c * b) (a * r) ((L : ℤ) - j)) ∪ {0})) := by
      intro j hj
      simp only [C, mem_union, mem_filter, mem_singleton, ← hL, hj, true_and]
      by_cases q0 : j = 0
      · simp [q0]
      · by_cases q1 : Sol (c * b) (a * r) j
        · simp [q1]
        · by_cases q2 : Sol (c * b) (a * r) ((L : ℤ) - j)
          · simp [q2]
          · exact Or.inl ⟨by omega, q1, q2⟩
    have k4 := card_le_card k3
    rw [card_range] at k4
    have k5 := card_union_le (C o) (((range L).filter fun j : ℕ => Sol (c * b) (a * r) j) ∪
        (((range L).filter fun j : ℕ => Sol (c * b) (a * r) ((L : ℤ) - j)) ∪ {0}))
    have k6 := card_union_le ((range L).filter fun j : ℕ => Sol (c * b) (a * r) j)
        (((range L).filter fun j : ℕ => Sol (c * b) (a * r) ((L : ℤ) - j)) ∪ {0})
    have k7 := card_union_le ((range L).filter fun j : ℕ => Sol (c * b) (a * r) ((L : ℤ) - j)) {0}
    rw [card_singleton] at k7
    have := nN H xa xb xc E hN o.1
    omega
  obtain ⟨g, h1, h3, h5⟩ := greedy_near (BagTree.Nb a D) (z := z) (C := C) (J := J) (τ := N / 4000)
    (k := 100000) (slots N) (fun _ => 0) (fun o => (((c * b) ^ (o.2.1 : ℤ) * a : G) : G ⧸ D))
    (fun p q h => by
      refine le_trans ?_ (hJ p q h)
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard (fun x hx => (mem_filter.1 (mem_coe.1 hx)).2) (Set.toFinite _))
    (fun o _ j _ => nb_ne H xa xb xc E _)
    (fun o _ j _ s => by
      rw [← place_point H xa xb xc E o.1 _ (j : ℤ)]
      exact nb_nb H xa xb xc E _ s)
    (fun o _ s j hj j' hj' h => by
      have q := mem_range.1 (mem_filter.1 hj).1
      have q' := mem_range.1 (mem_filter.1 hj').1
      have := lm o.1
      simp only [z] at h
      rw [nb_place H xa xb xc E, nb_place H xa xb xc E] at h
      have e := pa_inj H xa xb xc E h
      rw [zpow_sub, zpow_sub] at e
      have e2 := mul_right_cancel e
      have e3 : (c * b) ^ (j : ℤ) = (c * b) ^ (j' : ℤ) := by
        cases ht : o.1 <;> simp only [ht, Bool.false_eq_true, ite_false, ite_true] at e2
        · exact e2
        · rwa [zpow_neg, zpow_neg, inv_inj] at e2
      have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e3
      omega)
    (fun p => by
      by_cases hp : ∃ o ∈ slots N, (((c * b) ^ (o.2.1 : ℤ) * a : G) : G ⧸ D) = p
      · obtain ⟨o, ho, rfl⟩ := hp
        rw [mem_slots] at ho
        refine (card_le_card (t := (univ : Finset Bool) ×ˢ ({o.2.1} : Finset ℕ) ×ˢ (univ : Finset Bool))
          fun o' ho' => ?_).trans (by simp)
        obtain ⟨q, q1⟩ := mem_filter.1 ho'
        rw [mem_slots] at q
        have e := pa_inj H xa xb xc E (u := 1) (z := (o'.2.1 : ℤ)) (z' := (o.2.1 : ℤ))
          (by simpa only [one_mul] using q1)
        have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e
        simp only [mem_product, mem_univ, mem_singleton, true_and, and_true]
        omega
      · rw [filter_eq_empty_iff.2 fun o ho h => hp ⟨o, ho, h⟩]; simp)
    (by
      rw [slots_card]
      have q : 200000 * J ≤ N / 4000 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
      have q1 : N ≤ 4000 * (N / 4000) + 4000 := by omega
      set τ := N / 4000
      have q2 : 16 * N ≤ 100000 * τ := by omega
      calc 2 * (2 * (4 * N)) * J = (16 * N) * J := by ring
        _ ≤ (100000 * τ) * J := Nat.mul_le_mul_right _ q2
        _ = τ * (100000 * J) := by ring
        _ < τ * (200000 * J) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ ≤ τ * τ := Nat.mul_le_mul_left _ q
        _ = τ ^ 2 := by ring)
    (by rw [slots_card]; omega)
    (fun o _ => by have := hC o; omega)
  refine ⟨fun o => place a b c o.1 (o.2.1 : ℤ) (g o : ℤ), fun o ho => ?_, h3, fun p => ?_⟩
  · obtain ⟨q1, q2, q3, q4⟩ := mem_filter.1 (h1 o ho)
    exact ⟨0, g o, by exact_mod_cast q2, by exact_mod_cast mem_range.1 q1, q3, q4, by
      rw [mul_zero, add_zero]⟩
  · have := h5 p
    refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ this)) (by omega)
    unfold dg
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun q hq => mem_coe.2 (mem_filter.2 ⟨mem_used.2 hq.2, hq.1⟩))
      (Set.toFinite _)

end

end EvenRefl
