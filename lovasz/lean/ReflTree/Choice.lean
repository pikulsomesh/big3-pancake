import EvenRefl.Choice
import ReflTree.Pick
import ReflTree.Free

/-! The choice of the free places for small `N = min(n, |cb| - n)`, if `|cb|` is at least a constant
times the number `J` of common neighbours: all free places at all neighbours of `D` are candidates. -/

namespace ReflTree

open HardCase PathTheorem CoreLoop OddOrders Finset EvenRefl
open TheoremD hiding Good Good.const Good.connected
open ReflDense (Sol)
open ShortChains (Common)
open EvenOverlap (s_mem)
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- A candidate: a slot, the number `k` of the neighbour, and the number `j` of the place. -/
abbrev Cand := Slot × ℕ × ℕ

/-- The candidates. -/
noncomputable def cands (a b c r : G) (n N : ℕ) : Finset Cand :=
  (slots N ×ˢ range (orderOf (c * b) / N) ×ˢ range (orderOf (c * b))).filter fun w =>
    w.2.2 ∈ free a b c r n w.1.1

/-- The place of a candidate. -/
def cpl (a b c : G) (N : ℕ) (w : Cand) : G := place a b c w.1.1 (w.1.2.1 + N * (w.2.1 : ℤ)) w.2.2

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) {J N : ℕ} (hJ : Common a D J)
include H xa xb xc E

lemma len_lt (t : Bool) : len b c n t < orderOf (c * b) := by
  have := E.n0
  have := E.nm
  unfold len; cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

lemma cands_free {w : Cand} (hw : w ∈ cands a b c r n N) : w.1 ∈ slots N ∧
    w.2.1 < orderOf (c * b) / N ∧ w.2.2 < len b c n w.1.1 ∧ 0 < w.2.2 ∧ ¬ Sol (c * b) (a * r) w.2.2 ∧
      ¬ Sol (c * b) (a * r) (len b c n w.1.1 - w.2.2) := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hw
  obtain ⟨h3, h4, h5, h6⟩ := mem_filter.1 h2
  obtain ⟨h7, h8⟩ := mem_product.1 h1
  exact ⟨h7, mem_range.1 (mem_product.1 h8).1, mem_range.1 h3, h4, h5, h6⟩

lemma cpl_outer {w : Cand} (hw : w ∈ cands a b c r n N) (s : Bool) :
    Outer a D (nb a b (cpl a b c N w) s : G) := by
  obtain ⟨-, -, h1, h2, h3, h4⟩ := cands_free H xa xb xc E hw
  exact place_outer H xa xb xc E (by exact_mod_cast h2) (by exact_mod_cast h1) h3 h4 s

include hJ

/-- A point lies on the hexagons of at most `8J` candidates. -/
lemma cands_point (N0 : 0 < N) {p : G ⧸ D} (hp : p ≠ ((1 : G) : G ⧸ D)) :
    ((cands a b c r n N).filter fun w => ∃ s, ((nb a b (cpl a b c N w) s : G) : G ⧸ D) = p).card ≤
      8 * J := by
  let W : Bool × Bool × Bool → Finset Cand := fun q => (cands a b c r n N).filter fun w =>
    w.1.1 = q.1 ∧ w.1.2.2 = q.2.1 ∧ ((nb a b (cpl a b c N w) q.2.2 : G) : G ⧸ D) = p
  have h1 : ((cands a b c r n N).filter fun w => ∃ s, ((nb a b (cpl a b c N w) s : G) : G ⧸ D) = p) ⊆
      (univ : Finset (Bool × Bool × Bool)).biUnion W := by
    intro w hw
    obtain ⟨h1, s, h2⟩ := mem_filter.1 hw
    exact mem_biUnion.2 ⟨(w.1.1, w.1.2.2, s), mem_univ _, mem_filter.2 ⟨h1, rfl, rfl, h2⟩⟩
  refine (card_le_card h1).trans ((card_biUnion_le_card_mul _ _ J fun q _ => ?_).trans (by simp))
  refine le_trans ?_ (hJ _ _ hp.symm)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn
    (fun w : Cand => (((c * b) ^ ((w.1.2.1 : ℤ) + N * (w.2.1 : ℤ)) * a : G) : G ⧸ D)) ?_ ?_ (Set.toFinite _)
  · intro w hw
    obtain ⟨-, -, -, h2⟩ := mem_filter.1 (mem_coe.1 hw)
    refine ⟨nb_S H xa xb xc E _, ?_⟩
    rw [← h2]
    refine nb_symm H ?_
    rw [← place_point H xa xb xc E w.1.1 _ (w.2.2 : ℤ)]
    exact nb_nb H xa xb xc E _ _
  · rintro ⟨⟨t, i, σ⟩, k, j⟩ hw ⟨⟨t', i', σ'⟩, k', j'⟩ hw' h
    obtain ⟨q1, q2, q3, q4⟩ := mem_filter.1 (mem_coe.1 hw)
    obtain ⟨q1', q2', q3', q4'⟩ := mem_filter.1 (mem_coe.1 hw')
    obtain ⟨f1, f2, f3, f4, -⟩ := cands_free H xa xb xc E q1
    obtain ⟨f1', f2', f3', f4', -⟩ := cands_free H xa xb xc E q1'
    rw [mem_slots] at f1 f1'
    simp only at q2 q3 q2' q3' h f1 f1' f2 f2' f3 f3' f4 f4'
    subst q2 q3 q2' q3'
    have b1 : ∀ i k : ℕ, i < N → k < orderOf (c * b) / N → i + N * k < orderOf (c * b) := fun i k hi hk => by
      have h1 : N * (k + 1) ≤ N * (orderOf (c * b) / N) := Nat.mul_le_mul_left _ hk
      have h2 := Nat.mul_div_le (orderOf (c * b)) N
      have h3 : N * (k + 1) = N * k + N := by ring
      omega
    have e := pa_inj H xa xb xc E (u := 1) (z := (i : ℤ) + N * (k : ℤ)) (z' := (i' : ℤ) + N * (k' : ℤ))
      (by simpa only [one_mul] using h)
    have e2 := zpow_ne' H xa xb xc E (by positivity) (by exact_mod_cast b1 i k f1 f2) (by positivity)
      (by exact_mod_cast b1 i' k' f1' f2') e
    have e3 : i + N * k = i' + N * k' := by exact_mod_cast e2
    have e4 : i = i' := by
      have := congrArg (· % N) e3
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt f1, Nat.mod_eq_of_lt f1'] using this
    subst e4
    have e5 : k = k' := Nat.eq_of_mul_eq_mul_left N0 (Nat.add_left_cancel e3)
    subst e5
    have h := q4.trans q4'.symm
    simp only [cpl] at h
    rw [nb_place H xa xb xc E, nb_place H xa xb xc E] at h
    have e := pa_inj H xa xb xc E h
    rw [zpow_sub, zpow_sub] at e
    have e2 := mul_right_cancel e
    have e3 : (c * b) ^ (j : ℤ) = (c * b) ^ (j' : ℤ) := by
      cases hq : q.1 <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at e2
      · exact e2
      · rwa [zpow_neg, zpow_neg, inv_inj] at e2
    have := len_lt H xa xb xc E q.1
    have := zpow_ne' H xa xb xc E (by omega) (by omega) (by omega) (by omega) e3
    have : j = j' := by omega
    rw [this]

/-- Every slot has at least `|cb| / 36` candidates. -/
lemma cands_slot (h : J < orderOf (c * b) / 8) (hN : N = min n (orderOf (c * b) - n))
    (h2 : 2 ≤ N) (h4 : 8 * N ≤ orderOf (c * b)) {o : Slot} (ho : o ∈ slots N) :
    orderOf (c * b) ≤ 36 * ((cands a b c r n N).filter fun w => w.1 = o).card := by
  have h1 : (range (orderOf (c * b) / N) ×ˢ free a b c r n o.1).card ≤
      ((cands a b c r n N).filter fun w => w.1 = o).card := by
    refine card_le_card_of_injOn (fun x => (o, x)) (fun x hx => ?_) fun x _ y _ h => (Prod.mk.inj h).2
    obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hx)
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨ho, mem_product.2 ⟨h1,
      mem_range.2 ?_⟩⟩, h2⟩, rfl⟩)
    exact (mem_range.1 (mem_filter.1 h2).1).trans (len_lt H xa xb xc E _)
  rw [card_product, card_range] at h1
  have h3 := free_card H xa xb xc E hJ h hN h2 h4 o.1
  have h5 := Nat.mul_le_mul_left (orderOf (c * b) / N) h3
  have h6 := Nat.div_add_mod (orderOf (c * b)) N
  have h7 := Nat.mod_lt (orderOf (c * b)) (show 0 < N by omega)
  have h8 : orderOf (c * b) / N * (18 * (free a b c r n o.1).card) =
    18 * (orderOf (c * b) / N * (free a b c r n o.1).card) := by ring
  have h9 : orderOf (c * b) / N * N = N * (orderOf (c * b) / N) := mul_comm _ _
  omega

/-- **Small `N`.** The condition on `J` is linear. -/
theorem choice_linear (hN : N = min n (orderOf (c * b) - n)) (h2 : 2 ≤ N)
    (h9 : 2304 * J ≤ orderOf (c * b)) (h4 : 32000 * N ≤ orderOf (c * b)) :
    ∃ f, Chosen a b c D r n N f := by
  have hJ1 := one_le_J H xa xb xc E hJ
  let R : Cand → Cand → Prop := fun v w => ∃ s s',
    ((nb a b (cpl a b c N v) s : G) : G ⧸ D) = (nb a b (cpl a b c N w) s' : G)
  obtain ⟨S, h1, h3, h5⟩ := exists_pick' (U := cands a b c r n N) (π := fun w => w.1) (R := R)
    (fun v w ⟨s, s', h⟩ => ⟨s', s, h.symm⟩) (Δ := 16 * J) (by omega) (slots N) (fun v hv => by
      have k := fun s => cands_point H xa xb xc E hJ (N := N) (by omega)
        (cpl_outer H xa xb xc E hv s).1
      have k1 := k false
      have k2 := k true
      refine le_trans (card_le_card fun w hw => ?_) ((card_union_le _ _).trans (Nat.add_le_add k1 k2) |>.trans (by omega))
      obtain ⟨hw, s, s', h⟩ := mem_filter.1 hw
      cases s
      · exact mem_union_left _ (mem_filter.2 ⟨hw, s', h.symm⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hw, s', h.symm⟩))
    (fun o ho => by
      have := cands_slot H xa xb xc E hJ (by omega) hN h2 (by omega) ho
      omega)
  have hch : ∀ o : Slot, ∃ w : Cand, o ∈ slots N → w ∈ S ∧ w.1 = o := fun o => by
    by_cases ho : o ∈ slots N
    · obtain ⟨w, hw, h⟩ := h3 o ho
      exact ⟨w, fun _ => ⟨hw, h⟩⟩
    · exact ⟨(o, 0, 0), fun h => absurd h ho⟩
  choose g hg using hch
  refine ⟨fun o => cpl a b c N (g o), fun o ho => ?_, fun o ho o' ho' s s' h => ?_, fun p => ?_⟩
  · obtain ⟨g1, g2⟩ := hg o ho
    obtain ⟨-, -, f1, f2, f3, f4⟩ := cands_free H xa xb xc E (h1 g1)
    rw [g2] at f1 f4
    exact ⟨(g o).2.1, (g o).2.2, by exact_mod_cast f2, by exact_mod_cast f1, f3, f4, by simp only [cpl, g2]⟩
  · obtain ⟨g1, g2⟩ := hg o ho
    obtain ⟨g1', g2'⟩ := hg o' ho'
    have e : o = o' := by
      by_contra hne
      exact h5 _ g1 _ g1' (by simp only [g2, g2']; exact hne) ⟨s, s', h⟩
    subst e
    refine ⟨rfl, ?_⟩
    have hj := nb_ne H xa xb xc E (cpl a b c N (g o))
    cases s <;> cases s' <;> first | rfl | exact absurd h hj | exact absurd h.symm hj
  · let U : Finset (G ⧸ D) := (slots N ×ˢ (univ : Finset Bool)).image fun x =>
      ((nb a b (cpl a b c N (g x.1)) x.2 : G) : G ⧸ D)
    have hU : U.card ≤ 8 * N := by
      refine card_image_le.trans ?_
      rw [card_product, slots_card, card_univ, Fintype.card_bool]; omega
    refine le_trans (Nat.mul_le_mul_left _ (le_trans ?_ hU)) (by omega)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun q hq => ?_) (Set.toFinite _)
    obtain ⟨-, o, ho, s, rfl⟩ := hq
    exact mem_coe.2 (mem_image.2 ⟨(o, s), mem_product.2 ⟨ho, mem_univ _⟩, rfl⟩)

/-- **The choice of the places if `|cb| ≥ 32·10¹² J`.** -/
theorem choice_all (hN : N = min n (orderOf (c * b) - n)) (h2 : 2 ≤ N)
    (h9 : 32 * 10 ^ 12 * J ≤ orderOf (c * b)) : ∃ f, Chosen a b c D r n N f := by
  by_cases h : 32000 * N ≤ orderOf (c * b)
  · exact choice_linear H xa xb xc E hJ hN h2 (by omega) h
  · exact choice_near H xa xb xc E hJ hN (by omega)

end

end ReflTree
