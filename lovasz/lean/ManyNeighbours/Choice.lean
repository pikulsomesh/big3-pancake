import ManyNeighbours.Group

/-! The choice of the closed chain of 4 hexagons if two points have many common neighbours
(`MANY_NEIGHBOURS.md`, section 3, "Choice of the chain"). -/

namespace ManyNeighbours

set_option linter.unusedSectionVars false

open HardCase PathTheorem OddOrders ShortChains

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H xa xb xc

open Classical in
/-- The curve of the chain, with its first hexagons and signs (the proof of `exists_bas`). -/
theorem exists_bas' [Finite G] (T : Lin (On a b D)) {y : ZMod 4 → G}
    (adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1))
    (hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1))) :
    ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop), Bas a b c D χ 4 g i neg ∧
      (∀ k, (g k : G ⧸ D) = y k) ∧ (∀ k, hx a b (g k) = hx a b (y (k - 1))) ∧
      ∀ k, neg k ↔ χ (y k) = 1 := by
  have u1 : ∀ x : G, χ x ≠ 1 → χ x = -1 := fun x h => (Int.units_eq_one_or _).resolve_left h
  have m0 := orderOf_pos (c * b)
  have pinj : ∀ k l, (y k : G ⧸ D) = y l → k = l := by
    have hst : ∀ k, (y k : G ⧸ D) ≠ y (k + 1) := fun k h => H.ne1 (y k) (by rw [adj, h])
    have o1 : ∀ k, On a b D (y k : G ⧸ D) (hx a b (y k)) := fun k => on_self H _
    have o2 : ∀ k, On a b D (y (k + 1) : G ⧸ D) (hx a b (y k)) := fun k =>
      ⟨y k * a, hx_a H _, adj k⟩
    have key2 : ∀ k, (y k : G ⧸ D) ≠ y (k + 2) := fun k h => by
      have h1 := o2 (k + 1)
      rw [(s1 k).2.2.2.2.2.2.1, ← h] at h1
      exact hne k (T.two (hst k) (o1 k) (o2 k) h1 (o1 _))
    intro k l h
    rcases four k l with rfl | rfl | rfl | rfl
    · rfl
    · exact absurd h (hst k)
    · exact absurd h (key2 k)
    · have := hst (k + 3)
      rw [(s1 k).2.2.2.2.2.2.2.2] at this
      exact absurd h.symm this
  let e : ZMod 4 → G := fun k => y (k - 1) * a
  let g : ZMod 4 → G := fun k => if χ (e k) = 1 then e k else e k * b
  let o : ZMod 4 → G := fun k => if χ (y k) = 1 then y k * b else y k
  have ge : ∀ k, g k = e k ∨ g k = e k * b := fun k => by simp only [g]; split_ifs <;> simp
  have oe : ∀ k, o k = y k ∨ o k = y k * b := fun k => by simp only [o]; split_ifs <;> simp
  have pe : ∀ k, (e k : G ⧸ D) = y k := fun k => by simp only [e]; rw [adj, sub_add_cancel]
  have pg : ∀ k, (g k : G ⧸ D) = y k := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [H.pb, pe]
  have po : ∀ k, (o k : G ⧸ D) = y k := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [H.pb]
  have hg : ∀ k, hx a b (g k) = hx a b (y (k - 1)) := fun k => by
    rcases ge k with h | h <;> rw [h] <;> simp only [e, hx_a H, hx_b H]
  have ho : ∀ k, hx a b (o k) = hx a b (y k) := fun k => by
    rcases oe k with h | h <;> rw [h]; rw [hx_b H]
  have sg : ∀ k, χ (g k) = 1 := fun k => by
    simp only [g]; split_ifs with h
    · exact h
    · rw [chi_b xb, u1 _ h, neg_neg]
  have so : ∀ k, χ (o k) = -1 := fun k => by
    simp only [o]; split_ifs with h
    · rw [chi_b xb, h]
    · exact u1 _ h
  -- the turn
  have hi : ∀ k, ∃ i, i + 2 ≤ orderOf (c * b) ∧ o k = g k * (c * b) ^ (i + 1) * b := by
    intro k
    obtain ⟨j, hj, h | h⟩ := mem_coset H ((po k).trans (pg k).symm)
    · have := so k
      rw [h, chi_pow xb xc, sg] at this
      exact absurd this (by decide)
    · refine ⟨j, ?_, by rw [h, pow_b H]⟩
      by_contra hj'
      have h1 : o k = g k * b := by
        rw [h, OddOrders.mul_b_last H (g k), show orderOf (c * b) - 1 = j by omega]
      have h2 := ho k
      rw [h1, hx_b H, hg] at h2
      have h3 := hne (k - 1)
      rw [sub_add_cancel] at h3
      exact h3 h2
  choose i hi1 hi2 using hi
  have hn : ∀ k, nxt a b c g i k = o k * a := fun k => by rw [nxt, ← hi2]
  have hnU : ∀ k, χ (y k) = 1 → nxt a b c g i k = y k * b * a := fun k h => by
    rw [hn]; simp only [o, h, ite_true]
  have es : ∀ k, e (k + 1) = y k * a := fun k => by simp only [e, add_sub_cancel_right]
  refine ⟨g, i, fun k => χ (y k) = 1, ⟨by norm_num, sg, hi1, fun k hk => ?_, fun k hk => ?_,
    fun k l h => ?_⟩, pg, hg, fun k => Iff.rfl⟩
  · have h1 : χ (y k * a) = 1 := by rw [chi_a xa, u1 _ hk, neg_neg]
    rw [hn]; simp only [g, o, es, h1, hk, ite_true, ite_false]
  · have h1 : χ (y k * a) ≠ 1 := by rw [chi_a xa, hk]; decide
    rw [hnU k hk]; simp only [g, es, h1, ite_false]
    rw [← H.aba, H.aa]
  · rw [pg, pg] at h; exact pinj _ _ h

end

lemma sum4 (f : ZMod 4 → ℕ) : ∑ k, f k = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f

open Classical in
/-- The in-vertex of the `b`-edge of `x`. -/
noncomputable def iv (χ : G →* ℤˣ) (b x : G) : G := if χ x = 1 then x else x * b

section
variable [Finite G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H

lemma iv_or (x : G) : iv χ b x = x ∨ iv χ b x = x * b := by unfold iv; split_ifs <;> simp

lemma iv_pt (x : G) : ((iv χ b x : G) : G ⧸ D) = x := by
  rcases iv_or (χ := χ) H x with h | h <;> rw [h]; rw [H.pb]

lemma iv_hx (x : G) : hx a b (iv χ b x) = hx a b x := by
  rcases iv_or (χ := χ) H x with h | h <;> rw [h]; rw [hx_b H]

include xb in
omit H [Finite G] in
lemma iv_chi (x : G) : χ (iv χ b x) = 1 := by
  unfold iv; split_ifs with h
  · exact h
  · rw [chi_b xb, (Int.units_eq_one_or _).resolve_left h, neg_neg]

include xb xc

/-- In-vertices at one point are numbered. -/
lemma idx {u x : G} (hu : χ u = 1) (hx' : χ x = 1) (h : (x : G ⧸ D) = u) :
    ∃ j < orderOf (c * b), x = u * (c * b) ^ j := by
  obtain ⟨j, hj, h1 | h1⟩ := mem_coset H h
  · exact ⟨j, hj, h1⟩
  · have h2 : χ x = - χ u := by rw [h1, map_mul, chi_pow xb xc, xc, mul_neg_one]
    rw [hu, hx'] at h2
    exact absurd h2 (by decide)

omit xc in
/-- In-vertices on one hexagon at one point are equal. -/
lemma iv_eq {x y : G} (h1 : χ x = 1) (h2 : χ y = 1) (h : hx a b x = hx a b y)
    (hp : (x : G ⧸ D) = y) : x = y := by
  rcases same H h hp with h3 | h3
  · exact h3.symm
  · have := chi_b xb x
    rw [← h3, h1, h2] at this
    exact absurd this (by decide)

variable {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}

/-- **The turn at `P_k` in terms of numbers.** -/
lemma turn_num (C : Bas a b c D χ 4 g i neg) {k : ZMod 4} {u A₀ B₀ : G} {α β : ℕ}
    (hA : χ A₀ = 1) (hB : χ B₀ = 1) (pA : (A₀ : G ⧸ D) = g k) (pB : (B₀ : G ⧸ D) = g k)
    (hA' : hx a b A₀ = hx a b (g k)) (hB' : hx a b B₀ = hx a b (g (k + 1)))
    (eA : A₀ = u * (c * b) ^ α) (eB : B₀ = u * (c * b) ^ β) (hα : α < orderOf (c * b))
    (hβ : β < orderOf (c * b)) :
    β = α + (i k + 1) ∨ β + orderOf (c * b) = α + (i k + 1) := by
  have h1 : A₀ = g k := iv_eq H xb hA (C.sign k) hA' pA
  have h2 : B₀ = g k * (c * b) ^ (i k + 1) := by
    refine iv_eq H xb hB (by rw [chi_pow xb xc, C.sign]) ?_ (by rw [pB, p_pow H])
    rw [hB', hk_next H C, hk_eq H]
  have h3 : u * (c * b) ^ β = u * (c * b) ^ (α + (i k + 1)) := by
    rw [← eB, h2, ← h1, eA, mul_assoc, ← pow_add]
  have ht := C.turn k
  rcases Nat.lt_or_ge (α + (i k + 1)) (orderOf (c * b)) with h4 | h4
  · exact Or.inl (pow_inj hβ h4 h3)
  · right
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
    rw [hd, pow_add, pow_orderOf_eq_one, one_mul] at h3
    have := pow_inj hβ (by omega) h3
    omega

end

section
variable [Fintype G] (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D))
include H xa xb xc T

/-- Four points are not on one hexagon. -/
lemma four_pts {p q r s : G ⧸ D} {h} (h1 : p ≠ q) (h2 : p ≠ r) (h3 : p ≠ s) (h4 : q ≠ r)
    (h5 : q ≠ s) (h6 : r ≠ s) (a1 : On a b D p h) (a2 : On a b D q h) (a3 : On a b D r h)
    (a4 : On a b D s h) : False := by
  classical
  have h7 : ({p, q, r, s} : Finset (G ⧸ D)) ⊆ trh a b D h := by
    intro x hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl <;> exact mem_trh.2 (by assumption)
  have h8 := Finset.card_le_card h7
  rw [(geo H xb xc T).card3] at h8
  have h9 : ({p, q, r, s} : Finset (G ⧸ D)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]), Finset.card_pair h6]
  omega

/-- **A closed chain with steps of both signs, short arcs and few overlaps.** -/
theorem exists_good (hm : 1000000 ≤ orderOf (c * b)) {p q : G ⧸ D} (hpq : p ≠ q)
    (hJ : 500000 < {r | ShortChains.Nb a D p r ∧ ShortChains.Nb a D q r}.ncard) :
    ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop), Bas a b c D χ 4 g i neg ∧
      (∃ k, neg k) ∧ ∑ k, (i k + 1) ≤ 2 * orderOf (c * b) ∧
      ∃ k₀ k₁ : ZMod 4, k₀ ≠ k₁ ∧ (∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁) ∧
        1000 * (i k₀ + i k₁ + 4) ≤ 514 * orderOf (c * b) := by
  classical
  set m := orderOf (c * b) with hmdef
  set S := {r | ShortChains.Nb a D p r ∧ ShortChains.Nb a D q r} with hS
  obtain ⟨x₀, hx₀⟩ := QuotientGroup.mk_surjective p
  -- the data of a common neighbour
  have hdat : ∀ r : S, ∃ (e f : G) (j l : ℕ), (e : G ⧸ D) = p ∧ ((e * a : G) : G ⧸ D) = r.1 ∧
      (f : G ⧸ D) = r.1 ∧ ((f * a : G) : G ⧸ D) = q ∧ j < m ∧ l < m ∧
      iv χ b e = iv χ b x₀ * (c * b) ^ j ∧ iv χ b f = iv χ b (e * a) * (c * b) ^ l := by
    rintro ⟨r, ⟨e, h1, h2⟩, x, h3, h4⟩
    have h5 : ((x * a * a : G) : G ⧸ D) = q := by rw [mul_assoc, H.a2, mul_one, h3]
    obtain ⟨j, hj, hj'⟩ := idx H xb xc (u := iv χ b x₀) (x := iv χ b e) (iv_chi xb _) (iv_chi xb _)
      (by rw [iv_pt H, iv_pt H, h1]; exact hx₀.symm)
    obtain ⟨l, hl, hl'⟩ := idx H xb xc (u := iv χ b (e * a)) (x := iv χ b (x * a)) (iv_chi xb _)
      (iv_chi xb _) (by rw [iv_pt H, iv_pt H, h2, h4])
    exact ⟨e, x * a, j, l, h1, h2, h4, h5, hj, hl, hj', hl'⟩
  choose e f j l e1 e2 f1 f2 hj hl hj' hl' using hdat
  have m0 : 0 < m := by omega
  have hbox : ∀ n, n < m → 500 * n / m < 500 := fun n hn => by
    rw [Nat.div_lt_iff_lt_mul m0]; omega
  -- pigeonhole
  let F : S → Bool × Fin 500 × Fin 500 := fun r =>
    (decide (χ (e r) = 1), ⟨500 * j r / m, hbox _ (hj r)⟩, ⟨500 * l r / m, hbox _ (hl r)⟩)
  have hF : ¬ Function.Injective F := fun h => by
    have h1 := Nat.card_le_card_of_injective F h
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h1
    omega
  obtain ⟨r, r', hF, hrr⟩ := Function.not_injective_iff.1 hF
  simp only [F, Prod.mk.injEq, Fin.mk.injEq, decide_eq_decide] at hF
  obtain ⟨F1, F2, F3⟩ := hF
  have near : ∀ x y : ℕ, 500 * x / m = 500 * y / m → 500 * x < 500 * y + m := fun x y h => by
    have h1 := Nat.div_add_mod (500 * x) m
    have h2 := Nat.div_mul_le_self (500 * y) m
    have h3 := Nat.mod_lt (500 * x) m0
    rw [h, mul_comm] at h1
    omega
  have n1 := near _ _ F2
  have n2 := near _ _ F2.symm
  have n3 := near _ _ F3
  have n4 := near _ _ F3.symm
  have hrr' : r.1 ≠ r'.1 := fun h => hrr (Subtype.ext h)
  -- the four hexagons
  have nr : ∀ r : S, p ≠ r.1 ∧ q ≠ r.1 := fun r => ⟨by
    rw [← e1 r, ← e2 r]; exact H.ne1 _, by rw [← f1 r, ← f2 r]; exact (H.ne1 _).symm⟩
  have o1 : ∀ r, On a b D p (hx a b (e r)) := fun r => ⟨_, rfl, e1 r⟩
  have o2 : ∀ r, On a b D r.1 (hx a b (e r)) := fun r => ⟨_, hx_a H _, e2 r⟩
  have o3 : ∀ r, On a b D r.1 (hx a b (f r)) := fun r => ⟨_, rfl, f1 r⟩
  have o4 : ∀ r, On a b D q (hx a b (f r)) := fun r => ⟨_, hx_a H _, f2 r⟩
  have L12 : ∀ r r' : S, r.1 ≠ r'.1 → hx a b (e r) ≠ hx a b (f r) := by
    intro r r' hr h
    have h1 := T.tri hpq (nr r').2 (nr r').1.symm (o1 r) (h ▸ o4 r) (o4 r') (o3 r') (o2 r') (o1 r')
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hr (o1 r) (h ▸ o4 r)
      (o2 r) (h1 ▸ o3 r')
  have L23 : hx a b (f r) ≠ hx a b (f r') := by
    intro h
    have h1 := T.tri hrr' (nr r').1.symm (nr r).1 (o3 r) (h ▸ o3 r') (o2 r') (o1 r') (o1 r) (o2 r)
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hrr' (h1 ▸ o1 r')
      (o4 r) (o3 r) (h ▸ o3 r')
  have L41 : hx a b (e r') ≠ hx a b (e r) := by
    intro h
    have h1 := T.tri hrr' (nr r').2.symm (nr r).2 (o2 r) (h ▸ o2 r') (o3 r') (o4 r') (o4 r) (o3 r)
    exact four_pts H xa xb xc T hpq (nr r).1 (nr r').1 (nr r).2 (nr r').2 hrr' (o1 r)
      (h1 ▸ o4 r') (o2 r) (h ▸ o2 r')
  let y : ZMod 4 → G := ![e r, f r, f r' * a, e r' * a]
  have y0 : y 0 = e r := rfl
  have y1 : y 1 = f r := rfl
  have y2 : y 2 = f r' * a := rfl
  have y3 : y 3 = e r' * a := rfl
  have z4 : ∀ {Q : ZMod 4 → Prop}, Q 0 → Q 1 → Q 2 → Q 3 → ∀ k, Q k := by
    intro Q h0 h1 h2 h3 k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have a30 : (3 : ZMod 4) + 1 = 0 := by decide
  have a12 : (1 : ZMod 4) + 1 = 2 := by decide
  have a23 : (2 : ZMod 4) + 1 = 3 := by decide
  have adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1) := by
    refine z4 ?_ ?_ ?_ ?_
    · rw [zero_add, y0, y1, e2, f1]
    · rw [a12, y1, y2, f2, f2]
    · rw [a23, y2, y3, e2, mul_assoc, H.a2, mul_one, f1]
    · rw [a30, y3, y0, mul_assoc, H.a2, mul_one, e1, e1]
  have hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1)) := by
    refine z4 ?_ ?_ ?_ ?_
    · rw [zero_add, y0, y1]; exact L12 r r' hrr'
    · rw [a12, y1, y2, hx_a H]; exact L23
    · rw [a23, y2, y3, hx_a H, hx_a H]; exact (L12 r' r hrr'.symm).symm
    · rw [a30, y3, y0, hx_a H]; exact L41
  obtain ⟨g, i, neg, C, pg, hg, hneg⟩ := exists_bas' H xa xb xc T adj hne
  have hg' : ∀ k, hx a b (g (k + 1)) = hx a b (y k) := fun k => by rw [hg, add_sub_cancel_right]
  have g0 : hx a b (g 0) = hx a b (e r') := by
    have := hg' 3; rwa [a30, y3, hx_a H] at this
  have g1 : hx a b (g 1) = hx a b (e r) := by
    have := hg' 0; rwa [zero_add, y0] at this
  have g2 : hx a b (g 2) = hx a b (f r) := by
    have := hg' 1; rwa [a12, y1] at this
  have g3 : hx a b (g 3) = hx a b (f r') := by
    have := hg' 2; rwa [a23, y2, hx_a H] at this
  -- the turns
  have t0 := turn_num H xb xc C (k := 0) (u := iv χ b x₀) (A₀ := iv χ b (e r')) (B₀ := iv χ b (e r))
    (iv_chi xb _) (iv_chi xb _) (by rw [iv_pt H, e1, pg, y0, e1]) (by rw [iv_pt H, pg, y0])
    (by rw [iv_hx H, g0]) (by rw [iv_hx H, zero_add, g1]) (hj' r') (hj' r) (hj r') (hj r)
  have t1 := turn_num H xb xc C (k := 1) (u := iv χ b (e r * a)) (A₀ := iv χ b (e r * a))
    (B₀ := iv χ b (f r)) (α := 0) (iv_chi xb _) (iv_chi xb _) (by rw [iv_pt H, e2, pg, y1, f1])
    (by rw [iv_pt H, pg, y1]) (by rw [iv_hx H, hx_a H, g1]) (by rw [iv_hx H, a12, g2])
    (by rw [pow_zero, mul_one]) (hl' r) m0 (hl r)
  have t3 := turn_num H xb xc C (k := 3) (u := iv χ b (e r' * a)) (A₀ := iv χ b (f r'))
    (B₀ := iv χ b (e r' * a)) (β := 0) (iv_chi xb _) (iv_chi xb _)
    (by rw [iv_pt H, f1, pg, y3, e2]) (by rw [iv_pt H, pg, y3]) (by rw [iv_hx H, g3])
    (by rw [iv_hx H, hx_a H, a30, g0]) (hl' r') (by rw [pow_zero, mul_one]) (hl r') m0
  have u0 := C.turn 0
  have u1 := C.turn 1
  have u2 := C.turn 2
  have u3 := C.turn 3
  rw [← hmdef] at t0 t1 t3 u0 u1 u2 u3
  -- the signs of the steps
  have hmix : (∃ k, neg k) ∧ ∃ k, ¬ neg k := by
    have h0 := hneg 0
    have h3 := hneg 3
    rw [y0] at h0
    rw [y3, chi_a xa] at h3
    rcases Int.units_eq_one_or (χ (e r)) with h | h
    · have h' := F1.1 h
      exact ⟨⟨0, h0.2 h⟩, 3, fun h4 => by
        have := h3.1 h4; rw [h'] at this; exact absurd this (by decide)⟩
    · have h' : χ (e r') = -1 := (Int.units_eq_one_or _).resolve_left fun h4 => by
        have := F1.2 h4; rw [h] at this; exact absurd this (by decide)
      exact ⟨⟨3, h3.2 (by rw [h', neg_neg])⟩, 0, fun h4 => by
        have := h0.1 h4; rw [h] at this; exact absurd this (by decide)⟩
  -- the bounds, for both senses
  have fin : ∀ i : ZMod 4 → ℕ, (∀ k, i k + 2 ≤ m) → 998 * m ≤ 1000 * (i 1 + i 3 + 2) →
      1000 * (i 1 + i 3 + 2) ≤ 1002 * m →
      (500 * (i 0 + 1) ≤ m ∨ 499 * m ≤ 500 * (i 0 + 1)) → ∑ k, (i k + 1) ≤ 2 * m →
      ∃ k₀ k₁ : ZMod 4, k₀ ≠ k₁ ∧ (∀ k, k = k₀ ∨ k + 2 = k₀ ∨ k = k₁ ∨ k + 2 = k₁) ∧
        1000 * (i k₀ + i k₁ + 4) ≤ 514 * m := by
    intro i ht h1 h2 h3 h4
    rw [sum4] at h4
    rcases h3 with h3 | h3 <;> rcases le_total (i 1) (i 3) with h5 | h5
    · exact ⟨0, 1, by decide, by decide, by omega⟩
    · exact ⟨0, 3, by decide, by decide, by omega⟩
    · exact ⟨2, 1, by decide, by decide, by omega⟩
    · exact ⟨2, 3, by decide, by decide, by omega⟩
  by_cases hs : ∑ k, (i k + 1) ≤ 2 * m
  · exact ⟨g, i, neg, C, hmix.1, hs, fin i C.turn (by omega) (by omega) (by omega) hs⟩
  · have C' := C.rev H xb xc
    have hs' : ∑ k, (m - 2 - i (-k) + 1) ≤ 2 * m := by
      rw [sum4] at hs ⊢
      rw [neg_zero, show -(1 : ZMod 4) = 3 by decide, show -(2 : ZMod 4) = 2 by decide,
        show -(3 : ZMod 4) = 1 by decide]
      omega
    refine ⟨_, _, _, C', ?_, hs', fin _ C'.turn ?_ ?_ ?_ hs'⟩
    · obtain ⟨k, hk⟩ := hmix.2
      exact ⟨-(k + 1), by rwa [show -(-(k + 1)) - 1 = k by ring]⟩
    all_goals
      rw [← hmdef]
      simp only [neg_zero, show -(1 : ZMod 4) = 3 by decide, show -(3 : ZMod 4) = 1 by decide]
      omega

end

end ManyNeighbours
