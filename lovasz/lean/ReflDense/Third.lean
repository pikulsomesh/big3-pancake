import ReflDense.Choice

/-! The hexagons at a point `v` whose two other points are the ends of a band. They are the second
hexagons through these ends, and `v` is the point `g_k (cb)ˡ u D` with a fixed `u`. There are at most
about `|bc|/2` of them. -/

namespace ReflDense

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The numbers of the hexagons at `v` whose two other points are a band. -/
noncomputable def Nn (a b c : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (v : G) :
    Finset ℕ :=
  (Finset.range (orderOf (c * b))).filter fun j =>
    Bd a b c D g i (nb a b (v * (c * b) ^ j) false : G) (nb a b (v * (c * b) ^ j) true : G)

/-- The exploded hexagons at `P_k` whose band has `p` as its other neighbour. -/
noncomputable def Lk (a b c r : G) (D : Subgroup G) (g : ZMod 2 → G) (i : ZMod 2 → ℕ) (k : ZMod 2)
    (p : G ⧸ D) : Finset ℕ :=
  (Finset.Icc 1 (i k)).filter fun l => ((g k * (c * b) ^ l * (a * b * r * b * a) : G) : G ⧸ D) = p

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H E

/-- The two hexagons through two points of a hexagon. -/
lemma two_hx {x y : G} (h : ((nb a b y false : G) : G ⧸ D) = (nb a b x false : G) ∧
      ((nb a b y true : G) : G ⧸ D) = (nb a b x true : G) ∨
    ((nb a b y false : G) : G ⧸ D) = (nb a b x true : G) ∧
      ((nb a b y true : G) : G ⧸ D) = (nb a b x false : G)) :
    hx a b y = hx a b x ∨ hx a b y = hx a b (x * a * b * r) := by
  have e1 : ∀ z : G, ((z * a * b : G) : G ⧸ D) = (nb a b z false : G) := fun z => H.pb _
  have e2 : ∀ z : G, ((z * a * b * a : G) : G ⧸ D) = (nb a b z true : G) := fun z => by
    rw [H.aba, H.pb]; rfl
  have hy : hx a b (y * a * b) = hx a b y := by rw [hx_b H, hx_a H]
  have hx' : hx a b (x * a * b) = hx a b x := by rw [hx_b H, hx_a H]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases E.flag H (x := x * a * b) (y := y * a * b) (by rw [e1, e1, h1]) (by rw [e2, e2, h2]) with
      h | h
    · exact Or.inl (by rw [← hy, h, hx'])
    · exact Or.inr (by rw [← hy, h])
  · rcases E.flag H (x := x * a * b * a) (y := y * a * b) (by rw [e1, e2, h1])
      (by rw [e2, H.aa, e1, h2]) with h | h
    · exact Or.inl (by rw [← hy, h, hx_a H, hx'])
    · refine Or.inr ?_
      rw [← hy, h, mul_assoc _ a r, E.com, ← mul_assoc, hx_a H]

include xb xc R

lemma mem_Nn {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v) {j : ℕ} (hj : j ∈ Nn a b c D g i v) :
    ∃ k, ∃ l ∈ Lk a b c r D g i k (v : G ⧸ D),
      hx a b (v * (c * b) ^ j) = hx a b (g k * (c * b) ^ l * a * b * r) := by
  obtain ⟨-, hB⟩ := Finset.mem_filter.1 hj
  set y := v * (c * b) ^ j with hy
  have yv : (y : G ⧸ D) = v := p_pow H _ _
  obtain ⟨k, l, s, h0, hl, h1, h2⟩ := hB
  set x := g k * (c * b) ^ l with hx'
  have hoff : ∀ s, ¬ OnC a b c D g i neg (nb a b y s : G) := by
    rintro (_ | _)
    · rw [h1]; exact exOff H xb xc E R h0 hl _
    · rw [h2]; exact exOff H xb xc E R h0 hl _
  have h3 : hx a b y = hx a b (x * a * b * r) := by
    refine (two_hx H E ?_).resolve_left fun h => ?_
    · cases s
      exacts [Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩]
    · have h4 := onP2 (a := a) (b := b) (c := c) (g := g) H k l
      rw [← hx', ← h] at h4
      obtain ⟨t, ht⟩ := on_nb H h4 (by rw [yv]; exact nP k)
      exact hoff t (Or.inl ⟨k, ht.symm⟩)
  refine ⟨k, l, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨h0, hl⟩, ?_⟩, h3⟩
  have p1 : ((x * a * b * r : G) : G ⧸ D) = (nb a b x false : G) := by
    rw [QuotientGroup.mk_mul_of_mem _ E.mem, H.pb]; rfl
  have p2 : ((x * a * b * r * a : G) : G ⧸ D) = (nb a b x true : G) := by
    rw [mul_assoc _ r a, ← E.com, ← mul_assoc, QuotientGroup.mk_mul_of_mem _ E.mem, H.aba, H.pb]; rfl
  have hne : ∀ s, (v : G ⧸ D) ≠ (nb a b x s : G) := by
    intro s' h
    have h5 : ∃ t, ((nb a b x s' : G) : G ⧸ D) = (nb a b y t : G) := by
      by_cases hs : s' = s
      · subst hs; exact ⟨false, h1.symm⟩
      · obtain rfl := bnot_of_ne (Ne.symm hs); exact ⟨true, h2.symm⟩
    obtain ⟨t, ht⟩ := h5
    rw [ht, ← yv] at h
    exact nb_ne H y t h.symm
  have o : On a b D (v : G ⧸ D) (hx a b (x * a * b * r)) := ⟨y, h3, yv⟩
  obtain ⟨t, ht⟩ := on_nb H o (by rw [p1]; exact hne false)
  cases t
  · exact absurd (ht.trans p2) (hne true)
  · rw [ht]
    refine congrArg _ ?_
    change _ = x * a * b * r * b * a
    simp only [hx', mul_assoc]

/-- The two counts. -/
lemma card_Nn {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v) :
    (Nn a b c D g i v).card ≤ (Lk a b c r D g i 0 (v : G ⧸ D)).card +
      (Lk a b c r D g i 1 (v : G ⧸ D)).card := by
  have h : Nn a b c D g i v ⊆ (Finset.univ : Finset (ZMod 2)).biUnion fun k =>
      (Lk a b c r D g i k (v : G ⧸ D)).biUnion fun l => (Nn a b c D g i v).filter fun j =>
        hx a b (v * (c * b) ^ j) = hx a b (g k * (c * b) ^ l * a * b * r) := by
    intro j hj
    obtain ⟨k, l, hl, h⟩ := mem_Nn H xb xc E R nP hj
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨l, hl,
      Finset.mem_filter.2 ⟨hj, h⟩⟩⟩
  refine (Finset.card_le_card h).trans (Finset.card_biUnion_le.trans ?_)
  have h1 : ∀ k, ((Lk a b c r D g i k (v : G ⧸ D)).biUnion fun l =>
      (Nn a b c D g i v).filter fun j =>
        hx a b (v * (c * b) ^ j) = hx a b (g k * (c * b) ^ l * a * b * r)).card ≤
      (Lk a b c r D g i k (v : G ⧸ D)).card := fun k => by
    refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 1 fun l _ => ?_)).trans
      (by simp)
    rw [Finset.card_le_one]
    intro j hj j' hj'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    obtain ⟨h1', h2'⟩ := Finset.mem_filter.1 hj'
    exact hx_num H xb xc (Finset.mem_range.1 (Finset.mem_filter.1 h1).1)
      (Finset.mem_range.1 (Finset.mem_filter.1 h1').1) (h2.trans h2'.symm)
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  exact Fin.sum_univ_two fun k : Fin 2 => (Lk a b c r D g i k (v : G ⧸ D)).card

omit xb xc E in
/-- A set of numbers without neighbours. -/
lemma card_gap {S : Finset ℕ} {N : ℕ} (h : S ⊆ Finset.Icc 1 N) (h' : ∀ l ∈ S, l + 1 ∉ S) :
    2 * S.card ≤ N + 1 := by
  have h1 : Disjoint S (S.image (· + 1)) := Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', h2, rfl⟩ := Finset.mem_image.1 hl'
    exact h' l' h2 hl
  have h2 : S ∪ S.image (· + 1) ⊆ Finset.Icc 1 (N + 1) := by
    intro l hl
    rcases Finset.mem_union.1 hl with hl | hl
    · have := Finset.mem_Icc.1 (h hl); exact Finset.mem_Icc.2 (by omega)
    · obtain ⟨l', h2, rfl⟩ := Finset.mem_image.1 hl
      have := Finset.mem_Icc.1 (h h2); exact Finset.mem_Icc.2 (by omega)
  have h3 := Finset.card_le_card h2
  rw [Finset.card_union_of_disjoint h1, Finset.card_image_of_injective _ (add_left_injective 1),
    Nat.card_Icc] at h3
  omega

include xa

/-- **At least about half of the hexagons at a point are not over a band.** -/
theorem half [Finite G] {v : G} (nP : ∀ k, (g k : G ⧸ D) ≠ v) :
    2 * (Nn a b c D g i v).card ≤ orderOf (c * b) := by
  have h1 := card_Nn H xb xc E R nP
  have w0 := R.wide 0
  have w1 := R.wide 1
  have sub : ∀ k, Lk a b c r D g i k (v : G ⧸ D) ⊆ Finset.Icc 1 (i k) := fun k =>
    Finset.filter_subset _ _
  set t := a * b * r * b * a with ht
  by_cases hu : t⁻¹ * (c * b) * t ∈ D
  swap
  · have h2 : ∀ k, 2 * (Lk a b c r D g i k (v : G ⧸ D)).card ≤ i k + 1 := fun k => by
      refine card_gap H R (sub k) fun l hl hl' => hu ?_
      have h3 := (Finset.mem_filter.1 hl).2.trans (Finset.mem_filter.1 hl').2.symm
      have h4 := QuotientGroup.eq.1 h3
      rw [pow_succ] at h4
      convert h4 using 1
      rw [ht]; group
    have := h2 0
    have := h2 1
    omega
  -- all numbers or none
  have hrot : ∀ l : ℕ, t⁻¹ * (c * b) ^ l * t ∈ D := fun l => by
    have h2 := D.pow_mem hu l
    have h3 := _root_.conj_pow (i := l) (a := t⁻¹) (b := c * b)
    rw [inv_inv] at h3
    rwa [h3] at h2
  have hall : ∀ k l, l ∈ Lk a b c r D g i k (v : G ⧸ D) → ((g k * t : G) : G ⧸ D) = v := by
    intro k l hl
    rw [← (Finset.mem_filter.1 hl).2, QuotientGroup.eq]
    convert hrot l using 1
    rw [ht]; group
  have hs : (c * b) ≠ 1 := fun h => by
    rw [h, orderOf_one] at w0; omega
  by_cases e0 : (Lk a b c r D g i 0 (v : G ⧸ D)).card = 0
  · have := Finset.card_le_card (sub 1)
    rw [Nat.card_Icc] at this
    omega
  by_cases e1 : (Lk a b c r D g i 1 (v : G ⧸ D)).card = 0
  · have := Finset.card_le_card (sub 0)
    rw [Nat.card_Icc] at this
    omega
  exfalso
  obtain ⟨l0, k0⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero e0)
  obtain ⟨l1, k1⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero e1)
  have h2 := QuotientGroup.eq.1 ((hall 0 l0 k0).trans (hall 1 l1 k1).symm)
  -- `y s y⁻¹` is `s` or its inverse for `y` in `D`
  have cD : ∀ y ∈ D, ∀ z : ℤ, ∃ w : ℤ, (w = z ∨ w = -z) ∧ y * (c * b) ^ z * y⁻¹ = (c * b) ^ w := by
    intro y hy z
    obtain ⟨q, h | h⟩ := E.form H hy
    · refine ⟨z, Or.inl rfl, ?_⟩
      rw [h, ← zpow_neg, ← zpow_add, ← zpow_add]; congr 1; ring
    · refine ⟨-z, Or.inr rfl, ?_⟩
      have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left E.sq
      rw [h, mul_inv_rev, ir, show (c * b) ^ q * r * (c * b) ^ z * (r * ((c * b) ^ q)⁻¹) =
        (c * b) ^ q * (r * (c * b) ^ z * r) * ((c * b) ^ q)⁻¹ by simp only [mul_assoc], E.conj H,
        ← zpow_neg, ← zpow_add, ← zpow_add]
      congr 1; ring
  obtain ⟨z, hz⟩ : ∃ z : ℤ, t⁻¹ * (c * b) * t = (c * b) ^ z := by
    obtain ⟨q, h | h⟩ := E.form H hu
    · exact ⟨q, h⟩
    · have := congrArg χ h
      have sg : ∀ z : ℤ, χ ((c * b) ^ z) = 1 := fun z => by rw [map_zpow, map_mul, xb, xc]; simp
      rw [map_mul χ _ t, map_mul χ t⁻¹, map_inv, map_mul χ _ r, sg, E.sg, mul_right_comm,
        inv_mul_cancel, map_mul χ c b, xb, xc] at this
      exact absurd this (by decide)
  -- the element that takes `P_0` to `P_1` normalises the rotations
  set d := (g 0 * t)⁻¹ * (g 1 * t) with hd
  have hy : (g 0)⁻¹ * g 1 = t * d * t⁻¹ := by rw [hd]; group
  have h3 : ∃ w : ℤ, (w = 1 ∨ w = -1) ∧
      (g 0)⁻¹ * g 1 * (c * b) * ((g 0)⁻¹ * g 1)⁻¹ = (c * b) ^ w := by
    obtain ⟨w, hw, h4⟩ := cD d h2 z
    have h5 : (c * b) = t * (c * b) ^ z * t⁻¹ := by rw [← hz]; group
    have h6 : t * (c * b) ^ w * t⁻¹ = (g 0)⁻¹ * g 1 * (c * b) * ((g 0)⁻¹ * g 1)⁻¹ := by
      rw [← h4, ← hz, hy]; group
    rcases hw with rfl | rfl
    · exact ⟨1, Or.inl rfl, by rw [← h6, zpow_one]; exact h5.symm⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [← h6, zpow_neg, zpow_neg, zpow_one]
      nth_rw 2 [h5]; group
  obtain ⟨w, hw, h3⟩ := h3
  obtain ⟨y, y1, y2⟩ := adj_P H R 0
  have d1 := QuotientGroup.eq.1 y1.symm
  have d2 := QuotientGroup.eq.1 y2
  rw [zero_add] at d2
  set d1' := (g 0)⁻¹ * y with hd1
  set d2' := (y * a)⁻¹ * g 1 with hd2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h4 : (g 0)⁻¹ * g 1 = d1' * a * d2' := by rw [hd1, hd2]; group
  obtain ⟨w2, hw2, h5⟩ := cD d2' d2 1
  rw [zpow_one] at h5
  have h6 : a * (c * b) ^ w2 * a = d1'⁻¹ * (c * b) ^ w * d1' := by
    rw [← h3, h4, ← h5]
    simp only [mul_inv_rev, ia]; group
  have h7 := E.rot H xa xb xc w2 (by
    rw [h6]
    exact D.mul_mem (D.mul_mem (D.inv_mem d1) (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _)) d1)
  rcases hw2 with rfl | rfl
  · exact hs (by simpa using h7)
  · rw [zpow_neg, inv_eq_one, zpow_one] at h7
    exact hs h7

end

end ReflDense
