import ShortChains.Plane

/-! The curve of a closed chain of 4 hexagons, in both senses (`SHORT_CHAINS.md`, section 2 and
step 1 of Proposition 1). -/

namespace ShortChains

open HardCase PathTheorem OddOrders

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {L : ℕ}
  {g : ZMod L → G} {i : ZMod L → ℕ} {neg : ZMod L → Prop}

/-- A closed curve through `L` different points: it enters `P_k` at the in-vertex `g k` (number 0),
leaves it at the out-vertex number `2 (i k) + 1`, and goes to `P_{k+1}` directly or, if `neg k`,
over the third point of the hexagon. In the notation of the paper `α_k = i k + 1`. -/
structure Bas (a b c : G) (D : Subgroup G) (χ : G →* ℤˣ) (L : ℕ) (g : ZMod L → G)
    (i : ZMod L → ℕ) (neg : ZMod L → Prop) : Prop where
  pos : 0 < L
  sign : ∀ k, χ (g k) = 1
  turn : ∀ k, i k + 2 ≤ orderOf (c * b)
  next : ∀ k, ¬ neg k → g (k + 1) = nxt a b c g i k
  next' : ∀ k, neg k → g (k + 1) = nxt a b c g i k * b * a
  inj : ∀ k l, (g k : G ⧸ D) = g l → k = l

/-- The hexagon of the curve between `P_k` and `P_{k+1}`. -/
def hk (a b c : G) (g : ZMod L → G) (i : ZMod L → ℕ) (k : ZMod L) :
    G ⧸ Subgroup.closure {a, b} := hx a b (nxt a b c g i k)

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H

lemma hk_eq (k : ZMod L) : hk a b c g i k = hx a b (g k * (c * b) ^ (i k + 1)) := by
  rw [hk, nxt, hx_a H, hx_b H]

lemma hk_next (C : Bas a b c D χ L g i neg) (k : ZMod L) : hx a b (g (k + 1)) = hk a b c g i k := by
  by_cases h : neg k
  · rw [C.next' k h, hx_a H, hx_b H, hk]
  · rw [C.next k h, hk]

include xb xc

/-- The hexagons at one point have different numbers. -/
lemma hx_num {u : G} {j l : ℕ} (hj : j < orderOf (c * b)) (hl : l < orderOf (c * b))
    (h : hx a b (u * (c * b) ^ j) = hx a b (u * (c * b) ^ l)) : j = l := by
  rcases same H h (by rw [p_pow H, p_pow H]) with h1 | h1
  · exact (pow_inj hl hj h1).symm
  · have := congrArg χ h1
    rw [chi_pow xb xc, chi_b xb, chi_pow xb xc] at this
    rcases Int.units_eq_one_or (χ u) with h2 | h2 <;> rw [h2] at this <;>
      exact absurd this (by decide)

lemma hx_num0 {u : G} {j : ℕ} (hj : j < orderOf (c * b))
    (h : hx a b (u * (c * b) ^ j) = hx a b u) : j = 0 :=
  hx_num H xb xc hj (l := 0) (by omega) (by rw [h, pow_zero, mul_one])

omit xb xc

/-- **The other sense.** -/
theorem Bas.rev [Finite G] (xb : χ b = -1) (xc : χ c = -1) (C : Bas a b c D χ L g i neg) :
    Bas a b c D χ L (fun k => g (-k) * (c * b) ^ (i (-k) + 1))
      (fun k => orderOf (c * b) - 2 - i (-k)) (fun k => ¬ neg (-k - 1)) := by
  have hn : ∀ k, nxt a b c (fun k => g (-k) * (c * b) ^ (i (-k) + 1))
      (fun k => orderOf (c * b) - 2 - i (-k)) k = g (-k) * b * a := by
    intro k
    have := C.turn (-k)
    rw [nxt, mul_assoc (g (-k)), ← pow_add,
      show i (-k) + 1 + (orderOf (c * b) - 2 - i (-k) + 1) = orderOf (c * b) by omega,
      pow_orderOf_eq_one, mul_one]
  have e : ∀ k : ZMod L, -k - 1 + 1 = -k := fun k => by ring
  have e' : ∀ k : ZMod L, -(k + 1) = -k - 1 := fun k => by ring
  refine ⟨C.pos, fun k => by rw [chi_pow xb xc, C.sign], fun k => ?_, fun k hk => ?_,
    fun k hk => ?_, fun k l h => ?_⟩
  · have := C.turn (-k); omega
  · rw [not_not] at hk
    have := C.next' _ hk
    rw [e] at this
    rw [hn, this, e', nxt, H.aba, H.bb, H.aa, H.bb]
  · have := C.next _ hk
    rw [e] at this
    rw [hn, this, e', nxt, H.aba, H.bb, H.aa, H.bb]
  · rw [p_pow H, p_pow H] at h
    exact neg_injective (C.inj _ _ h)

end

section
variable {g : ZMod 4 → G} {i : ZMod 4 → ℕ} {neg : ZMod 4 → Prop}
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Lin (On a b D)) (C : Bas a b c D χ 4 g i neg)
include H xb xc C

lemma Bas.ch4 : Ch4 (On a b D) (fun k => (g k : G ⧸ D)) (hk a b c g i) := by
  refine ⟨C.inj, fun k => ⟨_, (hk_eq H k).symm, p_pow H _ _⟩, fun k => ⟨_, hk_next H C k, rfl⟩,
    fun k h => ?_⟩
  rw [← hk_next H C, hk_eq H] at h
  have := hx_num0 H xb xc (by have := C.turn (k + 1); omega) h.symm
  omega

lemma hk_prev (k : ZMod 4) : hk a b c g i (k + 3) = hx a b (g k) := by
  rw [← hk_next H C]; congr 2; exact (s1 k).2.2.2.2.2.2.2.2

lemma num_ne {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1) :
    hx a b (g k * (c * b) ^ j) ≠ hk a b c g i k ∧
      hx a b (g k * (c * b) ^ j) ≠ hk a b c g i (k + 3) := by
  constructor
  · rw [hk_eq H]
    exact fun h => hji (hx_num H xb xc hj (by have := C.turn k; omega) h)
  · rw [hk_prev H xb xc C]
    exact fun h => by have := hx_num0 H xb xc hj h; omega

lemma onP (k : ZMod 4) (j : ℕ) : On a b D (g k : G ⧸ D) (hx a b (g k * (c * b) ^ j)) :=
  ⟨_, rfl, p_pow H _ _⟩

include T

/-- The third points are not among the `P_k`. -/
lemma third {k l : ZMod 4} (hn : neg k) : ((nxt a b c g i k : G) : G ⧸ D) ≠ g l := by
  intro h
  have h1 : ((nxt a b c g i k : G) : G ⧸ D) ≠ g k := by
    rw [nxt]
    intro h
    refine H.ne1 (g k * (c * b) ^ (i k + 1) * b) ?_
    rw [h, H.pb, p_pow H]
  have h2 : On a b D ((nxt a b c g i k : G) : G ⧸ D) (hk a b c g i k) := ⟨_, rfl, rfl⟩
  rw [h] at h2
  rcases (C.ch4 H xb xc).on_iff T h2 with rfl | rfl
  · exact h1 h
  · rw [C.next' k hn] at h; exact H.ne2 _ h

omit T C xb xc in
/-- The points of a hexagon. -/
lemma On.nb (x : G) (s : Bool) : On a b D (nb a b x s : G) (hx a b x) := ⟨_, hx_nb H x s, rfl⟩

omit T C xb xc H in
/-- The points of the curve. -/
lemma onC_iff {p : G ⧸ D} : OnC a b c D g i neg p ↔
    (∃ k, p = g k) ∨ ∃ k, neg k ∧ p = (nxt a b c g i k : G) := Iff.rfl

/-- A hexagon at `P_k`, not on the chain, contains no other point of the curve. -/
lemma offC {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    {p : G ⧸ D} (hp : On a b D p (hx a b (g k * (c * b) ^ j))) (hpk : p ≠ g k) :
    ¬ OnC a b c D g i neg p := by
  obtain ⟨n1, n2⟩ := num_ne H xb xc C h0 hj hji
  have C4 := C.ch4 H xb xc
  rintro (⟨l, rfl⟩ | ⟨l, hl, rfl⟩)
  · exact hpk (by rw [C4.off T (onP H xb xc C k j) n1 n2 hp])
  · exact C4.offU T (u := ((nxt a b c g i l : G) : G ⧸ D)) (l := l)
      (fun j => third H xb xc T C hl) (onP H xb xc C k j) n1 n2 hp ⟨_, rfl, rfl⟩

lemma third' {k l : ZMod 4} (hk : neg k) (hl : neg l)
    (h : ((nxt a b c g i k : G) : G ⧸ D) = (nxt a b c g i l : G)) : k = l :=
  (C.ch4 H xb xc).uu T (u := ((nxt a b c g i k : G) : G ⧸ D)) (fun j => third H xb xc T C hk)
    ⟨_, rfl, rfl⟩ ⟨_, rfl, h.symm⟩

omit T C xb xc in
lemma nb_ne (x : G) (s : Bool) : ((nb a b x s : G) : G ⧸ D) ≠ x := by
  cases s
  · exact (H.ne1 x).symm
  · exact (H.ne2 x).symm

lemma nb_off {k : ZMod 4} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (s : Bool) : ¬ OnC a b c D g i neg (nb a b (g k * (c * b) ^ j) s : G) :=
  offC H xb xc T C h0 hj hji (On.nb H _ s) (by rw [← p_pow H (g k) j]; exact nb_ne H _ s)

/-- A hexagon at a third point `U_k`, not on the chain, contains no `P_l`. -/
lemma offU {k l : ZMod 4} (hkn : neg k) {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b))
    (hp : On a b D (g l : G ⧸ D) (hx a b (nxt a b c g i k * (c * b) ^ j))) : False := by
  have C4 := C.ch4 H xb xc
  have hu := fun j => third H xb xc T C (l := j) hkn
  have hue : On a b D ((nxt a b c g i k : G) : G ⧸ D)
      (hx a b (nxt a b c g i k * (c * b) ^ j)) := ⟨_, rfl, p_pow H _ _⟩
  have huk : On a b D ((nxt a b c g i k : G) : G ⧸ D) (hk a b c g i k) := ⟨_, rfl, rfl⟩
  have hne : hx a b (nxt a b c g i k * (c * b) ^ j) ≠ hk a b c g i k := fun h => by
    have := hx_num0 H xb xc hj h; omega
  by_cases h1 : hx a b (nxt a b c g i k * (c * b) ^ j) = hk a b c g i l
  · have := C4.uu T hu (h1 ▸ hue) huk
    exact hne (by rw [h1, this])
  by_cases h2 : hx a b (nxt a b c g i k * (c * b) ^ j) = hk a b c g i (l + 3)
  · have := C4.uu T hu (h2 ▸ hue) huk
    exact hne (by rw [h2, this])
  exact C4.offU T hu hp h1 h2 hue huk

end

/-! ### A chain from a relation -/

section
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
include H

/-- A relation of length 4 gives a closed chain. -/
lemma exists_steps {x₁ x₂ x₃ x₄ : G} (h1 : x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b)
    (h2 : x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) (h3 : x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b)
    (h4 : x₄ ∈ D ∧ x₄ ≠ 1 ∧ x₄ ≠ b) (h : a * x₁ * (a * x₂) * (a * x₃) * (a * x₄) = 1) :
    ∃ y : ZMod 4 → G, (∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1)) ∧
      ∀ k, hx a b (y k) ≠ hx a b (y (k + 1)) := by
  let y : ZMod 4 → G := ![x₄, x₄ * a * x₁, x₄ * a * x₁ * a * x₂, x₄ * a * x₁ * a * x₂ * a * x₃]
  let x : ZMod 4 → G := ![x₁, x₂, x₃, x₄]
  have hx' : ∀ k, x k ∈ D ∧ x k ≠ 1 ∧ x k ≠ b := by
    intro k
    fin_cases k
    exacts [h1, h2, h3, h4]
  have key : ∀ k, y (k + 1) = y k * a * x k := by
    intro k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · change x₄ = x₄ * a * x₁ * a * x₂ * a * x₃ * a * x₄
      have : x₄ * a * x₁ * a * x₂ * a * x₃ * a * x₄ =
        x₄ * (a * x₁ * (a * x₂) * (a * x₃) * (a * x₄)) := by simp only [mul_assoc]
      rw [this, h, mul_one]
  refine ⟨y, fun k => ?_, fun k h => ?_⟩
  · rw [key]; exact (QuotientGroup.mk_mul_of_mem _ (hx' k).1).symm
  · rw [key, ← hx_a H] at h
    rcases same H h (QuotientGroup.mk_mul_of_mem _ (hx' k).1).symm with h5 | h5
    · exact (hx' k).2.1 (mul_eq_left.1 h5)
    · exact (hx' k).2.2 (mul_left_cancel h5)

include xa xb xc

open Classical in
/-- The curve of the chain. -/
theorem exists_bas [Finite G] (T : Lin (On a b D)) {y : ZMod 4 → G}
    (adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1))
    (hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1))) :
    ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop), Bas a b c D χ 4 g i neg := by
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
        rw [h, mul_b_last H (g k), show orderOf (c * b) - 1 = j by omega]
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
    fun k l h => ?_⟩⟩
  · have h1 : χ (y k * a) = 1 := by rw [chi_a xa, u1 _ hk, neg_neg]
    rw [hn]; simp only [g, o, es, h1, hk, ite_true, ite_false]
  · have h1 : χ (y k * a) ≠ 1 := by rw [chi_a xa, hk]; decide
    rw [hnU k hk]; simp only [g, es, h1, ite_false]
    rw [← H.aba, H.aa]
  · rw [pg, pg] at h; exact pinj _ _ h

/-- **Step 1: the sense.** Either there is a step against the direction and a point `P_k` with an
untouched hexagon, or all steps are positive and nothing is exploded. -/
theorem exists_sense [Finite G] (T : Lin (On a b D)) {y : ZMod 4 → G}
    (adj : ∀ k, ((y k * a : G) : G ⧸ D) = y (k + 1))
    (hne : ∀ k, hx a b (y k) ≠ hx a b (y (k + 1))) (hm : 3 ≤ orderOf (c * b)) :
    ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop), Bas a b c D χ 4 g i neg ∧
      ((∃ k, neg k) ∧ (∃ k, i k + 3 ≤ orderOf (c * b)) ∨ (∀ k, ¬ neg k) ∧ ∀ k, i k = 0) := by
  obtain ⟨g, i, neg, C⟩ : ∃ (g : ZMod 4 → G) (i : ZMod 4 → ℕ) (neg : ZMod 4 → Prop),
      Bas a b c D χ 4 g i neg ∧ ∃ k, neg k := by
    obtain ⟨g, i, neg, C⟩ := exists_bas H xa xb xc T adj hne
    by_cases h : ∃ k, neg k
    · exact ⟨g, i, neg, C, h⟩
    · push Not at h
      exact ⟨_, _, _, C.rev H xb xc, 0, h _⟩
  obtain ⟨C, hk⟩ := C
  by_cases h : ∃ k, i k + 3 ≤ orderOf (c * b)
  · exact ⟨g, i, neg, C, Or.inl ⟨hk, h⟩⟩
  · push Not at h
    have h0 : ∀ k, orderOf (c * b) - 2 - i (-k) = 0 := fun k => by have := h (-k); omega
    refine ⟨_, _, _, C.rev H xb xc, ?_⟩
    by_cases h1 : ∃ k, ¬ neg (-k - 1)
    · exact Or.inl ⟨h1, 0, by rw [h0]; omega⟩
    · push Not at h1
      exact Or.inr ⟨fun k => not_not.2 (h1 k), h0⟩

end

end ShortChains
