import ForestSteps.LemmaK

/-! The corollary of Lemma K: the points outside the loop are connected by triples that avoid it. -/

open Finset ShortestLoop

namespace ForestSteps

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

open HardCase (turn loopPoints loopGroup tri outGraph Pts)

local notation "T0" => Subgroup.zpowers (turn a b c)
set_option quotPrecheck false in
local notation "D₀" => Subgroup.closure ({b, c} : Set G)

/-- The elements of `⟨a, c⟩`. -/
lemma dihedral [Finite G] (P : Odd3 a b c χ) {x : G} (hx : x ∈ Subgroup.closure ({a, c} : Set G)) :
    ∃ i : ℕ, x = (a * c) ^ i ∨ x = (a * c) ^ i * a := by
  have hs : ∀ y ∈ ({a, c} : Set G), ∀ x, (∃ i : ℕ, x = (a * c) ^ i ∨ x = (a * c) ^ i * a) →
      ∃ i : ℕ, x * y = (a * c) ^ i ∨ x * y = (a * c) ^ i * a := by
    rintro y (rfl | rfl) x ⟨i, rfl | rfl⟩
    · exact ⟨i, Or.inr rfl⟩
    · exact ⟨i, Or.inl (aa P _)⟩
    · refine ⟨i + (orderOf (a * y) - 1), Or.inr ?_⟩
      have h1 : (a * y) ^ i = (a * y) ^ (i + (orderOf (a * y) - 1)) * a * y := by
        rw [mul_assoc, ← pow_succ, add_assoc, Nat.sub_add_cancel (orderOf_pos _), pow_add,
          pow_orderOf_eq_one, mul_one]
      rw [h1, cc P]
    · exact ⟨i + 1, Or.inl (by rw [pow_succ, mul_assoc])⟩
  have hinv : ∀ y ∈ ({a, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left P.a2, inv_eq_of_mul_eq_one_left P.c2]
  induction hx using Subgroup.closure_induction_right with
  | one => exact ⟨0, Or.inl (pow_zero _).symm⟩
  | mul_right x hx y hy ih => exact hs y hy x ih
  | mul_inv_cancel x hx y hy ih => rw [hinv y hy]; exact hs y hy x ih

/-- The elements of `⟨a, b⟩`. -/
lemma six (P : Odd3 a b c χ) (hbr : b * a * b = a * b * a) {x : G}
    (hx : x ∈ Subgroup.closure ({a, b} : Set G)) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨ x = a * b * a := by
  have hs : ∀ y ∈ ({a, b} : Set G), ∀ x,
      (x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨ x = a * b * a) →
      (x * y = 1 ∨ x * y = a ∨ x * y = b ∨ x * y = a * b ∨ x * y = b * a ∨ x * y = a * b * a) := by
    rintro y (rfl | rfl) x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · left; exact P.a2
    · simp
    · simp
    · right; right; left; exact aa P _
    · right; right; right; left; exact aa P _
    · simp
    · simp
    · left; exact P.b2
    · right; left; exact bb P _
    · right; right; right; right; right; exact hbr
    · right; right; right; right; left; rw [← hbr]; exact bb P _
  have hinv : ∀ y ∈ ({a, b} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left P.a2, inv_eq_of_mul_eq_one_left P.b2]
  induction hx using Subgroup.closure_induction_right with
  | one => exact Or.inl rfl
  | mul_right x hx y hy ih => exact hs y hy x ih
  | mul_inv_cancel x hx y hy ih => rw [hinv y hy]; exact hs y hy x ih

section
variable [Fintype G] (P : Odd3 a b c χ) (H : Dist a b c) (O : OddOrders a b c)
include P H O

/-- **Corollary of Lemma K.** `|ab| = 3`, and `|ac|`, `|bc|` are odd. The set `Z` contains the points
of the loop. Only the ring triples `tⁱ⟨a, b⟩` have more than one point in `Z`, and along each
`⟨a, c⟩`-coset the points outside `Z` are a nonempty set of consecutive points. Then the points
outside `Z` are connected by triples. -/
theorem outside_connected (h3 : (a * b) ^ 3 = 1) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (Z : Finset (G ⧸ D₀))
    (hring : ∀ g, (∃ p ∈ tri a b D₀ g, ∃ q ∈ tri a b D₀ g, p ≠ q ∧ p ∈ Z ∧ q ∈ Z) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure ({a, b} : Set G))
    (hcons : ∀ g : G, ∃ j n : ℕ, 0 < n ∧ ∀ i < orderOf (a * c),
      (((g * (a * c) ^ (j + i) : G) : G ⧸ D₀) ∉ Z ↔ i < n)) :
    (outGraph a b D₀ Z).Preconnected := by
  classical
  have hb : b ∈ D₀ := Subgroup.subset_closure (by simp)
  have hc : c ∈ D₀ := Subgroup.subset_closure (by simp)
  have hbr : b * a * b = a * b * a := by
    have e : a * b * a * (b * a * b) = 1 := by
      rw [← h3, pow_succ, pow_two]; simp only [mul_assoc]
    have e2 : a * b * a * (a * b * a) = 1 := by
      simp only [← mul_assoc]; rw [aa P, bb P, P.a2]
    exact mul_left_cancel (e.trans e2.symm)
  have K : Pts a b c D₀ := ⟨⟨P.a2, P.b2, hbr.symm, hb⟩, P.c2, rfl, hgen, fun h =>
    H.x3 1 (one_mem _) (by rwa [one_mul])⟩
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D₀) = g := fun g => QuotientGroup.mk_mul_of_mem g hc
  let κ : {p // p ∉ Z} → (outGraph a b D₀ Z).ConnectedComponent :=
    (outGraph a b D₀ Z).connectedComponentMk
  have κtri : ∀ (g : G) (p q : {p // p ∉ Z}), p.1 ∈ tri a b D₀ g → q.1 ∈ tri a b D₀ g →
      κ p = κ q := by
    intro g p q hp hq
    by_cases h : p = q
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.eq.2
        (SimpleGraph.Adj.reachable ⟨h, g, hp, hq⟩)
  have hl := orderOf_pos (a * c)
  choose j n hn hout using fun q : G ⧸ Subgroup.closure ({a, c} : Set G) => hcons q.out
  let pt : ∀ (_ : G ⧸ Subgroup.closure ({a, c} : Set G)) (_ : ℕ), G := fun q i =>
    q.out * (a * c) ^ (j q + i)
  have h0 : ∀ q, ((pt q 0 : G) : G ⧸ D₀) ∉ Z := fun q => (hout q 0 hl).2 (hn q)
  let L : G ⧸ Subgroup.closure ({a, c} : Set G) → (outGraph a b D₀ Z).ConnectedComponent :=
    fun q => κ ⟨_, h0 q⟩
  -- the value of `L` is the component of every point outside `Z` on the polygon
  have hL : ∀ (x : G) (hx : ((x : G) : G ⧸ D₀) ∉ Z), L x = κ ⟨_, hx⟩ := by
    intro x hx
    obtain ⟨q, hq⟩ : ∃ q : G ⧸ Subgroup.closure ({a, c} : Set G), q = (x : G ⧸ Subgroup.closure ({a, c} : Set G)) :=
      ⟨_, rfl⟩
    have hmem : q.out⁻¹ * x ∈ Subgroup.closure ({a, c} : Set G) :=
      QuotientGroup.eq.1 ((QuotientGroup.out_eq' q).trans hq)
    have hi : ∃ i : ℕ, ((x : G) : G ⧸ D₀) = (q.out * (a * c) ^ i : G) := by
      obtain ⟨i, h | h⟩ := dihedral P hmem
      · exact ⟨i, by rw [← h, mul_inv_cancel_left]⟩
      · refine ⟨i + 1, ?_⟩
        rw [pow_succ, ← mul_assoc, ← mul_assoc, pc, mul_assoc, ← h, mul_inv_cancel_left]
    obtain ⟨i, hi⟩ := hi
    -- shift the index into the right range
    have hs : ∃ s < orderOf (a * c), ((x : G) : G ⧸ D₀) = (pt q s : G) := by
      let N := orderOf (a * c)
      have hN : 0 < N := hl
      refine ⟨(i + N * j q - j q) % N, Nat.mod_lt _ hl, ?_⟩
      rw [hi]
      congr 2
      rw [← pow_mod_orderOf, ← pow_mod_orderOf (a * c) (j q + _)]
      congr 1
      show i % N = (j q + (i + N * j q - j q) % N) % N
      have h1 : j q ≤ N * j q := Nat.le_mul_of_pos_left _ hN
      rw [Nat.add_mod_mod, show j q + (i + N * j q - j q) = i + N * j q by omega,
        Nat.add_mul_mod_self_left]
    obtain ⟨s, hs, hxs⟩ := hs
    have key : ∀ s < orderOf (a * c), ∀ h : ((pt q s : G) : G ⧸ D₀) ∉ Z, L q = κ ⟨_, h⟩ := by
      intro s
      induction s with
      | zero => intro _ _; rfl
      | succ s ih =>
        intro hs h
        have h1 := (hout q (s + 1) hs).1 h
        have h2 : ((pt q s : G) : G ⧸ D₀) ∉ Z := (hout q s (by omega)).2 (by omega)
        rw [ih (by omega) h2]
        refine κtri (pt q s) _ _ (by simp [tri]) ?_
        have e : ((pt q (s + 1) : G) : G ⧸ D₀) = (pt q s * a : G) := by
          have : pt q (s + 1) = pt q s * a * c := by
            show q.out * (a * c) ^ (j q + (s + 1)) = q.out * (a * c) ^ (j q + s) * a * c
            rw [← add_assoc, pow_succ]; simp only [mul_assoc]
          rw [this, pc]
        show ((pt q (s + 1) : G) : G ⧸ D₀) ∈ _
        rw [e]; simp [tri]
    rw [← hq, key s hs (hxs ▸ hx)]
    congr 1; exact Subtype.ext hxs.symm
  have La : ∀ g : G, L (g * a : G) = L g := fun g => congrArg L (QuotientGroup.mk_mul_of_mem g
    (Subgroup.subset_closure (by simp)))
  have ttri : ∀ x ∈ Subgroup.closure ({a, b} : Set G), ∀ g, tri a b D₀ (g * x) = tri a b D₀ g := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy => rcases hy with rfl | rfl; exacts [K.tri_a, K.tri_b]
    | one => intro g; rw [mul_one]
    | mul x y _ _ hx hy => intro g; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro g; have := hx (g * x⁻¹); rwa [inv_mul_cancel_right, eq_comm] at this
  -- two arcs of the same triangle outside `W` lie on polygons with the same value
  have two : ∀ g g' : G, g⁻¹ * g' ∈ Subgroup.closure ({a, b} : Set G) → ¬ OnW a b c g →
      ¬ OnW a b c g' → L g = L g' := by
    intro g g' hgg h1 h2
    by_cases hr : ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure ({a, b} : Set G)
    · obtain ⟨i, hi⟩ := hr
      have hi' : (turn a b c ^ i)⁻¹ * g' ∈ Subgroup.closure ({a, b} : Set G) := by
        have := mul_mem hi hgg; rwa [mul_assoc, mul_inv_cancel_left] at this
      have hT : turn a b c ^ i ∈ T0 := pow_mem (Subgroup.mem_zpowers _) i
      have only : ∀ g : G, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure ({a, b} : Set G) →
          ¬ OnW a b c g → L g = L (turn a b c ^ i * b : G) := by
        intro g hi h1
        obtain ⟨w, hw⟩ : ∃ w, w = (turn a b c ^ i)⁻¹ * g := ⟨_, rfl⟩
        have hg : g = turn a b c ^ i * w := by rw [hw, mul_inv_cancel_left]
        rw [← hw] at hi
        subst hg
        rw [onW_iff P] at h1
        rcases six P hbr hi with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (Or.inl (by rwa [mul_one])) h1
        · exact absurd (Or.inr (Or.inr (Or.inl (by rwa [aa P])))) h1
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inr (by rwa [← mul_assoc, bb P, aa P])))) h1
        · rw [← mul_assoc, La]
        · exact absurd (Or.inr (Or.inl (by
            simp only [← mul_assoc]; rwa [aa P, bb P, aa P]))) h1
      rw [only g hi h1, only g' hi' h2]
    · have hone : ∀ p ∈ tri a b D₀ g, ∀ q ∈ tri a b D₀ g, p ≠ q → p ∈ Z → q ∉ Z :=
        fun p hp q hq hne h h' => hr (hring g ⟨p, hp, q, hq, hne, h, h'⟩)
      have ht : tri a b D₀ g' = tri a b D₀ g := by
        have := ttri _ hgg g; rwa [mul_inv_cancel_left] at this
      -- each arc has an end outside `Z`
      have hend : ∀ x : G, tri a b D₀ x = tri a b D₀ g → ∃ y : G, ∃ hy : ((y : G) : G ⧸ D₀) ∉ Z,
          ((y : G) : G ⧸ D₀) ∈ tri a b D₀ g ∧ L x = κ ⟨_, hy⟩ := by
        intro x hx
        have m1 : ((x : G) : G ⧸ D₀) ∈ tri a b D₀ g := by rw [← hx]; simp [tri]
        have m2 : ((x * a : G) : G ⧸ D₀) ∈ tri a b D₀ g := by rw [← hx]; simp [tri]
        by_cases h : ((x : G) : G ⧸ D₀) ∈ Z
        · have h' := hone _ m1 _ m2 (K.ne1 x) h
          exact ⟨x * a, h', m2, by rw [← La]; exact hL _ h'⟩
        · exact ⟨x, h, m1, hL _ h⟩
      obtain ⟨y, hy, m, e⟩ := hend g rfl
      obtain ⟨y', hy', m', e'⟩ := hend g' ht
      rw [e, e']; exact κtri g _ _ m m'
  let T : G ⧸ Subgroup.closure ({a, b} : Set G) → (outGraph a b D₀ Z).ConnectedComponent := fun p =>
    if h : ∃ g : G, (g : G ⧸ Subgroup.closure ({a, b} : Set G)) = p ∧ ¬ OnW a b c g
    then L h.choose else L (1 : G)
  have hTL : ∀ g : G, g ∉ loopGroup a b c → g * a ∉ loopGroup a b c → T g = L g := by
    intro g h1 h2
    have hg : ¬ OnW a b c g := fun h => h.elim h1 h2
    have h : ∃ g' : G, (g' : G ⧸ Subgroup.closure ({a, b} : Set G)) = g ∧ ¬ OnW a b c g' := ⟨g, rfl, hg⟩
    simp only [T, dif_pos h]
    exact two _ _ (QuotientGroup.eq.1 h.choose_spec.1) h.choose_spec.2 hg
  obtain ⟨y, -, hy⟩ := lemma_K P H O T L hTL hgen
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
  refine SimpleGraph.ConnectedComponent.eq.1 (?_ : κ _ = κ _)
  exact (hL x hp).symm.trans ((hy _).trans ((hy _).symm.trans (hL z hq)))

/-- The same in terms of `f(B)`: some triple meets both `B` and the rest of the points outside `Z`. -/
theorem crossing (h3 : (a * b) ^ 3 = 1) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤)
    (Z : Finset (G ⧸ D₀))
    (hring : ∀ g, (∃ p ∈ tri a b D₀ g, ∃ q ∈ tri a b D₀ g, p ≠ q ∧ p ∈ Z ∧ q ∈ Z) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure ({a, b} : Set G))
    (hcons : ∀ g : G, ∃ j n : ℕ, 0 < n ∧ ∀ i < orderOf (a * c),
      (((g * (a * c) ^ (j + i) : G) : G ⧸ D₀) ∉ Z ↔ i < n))
    (B : Finset (G ⧸ D₀)) (hBZ : Disjoint B Z) (hB : B.Nonempty) (hB' : ∃ p, p ∉ B ∧ p ∉ Z) :
    ∃ g, (∃ p ∈ tri a b D₀ g, p ∈ B) ∧ ∃ p ∈ tri a b D₀ g, p ∉ B ∧ p ∉ Z := by
  obtain ⟨p, hp⟩ := hB
  obtain ⟨q, hq, hqZ⟩ := hB'
  have hpZ := disjoint_left.1 hBZ hp
  obtain ⟨w⟩ := outside_connected P H O h3 hgen Z hring hcons ⟨p, hpZ⟩ ⟨q, hqZ⟩
  have key : ∀ x y : {p // p ∉ Z}, (outGraph a b D₀ Z).Walk x y → x.1 ∈ B → y.1 ∉ B →
      ∃ g, (∃ p ∈ tri a b D₀ g, p ∈ B) ∧ ∃ p ∈ tri a b D₀ g, p ∉ B ∧ p ∉ Z := by
    intro x y w
    induction w with
    | nil => exact fun h h' => absurd h h'
    | @cons x v _ h _ ih =>
      intro hx hy
      by_cases hv : v.1 ∈ B
      · exact ih hv hy
      · obtain ⟨-, g, h1, h2⟩ := h
        exact ⟨g, ⟨_, h1, hx⟩, _, h2, hv, v.2⟩
  exact key _ _ w hp hq

end

end ForestSteps
