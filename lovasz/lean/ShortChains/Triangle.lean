import ShortChains.Bags

/-! Closed chains of 3 hexagons: the curve, and the distance of the cuts at one point
(`SHORT_CHAINS.md`, Lemma 1 and Lemma 4 (ii)). -/

namespace ShortChains

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- Two points are on at most one hexagon. -/
def Two (a b : G) (D : Subgroup G) : Prop := ∀ {p q : G ⧸ D} {h h'}, p ≠ q → On a b D p h →
  On a b D q h → On a b D p h' → On a b D q h' → h = h'

/-- **The turns of the 3-chains are at least `τ`**: if `a x₁ a x₂ a x₃ = 1` with `xᵢ ∈ D \ {1, b}`,
then `x₁` is not `(cb)^j` or `(cb)^j b` with `|j| < τ`. (By rotation the same holds for `x₂`, `x₃`.) -/
def Turn (a b c : G) (D : Subgroup G) (τ : ℕ) : Prop :=
  ∀ x₁ x₂ x₃ : G, (x₁ ∈ D ∧ x₁ ≠ 1 ∧ x₁ ≠ b) → (x₂ ∈ D ∧ x₂ ≠ 1 ∧ x₂ ≠ b) →
    (x₃ ∈ D ∧ x₃ ≠ 1 ∧ x₃ ≠ b) → a * x₁ * (a * x₂) * (a * x₃) = 1 → ¬ Near b c τ x₁

lemma t3 (k l : ZMod 3) : l = k ∨ l = k + 1 ∨ l = k + 2 := by revert k l; decide

lemma t1 (k : ZMod 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 1 + 1 = k + 2 ∧
    k + 2 + 1 = k := by revert k; decide

section
variable (H : Pts a b c D)
include H

lemma two_of_noChain (hN : NoChain 2 a b D) : Two a b D := by
  intro p q h h' hpq h1 h2 h3 h4
  by_contra hne
  obtain ⟨x, rfl, x1, x2⟩ := flagOn H hpq h1 h2
  obtain ⟨y, rfl, y1, y2⟩ := flagOn H hpq.symm h4 h3
  refine hN [(x * a)⁻¹ * y, (y * a)⁻¹ * x] (by simp) (by simp) ?_ (by simp; group)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨letter H (x2.trans y1.symm) hne, letter H (y2.trans x1.symm) (Ne.symm hne)⟩

/-- The turn at the point of `u` and `u'` of a triangle with two sides through this point. -/
lemma turn_at {τ : ℕ} (hT : Turn a b c D τ) {u u' : G} {p q : G ⧸ D} {h}
    (hu : (u : G ⧸ D) = u') (h1 : hx a b u ≠ hx a b u') (hp : On a b D p (hx a b u))
    (hpu : p ≠ u) (hq : On a b D q (hx a b u')) (hqu : q ≠ u) (hpq : q ≠ p)
    (hq' : On a b D q h) (hp' : On a b D p h) (n1 : h ≠ hx a b u) (n2 : h ≠ hx a b u') :
    ¬ Near b c τ (u⁻¹ * u') := by
  obtain ⟨x, x1, x2, x3⟩ := flagOn H hpu hp ⟨u, rfl, rfl⟩
  obtain ⟨y, y1, y2, y3⟩ := flagOn H hqu.symm ⟨u', rfl, hu.symm⟩ hq
  obtain ⟨z, z1, z2, z3⟩ := flagOn H hpq hq' hp'
  intro hn
  refine hT _ _ _ (letter H (x := x) (y := y) (x3.trans y2.symm) (by rwa [x1, y1]))
    (letter H (x := y) (y := z) (y3.trans z2.symm) (by rw [y1, z1]; exact n2.symm))
    (letter H (x := z) (y := x) (z3.trans x2.symm) (by rwa [z1, x1])) (by group) ?_
  have e1 := same H (x := u) (y := x * a) (by rw [hx_a H, x1]) x3.symm
  have e2 := same H (x := u') (y := y) y1.symm (hu.symm.trans y2.symm)
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> rw [e1, e2]
  · exact hn
  · rw [← mul_assoc]; exact (Near.mul_b H).2 hn
  · rw [mul_inv_rev, ib, mul_assoc]; exact (Near.b_mul H).2 hn
  · rw [mul_inv_rev, ib, mul_assoc, ← mul_assoc u⁻¹]
    exact (Near.b_mul H).2 ((Near.mul_b H).2 hn)

end

section
variable {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop}
variable (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (T : Two a b D) (B : Bas a b c D χ 3 g i neg)
include H xb xc B

lemma on3 (k : ZMod 3) : On a b D (g k : G ⧸ D) (hk a b c g i k) :=
  ⟨_, (hk_eq H k).symm, p_pow H _ _⟩

lemma on3' (k : ZMod 3) : On a b D (g (k + 1) : G ⧸ D) (hk a b c g i k) := ⟨_, hk_next H B k, rfl⟩

lemma on3'' (k : ZMod 3) : On a b D (g k : G ⧸ D) (hk a b c g i (k + 2)) := by
  have := on3' H xb xc B (k + 2)
  rwa [(t1 k).2.2.2.2] at this

lemma onP3 (k : ZMod 3) (j : ℕ) : On a b D (g k : G ⧸ D) (hx a b (g k * (c * b) ^ j)) :=
  ⟨_, rfl, p_pow H _ _⟩

lemma hk_ne (k : ZMod 3) : hk a b c g i k ≠ hk a b c g i (k + 1) := by
  intro h
  rw [← hk_next H B, hk_eq H] at h
  have := hx_num0 H xb xc (by have := B.turn (k + 1); omega) h.symm
  omega

lemma hk_inj {k l : ZMod 3} (h : hk a b c g i k = hk a b c g i l) : k = l := by
  rcases t3 k l with rfl | rfl | rfl
  · rfl
  · exact absurd h (hk_ne H xb xc B _)
  · have := hk_ne H xb xc B (k + 2)
    rw [(t1 k).2.2.2.2] at this
    exact absurd h.symm this

/-- Two points of the chain are on a hexagon of the chain. -/
lemma join3 {k l : ZMod 3} (hkl : k ≠ l) :
    ∃ n, On a b D (g k : G ⧸ D) (hk a b c g i n) ∧ On a b D (g l : G ⧸ D) (hk a b c g i n) := by
  rcases t3 k l with rfl | rfl | rfl
  · exact absurd rfl hkl
  · exact ⟨k, on3 H xb xc B k, on3' H xb xc B k⟩
  · exact ⟨k + 2, on3'' H xb xc B k, on3 H xb xc B _⟩

lemma pne3 {k l : ZMod 3} (hkl : k ≠ l) : (g k : G ⧸ D) ≠ g l := fun h => hkl (B.inj _ _ h)

include T

lemma onhk {j k : ZMod 3} (h : On a b D (g j : G ⧸ D) (hk a b c g i k)) : j = k ∨ j = k + 1 := by
  rcases t3 k j with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · have h1 := on3' H xb xc B (k + 1)
    rw [(t1 k).2.2.2.1] at h1
    exact absurd (T (pne3 H xb xc B (t1 k).2.2.1) (on3' H xb xc B k) h (on3 H xb xc B _) h1)
      (hk_ne H xb xc B k)

lemma num3 {k : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (l : ZMod 3) : hx a b (g k * (c * b) ^ j) ≠ hk a b c g i l := by
  intro h
  have h1 := onP3 H xb xc B k j
  rw [h] at h1
  rcases onhk H xb xc T B h1 with rfl | rfl
  · rw [hk_eq H] at h
    exact hji (hx_num H xb xc hj (by have := B.turn k; omega) h)
  · rw [← hk_next H B] at h
    have := hx_num0 H xb xc hj h; omega

/-- A hexagon at `P_k` off the chain contains no other `P_l`. -/
lemma exP {k l : ZMod 3} {j : ℕ} (h0 : 0 < j) (hj : j < orderOf (c * b)) (hji : j ≠ i k + 1)
    (h : On a b D (g l : G ⧸ D) (hx a b (g k * (c * b) ^ j))) : l = k := by
  by_contra hne
  obtain ⟨n, h1, h2⟩ := join3 H xb xc B hne
  exact num3 H xb xc T B h0 hj hji n (T (pne3 H xb xc B hne) h (onP3 H xb xc B k j) h1 h2)

lemma third3 {k l : ZMod 3} (hn : neg k) : ((nxt a b c g i k : G) : G ⧸ D) ≠ g l := by
  intro h
  have h1 : ((nxt a b c g i k : G) : G ⧸ D) ≠ g k := by
    rw [nxt]
    intro h
    refine H.ne1 (g k * (c * b) ^ (i k + 1) * b) ?_
    rw [h, H.pb, p_pow H]
  have h2 : On a b D ((nxt a b c g i k : G) : G ⧸ D) (hk a b c g i k) := ⟨_, rfl, rfl⟩
  rw [h] at h2
  rcases onhk H xb xc T B h2 with rfl | rfl
  · exact h1 h
  · rw [B.next' k hn] at h; exact H.ne2 _ h

lemma Bas.cv3 : Cv a b c D χ 3 g i neg := by
  refine ⟨B, fun _ _ hk => third3 H xb xc T B hk, fun k j h0 hj s l h => ?_⟩
  have h1 := On.nb H (g k * (c * b) ^ j) s
  rw [h] at h1
  have t := B.turn k
  obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h1
  exact nb_ne H (g l * (c * b) ^ j) s (by rw [h, p_pow H])

/-- Exploded hexagons are different. -/
lemma ex_inj {k k' : ZMod 3} {j j' : ℕ} (h0 : 0 < j) (hj : j ≤ i k) (hj' : j' ≤ i k')
    (h : hx a b (g k * (c * b) ^ j) = hx a b (g k' * (c * b) ^ j')) : k = k' ∧ j = j' := by
  have t := B.turn k
  have h1 := onP3 H xb xc B k' j'
  rw [← h] at h1
  obtain rfl := exP H xb xc T B h0 (by omega) (by omega) h1
  exact ⟨rfl, hx_num H xb xc (by omega) (by omega) h⟩

omit T xb xc B in
/-- The hexagon of a cut edge: exploded, or on the chain at a third point. -/
lemma cut_hx {u : G} (h : Cut a b c g i neg u) :
    (∃ k j, 0 < j ∧ j ≤ i k ∧ hx a b u = hx a b (g k * (c * b) ^ j)) ∨
      ∃ l, neg l ∧ u = nxt a b c g i l := by
  rcases h with ⟨k, j, h0, hj, rfl | rfl⟩ | h
  · exact Or.inl ⟨k, j, h0, hj, by rw [hx_a H, hx_b H]⟩
  · exact Or.inl ⟨k, j, h0, hj, by rw [hx_b H, hx_a H]⟩
  · exact Or.inr h

include xa

/-- A cut edge is given by its point and its hexagon. -/
lemma cut_same {u v : G} (hu : Cut a b c g i neg u) (hv : Cut a b c g i neg v)
    (hp : (u : G ⧸ D) = v) (h : hx a b u = hx a b v) : u = v := by
  have C := B.cv3 H xb xc T
  have s : ∀ {u}, Cut a b c g i neg u → χ u = 1 := by
    rintro u (⟨k, j, -, -, rfl | rfl⟩ | ⟨k, -, rfl⟩) <;> simp [nxt, xa, xb, xc, B.sign]
  rcases same H h hp with h1 | h1
  · exact h1.symm
  · have := s hv
    rw [h1, chi_b xb, s hu] at this
    exact absurd this (by decide)

/-- **Lemma 4 (ii).** Two different cut edges at one point are at least `τ` apart. -/
theorem cut_near {τ : ℕ} (hT : Turn a b c D τ) {u v : G} (hu : Cut a b c g i neg u)
    (hv : Cut a b c g i neg v) (hp : (u : G ⧸ D) = v) (hne : u ≠ v) : ¬ Near b c τ (u⁻¹ * v) := by
  have C := B.cv3 H xb xc T
  have hh : hx a b u ≠ hx a b v := fun h => hne (cut_same H xa xb xc T B hu hv hp h)
  have nP := fun l => Cut.not_P H C hu l
  have nP' := fun l => Cut.not_P H C hv l
  have ou : On a b D (u : G ⧸ D) (hx a b u) := on_self H _
  have ov : On a b D (u : G ⧸ D) (hx a b v) := ⟨v, rfl, hp.symm⟩
  -- a band at `P_k` and the third point `U_l`
  have key : ∀ {k j l}, 0 < j → j ≤ i k → On a b D (u : G ⧸ D) (hx a b (g k * (c * b) ^ j)) →
      On a b D (u : G ⧸ D) (hk a b c g i l) → k = l + 2 := by
    intro k j l h0 hj h1 h2
    have t := B.turn k
    have h3 : ∀ {l'}, On a b D (g k : G ⧸ D) (hk a b c g i l') → l' ≠ l := by
      rintro l' h3 rfl
      exact num3 H xb xc T B h0 (by omega) (by omega) l'
        (T (nP k) h1 (onP3 H xb xc B k j) h2 h3)
    rcases t3 l k with rfl | rfl | rfl
    · exact absurd rfl (h3 (on3 H xb xc B _))
    · exact absurd rfl (h3 (on3' H xb xc B _))
    · rfl
  rcases cut_hx H hu with ⟨k, j, h0, hj, e⟩ | ⟨l, hl, e⟩ <;>
    rcases cut_hx H hv with ⟨k', j', h0', hj', e'⟩ | ⟨l', hl', e'⟩
  · have t := B.turn k
    have t' := B.turn k'
    have hkk : k' ≠ k := by
      rintro rfl
      have h5 := T (nP k') (e ▸ ou) (onP3 H xb xc B k' j) (e' ▸ ov) (onP3 H xb xc B k' j')
      exact hh (by rw [e, e', h5])
    obtain ⟨n, h1, h2⟩ := join3 H xb xc B hkk
    exact turn_at H hT hp hh (p := (g k : G ⧸ D)) (q := (g k' : G ⧸ D)) (h := hk a b c g i n)
      (by rw [e]; exact onP3 H xb xc B k j) (nP k).symm (by rw [e']; exact onP3 H xb xc B k' j')
      (nP k').symm (pne3 H xb xc B hkk) h1 h2
      (by rw [e]; exact (num3 H xb xc T B h0 (by omega) (by omega) n).symm)
      (by rw [e']; exact (num3 H xb xc T B h0' (by omega) (by omega) n).symm)
  · have t := B.turn k
    have e2 : hx a b v = hk a b c g i l' := by rw [e']; rfl
    obtain rfl := key h0 hj (e ▸ ou) (e2 ▸ ov)
    refine turn_at H hT hp hh (p := (g (l' + 2) : G ⧸ D)) (q := (g l' : G ⧸ D))
      (h := hk a b c g i (l' + 2))
      (by rw [e]; exact onP3 H xb xc B _ j) (nP _).symm (by rw [e2]; exact on3 H xb xc B l')
      (nP l').symm (pne3 H xb xc B (t1 l').2.1.symm) (on3'' H xb xc B _) (on3 H xb xc B _)
      (by rw [e]; exact (num3 H xb xc T B h0 (by omega) (by omega) _).symm)
      (by rw [e2]; exact fun h => (t1 l').2.1 (hk_inj H xb xc B h))
  · have t := B.turn k'
    have e2 : hx a b u = hk a b c g i l := by rw [e]; rfl
    obtain rfl := key h0' hj' (e' ▸ ov) (e2 ▸ ou)
    refine turn_at H hT hp hh (p := (g l : G ⧸ D)) (q := (g (l + 2) : G ⧸ D))
      (h := hk a b c g i (l + 2))
      (by rw [e2]; exact on3 H xb xc B _) (nP _).symm (by rw [e']; exact onP3 H xb xc B _ j')
      (nP _).symm (pne3 H xb xc B (t1 l).2.1) (on3 H xb xc B _) (on3'' H xb xc B _)
      (by rw [e2]; exact fun h => (t1 l).2.1 (hk_inj H xb xc B h))
      (by rw [e']; exact (num3 H xb xc T B h0' (by omega) (by omega) _).symm)
  · exfalso
    have e2 : hx a b u = hk a b c g i l := by rw [e]; rfl
    have e2' : hx a b v = hk a b c g i l' := by rw [e']; rfl
    refine hh ?_
    rw [e2] at ou
    rw [e2'] at ov
    rw [e2, e2']
    rcases t3 l l' with rfl | rfl | rfl
    · rfl
    · exact T (nP (l + 1)) ou (on3' H xb xc B l) ov (on3 H xb xc B _)
    · exact T (nP l) ou (on3 H xb xc B l) ov (on3'' H xb xc B _)

omit xa in
/-- The turns of the curve. -/
lemma turn3 [Finite G] {τ : ℕ} (hT : Turn a b c D τ) (k : ZMod 3) :
    τ ≤ i k + 1 ∧ i k + 1 + τ ≤ orderOf (c * b) := by
  have t := B.turn k
  have e1 : hx a b (g k) = hk a b c g i (k + 2) := by
    rw [← hk_next H B, (t1 k).2.2.2.2]
  have e2 := (hk_eq (g := g) (i := i) H k).symm
  have h1 : ¬ Near b c τ ((g k)⁻¹ * (g k * (c * b) ^ (i k + 1))) := by
    refine turn_at H hT (p := (g (k + 2) : G ⧸ D)) (q := (g (k + 1) : G ⧸ D))
      (h := hk a b c g i (k + 1)) (p_pow H _ _).symm (fun h => ?_)
      (by rw [e1]; exact on3 H xb xc B _) (pne3 H xb xc B (t1 k).2.1)
      (by rw [e2]; exact on3' H xb xc B _) (pne3 H xb xc B (t1 k).1)
      (pne3 H xb xc B (t1 k).2.2.1) (on3 H xb xc B _) ?_
      (by rw [e1]; exact fun h => (t1 k).2.2.1 (hk_inj H xb xc B h))
      (by rw [e2]; exact fun h => (t1 k).1 (hk_inj H xb xc B h))
    · have := hx_num0 H xb xc (by omega) h.symm; omega
    · have := on3' H xb xc B (k + 1)
      rwa [(t1 k).2.2.2.1] at this
  rw [inv_mul_cancel_left] at h1
  constructor
  · by_contra h
    exact h1 ⟨(i k + 1 : ℕ), by omega, Or.inl (zpow_natCast _ _).symm⟩
  · by_contra h
    refine h1 ⟨((i k + 1 : ℕ) : ℤ) - orderOf (c * b), by omega, Or.inl ?_⟩
    rw [zpow_sub, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, inv_one, mul_one]

end

end ShortChains
