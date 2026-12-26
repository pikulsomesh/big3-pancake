import ShortestLoop.ThmQ

/-! Lemma R of `lovasz/SHORTEST_LOOP.md`: how a loop with distinct points runs through the
hexagons. Here `(ab)³ = 1`. -/

open Finset Equiv

namespace ShortestLoop

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The point of an element: its coset of `D = ⟨b, c⟩`. -/
abbrev Pt (b c : G) := G ⧸ Subgroup.closure {b, c}

/-- The points on a set of loops are distinct. -/
def DistinctPts (b c : G) (W : Perm G) : Prop :=
  ∀ g h, W g ≠ g → W h ≠ h → (g : Pt b c) = h → g = h

/-- The point `p` is on the loop. -/
def OnLoop (b c : G) (W : Perm G) (p : Pt b c) : Prop := ∃ g, W g ≠ g ∧ (g : Pt b c) = p

open Classical in
/-- Condition (Z1): no triple `gD, gaD, gbaD` has exactly two points on the loop. -/
def Z1 (a b c : G) (W : Perm G) : Prop :=
  ∀ g : G, (({(g : Pt b c), ((g * a : G) : Pt b c), ((g * b * a : G) : Pt b c)} :
    Finset (Pt b c)).filter (OnLoop b c W)).card ≠ 2

lemma moved (W : Perm G) {g : G} (h : W g ≠ g) : W (W g) ≠ W g := fun h' => h (W.injective h')

/-- **Lemma R, part 1.** Let `W` be a loop with distinct points that is not a single hexagon. From
any element of `W` at most two `a`-edges are used before the hexagon is left by a `c`-edge. In
particular each stretch of `W` inside one hexagon has one or two `a`-edges. -/
theorem lemma_R1 (P : Odd3 a b c χ) (h3 : orderOf (a * b) = 3) {W : Perm G}
    (hW : IsLoops a b c χ W) (hc : W.IsCycle) (hd : DistinctPts b c W)
    (hh : ¬ ∃ g, W g = g * a * b ∧ W (W g) = W g * a * b ∧ W (W (W g)) = g)
    {g : G} (hg : W g ≠ g) :
    W g = g * a * c ∨ (W g = g * a * b ∧ W (W g) = W g * a * c) := by
  rcases (hW g hg).2 with h1 | h1
  swap
  · exact Or.inl h1
  refine Or.inr ⟨h1, ?_⟩
  rcases (hW _ (moved W hg)).2 with h2 | h2
  swap
  · exact h2
  exfalso
  have e3 : a * b * a * b * a * b = 1 := by
    have := pow_orderOf_eq_one (a * b)
    rw [h3] at this
    simpa [pow_succ, mul_assoc] using this
  have e : W (W g) * a = g * b := by
    rw [h2, h1]
    calc g * a * b * a * b * a = g * (a * b * a * b * a * b) * b⁻¹ := by simp [mul_assoc]
      _ = g * b := by rw [e3, mul_one, inv_eq_of_mul_eq_one_left P.b2]
  rcases (hW _ (moved W (moved W hg))).2 with h4 | h4
  · exact hh ⟨g, h1, h2, by rw [h4, e, mul_assoc, P.b2, mul_one]⟩
  · rw [e] at h4
    have h5 := hd g _ hg (moved W (moved W (moved W hg))) (by
      rw [h4, QuotientGroup.eq, mul_assoc, inv_mul_cancel_left]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp)))
    rw [h4, mul_assoc] at h5
    have h6 : b * c = 1 := by simpa using h5.symm
    exact P.bc (by rw [← mul_one b, ← P.c2, ← mul_assoc, h6, one_mul])

/-- **Lemma R, part 2.** If (Z1) holds and the loop leaves the hexagon after one `a`-edge, from `g`
to `ga`, then the third point `gbaD` of the hexagon is on the loop too. -/
theorem lemma_R2 (P : Odd3 a b c χ) (haD : a ∉ Subgroup.closure {b, c}) {W : Perm G}
    (hz : Z1 a b c W) {g : G} (hg : W g ≠ g)
    (h1 : W g = g * a * c) : OnLoop b c W ((g * b * a : G) : Pt b c) := by
  classical
  by_contra h
  apply hz g
  have n1 : OnLoop b c W (g : Pt b c) := ⟨g, hg, rfl⟩
  have n2 : OnLoop b c W ((g * a : G) : Pt b c) := ⟨W g, moved W hg, by
    rw [h1, eq_comm, QuotientGroup.eq, inv_mul_cancel_left]
    exact Subgroup.subset_closure (by simp)⟩
  have ne : (g : Pt b c) ≠ ((g * a : G) : Pt b c) := fun h' => haD (by
    have := QuotientGroup.eq.1 h'; rwa [inv_mul_cancel_left] at this)
  rw [filter_insert, if_pos n1, filter_insert, if_pos n2, filter_singleton, if_neg h]
  exact card_pair ne

/-- If all stretches have two `a`-edges, the loop is `(abac)ᵏ` up to its starting place. -/
theorem all_two (P : Odd3 a b c χ) (h3 : orderOf (a * b) = 3) {W : Perm G}
    (hW : IsLoops a b c χ W) (hc : W.IsCycle) (hd : DistinctPts b c W)
    (hh : ¬ ∃ g, W g = g * a * b ∧ W (W g) = W g * a * b ∧ W (W (W g)) = g)
    (h2 : ∀ g, W g ≠ g → W g = g * a * c → W (W g) = W g * a * b) :
    ∃ g, W g ≠ g ∧ ∀ i : ℕ, (W ^ (2 * i)) g = g * (a * b * a * c) ^ i ∧
      (W ^ (2 * i + 1)) g = g * (a * b * a * c) ^ i * a * b := by
  obtain ⟨g₀, hg₀, -⟩ := id hc
  -- an element that is entered by a `c`-edge
  obtain ⟨x, hx, hx'⟩ : ∃ x, W x ≠ x ∧ W x = x * a * c := by
    rcases lemma_R1 P h3 hW hc hd hh hg₀ with h | h
    · exact ⟨g₀, hg₀, h⟩
    · exact ⟨W g₀, moved W hg₀, h.2⟩
  have step : ∀ y, W y ≠ y → W y = y * a * c → W (W (W y)) = W y * (a * b * a * c) ∧
      W (W (W y)) = W (W y) * a * c := by
    intro y hy h
    have h4 := h2 y hy h
    rcases lemma_R1 P h3 hW hc hd hh (moved W hy) with h5 | h5
    · rw [h4] at h5
      exact absurd (mul_left_cancel h5) P.bc
    · exact ⟨by rw [h5.2, h4]; simp only [mul_assoc], h5.2⟩
  refine ⟨W x, moved W hx, ?_⟩
  have key : ∀ i : ℕ, ∃ y, W y ≠ y ∧ W y = y * a * c ∧ (W ^ (2 * i)) (W x) = W y ∧
      W y = W x * (a * b * a * c) ^ i := by
    intro i
    induction i with
    | zero => exact ⟨x, hx, hx', by simp, by simp⟩
    | succ i ih =>
      obtain ⟨y, h4, h5, h6, h7⟩ := ih
      obtain ⟨s1, s2⟩ := step y h4 h5
      refine ⟨W (W y), moved W (moved W h4), s2, ?_, ?_⟩
      · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, pow_succ', pow_succ', Perm.mul_apply,
          Perm.mul_apply, h6]
      · rw [s1, h7, pow_succ]; simp only [mul_assoc]
  intro i
  obtain ⟨y, h4, h5, h6, h7⟩ := key i
  refine ⟨by rw [h6, h7], ?_⟩
  rw [pow_succ', Perm.mul_apply, h6, h2 y h4 h5, h7]

end ShortestLoop
