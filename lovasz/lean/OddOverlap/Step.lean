import CoreLoop.Many

/-! Switching several lifts of one hexagon (`ODD_OVERLAP.md`, Lemma T and Corollary T').
Everything is in one group; the lifts are the hexagons of `ζ^i e`, `i < g`. -/

namespace OddOverlap

open TheoremD hiding Good Good.const Good.connected
open HardCase PathTheorem CoreLoop

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The 2-factor of `col` without the `b`-edges at the vertices in `C`. -/
def cutFac (a b c : G) (col : G → G) (C : Set G) : SimpleGraph G where
  Adj x y := (fac a b c col).Adj x y ∧ ¬ (y = x * b ∧ x ∈ C) ∧ ¬ (x = y * b ∧ y ∈ C)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- All vertices of the lifts `ζ^i e` of the hexagon of `e`. -/
def liftSet (a b ζ e : G) : Set G := {x | ∃ i : ℕ, x ∈ hexagon a b (ζ ^ i * e)}

/-- What Corollary T' needs. The lifts of the hexagon of `e` are untouched. The vertices `ζ^i e`,
`i < g`, lie on `g` different cycles, `g` odd. The other two edges of the lifts lie on other cycles,
and walking along these cycles one meets the lifts in the order `ζ^i, ζ^(i+1), …`. -/
structure Lifts (a b c : G) (col : G → G) (χ : G →* ℤˣ) (ζ e : G) (g : ℕ) : Prop where
  odd : Odd g
  le : g ≤ orderOf ζ
  sign : χ ζ = 1
  free : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), col x = a
  distinct : ∀ i < g, ∀ j < g, (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * e) → i = j
  ne₁ : ∀ i j : ℕ, ¬ (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * (e * a))
  ne₂ : ∀ i j : ℕ, ¬ (fac a b c col).Reachable (ζ ^ i * e) (ζ ^ j * (e * b * a))
  ne₃ : ∀ i j : ℕ, ¬ (fac a b c col).Reachable (ζ ^ i * (e * a)) (ζ ^ j * (e * b * a))
  arc₁ : ∀ i : ℕ, (cutFac a b c col (liftSet a b ζ e)).Reachable (ζ ^ i * (e * a))
    (ζ ^ (i + 1) * (e * a * b))
  arc₂ : ∀ i : ℕ, (cutFac a b c col (liftSet a b ζ e)).Reachable (ζ ^ i * (e * b * a * b))
    (ζ ^ (i + 1) * (e * b * a))

namespace Lifts
variable {col : G → G} {χ : G →* ℤˣ} {ζ e : G} {g : ℕ}

lemma mem_hex {i : ℕ} {x : G} (hx : x ∈ hexagon a b (ζ ^ i * e)) :
    x = ζ ^ i * e ∨ x = ζ ^ i * e * b ∨ x = ζ ^ i * (e * a) ∨ x = ζ ^ i * (e * a) * b ∨
      x = ζ ^ i * (e * b * a) ∨ x = ζ ^ i * (e * b * a) * b := by
  simpa only [mem_hexagon, mul_assoc] using hx

/-- The next index, cyclically. -/
def nx (g i : ℕ) : ℕ := if i + 1 < g then i + 1 else 0

lemma nx_lt {i : ℕ} (hi : i < g) : nx g i < g := by unfold nx; split_ifs <;> omega

/-- Going two steps on in a cycle of odd length reaches everything. -/
lemma two_steps {X : Type*} (R : Setoid X) (hg : Odd g) (f : ℕ → X)
    (h : ∀ i < g, R (f i) (f (nx g (nx g i)))) : ∀ i < g, R (f 0) (f i) := by
  obtain ⟨m, rfl⟩ := hg
  have h2 : ∀ i, i + 2 < 2 * m + 1 → R (f i) (f (i + 2)) := fun i hi => by
    have := h i (by omega)
    have e : nx (2 * m + 1) (nx (2 * m + 1) i) = i + 2 := by
      unfold nx; rw [ite_eq_left (show i + 1 < 2 * m + 1 by omega), ite_eq_left (by omega)]
    rwa [e] at this
  have he : ∀ k, 2 * k < 2 * m + 1 → R (f 0) (f (2 * k)) := by
    intro k
    induction k with
    | zero => exact fun _ => R.refl _
    | succ k ih => exact fun hk => R.trans (ih (by omega)) (h2 (2 * k) (by omega))
  have ho : ∀ k, 2 * k + 1 < 2 * m + 1 → R (f 0) (f (2 * k + 1)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h3 := h (2 * m) (by omega)
      have e : nx (2 * m + 1) (nx (2 * m + 1) (2 * m)) = 1 := by
        unfold nx; rw [ite_eq_right (show ¬ 2 * m + 1 < 2 * m + 1 by omega), ite_eq_left (by omega)]
      rw [e] at h3
      exact R.trans (he m (by omega)) h3
    | succ k ih => exact fun hk => R.trans (ih (by omega)) (h2 (2 * k + 1) (by omega))
  intro i hi
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  exacts [he k hi, ho k hi]

open Classical in
/-- **Lemma T / Corollary T'.** Switch the lifts `ζ^i e`, `i < g`. All old cycles stay connected, and
the `g` cycles and the two others are joined to one. -/
theorem switch [Finite G] (W : Lifts a b c col χ ζ e g) (H : Hex a b D) (I : Invs a b c)
    (h0 : Valid a b c col) (xb : χ b = -1) :
    ∃ col', Valid a b c col' ∧
      (∀ i < g, ∀ x ∈ hexagon a b (ζ ^ i * e), col' x = b) ∧
      (∀ x, (∀ i < g, x ∉ hexagon a b (ζ ^ i * e)) → col' x = col x) ∧
      (∀ x y, (fac a b c col).Reachable x y → (fac a b c col').Reachable x y) ∧
      (∀ i < g, (fac a b c col').Reachable e (ζ ^ i * e)) ∧
      (fac a b c col').Reachable e (e * a) ∧ (fac a b c col').Reachable e (e * b * a) := by
  set U : Set G := {x | ∃ i < g, x ∈ hexagon a b (ζ ^ i * e)} with hU
  have hUb : ∀ x ∈ U, x * b ∈ U := by
    rintro x ⟨i, hi, hx⟩
    refine ⟨i, hi, ?_⟩
    rw [mem_hexagon] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [H.bb, true_or, or_true]
  have hUa : ∀ x ∈ U, x * a ∈ U := fun x ⟨i, hi, hx⟩ => ⟨i, hi, hexagon_a H hx⟩
  have hU0 : ∀ x ∈ U, col x = a := fun x ⟨i, _, hx⟩ => W.free i x hx
  let col' : G → G := fun x => if x ∈ U then b else col x
  have hin : ∀ x ∈ U, col' x = b := fun x hx => by simp only [col', ite_eq_left hx]
  have hout : ∀ x, x ∉ U → col' x = col x := fun x hx => by simp only [col', ite_eq_right hx]
  have hv : Valid a b c col' := by
    intro x
    by_cases hx : x ∈ U
    · rw [hin x hx]; exact ⟨by simp, hin _ (hUb x hx)⟩
    · rw [hout x hx]
      refine ⟨(h0 x).1, ?_⟩
      by_cases hx' : x * col x ∈ U
      · exfalso
        have h3 := (h0 x).2
        rw [hU0 _ hx'] at h3
        have := hUa _ hx'
        rw [← h3, H.aa] at this
        exact hx this
      · rw [hout _ hx', (h0 x).2]
  set R := (fac a b c col').Reachable with hR
  have lost : ∀ x y, (fac a b c col).Adj x y → ¬ (fac a b c col').Adj x y → x ∈ U ∧ y = x * b := by
    intro x y h hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff h
    have h4 : s = col' x := by
      by_contra h; exact hn (I.adj hv hs x h)
    by_cases hx : x ∈ U
    · rw [hin x hx] at h4; exact ⟨hx, by rw [h4]⟩
    · rw [hout x hx] at h4; exact absurd h4 h3
  have b0 : ∀ i : ℕ, ∀ x ∈ hexagon a b (ζ ^ i * e), (fac a b c col).Reachable x (x * b) :=
    fun i x hx => (I.adj h0 (by simp) x (by rw [W.free i x hx]; exact I.ab.symm)).reachable
  have m1 : ∀ i : ℕ, ζ ^ i * (e * a) ∈ hexagon a b (ζ ^ i * e) := fun i =>
    mem_hexagon.2 (by simp [mul_assoc])
  have m2 : ∀ i : ℕ, ζ ^ i * (e * b * a) ∈ hexagon a b (ζ ^ i * e) := fun i =>
    mem_hexagon.2 (by simp [mul_assoc])
  have m0 : ∀ i : ℕ, ζ ^ i * e ∈ hexagon a b (ζ ^ i * e) := fun i => mem_hexagon_self _
  have cut : ∀ x y, (cutFac a b c col (liftSet a b ζ e)).Reachable x y → R x y := by
    rintro x y ⟨w⟩
    induction w with
    | nil => exact .refl _
    | cons h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_contra hn
      obtain ⟨⟨i, _, h1⟩, h2⟩ := lost _ _ h.1 fun h => hn h.reachable
      exact h.2.1 ⟨h2, i, h1⟩
  have ra : ∀ x ∈ U, R x (x * a) := fun x hx =>
    (I.adj hv (by simp) x (by rw [hin x hx]; exact I.ab)).reachable
  have hinj : ∀ i < orderOf ζ, ∀ j < orderOf ζ, ∀ y : G, ζ ^ i * y = ζ ^ j * y → i = j :=
    fun i hi j hj y h => pow_injOn_Iio_orderOf hi hj (mul_right_cancel h)
  have par : ∀ i j : ℕ, ∀ y : G, ζ ^ i * y ≠ ζ ^ j * y * b := by
    intro i j y h
    have := congrArg χ h
    simp only [map_mul, map_pow, W.sign, one_pow, xb, one_mul, mul_neg, mul_one] at this
    rcases Int.units_eq_one_or (χ y) with h | h <;> rw [h] at this <;> exact absurd this (by decide)
  have n1 : ∀ j, g ≤ j → j < orderOf ζ → ζ ^ j * (e * a) * b ∉ U := by
    rintro j hj hj' ⟨i, hi, hx⟩
    have k1 := (b0 j _ (m1 j)).symm
    rcases mem_hex hx with h | h | h | h | h | h
    · rw [h] at k1; exact W.ne₁ i j k1
    · exact W.ne₁ i j (by rw [mul_right_cancel h])
    · exact par _ _ _ h.symm
    · have := hinj j hj' i (by have := W.le; omega) _ (mul_right_cancel h); omega
    · rw [h] at k1; exact W.ne₃ j i k1.symm
    · exact W.ne₃ j i (by rw [mul_right_cancel h])
  have n2 : ∀ j, g ≤ j → j < orderOf ζ → ζ ^ j * (e * b * a) ∉ U := by
    rintro j hj hj' ⟨i, hi, hx⟩
    rcases mem_hex hx with h | h | h | h | h | h
    · exact W.ne₂ i j (by rw [h])
    · refine W.ne₂ i j ?_
      rw [h]; exact b0 i _ (m0 i)
    · exact W.ne₃ i j (by rw [h])
    · refine W.ne₃ i j ?_
      rw [h]; exact b0 i _ (m1 i)
    · have := hinj j hj' i (by have := W.le; omega) _ h; omega
    · exact par _ _ _ h
  have cross : ∀ x, x ∉ U → col x = a → R x (x * b) := fun x hx h =>
    (I.adj hv (by simp) x (by rw [hout x hx, h]; exact I.ab.symm)).reachable
  -- the arcs from one switched lift to the next
  have go : ∀ y : G, (∀ i : ℕ, R (ζ ^ i * y) (ζ ^ (i + 1) * (y * b))) →
      (∀ j, g ≤ j → j < orderOf ζ → R (ζ ^ j * (y * b)) (ζ ^ j * y)) →
      ∀ i < g, R (ζ ^ i * y) (ζ ^ nx g i * (y * b)) := by
    intro y h1 h2 i hi
    unfold nx
    split_ifs with h
    · exact h1 i
    have key : ∀ k, g + k ≤ orderOf ζ → R (ζ ^ i * y) (ζ ^ (g + k) * (y * b)) := by
      intro k
      induction k with
      | zero =>
        intro _
        have := h1 i
        rwa [show i + 1 = g + 0 by omega] at this
      | succ k ih =>
        exact fun hk => ((ih (by omega)).trans (h2 _ (by omega) (by omega))).trans (h1 (g + k))
    have := key (orderOf ζ - g) (by have := W.le; omega)
    rwa [Nat.add_sub_cancel' W.le, pow_orderOf_eq_one, ← pow_zero ζ] at this
  have go1 := go (e * a) (fun i => cut _ _ (W.arc₁ i)) fun j hj hj' => by
    have h1 := n1 j hj hj'
    have h2 := cross _ h1 (W.free j _ (mem_hexagon.2 (by simp [mul_assoc])))
    rwa [H.bb, mul_assoc] at h2
  have go2 := go (e * b * a * b) (fun i => by rw [H.bb]; exact cut _ _ (W.arc₂ i)) fun j hj hj' => by
    have h1 := n2 j hj hj'
    have h2 := cross _ h1 (W.free j _ (m2 j))
    rw [H.bb]; rwa [mul_assoc (ζ ^ j)] at h2
  -- the cycle of `ζ^i e` loses only one edge
  have goC : ∀ i < g, R (ζ ^ i * e) (ζ ^ i * e * b) := by
    intro i hi
    have hadj : (fac a b c col).Adj (ζ ^ i * e) (ζ ^ i * e * b) :=
      I.adj h0 (by simp) _ (by rw [W.free i _ (m0 i)]; exact I.ab.symm)
    obtain ⟨w⟩ := (I.isCycles h0).reachable_deleteEdges hadj
    have key : ∀ x y, ((fac a b c col).deleteEdges {s(ζ ^ i * e, ζ ^ i * e * b)}).Walk x y →
        (fac a b c col).Reachable (ζ ^ i * e) x → R x y := by
      intro x y w
      induction w with
      | nil => exact fun _ => .refl _
      | @cons x z y h _ ih =>
        intro hx
        rw [SimpleGraph.deleteEdges_adj] at h
        refine SimpleGraph.Reachable.trans ?_ (ih (hx.trans h.1.reachable))
        by_contra hn
        obtain ⟨⟨j, hj, h1⟩, rfl⟩ := lost _ _ h.1 fun h => hn h.reachable
        have hb := b0 j _ (m0 j)
        rcases mem_hex h1 with rfl | rfl | rfl | rfl | rfl | rfl
        · obtain rfl := W.distinct i hi j hj hx
          exact h.2 rfl
        · obtain rfl := W.distinct i hi j hj (hx.trans hb.symm)
          exact h.2 (by rw [H.bb]; exact Sym2.eq_swap)
        · exact W.ne₁ i j hx
        · exact W.ne₁ i j (hx.trans (b0 j _ (m1 j)).symm)
        · exact W.ne₂ i j hx
        · exact W.ne₂ i j (hx.trans (b0 j _ (m2 j)).symm)
    exact key _ _ w (.refl _)
  have a1 : ∀ i < g, R (ζ ^ i * e) (ζ ^ i * (e * a)) := fun i hi => by
    have := ra _ ⟨i, hi, m0 i⟩; rwa [mul_assoc] at this
  have a2 : ∀ i < g, R (ζ ^ i * e * b) (ζ ^ i * (e * b * a)) := fun i hi => by
    have := ra _ (hUb _ ⟨i, hi, m0 i⟩); simpa only [mul_assoc] using this
  have a3 : ∀ i < g, R (ζ ^ i * (e * a * b)) (ζ ^ i * (e * b * a * b)) := fun i hi => by
    have := ra _ (hUb _ ⟨i, hi, m1 i⟩)
    rwa [mul_assoc (ζ ^ i) (e * a) b, mul_assoc (ζ ^ i) (e * a * b) a, H.aba] at this
  have hE : ∀ i < g, R e (ζ ^ i * e) := by
    have := two_steps (fac a b c col').reachableSetoid W.odd (fun i => ζ ^ i * e) (fun i hi => ?_)
    · intro i hi
      have h1 : R (ζ ^ 0 * e) (ζ ^ i * e) := this i hi
      rwa [pow_zero, one_mul] at h1
    · have h1 := nx_lt hi
      have h2 := nx_lt h1
      have h3 := go2 _ h1
      rw [H.bb] at h3
      exact ((a1 i hi).trans (go1 i hi)).trans ((a3 _ h1).trans (h3.trans
        ((a2 _ h2).symm.trans (goC _ h2).symm)))
  have hUE : ∀ x ∈ U, R e x := by
    rintro x ⟨i, hi, hx⟩
    have k0 := hE i hi
    have k1 := k0.trans (goC i hi)
    have k5 : R (ζ ^ i * (e * b * a * b)) (ζ ^ nx g i * (e * b * a)) := by
      have := go2 i hi; rwa [H.bb] at this
    have k6 := ((hE _ (nx_lt hi)).trans (goC _ (nx_lt hi))).trans (a2 _ (nx_lt hi))
    have k7 := k6.trans k5.symm
    rcases mem_hex hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact k0
    · exact k1
    · exact k0.trans (a1 i hi)
    · rw [mul_assoc]; exact k7.trans (a3 i hi).symm
    · exact k1.trans (a2 i hi)
    · rw [mul_assoc]; exact k7
  have hg0 : 0 < g := W.odd.pos
  refine ⟨col', hv, fun i hi x hx => hin x ⟨i, hi, hx⟩, fun x hx => hout x fun ⟨i, hi, h⟩ => hx i hi h,
    ?_, hE, hUE _ ⟨0, hg0, ?_⟩, hUE _ ⟨0, hg0, ?_⟩⟩
  · rintro x y ⟨w⟩
    induction w with
    | nil => exact .refl _
    | @cons x z y h _ ih =>
      refine SimpleGraph.Reachable.trans ?_ ih
      by_cases h' : (fac a b c col').Adj x z
      · exact h'.reachable
      · obtain ⟨h1, rfl⟩ := lost _ _ h h'
        exact (hUE _ h1).symm.trans (hUE _ (hUb _ h1))
  · simpa using m1 0
  · simpa using m2 0

end Lifts

end OddOverlap
