import HardCase.TheoremJ

/-! The gadget of `lovasz/HARD_CASE.md`, section 2: a closed walk `a x₁ a x₂ ⋯ a x_r` with every
`xᵢ ∈ {b, c}` that visits `r` different points is toggled in the 2-factor of all `b`- and
`c`-edges. The gadget of Theorem A in `CYCLES.md` is the case `xᵢ = c`. -/

namespace HardCase

open TheoremD hiding Good Good.const Good.connected

universe u

variable {G : Type u} [Group G] {a b c : G}

/-- The products `a x₀ a x₁ ⋯ a xₙ₋₁`. -/
def walk (a : G) (x : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => walk a x n * a * x n

/-- A closed walk `a x₀ ⋯ a x_{r-1} = 1` with every `xᵢ ∈ {b, c}` that visits `r` different
points (cosets of `D`). -/
structure ShortWalk (a b c : G) (D : Subgroup G) (r : ℕ) (x : ℕ → G) : Prop where
  letters : ∀ i, x i = b ∨ x i = c
  closed : walk a x r = 1
  distinct : ∀ i < r, ∀ j < r, ((walk a x i : G) : G ⧸ D) = (walk a x j : G) → i = j

/-- The points of the walk. -/
noncomputable def walkPoints (a : G) (D : Subgroup G) (r : ℕ) (x : ℕ → G) : Finset (G ⧸ D) := by
  classical exact (Finset.range r).image fun i => ((walk a x i : G) : G ⧸ D)

lemma mem_walkPoints {D : Subgroup G} {r : ℕ} {x : ℕ → G} {p : G ⧸ D} :
    p ∈ walkPoints a D r x ↔ ∃ i < r, p = (walk a x i : G) := by
  simp only [walkPoints, Finset.mem_image, Finset.mem_range, eq_comm]

namespace ShortWalk
variable {D : Subgroup G} {r : ℕ} {x : ℕ → G}

lemma card_points (W : ShortWalk a b c D r x) : (walkPoints a D r x).card = r := by
  classical
  rw [walkPoints, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact W.distinct i (by simpa using hi) j (by simpa using hj) h

variable (W : ShortWalk a b c D r x) (I : Invs a b c) (hb : b ∈ D) (hc : c ∈ D)
include W hb hc

lemma mem_D (i : ℕ) : x i ∈ D := by rcases W.letters i with h | h <;> rw [h] <;> assumption

/-- The point after step `i`, also at the end. -/
lemma point_succ (i : ℕ) : ((walk a x (i + 1) : G) : G ⧸ D) = (walk a x i * a : G) :=
  QuotientGroup.mk_mul_of_mem _ (W.mem_D hb hc i)

omit hb hc in
lemma distinct' (i j : ℕ) (hi : i < r) (hj : j < r)
    (h : ((walk a x (i + 1) : G) : G ⧸ D) = (walk a x (j + 1) : G)) : i = j := by
  have key : ∀ i < r, ∀ j < r, i + 1 = r → ((walk a x (i + 1) : G) : G ⧸ D) =
      (walk a x (j + 1) : G) → i = j := by
    intro i hi j hj h1 h
    by_cases h2 : j + 1 = r
    · omega
    · rw [h1, W.closed] at h
      have := W.distinct 0 (by omega) (j + 1) (by omega) h
      omega
  by_cases h1 : i + 1 = r
  · exact key i hi j hj h1 h
  by_cases h2 : j + 1 = r
  · exact (key j hj i hi h2 h.symm).symm
  · have := W.distinct (i + 1) (by omega) (j + 1) (by omega) h; omega

include I

/-- The gadget, with the edges it leaves out: `col g ≠ a` only at the two ends of the edge between
two steps `a`, and there `col g` is the letter of this edge. -/
theorem good_col [Finite G] (hD : D = Subgroup.closure {b, c}) :
    ∃ col, Good a b c (walkPoints a D r x : Set (G ⧸ D)) ∅ col ∧
      ∀ g, col g ≠ a → ∃ i < r, (g : G ⧸ D) = (walk a x (i + 1) : G) ∧ col g = x i := by
  classical
  -- the two ends of the removed edges
  let P : G → ℕ → Prop := fun g i => i < r ∧ (g = walk a x i * a ∨ g = walk a x (i + 1))
  have hxsq : ∀ i (g : G), g * x i * x i = g := fun i g => by
    rcases W.letters i with h | h <;> rw [h, mul_assoc] <;> simp [I.b2, I.c2]
  have hP : ∀ g i j, P g i → P g j → i = j := by
    have hp : ∀ g i, P g i → (g : G ⧸ D) = (walk a x (i + 1) : G) := by
      rintro g i ⟨-, rfl | rfl⟩
      · exact (W.point_succ hb hc i).symm
      · rfl
    intro g i j hi hj
    exact W.distinct' i j hi.1 hj.1 ((hp g i hi).symm.trans (hp g j hj))
  let col : G → G := fun g => if h : ∃ i, P g i then x h.choose else a
  have hcol : ∀ g i, P g i → col g = x i := fun g i h => by
    have h' : ∃ i, P g i := ⟨i, h⟩
    simp only [col, dite_eq_left h']
    rw [hP g _ _ h'.choose_spec h]
  have hcol' : ∀ g, (¬ ∃ i, P g i) → col g = a := fun g h => by simp only [col, dite_eq_right h]
  have hPx : ∀ g i, P g i → P (g * x i) i := by
    rintro g i ⟨hi, rfl | rfl⟩
    · exact ⟨hi, Or.inr rfl⟩
    · exact ⟨hi, Or.inl (by rw [walk, hxsq])⟩
  have hxa : ∀ i, x i ≠ a := fun i => by
    rcases W.letters i with h | h <;> rw [h]
    exacts [I.ab.symm, I.ac.symm]
  -- `ga` for an end `g` of a removed edge
  have hPa : ∀ g, (∃ i, P g i) → ∃ i, P (g * a) i := by
    rintro g ⟨i, hi, rfl | rfl⟩
    · rw [mul_assoc, I.a2, mul_one]
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨r - 1, by omega, Or.inr (by rw [Nat.sub_add_cancel (by omega), W.closed]; rfl)⟩
      · exact ⟨i - 1, by omega, Or.inr (by rw [Nat.sub_add_cancel h0])⟩
    · by_cases h : i + 1 = r
      · exact ⟨0, by omega, Or.inl (by rw [h, W.closed]; rfl)⟩
      · exact ⟨i + 1, by omega, Or.inl rfl⟩
  have hv : Valid a b c col := by
    intro g
    by_cases h : ∃ i, P g i
    · obtain ⟨i, hi⟩ := h
      rw [hcol g i hi]
      exact ⟨Or.inr (W.letters i), hcol _ i (hPx g i hi)⟩
    · rw [hcol' g h]
      refine ⟨Or.inl rfl, hcol' _ fun h' => h ?_⟩
      have := hPa _ h'
      rwa [mul_assoc, I.a2, mul_one] at this
  have hv0 := valid_const (a := a) (b := b) (c := c)
  have hmemP : ∀ g i, P g i → (g : G ⧸ D) ∈ walkPoints a D r x := by
    have h1 : ∀ i, i < r → ((walk a x (i + 1) : G) : G ⧸ D) ∈ walkPoints a D r x := fun i hi => by
      by_cases h : i + 1 = r
      · exact mem_walkPoints.2 ⟨0, by omega, by rw [h, W.closed]; rfl⟩
      · exact mem_walkPoints.2 ⟨i + 1, by omega, rfl⟩
    rintro g i ⟨hi, rfl | rfl⟩
    · rw [← W.point_succ hb hc i]; exact h1 i hi
    · exact h1 i hi
  -- a lost edge joins the two ends of a removed edge
  have hlost : ∀ u v, (fac a b c fun _ => a).Adj u v → ¬ (fac a b c col).Adj u v →
      ∃ i, P u i ∧ v = u * x i := by
    intro u v huv hn
    obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
    have h4 : s = col u := by
      by_contra h
      exact hn (I.adj hv hs u h)
    by_cases h : ∃ i, P u i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, hi, by rw [h4, hcol u i hi]⟩
    · rw [hcol' u h] at h4; exact absurd h4 h3
  have hreach : ∀ {u v}, (fac a b c fun _ => a).Reachable u v → (fac a b c col).Reachable u v := by
    intro u v
    refine reach_of_toggle (I.isCycles hv0) (fun g => (g : G ⧸ D)) ?_ ?_
    · intro u v huv
      obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff huv
      refine (QuotientGroup.mk_mul_of_mem u ?_).symm
      rcases hs with rfl | rfl | rfl
      exacts [absurd rfl h3, hb, hc]
    · intro u v u' v' h1 h2 h1' h2' h
      obtain ⟨i, hi, rfl⟩ := hlost u v h1 h2
      obtain ⟨i', hi', rfl⟩ := hlost u' v' h1' h2'
      have hp : ∀ g i, P g i → (g : G ⧸ D) = (walk a x (i + 1) : G) := by
        rintro g i ⟨-, rfl | rfl⟩
        · exact (W.point_succ hb hc i).symm
        · rfl
      have hii := W.distinct' i i' hi.1 hi'.1 ((hp u i hi).symm.trans (h.trans (hp u' i' hi')))
      subst hii
      rcases hi with ⟨-, rfl | rfl⟩ <;> rcases hi' with ⟨-, rfl | rfl⟩
      · rfl
      · rw [Sym2.eq_swap]; simp only [walk, hxsq]
      · rw [Sym2.eq_swap]; simp only [walk, hxsq]
      · rfl
  have hrb : ∀ g, (fac a b c col).Reachable g (g * b) := fun g =>
    hreach (I.adj hv0 (by simp) g I.ab.symm).reachable
  have hrc : ∀ g, (fac a b c col).Reachable g (g * c) := fun g =>
    hreach (I.adj hv0 (by simp) g I.ac.symm).reachable
  -- all elements at one point are on one cycle
  have hcoset : ∀ d ∈ D, ∀ g, (fac a b c col).Reachable g (g * d) := by
    intro d hd
    rw [hD] at hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧ ∀ g, (fac a b c col).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      exacts [⟨inv_eq_of_mul_eq_one_left I.b2, hrb⟩, ⟨inv_eq_of_mul_eq_one_left I.c2, hrc⟩]
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  have hmk : ∀ g g' : G, (g : G ⧸ D) = g' → (fac a b c col).Reachable g g' := by
    intro g g' h
    have := hcoset _ (QuotientGroup.eq.1 h) g
    simpa using this
  have hwalk : ∀ i < r, (fac a b c col).Reachable 1 (walk a x i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl _
    | succ i ih =>
      intro hi
      have h1 : (fac a b c col).Adj (walk a x i * a) (walk a x i * a * a) :=
        I.adj hv (by simp) _ (by rw [hcol _ i ⟨by omega, Or.inl rfl⟩]; exact (hxa i).symm)
      rw [mul_assoc, I.a2, mul_one] at h1
      exact ((ih (by omega)).trans h1.reachable.symm).trans
        (hmk _ _ (W.point_succ hb hc i).symm)
  refine ⟨col, ⟨hv, hrb, hrc, ?_, by simp, fun g => ?_⟩, fun g hg => ?_⟩
  rotate_left 2
  · have h : ∃ i, P g i := by_contra fun h => hg (hcol' g h)
    obtain ⟨i, hi⟩ := h
    refine ⟨i, hi.1, ?_, hcol g i hi⟩
    rcases hi with ⟨-, rfl | rfl⟩
    · exact (W.point_succ hb hc i).symm
    · rfl
  · intro g g' hg hg'
    obtain ⟨i, hi, h1⟩ := mem_walkPoints.1 (Finset.mem_coe.1 hg)
    obtain ⟨i', hi', h1'⟩ := mem_walkPoints.1 (Finset.mem_coe.1 hg')
    exact ((hmk _ _ h1).trans (hwalk i hi).symm).trans ((hwalk i' hi').trans (hmk _ _ h1'.symm))
  · by_cases h : ∃ i, P g i
    · obtain ⟨j, hj⟩ := hPa g h
      obtain ⟨i, hi⟩ := h
      exact Or.inr fun R hR => hR.1 _ (hmemP g i hi) _ (hmemP _ j hj)
    · exact Or.inl (hcol' g h)

/-- **The gadget**: after the walk is toggled, one cycle passes through all its points, and
nothing changes at the hexagons with at most one point on the walk. -/
theorem good [Finite G] (hD : D = Subgroup.closure {b, c}) :
    ∃ col, Good a b c (walkPoints a D r x : Set (G ⧸ D)) ∅ col :=
  (W.good_col I hb hc hD).imp fun _ h => h.1

end ShortWalk

/-- A short walk and a forest of triples that joins everything after the points of the walk are
contracted give a Hamilton cycle. -/
theorem ShortWalk.hamiltonian [Fintype G] [DecidableEq G] {r : ℕ} {x : ℕ → G}
    (W : ShortWalk a b c (Subgroup.closure {b, c}) r x) (hr : 0 < r) (I : Invs a b c)
    (braid : a * b * a = b * a * b)
    {S : Finset G} (hS : JoinsAll a b (walkPoints a (Subgroup.closure {b, c}) r x : Set (G ⧸ Subgroup.closure {b, c})) S)
    (hcard : 2 * S.card + (walkPoints a (Subgroup.closure {b, c}) r x).card =
      Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hb : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  obtain ⟨col, hG⟩ := W.good I hb hc rfl
  exact Hex.hamiltonian ⟨I.a2, I.b2, braid, hb⟩ I rfl
    (Finset.card_pos.1 (by rw [W.card_points]; exact hr)) hG hS hcard

end HardCase
