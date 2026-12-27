import SmallM.Near
import Mathlib.Algebra.Order.Chebyshev

/-! **Few hexagons inside a set of points** (`SMALL_M.md`, section 4, (X1)): `4 x² ≤ n² (n - 1)`, where `x`
is the sum of (points in the set) - 1 over the hexagons. There are no closed chains of 3 or 4 hexagons, so
the pairs of neighbours of one point, and the pairs of neighbours, are different pairs of points. -/

namespace SmallM

open HardCase OddOrders Sparse Finset
open NoChainLarge hiding cs
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}
variable (H : Pts a b c D) (hG : NoShort a b D)
include H hG

lemma el_uniq {x z : G} (h1 : (x : G ⧸ D) = z) (h2 : ((x * a : G) : G ⧸ D) = (z * a : G)) : x = z := by
  have h := inc2 H hG (H.ne1 x) (inc_mk x) (inc_a H x) (h1 ▸ inc_mk z) (h2 ▸ inc_a H z)
  rcases same H h h1 with h | h
  · exact h.symm
  · rw [h] at h2; exact absurd h2 (H.ne3 x)

omit hG in
lemma hx_ne {x z : G} (h1 : (x : G ⧸ D) = z) (h2 : x ≠ z) (h3 : z ≠ x * b) : hx a b x ≠ hx a b z := fun h => by
  rcases same H h h1 with h | h
  · exact h2 h.symm
  · exact h3 h

/-- a closed chain of three -/
lemma no_tri {x z z' : G} (h1 : (z : G ⧸ D) = z') (h2 : z ≠ z') (h3 : z' ≠ z * b)
    (e1 : (x : G ⧸ D) = (z * a : G)) (e2 : ((x * a : G) : G ⧸ D) = (z' * a : G)) : False := by
  have k := hx_ne H h1 h2 h3
  have n1 := H.ne1 z
  have n2 := H.ne1 x
  have n3 := H.ne1 z'
  rw [e1, e2] at n2
  have i1 := inc_mk (a := a) (b := b) (D := D) z
  have i2 := inc_a H z
  have i3 := inc_mk (a := a) (b := b) (D := D) z'
  have i4 := inc_a H z'
  have i5 := inc_mk (a := a) (b := b) (D := D) x
  have i6 := inc_a H x
  rw [e1] at i5; rw [e2] at i6; rw [← h1] at i3 n3
  refine inc3 H hG n1 n2 n3.symm i1 i2 i5 i6 i4 i3 (fun h => ?_) (fun h => ?_) k.symm
  · rw [← h] at i6; exact k (inc2 H hG n3 i1 i6 i3 i4)
  · rw [h] at i5; exact k (inc2 H hG n1 i1 i2 i3 i5)

/-- a closed chain of four -/
lemma no_four {x x' z z' : G} (h1 : (x : G ⧸ D) = x') (h2 : x ≠ x') (h3 : x' ≠ x * b)
    (k1 : (z : G ⧸ D) = z') (k2 : z ≠ z') (k3 : z' ≠ z * b)
    (e1 : ((x * a : G) : G ⧸ D) = (z * a : G)) (e2 : ((x' * a : G) : G ⧸ D) = (z' * a : G)) : (x : G ⧸ D) = z := by
  by_contra hne
  have j := hx_ne H h1 h2 h3
  have k := hx_ne H k1 k2 k3
  have n0 : ((x * a : G) : G ⧸ D) ≠ (x' * a : G) := fun h => h2 (el_uniq H hG h1 h)
  have n1 := H.ne1 x
  have n2 := H.ne1 x'
  have n3 := H.ne1 z
  have n4 := H.ne1 z'
  have i1 := inc_mk (a := a) (b := b) (D := D) x
  have i2 := inc_a H x
  have i3 := inc_mk (a := a) (b := b) (D := D) x'
  have i4 := inc_a H x'
  have i5 := inc_mk (a := a) (b := b) (D := D) z
  have i6 := inc_a H z
  have i7 := inc_mk (a := a) (b := b) (D := D) z'
  have i8 := inc_a H z'
  rw [← h1] at i3 n2; rw [← k1] at i7 n4; rw [← e1] at i6 n3; rw [← e2] at i8 n4
  by_cases c1 : hx a b x = hx a b z
  · by_cases c2 : hx a b x' = hx a b z'
    · rw [← c1] at i5; rw [← c2] at i7
      exact j (inc2 H hG hne i1 i5 i3 i7)
    · rw [← c1] at i5
      refine inc3 H hG hne n4 n2.symm i1 i5 i7 i8 i4 i3 (fun h => k (c1.symm.trans h)) (Ne.symm c2) j.symm
  · by_cases c2 : hx a b x' = hx a b z'
    · rw [← c2] at i7
      refine inc3 H hG hne n3 n1.symm i3 i7 i5 i6 i2 i1 (fun h => k (h.symm.trans c2)) (Ne.symm c1) j
    · exact inc4 H hG n1 n3.symm n4 n2.symm i1 i2 i6 i5 i7 i8 i4 i3 c1 k (Ne.symm c2) j.symm

variable [Fintype G]

omit hG in
/-- A hexagon has 6 elements. -/
lemma six_of (e : G) : (univ.filter fun x => hx a b x = hx a b e).card = 6 := by
  refine le_antisymm (card_hx H e) ?_
  have h1 : ∀ x ∈ univ.filter (fun x => hx a b x = hx a b e), (x : G ⧸ D) ∈ tri a b D e := fun x hx =>
    (mem_tri_hx H).2 ⟨x, (mem_filter.1 hx).2, rfl⟩
  rw [card_eq_sum_card_fiberwise h1]
  have h2 := card_nsmul_le_sum (tri a b D e) (fun p => ((univ.filter fun x => hx a b x = hx a b e).filter
    fun x : G => (x : G ⧸ D) = p).card) 2 fun p hp => by
      obtain ⟨x, h1, rfl⟩ := (mem_tri_hx H).1 hp
      rw [← card_pair (show x ≠ x * b from fun h => by
        have h1 : b = 1 := by simpa using h
        have h2 := H.ne3 x
        rw [h1, mul_one] at h2; exact h2 rfl)]
      refine card_le_card fun z hz => ?_
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [h1, hx_b H, H.pb]
  rw [H.tri_card] at h2
  exact h2

/-- **Lemma (X1).** -/
theorem dens (A : Finset (G ⧸ D)) :
    4 * ((∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1)) *
      ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1)) ≤ A.card * A.card * (A.card - 1) := by
  set n := A.card with hn
  let E : Finset G := univ.filter fun x => (x : G ⧸ D) ∈ A ∧ ((x * a : G) : G ⧸ D) ∈ A
  let F : Finset G := E.filter fun x => x * b ∈ E
  have mE : ∀ {x}, x ∈ E ↔ (x : G ⧸ D) ∈ A ∧ ((x * a : G) : G ⧸ D) ∈ A := by simp [E]
  have mF : ∀ {x}, x ∈ F ↔ x ∈ E ∧ x * b ∈ E := by simp [F]
  have bne : ∀ x : G, x * b ≠ x := fun x h => by
    have h1 : b = 1 := by simpa using h
    have h2 := H.ne3 x
    rw [h1, mul_one] at h2; exact h2 rfl
  -- the hexagons
  have hex : 6 * (∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1)) + F.card ≤ 3 * E.card := by
    rw [card_eq_sum_card_fiberwise (f := hx a b) (t := univ) (s := F) (fun _ _ => mem_univ _),
      card_eq_sum_card_fiberwise (f := hx a b) (t := univ) (s := E) (fun _ _ => mem_univ _), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun h _ => ?_
    obtain ⟨e, rfl⟩ : ∃ e, hx a b e = h := QuotientGroup.mk_surjective h
    have fe : (F.filter fun x => hx a b x = hx a b e).card ≤ (E.filter fun x => hx a b x = hx a b e).card :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    have k3 : (A.filter fun p => Inc p (hx a b e)) ⊆ tri a b D e := fun p hp => by
      obtain ⟨x, rfl, hx'⟩ := (mem_filter.1 hp).2
      rcases hx_pts H hx' with (h | h) | ⟨s, h⟩
      · rw [h]; simp [tri]
      · rw [h, H.pb]; simp [tri]
      · rw [h]; cases s <;> simp [tri, OddOrders.nb]
    have k3' := card_le_card k3
    rw [H.tri_card] at k3'
    rcases (by omega : (A.filter fun p => Inc p (hx a b e)).card ≤ 1 ∨ (A.filter fun p => Inc p (hx a b e)).card = 2 ∨
      (A.filter fun p => Inc p (hx a b e)).card = 3) with h | h | h
    · omega
    · obtain ⟨p, q, hpq, hs⟩ := card_eq_two.1 h
      have hp := mem_filter.1 (show p ∈ A.filter fun p => Inc p (hx a b e) by rw [hs]; simp)
      have hq := mem_filter.1 (show q ∈ A.filter fun p => Inc p (hx a b e) by rw [hs]; simp)
      obtain ⟨x, e1, e2, e3⟩ := stp H hp.2 hq.2 hpq
      have h1 : ({x, x * a} : Finset G) ⊆ E.filter fun x => hx a b x = hx a b e := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_filter.2 ⟨mE.2 ⟨e1 ▸ hp.1, e3 ▸ hq.1⟩, e2⟩
        · rw [mem_singleton.1 hz]
          exact mem_filter.2 ⟨mE.2 ⟨e3 ▸ hq.1, by rw [mul_assoc, H.a2, mul_one, e1]; exact hp.1⟩, by rw [hx_a H, e2]⟩
      have h2 := card_le_card h1
      rw [card_pair (fun h => H.ne1 x (by rw [← h]))] at h2
      have h3 : (F.filter fun x => hx a b x = hx a b e) = ∅ := by
        rw [filter_eq_empty_iff]
        intro z hz hz'
        obtain ⟨h4, h5⟩ := mF.1 hz
        obtain ⟨h4, h6⟩ := mE.1 h4
        obtain ⟨-, h5⟩ := mE.1 h5
        have h7 : tri a b D z ⊆ A.filter fun p => Inc p (hx a b e) := by
          intro r hr
          simp only [tri, mem_insert, mem_singleton] at hr
          rw [← hz']
          rcases hr with rfl | rfl | rfl
          exacts [mem_filter.2 ⟨h4, inc_mk _⟩, mem_filter.2 ⟨h6, inc_a H _⟩, mem_filter.2 ⟨h5, inc_u H _⟩]
        have := card_le_card h7
        rw [H.tri_card, h] at this; omega
      rw [h, h3, card_empty]; omega
    · have h1 : (univ.filter fun x => hx a b x = hx a b e) ⊆ E.filter fun x => hx a b x = hx a b e := by
        have hA : ∀ p, Inc (a := a) (b := b) p (hx a b e) → p ∈ A := fun p hp => by
          have : p ∈ tri a b D e := by
            obtain ⟨x, rfl, hx'⟩ := hp
            rcases hx_pts H hx' with (h | h) | ⟨s, h⟩
            · rw [h]; simp [tri]
            · rw [h, H.pb]; simp [tri]
            · rw [h]; cases s <;> simp [tri, OddOrders.nb]
          rw [← eq_of_subset_of_card_le k3 (by rw [H.tri_card, h])] at this
          exact (mem_filter.1 this).1
        intro z hz
        have hz := (mem_filter.1 hz).2
        exact mem_filter.2 ⟨mE.2 ⟨hA _ (hz ▸ inc_mk z), hA _ (hz ▸ inc_a H z)⟩, hz⟩
      have h2 := card_le_card h1
      have h3 := six_of H e
      have h4 : (F.filter fun x => hx a b x = hx a b e).card ≤ (univ.filter fun x => hx a b x = hx a b e).card :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      omega
  -- the points
  let e : G ⧸ D → ℕ := fun p => (E.filter fun x : G => (x : G ⧸ D) = p).card
  let f : G ⧸ D → ℕ := fun p => (F.filter fun x : G => (x : G ⧸ D) = p).card
  have sE : E.card = ∑ p ∈ A, e p := card_eq_sum_card_fiberwise fun x hx => (mE.1 hx).1
  have sF : F.card = ∑ p ∈ A, f p := card_eq_sum_card_fiberwise fun x hx => (mE.1 (mF.1 hx).1).1
  have hfe : ∀ p, f p ≤ e p := fun p => card_le_card (filter_subset_filter _ (filter_subset _ _))
  have hf2 : ∀ p, f p = 0 ∨ 2 ≤ f p := fun p => by
    rcases (F.filter fun x : G => (x : G ⧸ D) = p).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl (by simp only [f, h, card_empty])
    · right
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have : ({x, x * b} : Finset G) ⊆ F.filter fun x : G => (x : G ⧸ D) = p := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [mem_singleton.1 hz]
          exact mem_filter.2 ⟨mF.2 ⟨(mF.1 h1).2, by rw [mul_assoc, H.b2, mul_one]; exact (mF.1 h1).1⟩, by rw [H.pb, h2]⟩
      have h3 := card_le_card this
      rwa [card_pair (bne x).symm] at h3
  -- pairs
  let P : Finset (G × G) := (E ×ˢ E).filter fun z => (z.1 : G ⧸ D) = z.2 ∧ z.2 ≠ z.1 * b
  have cP : ∑ p ∈ A, e p * e p ≤ P.card + ∑ p ∈ A, f p := by
    have h1 : ((E ×ˢ E).filter fun z => (z.1 : G ⧸ D) = z.2).card = ∑ p ∈ A, e p * e p := by
      rw [card_eq_sum_card_fiberwise (f := fun z : G × G => (z.1 : G ⧸ D)) (t := A) fun z hz => (mE.1 (mem_product.1 (mem_filter.1 hz).1).1).1]
      refine sum_congr rfl fun p _ => ?_
      rw [← card_product]
      congr 1; ext z
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    rw [← h1, ← sF, ← card_filter_add_card_filter_not (s := (E ×ˢ E).filter fun z => (z.1 : G ⧸ D) = z.2) fun z => z.2 ≠ z.1 * b,
      filter_filter]
    refine Nat.add_le_add_left ?_ _
    refine card_le_card_of_injOn Prod.fst (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · obtain ⟨h1, h2⟩ := mem_filter.1 hz
      obtain ⟨h3, h4⟩ := mem_product.1 (mem_filter.1 h1).1
      exact mF.2 ⟨h3, (not_not.1 h2) ▸ h4⟩
    · have h1 := not_not.1 (mem_filter.1 hz).2
      have h2 := not_not.1 (mem_filter.1 hz').2
      exact Prod.ext h (by rw [h1, h2, h])
  have cP' : P.card ≤ n * n - n := by
    rw [hn, ← offDiag_card]
    have mP : ∀ {z}, z ∈ P → z.1 ∈ E ∧ z.2 ∈ E ∧ (z.1 : G ⧸ D) = z.2 ∧ z.2 ≠ z.1 * b := fun h => by
      obtain ⟨h1, h2⟩ := mem_filter.1 h
      exact ⟨(mem_product.1 h1).1, (mem_product.1 h1).2, h2⟩
    let φ : G × G → (G ⧸ D) × (G ⧸ D) := fun z =>
      if z.1 = z.2 then ((z.1 : G ⧸ D), ((z.1 * a : G) : G ⧸ D)) else (((z.1 * a : G) : G ⧸ D), ((z.2 * a : G) : G ⧸ D))
    refine card_le_card_of_injOn φ (fun z hz => ?_) (fun z hz z' hz' h => ?_)
    · obtain ⟨h1, h2, h3, h4⟩ := mP hz
      by_cases h : z.1 = z.2
      · simp only [φ, h, ite_true]
        exact mem_offDiag.2 ⟨(mE.1 h2).1, (mE.1 h2).2, H.ne1 _⟩
      · simp only [φ, h, ite_false]
        exact mem_offDiag.2 ⟨(mE.1 h1).2, (mE.1 h2).2, fun h' => h (el_uniq H hG h3 h')⟩
    · obtain ⟨h1, h2, h3, h4⟩ := mP hz
      obtain ⟨k1, k2, k3, k4⟩ := mP hz'
      obtain ⟨x, x'⟩ := z
      obtain ⟨z, z'⟩ := z'
      simp only at *
      by_cases h5 : x = x' <;> by_cases h6 : z = z' <;> simp only [φ, h5, h6, ite_true, ite_false, Prod.mk.injEq] at h
      · subst h5 h6
        rw [el_uniq H hG h.1 h.2]
      · subst h5
        exact (no_tri H hG k3 h6 k4 h.1 h.2).elim
      · subst h6
        exact (no_tri H hG h3 h5 h4 h.1.symm h.2.symm).elim
      · have h7 := no_four H hG h3 h5 h4 k3 h6 k4 h.1 h.2
        rw [el_uniq H hG h7 h.1, el_uniq H hG ((h3.symm.trans h7).trans k3) h.2]
  -- Cauchy and Schwarz
  set X := ∑ h : G ⧸ Subgroup.closure {a, b}, ((A.filter fun p => Inc p h).card - 1) with hX
  have cs1 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun p => (3 * e p - f p : ℤ))
  have pt : ∀ p ∈ A, (3 * e p - f p : ℤ) ^ 2 ≤ 9 * (e p * e p - f p) := fun p _ => by
    have h1 : (f p : ℤ) ≤ e p := by exact_mod_cast hfe p
    rcases hf2 p with h | h
    · rw [h]; push_cast; nlinarith
    · have h2 : (2 : ℤ) ≤ f p := by exact_mod_cast h
      nlinarith
  have s1 := sum_le_sum pt
  rw [← mul_sum, sum_sub_distrib] at s1
  have s2 : (∑ p ∈ A, (3 * e p - f p : ℤ)) = 3 * E.card - F.card := by
    rw [sE, sF, sum_sub_distrib, ← mul_sum]; push_cast; rfl
  rw [s2] at cs1
  have s3 : (∑ p ∈ A, (e p * e p : ℤ)) - ∑ p ∈ A, (f p : ℤ) ≤ n * n - n := by
    have h1 : n ≤ n * n := Nat.le_mul_self n
    have : ∑ p ∈ A, e p * e p + n ≤ n * n + ∑ p ∈ A, f p := by omega
    have : ((∑ p ∈ A, e p * e p + n : ℕ) : ℤ) ≤ ((n * n + ∑ p ∈ A, f p : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; linarith
  have s4 : (6 * X : ℤ) ≤ 3 * E.card - F.card := by
    have : ((6 * X + F.card : ℕ) : ℤ) ≤ ((3 * E.card : ℕ) : ℤ) := by exact_mod_cast hex
    push_cast at this; linarith
  have n0 : (0 : ℤ) ≤ n := by positivity
  have s5 : (6 * X : ℤ) ^ 2 ≤ n * (9 * (n * n - n)) := by
    calc (6 * X : ℤ) ^ 2 ≤ (3 * E.card - F.card : ℤ) ^ 2 := pow_le_pow_left₀ (by positivity) s4 2
      _ ≤ _ := cs1
      _ ≤ n * (9 * (n * n - n)) := by
        refine mul_le_mul_of_nonneg_left (s1.trans ?_) n0
        linarith
  have s6 : (4 * (X * X) : ℤ) ≤ n * n * (n - 1) := by nlinarith
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h] at s6 ⊢
    have : (4 * (X * X) : ℤ) ≤ 0 := by simpa using s6
    have : 4 * (X * X) ≤ 0 := by exact_mod_cast this
    simpa using this
  · have : ((4 * (X * X) : ℕ) : ℤ) ≤ ((n * n * (n - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h]; exact s6
    exact_mod_cast this

end SmallM
