import ShortRings.Factor

/-! The number of cycles after a loop with distinct points is toggled: the first half of Lemma 2 of
`lovasz/SHORT_RINGS.md`, for any loop. -/

namespace ShortRings

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop Equiv

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The number of cycles of a 2-factor: of connected components. -/
noncomputable def cycles (F : SimpleGraph G) : ℕ := Nat.card F.ConnectedComponent

lemma valid_const (I : Invs a b c) : Valid a b c fun _ => a := fun _ => ⟨Or.inl rfl, rfl⟩

/-- Two elements of the same point are joined by `b`- and `c`-edges. -/
lemma reach_point (I : Invs a b c) {u v : G} (h : (u : Pt b c) = v) :
    (fac a b c fun _ => a).Reachable u v := by
  have key : ∀ d ∈ Subgroup.closure {b, c}, ∀ g, (fac a b c fun _ => a).Reachable g (g * d) := by
    intro d hd
    have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y ∧
        ∀ g, (fac a b c fun _ => a).Reachable g (g * y) := by
      rintro y (rfl | rfl)
      · exact ⟨inv_eq_of_mul_eq_one_left I.b2,
          fun g => (I.adj (valid_const I) (by simp) g I.ab.symm).reachable⟩
      · exact ⟨inv_eq_of_mul_eq_one_left I.c2,
          fun g => (I.adj (valid_const I) (by simp) g I.ac.symm).reachable⟩
    induction hd using Subgroup.closure_induction_right with
    | one => intro g; rw [mul_one]
    | mul_right x _ y hy h => intro g; rw [← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
    | mul_inv_cancel x _ y hy h =>
      intro g; rw [(hs y hy).1, ← mul_assoc]; exact (h g).trans ((hs y hy).2 _)
  have := key _ (QuotientGroup.eq.1 h) u
  simpa using this

lemma pt_mul {s : G} (hs : s = b ∨ s = c) (g : G) : ((g * s : G) : Pt b c) = g :=
  QuotientGroup.mk_mul_of_mem g (Subgroup.subset_closure (by simpa using hs))

section
variable [Finite G] (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)
include P hπ

/-- The next element of the loop lies in the point of `ga`. -/
lemma pt_next {g : G} (hg : π g ≠ g) : ((π g : G) : Pt b c) = (g * a : G) := by
  rcases (hπ g hg).2 with h | h <;> rw [h]
  exacts [pt_mul (by simp) _, pt_mul (by simp) _]

/-- A point that is passed once keeps its elements together. -/
lemma keep_point (hd : DistinctPts b c π) {u v : G} (h : (u : Pt b c) = v) :
    (toggled a b c π).Reachable u v := by
  have I := invs P
  refine reach_of_toggle (I.isCycles (valid_const I)) (fun g => (g : Pt b c)) ?_ ?_
    (reach_point I h)
  · intro u v h
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
    exact (pt_mul (hs.resolve_left h1) u).symm
  · have key : ∀ u v, (fac a b c fun _ => a).Adj u v → ¬ (toggled a b c π).Adj u v →
        ∃ g, π g ≠ g ∧ s(u, v) = s(g * a, π g) ∧ (u : Pt b c) = (π g : G) := by
      intro u v h h'
      obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
      rcases Int.units_eq_one_or (χ u) with hu | hu
      · have h2 : χ (u * s * a) = 1 := by
          rw [odd_mul P.xa, odd_mul (chi P hs), hu]; rfl
        have e : u * s * a * a = u * s := ss I (by simp) _
        have h3 := toggled_adj P hπ h2 hs
        rw [e, ss I hs, SimpleGraph.adj_comm] at h3
        have h4 : π (u * s * a) = u := by by_contra h4; exact h' (h3.2 h4)
        refine ⟨u * s * a, fun h5 => ?_, by rw [e, h4]; exact Sym2.eq_swap, by rw [h4]⟩
        rw [h5] at h4
        have : u * s * a * a = u * a := by rw [h4]
        rw [e] at this
        exact h1 (mul_left_cancel this)
      · obtain ⟨k, hk, rfl⟩ := sym2_parity P u hu
        have h4 : π k = k * a * s := by
          by_contra h4; exact h' ((toggled_adj P hπ hk hs).2 h4)
        have h5 : π k ≠ k := fun h5 => by
          rw [h5] at h4
          have : k * a * s = k * a * a := by rw [← h4, ss I (by simp)]
          exact h1 (mul_left_cancel this)
        exact ⟨k, h5, by rw [h4], (pt_next P hπ h5).symm⟩
    intro u v u' v' h1 h2 h3 h4 h5
    obtain ⟨g, hg, e, e'⟩ := key u v h1 h2
    obtain ⟨k, hk, f, f'⟩ := key u' v' h3 h4
    have : π g = π k := hd _ _ (moved π hg) (moved π hk) (e'.symm.trans (h5.trans f'))
    rw [e, f, π.injective this]

/-- All points of one loop are joined. -/
lemma keep_loop (hc : π.IsCycle) (hd : DistinctPts b c π) {g h : G} (hg : π g ≠ g)
    (hh : π h ≠ h) : (toggled a b c π).Reachable g h := by
  have I := invs P
  have step : ∀ g, (toggled a b c π).Reachable g (π g) := by
    intro g
    by_cases hg : π g = g
    · rw [hg]
    have h1 := (hπ g hg).1
    have h2 := (toggled_adj P hπ h1 (s := a) (by simp)).2 (by rwa [ss I (by simp)])
    rw [ss I (by simp)] at h2
    exact h2.symm.reachable.trans (keep_point P hπ hd (pt_next P hπ hg).symm)
  obtain ⟨n, hn⟩ := (hc.sameCycle hg hh).exists_nat_pow_eq
  rw [← hn]
  clear hn
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (step _)

/-- An edge joins elements of the same point, or two points of the loop. -/
lemma edge_points {u v : G} (h : (toggled a b c π).Adj u v) :
    (u : Pt b c) = v ∨ (OnLoop b c π u ∧ OnLoop b c π v) := by
  have I := invs P
  obtain ⟨s, hs, rfl⟩ := (cay_iff I).1 (toggled_le P hπ h)
  rcases hs with rfl | hs
  swap
  · exact Or.inl (pt_mul hs u).symm
  right
  have key : ∀ g, χ g = 1 → (toggled s b c π).Adj (g * s) (g * s * s) →
      OnLoop b c π g ∧ OnLoop b c π (g * s : G) := by
    intro g hg h
    have h1 := (toggled_adj P hπ hg (by simp)).1 h
    rw [ss I (by simp)] at h1
    exact ⟨⟨g, h1, rfl⟩, ⟨π g, moved π h1, pt_next P hπ h1⟩⟩
  rcases Int.units_eq_one_or (χ u) with hu | hu
  · exact key u hu (by rw [ss I (by simp)]; exact h.symm)
  · obtain ⟨k, hk, rfl⟩ := sym2_parity P u hu
    have := key k hk h
    rw [ss I (by simp)]
    exact this.symm

open Classical in
/-- **Lemma 2**, the count: toggling a loop with `λ` distinct points in the 2-factor of all `b`- and
`c`-edges leaves `v - λ + 1` cycles, where `v` is the number of points. -/
theorem cycles_toggled [Fintype G] (hc : π.IsCycle) (hd : DistinctPts b c π) :
    cycles (toggled a b c π) + π.support.card = Nat.card (Pt b c) + 1 := by
  classical
  set F := toggled a b c π with hF
  let Z : Finset (Pt b c) := π.support.image fun g : G => (g : Pt b c)
  have hZ : ∀ p, p ∈ Z ↔ OnLoop b c π p := fun p => by
    simp [Z, OnLoop, Finset.mem_image, Perm.mem_support]
  have hZc : Z.card = π.support.card := Finset.card_image_of_injOn fun g hg h hh hgh =>
    hd g h (by simpa using hg) (by simpa using hh) hgh
  let L : G → Option {p : Pt b c // p ∉ Z} := fun g =>
    if h : (g : Pt b c) ∈ Z then none else some ⟨g, h⟩
  have L0 : ∀ g, L g = none ↔ (g : Pt b c) ∈ Z := fun g => by
    by_cases h : (g : Pt b c) ∈ Z <;> simp [L, h]
  have Lpt : ∀ g h : G, (g : Pt b c) = h → L g = L h := fun g h e => by simp only [L, e]
  have L1 : ∀ g h, L g = L h → (g : Pt b c) ∉ Z → (g : Pt b c) = h := fun g h e hg => by
    have hh : (h : Pt b c) ∉ Z := fun hh => hg ((L0 g).1 (e.trans ((L0 h).2 hh)))
    simpa [L, hg, hh] using e
  have hL : ∀ u v, F.Reachable u v ↔ L u = L v := by
    intro u v
    constructor
    · rintro ⟨w⟩
      induction w with
      | nil => rfl
      | cons h _ ih =>
        refine Eq.trans ?_ ih
        rcases edge_points P hπ h with h | ⟨h1, h2⟩
        · exact Lpt _ _ h
        · rw [(L0 _).2 ((hZ _).2 h1), (L0 _).2 ((hZ _).2 h2)]
    · intro h
      by_cases hu : (u : Pt b c) ∈ Z
      · have hv := (L0 v).1 (h ▸ (L0 u).2 hu)
        obtain ⟨g, hg, e⟩ := (hZ _).1 hu
        obtain ⟨k, hk, e'⟩ := (hZ _).1 hv
        exact ((keep_point P hπ hd e).symm.trans (keep_loop P hπ hc hd hg hk)).trans
          (keep_point P hπ hd e')
      · exact keep_point P hπ hd (L1 u v h hu)
  have hsurj : Function.Surjective L := by
    rintro (_ | ⟨p, hp⟩)
    · obtain ⟨g, hg, -⟩ := hc
      exact ⟨g, (L0 g).2 ((hZ _).2 ⟨g, hg, rfl⟩)⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      exact ⟨g, by simp only [L]; rw [dif_neg hp]⟩
  let φ : F.ConnectedComponent → Option {p : Pt b c // p ∉ Z} :=
    Quot.lift L fun u v h => (hL u v).1 h
  have hφ : Function.Bijective φ := by
    constructor
    · intro x y
      obtain ⟨u, rfl⟩ := Quot.exists_rep x
      obtain ⟨v, rfl⟩ := Quot.exists_rep y
      exact fun h => Quot.sound ((hL u v).2 h)
    · intro x
      obtain ⟨g, hg⟩ := hsurj x
      exact ⟨Quot.mk _ g, hg⟩
  have h1 := Z.card_le_univ
  rw [cycles, Nat.card_congr (Equiv.ofBijective φ hφ), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe, ← hZc,
    Nat.card_eq_fintype_card]
  omega

end

end ShortRings
