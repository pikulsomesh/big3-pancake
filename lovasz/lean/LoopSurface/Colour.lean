import ShortRings.Count

/-! Loops in the Cayley graph and the first homology of the surface of `lovasz/LOOP_SURFACE.md`.

The surface `S` has one disc for each loop and one disc for each point that is visited. They are glued
along the `b`- and `c`-edges of the loops. A step of a loop runs from an even element `g` to `ga` and
then along the glued edge `{ga, π g}`. So the glued edges are given by the elements `g` that `π`
moves. -/

namespace LoopSurface

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop ShortRings Equiv Module

universe u

/-! ### Linear algebra over the field with two elements -/

section Linear
variable {α : Type u} [Fintype α] [DecidableEq α]

lemma two_smul' (t : ZMod 2) : t + t = 0 := by revert t; decide

/-- A linear function of a vector is a scalar product. -/
lemma dual_eq (φ : (α → ZMod 2) →ₗ[ZMod 2] ZMod 2) (f : α → ZMod 2) :
    φ f = ∑ i, φ (Pi.single i 1) * f i := by
  conv_lhs => rw [← Finset.univ_sum_single f, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- What is orthogonal to everything orthogonal to `K` lies in `K`. -/
lemma mem_of_orth {K : Submodule (ZMod 2) (α → ZMod 2)} {f : α → ZMod 2}
    (h : ∀ y : α → ZMod 2, (∀ k ∈ K, ∑ i, y i * k i = 0) → ∑ i, y i * f i = 0) : f ∈ K := by
  by_contra hf
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hf
  refine h1 ?_
  rw [dual_eq]
  refine h _ fun k hk => ?_
  rw [← dual_eq]
  exact h2 hk

/-- Values with sum zero on every cycle of a permutation are the increments of a function. -/
lemma exists_primitive (σ : Perm α) (y : α → ZMod 2)
    (h : ∀ c : α → ZMod 2, (∀ g, c (σ g) = c g) → ∑ g, c g * y g = 0) :
    ∃ P : α → ZMod 2, ∀ g, P (σ g) = P g + y g := by
  let L : (α → ZMod 2) →ₗ[ZMod 2] (α → ZMod 2) :=
    { toFun := fun P g => P (σ g) + P g
      map_add' := fun P Q => by ext g; simp only [Pi.add_apply]; ring
      map_smul' := fun t P => by ext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hy : y ∈ LinearMap.range L := by
    refine mem_of_orth fun c hc => h c fun g => ?_
    have h1 := hc _ ⟨Pi.single (σ g) 1, rfl⟩
    have h2 : ∀ i, c i * L (Pi.single (σ g) 1) i =
        (if i = g then c g else 0) + if i = σ g then c (σ g) else 0 := by
      intro i
      change c i * ((Pi.single (σ g) 1 : α → ZMod 2) (σ i) + (Pi.single (σ g) 1 : α → ZMod 2) i) = _
      simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, mul_add]
      congr 1
      · split_ifs with h <;> simp [h]
      · split_ifs with h <;> simp [h]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact (ShortestLoop.eq_of_add h1).symm
  obtain ⟨P, hP⟩ := hy
  refine ⟨P, fun g => ?_⟩
  rw [← hP]
  change P (σ g) = P g + (P (σ g) + P g)
  rw [add_left_comm, two_smul', add_zero]

end Linear

/-! ### The homology of the surface -/

variable {G : Type u} [Group G] {a b c : G}

open Classical in
/-- The first homology of the surface, with coefficients mod 2: the cycle space of the graph with a
vertex for each disc and an edge for each glued edge. So it is the space of functions `x` on the
glued edges with sum zero on every loop and on every point. An edge is given by the element `g` at
which its step starts; it lies on the loop of `g` and on the point of `ga`. -/
def H1 [Fintype G] (a b c : G) (π : Perm G) : Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {x | (∀ g, π g = g → x g = 0) ∧
    (∀ g, ∑ h with π.SameCycle g h, x h = 0) ∧
    ∀ p : Pt b c, ∑ h with ((h * a : G) : Pt b c) = p, x h = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨h1, h2, h3⟩ ⟨k1, k2, k3⟩
    refine ⟨fun g hg => by simp [h1 g hg, k1 g hg], fun g => ?_, fun p => ?_⟩
    · simp [Finset.sum_add_distrib, h2 g, k2 g]
    · simp [Finset.sum_add_distrib, h3 p, k3 p]
  smul_mem' := by
    rintro t x ⟨h1, h2, h3⟩
    refine ⟨fun g hg => by simp [h1 g hg], fun g => ?_, fun p => ?_⟩
    · simp [← Finset.mul_sum, h2 g]
    · simp [← Finset.mul_sum, h3 p]

/-- The curve `x` cuts every disc into regions. A colouring gives each region a colour, 0 or 1, so
that regions on two sides of `x` get different colours. `P g` is the colour in the disc of the loop
at `g` (along the `a`-edge from `g` to `ga`). `Q u` is the colour in the disc of the point of `u`, at
the vertex `u`. The colour changes at a glued edge `e` exactly if `x e = 1`, and it is the same at
both ends of an edge of the point that is not glued. -/
structure Colour (a b c : G) (π : Perm G) (x P Q : G → ZMod 2) : Prop where
  loop : ∀ g, P (π g) = P g + x g
  jump : ∀ g, π g ≠ g → Q (π g) = Q (g * a) + x g
  flat : ∀ u s, (s = b ∨ s = c) → (toggled a b c π).Adj u (u * s) → Q (u * s) = Q u

section Sums
variable [Fintype G] {π : Perm G}

open Classical in
/-- Sums over the classes of a map. -/
lemma sum_fiber {β : Type*} [Fintype β] (f : G → β) (x : G → ZMod 2) (C : β → ZMod 2)
    (h : ∀ p, ∑ h with f h = p, x h = 0) : ∑ g, C (f g) * x g = 0 := by
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := f)]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Finset.sum_congr rfl (g := fun g => C p * x g) fun g hg => by
    rw [(Finset.mem_filter.1 hg).2], ← Finset.mul_sum, h p, mul_zero]

/-- A cycle is orthogonal to functions that are constant on the loops. -/
lemma sum_loop {x : G → ZMod 2} (hx : x ∈ H1 a b c π) {C : G → ZMod 2}
    (hC : ∀ g, C (π g) = C g) : ∑ g, C g * x g = 0 := by
  classical
  have hs : ∀ g h, π.SameCycle g h → C g = C h := by
    rintro g h ⟨n, rfl⟩
    have : ∀ n : ℕ, ∀ g, C ((π ^ n) g) = C g := by
      intro n
      induction n with
      | zero => intro g; rfl
      | succ n ih => intro g; rw [pow_succ', Perm.mul_apply, hC, ih]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, this]
    · rw [← this m ((π ^ (-(m : ℤ))) g), ← zpow_natCast, ← Perm.mul_apply, ← zpow_add]
      simp
  let _ : Fintype (Quotient (Perm.SameCycle.setoid π)) := Fintype.ofFinite _
  have := sum_fiber (fun g => (Quotient.mk (Perm.SameCycle.setoid π) g)) x
    (Quotient.lift C fun g h e => hs g h e) (by
      intro p
      obtain ⟨g, rfl⟩ := Quotient.exists_rep p
      rw [← hx.2.1 g]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Quotient.eq]
      exact Perm.sameCycle_comm)
  exact this

/-- A cycle is orthogonal to functions that are constant on the points. -/
lemma sum_point {x : G → ZMod 2} (hx : x ∈ H1 a b c π) (C : Pt b c → ZMod 2) :
    ∑ g, C (g * a : G) * x g = 0 := by
  classical
  let _ : Fintype (Pt b c) := Fintype.ofFinite _
  exact sum_fiber (fun g => ((g * a : G) : Pt b c)) x C fun p => by convert hx.2.2 p

end Sums

section
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)
include P hπ

/-- The two edges of a point at the odd vertex `ga`. -/
lemma odd_edge {g : G} (hg : χ g = 1) {s : G} (hs : s = b ∨ s = c) :
    (toggled a b c π).Adj (g * a) (g * a * s) ∨ (π g ≠ g ∧ π g = g * a * s) := by
  by_cases h : π g = g * a * s
  · right
    refine ⟨fun h1 => ?_, h⟩
    rw [h1] at h
    have : g * a * s = g * a * a := by rw [← h, ss (invs P) (by simp)]
    have := mul_left_cancel this
    rcases hs with rfl | rfl
    exacts [P.ab this.symm, P.ac this.symm]
  · exact Or.inl ((toggled_adj P hπ hg (by tauto)).2 h)

/-- The values of `Q` at the two edges of a point at an odd vertex. -/
lemma Colour.odd {x C Q : G → ZMod 2} (hC : Colour a b c π x C Q) {g : G} (hg : χ g = 1) :
    (π g = g * a * b ∧ Q (g * a * b) = Q (g * a) + x g ∧ Q (g * a * c) = Q (g * a)) ∨
    (π g = g * a * c ∧ Q (g * a * b) = Q (g * a) ∧ Q (g * a * c) = Q (g * a) + x g) ∨
    (π g = g ∧ Q (g * a * b) = Q (g * a) ∧ Q (g * a * c) = Q (g * a)) := by
  have hbc : g * a * b ≠ g * a * c := fun h => P.bc (mul_left_cancel h)
  rcases odd_edge P hπ hg (s := b) (by simp) with h1 | ⟨h1, h1'⟩ <;>
    rcases odd_edge P hπ hg (s := c) (by simp) with h2 | ⟨h2, h2'⟩
  · right; right
    refine ⟨?_, hC.flat _ _ (by simp) h1, hC.flat _ _ (by simp) h2⟩
    by_contra h
    rcases (hπ g h).2 with h3 | h3
    · exact (toggled_adj P hπ hg (by simp)).1 h1 h3
    · exact (toggled_adj P hπ hg (by simp)).1 h2 h3
  · right; left
    exact ⟨h2', hC.flat _ _ (by simp) h1, by rw [← h2']; exact hC.jump g h2⟩
  · left
    exact ⟨h1', by rw [← h1']; exact hC.jump g h1, hC.flat _ _ (by simp) h2⟩
  · exact absurd (h1'.symm.trans h2') hbc

omit hπ in
/-- Every point has an even element. -/
lemma exists_even_rep (p : Pt b c) : ∃ w : G, χ w = 1 ∧ (w : Pt b c) = p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rcases Int.units_eq_one_or (χ g) with h | h
  · exact ⟨g, h, rfl⟩
  · exact ⟨g * b, by rw [odd_mul P.xb, h, neg_neg], pt_mul (by simp) g⟩

omit hπ in
/-- A function on the even elements that is invariant under `bc` is a function of the point. -/
lemma const_point {C : G → ZMod 2} (hC : ∀ g, C (g * (b * c)) = C g) {w w' : G} (h : χ w = 1)
    (h' : χ w' = 1) (e : (w : Pt b c) = w') : C w = C w' := by
  have h1 : w⁻¹ * w' ∈ Subgroup.closure {b, c} ⊓ χ.ker :=
    Subgroup.mem_inf.2 ⟨QuotientGroup.eq.1 e, by simp [MonoidHom.mem_ker, h, h']⟩
  rw [HardCase.even_dihedral P.b2 P.c2 P.xb P.xc] at h1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h1
  have key : ∀ n : ℕ, ∀ g, C (g * (b * c) ^ n) = C g := by
    intro n
    induction n with
    | zero => intro g; rw [pow_zero, mul_one]
    | succ n ih => intro g; rw [pow_succ, ← mul_assoc, hC, ih]
  have e' : w' = w * (b * c) ^ n := by rw [hn, mul_inv_cancel_left]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [e', zpow_natCast, key]
  · have : w = w' * (b * c) ^ m := by
      rw [e', mul_assoc, ← zpow_natCast, ← zpow_add]; simp
    rw [this, key]

open Classical in
/-- Every cycle has a colouring. -/
lemma exists_colour [Fintype G] {x : G → ZMod 2} (hx : x ∈ H1 a b c π) :
    ∃ C Q, Colour a b c π x C Q := by
  have I := invs P
  obtain ⟨C, hC⟩ := exists_primitive π x fun c hc => sum_loop hx hc
  have bb : ∀ g : G, g * b * b = g := ss I (by simp)
  have cc : ∀ g : G, g * c * c = g := ss I (by simp)
  have aa : ∀ g : G, g * a * a = g := ss I (by simp)
  let e : G ≃ G := ⟨fun k => k * a * b, fun w => w * b * a, fun k => by simp [bb, aa],
    fun k => by simp [bb, aa]⟩
  obtain ⟨R, hR⟩ := exists_primitive (Equiv.mulRight (b * c))
    (fun w => if χ w = 1 then x (w * b * a) else 0) (by
    intro K hK
    replace hK : ∀ g, K (g * (b * c)) = K g := hK
    choose rep r1 r2 using exists_even_rep (b := b) (c := c) P
    refine Eq.trans ?_ (sum_point hx fun p => K (rep p))
    refine (Equiv.sum_comp e _).symm.trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    change K (k * a * b) * (if χ (k * a * b) = 1 then x (k * a * b * b * a) else 0) = _
    rw [bb, aa, odd_mul P.xb, odd_mul P.xa, neg_neg]
    by_cases hk : χ k = 1
    · rw [if_pos hk, const_point P hK (by rw [odd_mul P.xb, odd_mul P.xa, neg_neg, hk]) (r1 _)]
      rw [r2]; exact pt_mul (by simp) _
    · have : π k = k := by
        by_contra h; exact hk (hπ k h).1
      rw [if_neg hk, hx.1 k this, mul_zero, mul_zero])
  replace hR : ∀ w, χ w = 1 → R (w * b * c) = R w + x (w * b * a) := fun w hw => by
    have := hR w
    rw [if_pos hw] at this
    rw [← this, mul_assoc]; rfl
  let Q : G → ZMod 2 := fun u => if χ u = 1 then R u else
    if π (u * a) = u * b then R (u * b) + x (u * a) else R (u * b)
  have Q1 : ∀ w, χ w = 1 → Q w = R w := fun w h => if_pos h
  have Q2 : ∀ g, χ g = 1 → Q (g * a) =
      if π g = g * a * b then R (g * a * b) + x g else R (g * a * b) := fun g h => by
    have : ¬ χ (g * a) = 1 := by rw [odd_mul P.xa, h]; decide
    simp only [Q, this, if_false, aa]
  have hev : ∀ g s, χ g = 1 → (s = b ∨ s = c) → χ (g * a * s) = 1 := fun g s hg hs => by
    rw [odd_mul (chi P (by tauto)), odd_mul P.xa, hg]; rfl
  have hRc : ∀ g, χ g = 1 → R (g * a * c) = R (g * a * b) + x g := fun g hg => by
    have := hR (g * a * b) (hev g b hg (by simp))
    rwa [bb, aa] at this
  have hbc : ∀ g : G, g * a * b ≠ g * a * c := fun g h => P.bc (mul_left_cancel h)
  have flat : ∀ g s, χ g = 1 → (s = b ∨ s = c) → (toggled a b c π).Adj (g * a) (g * a * s) →
      Q (g * a * s) = Q (g * a) := by
    intro g s hg hs h
    have h1 := (toggled_adj P hπ hg (by tauto)).1 h
    rw [Q1 _ (hev g s hg hs), Q2 g hg]
    rcases hs with rfl | rfl
    · rw [if_neg h1]
    · rw [hRc g hg]
      by_cases h2 : π g = g * a * b
      · rw [if_pos h2]
      · have h3 : π g = g := by
          by_contra h3; exact ((hπ g h3).2.elim h2 h1)
        rw [if_neg h2, hx.1 g h3, add_zero]
  refine ⟨C, Q, hC, fun g hg => ?_, fun u s hs h => ?_⟩
  · obtain ⟨h1, h2⟩ := hπ g hg
    rcases h2 with h2 | h2
    · rw [h2, Q1 _ (hev g b h1 (by simp)), Q2 g h1, if_pos h2, add_assoc, two_smul', add_zero]
    · rw [h2, Q1 _ (hev g c h1 (by simp)), Q2 g h1, hRc g h1,
        if_neg (by rw [h2]; exact (hbc g).symm)]
  · have hs' : u * s * s = u := ss I (by tauto) u
    rcases Int.units_eq_one_or (χ u) with hu | hu
    · have h1 : χ (u * s * a) = 1 := by
        rw [odd_mul P.xa, odd_mul (chi P (by tauto)), hu]; rfl
      have h2 := flat (u * s * a) s h1 hs (by rw [aa, hs']; exact h.symm)
      rw [aa, hs'] at h2
      exact h2.symm
    · obtain ⟨g, hg, rfl⟩ := sym2_parity P u hu
      exact flat g s hg hs h

open Classical in
/-- A function that has jumps `x` at the glued edges of a point forces the sum of `x` on the point to
be zero. -/
lemma sum_point_eq_zero [Fintype G] {x Q : G → ZMod 2} (hx : ∀ g, π g = g → x g = 0)
    (h1 : ∀ g, π g ≠ g → Q (π g) = Q (g * a) + x g)
    (h2 : ∀ u s, (s = b ∨ s = c) → (toggled a b c π).Adj u (u * s) → Q (u * s) = Q u)
    (p : Pt b c) : ∑ h with ((h * a : G) : Pt b c) = p, x h = 0 := by
  have I := invs P
  have hodd : ∀ g, χ g = 1 → x g = Q (g * a * b) + Q (g * a * c) := by
    intro g hg
    have hbc : g * a * b ≠ g * a * c := fun h => P.bc (mul_left_cancel h)
    have e : ∀ s t : ZMod 2, t = (s + t) + s ∧ t = s + (s + t) := by decide
    rcases odd_edge P hπ hg (s := b) (by simp) with k1 | ⟨k1, k1'⟩ <;>
      rcases odd_edge P hπ hg (s := c) (by simp) with k2 | ⟨k2, k2'⟩
    · have : π g = g := by
        by_contra h
        rcases (hπ g h).2 with h3 | h3
        · exact (toggled_adj P hπ hg (by simp)).1 k1 h3
        · exact (toggled_adj P hπ hg (by simp)).1 k2 h3
      rw [hx g this, h2 _ _ (by simp) k1, h2 _ _ (by simp) k2, two_smul']
    · rw [h2 _ _ (by simp) k1, ← k2', h1 g k2]; exact (e _ _).2
    · rw [h2 _ _ (by simp) k2, ← k1', h1 g k1]; exact (e _ _).1
    · exact absurd (k1'.symm.trans k2') hbc
  have key : ∀ s, (s = b ∨ s = c) →
      ∑ h with (((h * a : G) : Pt b c) = p ∧ χ h = 1), Q (h * a * s) =
      ∑ w ∈ Finset.univ.filter (fun w : G => (w : Pt b c) = p ∧ χ w = 1), Q w := by
    intro s hs
    have e1 : ∀ g : G, g * s * s = g := ss I (by tauto)
    have e2 : ∀ g : G, g * a * a = g := ss I (by simp)
    have e3 := chi P (s := s) (by tauto)
    refine Finset.sum_bij' (fun h _ => h * a * s) (fun w _ => w * s * a) ?_ ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [pt_mul hs, odd_mul e3, odd_mul P.xa, neg_neg]; exact hh
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [e2, pt_mul hs, odd_mul P.xa, odd_mul e3, neg_neg]; exact hw
    · intro h _; simp only [e1, e2]
    · intro h _; simp only [e1, e2]
    · intro h _; rfl
  have h3 : ∑ h with ((h * a : G) : Pt b c) = p, x h =
      ∑ h with (((h * a : G) : Pt b c) = p ∧ χ h = 1), x h := by
    rw [← Finset.filter_filter]
    refine (Finset.sum_filter_of_ne fun h _ hne => ?_).symm
    by_contra h4
    exact hne (hx h (by by_contra h5; exact h4 (hπ h h5).1))
  rw [h3, Finset.sum_congr rfl fun h hh => hodd h (Finset.mem_filter.1 hh).2.2,
    Finset.sum_add_distrib, key b (by simp), key c (by simp), two_smul']

/-- A sum over a loop of the increments of a function is zero. -/
lemma sum_loop_eq_zero [Fintype G] {x C : G → ZMod 2} [∀ g h, Decidable (π.SameCycle g h)]
    (h : ∀ g, C (π g) = C g + x g) (g : G) : ∑ h with π.SameCycle g h, x h = 0 := by
  have e : ∀ s t : ZMod 2, t = (s + t) + s := by decide
  have h1 : ∀ k, x k = C (π k) + C k := fun k => by rw [h]; exact e _ _
  simp only [h1, Finset.sum_add_distrib]
  have : ∑ k with π.SameCycle g k, C (π k) = ∑ k with π.SameCycle g k, C k := by
    refine Finset.sum_bij' (fun k _ => π k) (fun k _ => π.symm k) ?_ ?_ ?_ ?_ ?_ <;>
      simp [Perm.sameCycle_apply_right]
  rw [this, two_smul']

end

end LoopSurface
