import ShortRings.Rings

/-! Lemma 2 of `lovasz/SHORT_RINGS.md`: the loop of a ring, its number of steps, and the parity of
the number of cycles that are left. -/

namespace ShortRings

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop Equiv

universe u
variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

/-- The loops of a 2-factor, read off from the left-out matching. -/
lemma match_of_eq (P : Odd3 a b c χ) {col : G → G} {π : Perm G} (hv : Valid a b c col)
    (hπ : IsLoops a b c χ π) (h : toggled a b c π = fac a b c col) : Match a χ col π := by
  intro g hg
  by_contra h1
  have hc := (hv (g * a)).1
  have h2 := (toggled_adj P hπ hg hc).2 h1
  rw [h, fac_iff (invs P) hv hc] at h2
  exact h2 rfl

open Classical in
/-- The elements of a hexagon at which the ring's loop starts a step, seen from the exit. -/
noncomputable def parts (a b s : G) : Finset G :=
  if s = a then {1} else if s = b then {1, a * b, b * a} else {1, a * b}

namespace Hexa
variable (H : Hexa a b c χ)
include H

lemma card_parts (s : G) : (parts a b s).card = aEdges a b s := by
  classical
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, -, -, l1, -⟩ := H.ineq
  unfold parts aEdges
  split_ifs
  · simp
  · rw [Finset.card_insert_of_notMem (by simp [n3.symm, n4.symm]), Finset.card_pair l1.symm]
  · rw [Finset.card_pair n3.symm]

lemma parts_mem {s d : G} (hd : d ∈ parts a b s) : d = 1 ∨ d = a * b ∨ d = b * a := by
  unfold parts at hd
  split_ifs at hd <;> simp at hd <;> tauto

lemma parts_iff {s d : G} (hs : s = a ∨ s = b ∨ s = a * b * a)
    (hd : d ∈ Subgroup.closure {a, b}) (hχ : χ d = 1) :
    d ∈ parts a b s ↔ tab a b c s (d * a) ≠ a := by
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨m1, m2, m3, m4⟩, ⟨k1, k2, k3⟩, l1, l2, l3⟩ := H.ineq
  have I := H.I
  have hac := I.ac
  have hbc := I.bc
  have hab := I.ab
  have e1 := H.aa
  have hd' : d = 1 ∨ d = a * b ∨ d = b * a := by
    rcases H.mem.1 hd with h | h | h | h | h | h
    · exact Or.inl h
    · rw [h, H.xa] at hχ; exact absurd hχ (by decide)
    · exact Or.inr (Or.inl h)
    · rw [h] at hχ; simp [H.xa, H.xb] at hχ
    · exact Or.inr (Or.inr h)
    · rw [h, H.xb] at hχ; exact absurd hχ (by decide)
  clear hd hχ
  rcases hs with rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl <;>
    simp [parts, tab, *, Ne.symm]

end Hexa

namespace Ring
variable (H : Hexa a b c χ) {r : ℕ} {s : ℕ → G} (R : Ring a b c r s)
include H R

lemma chi_pt : ∀ i ≤ r, χ (ringPt c s i) = 1 := by
  intro i
  induction i with
  | zero => intro _; exact map_one χ
  | succ i ih =>
    intro h
    rw [ringPt, map_mul, map_mul, ih (by omega), H.xc, (H.s_mem (R.letters i (by omega))).2.2.2]
    rfl

section
variable {π : Perm G} (hπ : IsLoops a b c χ π) (T : Toggles a b c b r s (toggled a b c π))
include hπ T

/-- One step of the ring's loop. -/
lemma loop_step {i : ℕ} (hi : i < r) {d : G} (hd : d ∈ Subgroup.closure {a, b}) (hχ : χ d = 1) :
    π (ringPt c s (i + 1) * d) = ringPt c s (i + 1) * (d * a) * tab a b c (s i) (d * a) := by
  obtain ⟨col, hv, e⟩ := T.factor.exists_col H.I
  have hm := match_of_eq H.toOdd3 hv hπ e
  rw [e] at T
  have h := (R.toggles_iff H hv).1 T
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  rw [hm _ (by rw [map_mul, R.chi_pt H (i + 1) hi, hχ]; rfl), mul_assoc (ringPt c s (i + 1)),
    h.1 i hi _ (mul_mem hd hA)]

lemma loop_off {g : G} (hg : ∀ i < r, (g : Hx a b) ≠ ringPt c s (i + 1)) : π g = g := by
  by_contra h1
  have h2 := (hπ g h1).1
  obtain ⟨col, hv, e⟩ := T.factor.exists_col H.I
  have hm := match_of_eq H.toOdd3 hv hπ e
  rw [e] at T
  have h := (R.toggles_iff H hv).1 T
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  refine h1 ?_
  rw [hm g h2, h.2 _ fun i hi => by rw [H.mk_mul _ hA]; exact hg i hi, H.aa]

/-- The moved elements of a hexagon. -/
lemma moved_iff {i : ℕ} (hi : i < r) {d : G} (hd : d ∈ Subgroup.closure {a, b}) :
    π (ringPt c s (i + 1) * d) ≠ ringPt c s (i + 1) * d ↔ d ∈ parts a b (s i) := by
  have hy := R.chi_pt H (i + 1) hi
  rcases Int.units_eq_one_or (χ d) with hχ | hχ
  · rw [R.loop_step H hπ T hi hd hχ, H.parts_iff (R.letters i hi) hd hχ, not_iff_not]
    constructor
    · intro h
      have : d * a * tab a b c (s i) (d * a) = d * a * a := by
        rw [H.aa]; rw [mul_assoc] at h; exact mul_left_cancel h
      exact mul_left_cancel this
    · intro h; rw [h, mul_assoc, H.aa]
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · have := (hπ _ h).1
      rw [map_mul, hy, hχ] at this; exact absurd this (by decide)
    · rcases H.parts_mem h with rfl | rfl | rfl <;> simp [H.xa, H.xb] at hχ

/-- The loop runs from the exit of a hexagon through its moved elements to the entry, and then to
the exit of the hexagon before. -/
lemma loop_run {i : ℕ} (hi : i < r) : (∀ d ∈ parts a b (s i),
    π.SameCycle (ringPt c s (i + 1)) (ringPt c s (i + 1) * d)) ∧
    π.SameCycle (ringPt c s (i + 1)) (ringPt c s i) := by
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, ⟨m1, m2, m3, m4⟩, ⟨k1, k2, k3⟩, l1, l2, l3⟩ := H.ineq
  have hen := R.entry H i hi
  have st := fun d hd hχ => R.loop_step H hπ T hi (d := d) hd hχ
  set y := ringPt c s (i + 1)
  have hA : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have hB : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have s1 := st 1 (Subgroup.one_mem _) (map_one χ)
  have s2 := st (a * b) (mul_mem hA hB) (by simp [H.xa, H.xb])
  have s3 := st (b * a) (mul_mem hB hA) (by simp [H.xa, H.xb])
  have sc : ∀ g h, π g = h → π.SameCycle g h := fun g h e => e ▸ Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  have hex : y * s i * c = ringPt c s i := by rw [hen, H.cc]
  have hs := R.letters i hi
  rw [one_mul, mul_one] at s1
  rcases hs with h | h | h <;> rw [h] at s1 s2 s3 hex ⊢
  · have e1 : π y = ringPt c s i := by rw [s1, H.tab_c.2 (Or.inr rfl), hex]
    refine ⟨fun d hd => ?_, sc _ _ e1⟩
    have : d = 1 := by simpa [parts] using hd
    rw [this, mul_one]
  · have e1 : π y = y * (a * b) := by rw [s1, ← mul_assoc]; simp [tab, *, Ne.symm]
    have e2 : π (y * (a * b)) = y * (b * a) := by
      have : tab a b c b (a * b * a) = b := by simp [tab, *, Ne.symm]
      rw [s2, this, mul_assoc, H.braid]
    have e3 : π (y * (b * a)) = ringPt c s i := by
      rw [s3, H.aa, H.tab_c.2 (Or.inr rfl), hex]
    have t1 := sc _ _ e1
    have t2 := t1.trans (sc _ _ e2)
    refine ⟨fun d hd => ?_, t2.trans (sc _ _ e3)⟩
    rcases H.parts_mem hd with rfl | rfl | rfl
    exacts [by rw [mul_one], t1, t2]
  · have e1 : π y = y * (a * b) := by rw [s1, ← mul_assoc]; simp [tab, *, Ne.symm]
    have e2 : π (y * (a * b)) = ringPt c s i := by
      rw [s2, H.tab_c.2 (Or.inr rfl), hex]
    have t1 := sc _ _ e1
    refine ⟨fun d hd => ?_, t1.trans (sc _ _ e2)⟩
    have : d = 1 ∨ d = a * b := by simpa [parts, m4, k3] using hd
    rcases this with rfl | rfl
    exacts [by rw [mul_one], t1]

/-- Everything that moves is on one cycle. -/
lemma loop_isCycle : π.IsCycle := by
  have h1 : ∀ n ≤ r, π.SameCycle 1 (ringPt c s n) := by
    intro n
    induction n with
    | zero => intro _; exact Perm.SameCycle.refl _ _
    | succ n ih => intro h; exact (ih (by omega)).trans (R.loop_run H hπ T (by omega)).2.symm
  have hr := R.pos
  have h2 : π 1 ≠ 1 := by
    have := (R.moved_iff H hπ T (i := r - 1) (by omega) (Subgroup.one_mem _)).2
      (by unfold parts; split_ifs <;> simp)
    rwa [mul_one, Nat.sub_add_cancel hr, R.closed] at this
  refine ⟨1, h2, fun g hg => ?_⟩
  rcases cases_hex (a := a) (b := b) (c := c) (r := r) (s := s) g with h | ⟨i, hi, d, hd, rfl⟩
  · exact absurd (R.loop_off H hπ T h) hg
  · exact (h1 (i + 1) hi).trans ((R.loop_run H hπ T hi).1 d ((R.moved_iff H hπ T hi hd).1 hg))

/-- The number of steps of the ring's loop. -/
lemma loop_card [Fintype G] [DecidableEq G] :
    π.support.card = ∑ i ∈ Finset.range r, aEdges a b (s i) := by
  have hcl : ∀ i, ∀ d ∈ parts a b (s i), d ∈ Subgroup.closure ({a, b} : Set G) := fun i d hd =>
    H.mem.2 (by rcases H.parts_mem hd with h | h | h <;> simp [h])
  have e : π.support = (Finset.range r).biUnion fun i =>
      (parts a b (s i)).image fun d => ringPt c s (i + 1) * d := by
    ext g
    simp only [Perm.mem_support, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hg
      rcases cases_hex (a := a) (b := b) (c := c) (r := r) (s := s) g with
        h | ⟨i, hi, d, hd, rfl⟩
      · exact absurd (R.loop_off H hπ T h) hg
      · exact ⟨i, hi, d, (R.moved_iff H hπ T hi hd).1 hg, rfl⟩
    · rintro ⟨i, hi, d, hd, rfl⟩
      exact (R.moved_iff H hπ T hi (hcl i d hd)).2 hd
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_image_of_injective _ (mul_right_injective _), H.card_parts]
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    simp only [Finset.mem_image] at hg hg'
    obtain ⟨d, hd, rfl⟩ := hg
    obtain ⟨d', hd', h⟩ := hg'
    refine hij (R.hex_inj (by simpa using hi) (by simpa using hj) ?_)
    rw [← H.mk_mul (ringPt c s (i + 1)) (hcl i d hd), ← h, H.mk_mul _ (hcl j d' hd')]

end

omit H R in
lemma parity_sum (r : ℕ) (s : ℕ → G) :
    Even (∑ i ∈ Finset.range r, aEdges a b (s i)) ↔ Even (shortSteps a b r s) := by
  classical
  rw [shortSteps, Finset.card_filter]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.even_add, Nat.even_add, ih]
    refine iff_congr Iff.rfl ?_
    unfold aEdges
    by_cases h1 : s r = a <;> by_cases h2 : s r = b <;> simp [h1, h2] <;> split_ifs <;> decide

/-- **Lemma 2** of `SHORT_RINGS.md`. A ring is toggled in the 2-factor of all `b`- and `c`-edges.
There is a loop `π` of steps `ab`, `ac` with the same effect. It has `λ` steps, where `λ` is the
number of `sᵢ = a`, plus twice the number of `sᵢ = aba`, plus three times the number of `sᵢ = b`.
If it passes `λ` different points, `v - λ + 1` cycles are left, where `v` is the number of points.
If `v` is even, this is odd exactly when an even number of the `sᵢ` lie in `{a, b}`. -/
theorem lemma_2 [Fintype G] [DecidableEq G] {F : SimpleGraph G} (hF : Toggles a b c b r s F) :
    ∃ π : Perm G, IsLoops a b c χ π ∧ toggled a b c π = F ∧ π.IsCycle ∧
      π.support.card = ∑ i ∈ Finset.range r, aEdges a b (s i) ∧
      (DistinctPts b c π →
        cycles F + ∑ i ∈ Finset.range r, aEdges a b (s i) = Nat.card (Pt b c) + 1 ∧
        (Even (Nat.card (Pt b c)) → (Odd (cycles F) ↔ Even (shortSteps a b r s)))) := by
  obtain ⟨π, ⟨hπ, rfl⟩, -⟩ := lemma_3 H.toOdd3 hF.factor
  have h1 := R.loop_isCycle H hπ hF
  have h2 := R.loop_card H hπ hF
  refine ⟨π, hπ, rfl, h1, h2, fun hd => ?_⟩
  have h3 : cycles (toggled a b c π) + ∑ i ∈ Finset.range r, aEdges a b (s i) =
      Nat.card (Pt b c) + 1 := by
    rw [← h2]; convert cycles_toggled H.toOdd3 hπ h1 hd
  refine ⟨h3, fun hv => ?_⟩
  rw [← parity_sum r s]
  have h4 : Odd (cycles (toggled a b c π) + ∑ i ∈ Finset.range r, aEdges a b (s i)) := by
    rw [h3]; exact hv.add_one
  rw [Nat.odd_add] at h4
  exact h4

end Ring

end ShortRings
