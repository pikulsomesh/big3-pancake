import OddSharp.Sites

/-! A set of hexagons with `c` leaving edges and without a whole face has at most `c (c - 2)` darts:
the faces next to a run of a face in the set are different, and each of them has a leaving edge. -/

set_option linter.unusedSectionVars false

namespace ChainsMod

open HexMap Order3 Order3.Trio

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {T : Trio G} {m : ℕ}

lemma pt_iter (n : ℕ) (g : G) : T.pt (T.zig.φ^[n] g) = T.pt g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', pt_φ, ih]

lemma x_iter (n : ℕ) (g : G) : T.χ (T.zig.φ^[n] g) = (-1) ^ n * T.χ g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ y, T.χ (T.zig.φ y) = - T.χ y := fun y => by
      rcases T.x1 y with h | h
      · rw [φ_e h, T.x_c]
      · rw [φ_o h, T.x_a]
    rw [Function.iterate_succ_apply', h, ih, pow_succ]; simp

/-- The faces on the other side of the edges of a face are different. -/
lemma across_inj (B : Big T m) (g : G) {i j : ℕ} (hij : i < j) (hj : j - i < 2 * m)
    (h : T.pt (T.zig.α (T.zig.φ^[i] g)) = T.pt (T.zig.α (T.zig.φ^[j] g))) : False := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij.le
  rw [add_comm i k, Function.iterate_add_apply] at h
  set z := T.zig.φ^[i] g with hz
  have k0 : 0 < k := by omega
  have k1 : k < 2 * m := by omega
  have ha : ∀ y, T.zig.α y = y * T.b := fun _ => rfl
  rw [ha, ha, pt_eq] at h
  have hd : z⁻¹ * T.zig.φ^[k] z ∈ T.Dp := T.pt_eq.1 (pt_iter k z).symm
  have hb : T.b * (z⁻¹ * T.zig.φ^[k] z) * T.b ∈ T.Dp := by
    rwa [mul_inv_rev, T.bi, mul_assoc, ← mul_assoc z⁻¹, ← mul_assoc T.b] at h
  have hx := B.refl _ hd hb
  rw [map_mul, x_iter, map_inv, mul_comm, mul_assoc, mul_inv_cancel, mul_one] at hx
  have hev : Even k := by
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_one_pow] at hx
    exact absurd hx (by decide)
  obtain ⟨n, hn⟩ := hev
  obtain rfl : k = 2 * n := by omega
  have key : ∃ q : ℤ, (q = n ∨ q = -n) ∧ T.b * (T.a * T.c) ^ q * T.b ∈ T.Dp := by
    rcases T.x1 z with h1 | h1
    · refine ⟨-n, Or.inr rfl, ?_⟩
      rwa [φ2_e h1, inv_mul_cancel_left] at hb
    · refine ⟨n, Or.inl rfl, ?_⟩
      rwa [φ2_o h1, inv_mul_cancel_left] at hb
  obtain ⟨q, hq, h3⟩ := key
  have h4 : m ∣ n := by
    have := B.far q h3
    rcases hq with rfl | rfl
    · exact Int.natCast_dvd_natCast.1 this
    · exact Int.natCast_dvd_natCast.1 ((dvd_neg).1 this)
  have := Nat.le_of_dvd (by omega) h4
  omega

/-- A run of a face in a set without whole faces is shorter than the number of leaving edges. -/
lemma run_short (B : Big T m) {X : Finset G} (hX : TC T.zig X)
    (hm : (cut T.zig Finset.univ X).card < m) (hw : ¬ (whole T X).Nonempty) {x : G} (hx : x ∈ X) :
    ∃ i < (cut T.zig Finset.univ X).card - 2, T.zig.φ^[i] x ∈ cut T.zig Finset.univ X := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = (cut T.zig Finset.univ X).card := ⟨_, rfl⟩
  rw [← hc] at hm ⊢
  by_contra hno
  push Not at hno
  have hin : ∀ i, i + 2 ≤ c ∨ i = 0 → T.zig.φ^[i] x ∈ X := by
    intro i
    induction i with
    | zero => intro _; exact hx
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply']
      have h1 := ih (by omega)
      refine hX _ ?_
      by_contra h
      exact hno i (by omega) (mem_cut.2 ⟨h1, Finset.mem_univ _, h⟩)
  set y := T.zig.ψ x with hy
  have e : T.zig.φ y = x := T.zig.φψ x
  have it : ∀ i, T.zig.φ^[i + 1] y = T.zig.φ^[i] x := fun i => by
    rw [Function.iterate_succ_apply, e]
  -- each face has a dart in `X`
  have mt : ∀ i < c, ∃ z ∈ X, T.pt z = T.pt (T.zig.α (T.zig.φ^[i] y)) := by
    intro i hi
    rcases i with _ | i
    · refine ⟨T.zig.α y, ?_, rfl⟩
      have h1 : T.zig.τ (T.zig.α y) ∈ X := by
        change T.zig.φ y ∈ X; rwa [e]
      exact (T.zig.TC_iff hX).1 h1
    · refine ⟨T.zig.τ (T.zig.φ^[i] x), hX _ (hin i (by omega)), ?_⟩
      rw [it, ← T.zig.φa, pt_φ]
  have cr : ∀ z ∈ X, T.pt z ∈ cross T X := fun z hz => by
    by_contra h
    exact hw ⟨_, whole_of hX hz h⟩
  let f : ℕ → G ⧸ T.Dp := fun i => T.pt (T.zig.α (T.zig.φ^[i] y))
  have hsub : insert (T.pt x) ((Finset.range c).image f) ⊆ cross T X := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact cr x hx
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨z, hz, h1⟩ := mt i (Finset.mem_range.1 hi)
      change T.pt (T.zig.α (T.zig.φ^[i] y)) ∈ _
      rw [← h1]; exact cr z hz
  have h1 : ((Finset.range c).image f).card = c := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj h
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h2 | h2 | h2
    · exact (across_inj B y h2 (by omega) h).elim
    · exact h2
    · exact (across_inj B y h2 (by omega) h.symm).elim
  have h2 : T.pt x ∉ (Finset.range c).image f := by
    rw [Finset.mem_image]
    rintro ⟨i, -, h⟩
    have h : T.pt (T.zig.φ^[i] y * T.b) = T.pt x := h
    rw [← e, pt_φ, ← pt_iter i y, eq_comm, pt_eq, inv_mul_cancel_left] at h
    exact B.ring2 0 (by simpa using h)
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem h2, h1] at h3
  have h4 := card_cross (T := T) X
  omega

/-- **Small sets.** -/
theorem card_runs (B : Big T m) {X : Finset G} (hX : TC T.zig X)
    (hm : (cut T.zig Finset.univ X).card < m) (hw : ¬ (whole T X).Nonempty) :
    X.card ≤ (cut T.zig Finset.univ X).card * ((cut T.zig Finset.univ X).card - 2) := by
  classical
  have h1 := fun x (hx : x ∈ X) => run_short B hX hm hw hx
  choose! f hf hf' using h1
  have h2 := Finset.card_le_card_of_injOn (s := X)
    (t := cut T.zig Finset.univ X ×ˢ Finset.range ((cut T.zig Finset.univ X).card - 2))
    (fun x => (T.zig.φ^[f x] x, f x))
    (fun x hx => by
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact ⟨hf' x hx, hf x hx⟩) (by
      intro x _ y _ h
      simp only [Prod.mk.injEq] at h
      rw [h.2] at h
      exact (Function.Injective.iterate (fun _ _ => T.zig.φ_inj) _) h.1)
  rwa [Finset.card_product, Finset.card_range] at h2

/-- As `OddSharp.card_small`, with the better count. -/
theorem card_small (B : Big T m) {A : Finset G} (hA : TC T.zig A) (hAV : A ⊆ T.zig.V) {n : ℕ}
    (hn : A.card ≤ n) (hm : n + 2 < m) (he : 2 * (cut T.zig T.zig.V A).card < m) :
    A.card ≤ 2 * (cut T.zig T.zig.V A).card * (2 * (cut T.zig T.zig.V A).card - 2) := by
  classical
  have ho := le_ord B
  have h1 := OddSharp.sites_le B hA hAV (by omega)
  have h2 : (cut T.zig Finset.univ A).card ≤ 2 * (cut T.zig T.zig.V A).card := by
    have hsub : cut T.zig Finset.univ A ⊆ cut T.zig T.zig.V A ∪ T.zig.sites A := by
      intro g hg
      rw [mem_cut] at hg
      by_cases hv : T.zig.α g ∈ T.zig.V
      · exact Finset.mem_union_left _ (mem_cut.2 ⟨hg.1, hv, hg.2.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg.1, hv⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h3 : ¬ (whole T A).Nonempty := by
    rintro ⟨p, hp⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
    have h4 : (Finset.range (orderOf (T.a * T.c))).card ≤ A.card := by
      refine Finset.card_le_card_of_injOn (fun j : ℕ => x * (T.a * T.c) ^ j) (fun j _ => ?_)
        fun j hj j' hj' h => ?_
      · exact mem_whole.1 hp _ (T.pt_mul x (pow_mem (mul_mem T.a_mem T.c_mem) j))
      · exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hj') (mul_left_cancel h)
    rw [Finset.card_range] at h4
    omega
  exact (card_runs B hA (by omega) h3).trans (Nat.mul_le_mul h2 (by omega))

end ChainsMod
