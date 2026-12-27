import OverlapOrder3.Points
import OverlapOrder3.Pure

/-! Off the closed walk the hexagon graph has no small cut with large sides on both sides. Each face
at the walk visits it once, so it runs from one site to the next site of the same kind. A small cut
meets few of these runs, and `no_big_cut` shows that all others of one kind lie on one side. -/

set_option linter.unusedSectionVars false

namespace Order3

open HexMap

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G]

namespace Trio
variable {T : Trio G} {m : ℕ} (B : Big T m) {d : G} {ε : ℤ}

/-- The run of the face through `tⁱ d` lies in `A`. -/
def Arc (T : Trio G) (d : G) (A : Finset G) (i : ℤ) : Prop :=
  ∀ j, 1 ≤ j → j + 3 ≤ 2 * orderOf (T.a * T.c) → T.zig.ψ^[j] (T.t ^ i * d) ∈ A

include B

lemma le_ord : m ≤ orderOf (T.a * T.c) := by
  have h := B.far (orderOf (T.a * T.c) : ℤ) (by
    rw [zpow_natCast, pow_orderOf_eq_one, mul_one, T.b2]; exact Subgroup.one_mem _)
  exact Nat.le_of_dvd (orderOf_pos _) (by exact_mod_cast h)

omit B in
lemma Base.pt_ψ (g : G) : T.pt (T.zig.ψ g) = T.pt g := by
  rw [← pt_φ, T.zig.φψ]

omit B in
lemma pt_ψi (n : ℕ) (g : G) : T.pt (T.zig.ψ^[n] g) = T.pt g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Base.pt_ψ, ih]

/-- Points along the closed walk are different. -/
lemma pt_walk (D : T.Base d ε) {i j : ℤ} (h : T.pt (T.t ^ i * d) = T.pt (T.t ^ j * d)) :
    T.t ^ i = T.t ^ j := by
  have h1 : T.t ^ (-i + j) = 1 := by
    rw [pt_eq] at h
    rcases D with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · apply B.ring1
      rwa [mul_one, mul_one, ← zpow_neg, ← zpow_add] at h
    · apply B.ring3
      rw [mul_inv_rev, T.bi, ← zpow_neg] at h
      rw [zpow_add]
      simpa only [mul_assoc] using h
  rw [zpow_add, zpow_neg, inv_mul_eq_one] at h1
  exact h1

/-- The face visits the walk only once. -/
lemma ψ_notD (D : T.Base d ε) {n : ℕ} (h0 : 0 < n) (hn : n < 2 * orderOf (T.a * T.c)) (i : ℤ) :
    T.zig.ψ^[n] (T.t ^ i * d) ∉ T.zig.D := by
  intro h
  have h1 := pt_ψi (T := T) n (T.t ^ i * d)
  have key : T.zig.ψ^[n] (T.t ^ i * d) = T.t ^ i * d := by
    obtain ⟨j, hj⟩ := T.mem_D.1 h
    rcases D with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · rcases hj with hj | hj
      · rw [hj] at h1 ⊢
        rw [mul_one, pt_walk B (Or.inl ⟨rfl, rfl⟩) (i := j) (j := i) (by rwa [mul_one])]
      · exfalso
        rw [hj, pt_eq, mul_inv_rev, T.bi, ← zpow_neg, mul_one, mul_assoc, ← zpow_add] at h1
        exact B.ring2 _ h1
    · rcases hj with hj | hj
      · exfalso
        rw [hj, eq_comm, pt_eq, mul_inv_rev, T.bi, ← zpow_neg, mul_assoc, ← zpow_add] at h1
        exact B.ring2 _ h1
      · rw [hj] at h1 ⊢
        rw [pt_walk B (Or.inr ⟨rfl, rfl⟩) h1]
  -- so the number of steps is a multiple of the period
  have hx := T.x_ψi n (T.t ^ i * d)
  rw [key] at hx
  have hev : Even n := by
    by_contra ho
    rw [Nat.not_even_iff_odd] at ho
    rw [ho.neg_one_pow] at hx
    rcases T.x1 (T.t ^ i * d) with h' | h' <;> rw [h'] at hx <;> exact absurd hx (by decide)
  obtain ⟨q, rfl⟩ := hev
  rw [← two_mul] at key h0 hn
  have h2 : (T.a * T.c) ^ q = 1 := by
    rcases T.x1 (T.t ^ i * d) with h' | h'
    · rw [T.ψ2_e h'] at key; exact mul_eq_left.1 key
    · rw [T.ψ2_o h'] at key
      have := mul_eq_left.1 key
      rw [show T.c * T.a = (T.a * T.c)⁻¹ by rw [mul_inv_rev, T.ai, T.ci], inv_pow, inv_eq_one] at this
      exact this
  have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)
  omega

lemma arc_V (D : T.Base d ε) (i : ℤ) : Arc T d T.zig.V i := by
  intro j h1 h3
  rw [Zig.mem_V]
  rintro ⟨e, he, h | h | h⟩
  · exact ψ_notD B D (by omega) (by omega) i (h ▸ he)
  · refine ψ_notD B D (n := j + 1) (by omega) (by omega) i ?_
    rw [Function.iterate_succ_apply', h, T.zig.ψφ]; exact he
  · refine ψ_notD B D (n := j + 2) (by omega) (by omega) i ?_
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, T.zig.ψφ, T.zig.ψφ]; exact he

omit B in
/-- The last dart of a run is in the hexagon of the next site of the same kind. -/
lemma arc_last (D : T.Base d ε) (h3 : 3 ≤ orderOf (T.a * T.c)) {A : Finset G} (hA : TC T.zig A)
    {i : ℤ} (h : Arc T d A i) : T.t ^ i * T.zig.ψ d ∈ A ∧ T.t ^ (i - ε) * T.zig.ψ d ∈ A := by
  constructor
  · have := h 1 le_rfl (by omega)
    rwa [Function.iterate_one, T.ψ_t] at this
  · have h1 := h (2 * orderOf (T.a * T.c) - 3) (by omega) (by omega)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ 2 * orderOf (T.a * T.c) by omega)
    have h2 := T.ψ_period (T.t ^ i * d)
    rw [hq] at h1 h2
    rw [Nat.add_sub_cancel] at h1
    have h3 : T.zig.ψ^[q] (T.t ^ i * d) = T.zig.φ (T.zig.φ (T.zig.φ (T.t ^ i * d))) := by
      conv_rhs => rw [← h2]
      rw [show q + 3 = q + 2 + 1 by ring, T.φψs, show q + 2 = q + 1 + 1 by ring, T.φψs, T.φψs]
    rw [h3, T.φ_t, T.φ_t, T.φ_t] at h1
    have h4 : T.zig.τ (T.t ^ (i - ε) * T.zig.ψ d) = T.t ^ i * T.zig.φ (T.zig.φ (T.zig.φ d)) := by
      rw [T.zτ, T.tau_t, ← T.zτ, D.turn, T.ttL, sub_add_cancel]
    exact (T.zig.TC_iff hA).1 (h4 ▸ h1)

omit B in
/-- The darts of the edges cut by `A`, in a form that meets every face that changes sides. -/
noncomputable def bdc (T : Trio G) (A : Finset G) : Finset (G ⧸ T.Dp) :=
  ((cut T.zig T.zig.V A).image T.zig.τ ∪ (cut T.zig T.zig.V A).image T.zig.φ).image T.pt

omit B in
lemma card_bdc (A : Finset G) : (bdc T A).card ≤ 2 * (cut T.zig T.zig.V A).card := by
  refine Finset.card_image_le.trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := cut T.zig T.zig.V A) (f := T.zig.τ)
  have h2 := Finset.card_image_le (s := cut T.zig T.zig.V A) (f := T.zig.φ)
  omega

/-- A run that avoids the cut lies on one side. -/
lemma dich (D : T.Base d ε) {A : Finset G} (hA : TC T.zig A) {i : ℤ}
    (h : T.pt (T.t ^ i * d) ∉ bdc T A) : Arc T d A i ∨ Arc T d (T.zig.V \ A) i := by
  have hV := arc_V B D i
  have step : ∀ j, 1 ≤ j → j + 1 + 3 ≤ 2 * orderOf (T.a * T.c) →
      (T.zig.ψ^[j + 1] (T.t ^ i * d) ∈ A ↔ T.zig.ψ^[j] (T.t ^ i * d) ∈ A) := by
    intro j h1 h3
    have v0 := hV j h1 (by omega)
    have v1 := hV (j + 1) (by omega) h3
    have hp := pt_ψi (T := T) j (T.t ^ i * d)
    rw [Function.iterate_succ_apply'] at v1 ⊢
    generalize T.zig.ψ^[j] (T.t ^ i * d) = x at v0 v1 hp ⊢
    have tt : T.zig.τ (T.zig.τ x) ∈ A ↔ x ∈ A := by rw [T.zig.TC_iff hA, T.zig.TC_iff hA]
    have vt : T.zig.τ (T.zig.τ x) ∈ T.zig.V := T.zig.TC_V _ (T.zig.TC_V _ v0)
    constructor
    · intro h4
      by_contra h5
      apply h
      rw [← hp]
      refine Finset.mem_image_of_mem _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨T.zig.ψ x, mem_cut.2 ⟨h4, ?_, ?_⟩, T.zig.φψ x⟩))
      · rw [Zig.ψ, T.zig.aa]; exact vt
      · rw [Zig.ψ, T.zig.aa, tt]; exact h5
    · intro h4
      by_contra h5
      apply h
      rw [← hp]
      exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_image.2
        ⟨T.zig.τ (T.zig.τ x), mem_cut.2 ⟨tt.2 h4, v1, h5⟩, T.zig.ttt x⟩))
  by_cases h1 : T.zig.ψ^[1] (T.t ^ i * d) ∈ A
  · left
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact h1
    | succ j hj ih => intro h3; exact (step j hj h3).2 (ih (by omega))
  · right
    have key : ∀ j, 1 ≤ j → j + 3 ≤ 2 * orderOf (T.a * T.c) → T.zig.ψ^[j] (T.t ^ i * d) ∉ A := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => intro _; exact h1
      | succ j hj ih => intro h3; exact fun h => ih (by omega) ((step j hj h3).1 h)
    exact fun j h1 h3 => Finset.mem_sdiff.2 ⟨hV j h1 h3, key j h1 h3⟩

/-- Among enough consecutive runs one avoids a given small set of points. -/
lemma window (D : T.Base d ε) (S : Finset (G ⧸ T.Dp)) {n : ℕ} (hn : S.card < n)
    (hk : n ≤ orderOf T.t) (i : ℤ) : ∃ j : ℕ, j < n ∧ T.pt (T.t ^ (i + j) * d) ∉ S := by
  by_contra hno
  push Not at hno
  have := Finset.card_le_card_of_injOn (s := Finset.range n) (t := S)
    (fun j : ℕ => T.pt (T.t ^ (i + j) * d)) (fun j hj => hno j (by simpa using hj)) (by
      intro x hx y hy h
      have h1 := pt_walk B D h
      rw [zpow_add, zpow_add, mul_left_cancel_iff, zpow_natCast, zpow_natCast] at h1
      rw [Finset.coe_range, Set.mem_Iio] at hx hy
      exact pow_injOn_Iio_orderOf (by simpa using hx.trans_le hk) (by simpa using hy.trans_le hk) h1)
  rw [Finset.card_range] at this
  omega

/-- A run in a set with few leaving edges gives a whole face in it. -/
lemma arc_whole {X : Finset G} (hX : TC T.zig X) (hc : (cut T.zig Finset.univ X).card ≤ 738)
    (hm : 2953 ≤ m) {i : ℤ} (h : ∀ j, 1 ≤ j → j + 3 ≤ 2 * orderOf (T.a * T.c) →
      T.zig.ψ^[j] (T.t ^ i * d) ∈ X) : (whole T X).Nonempty := by
  have h1 := le_ord B
  refine whole_of_arc B hX hc (by omega) (x := T.zig.ψ^[1478] (T.t ^ i * d)) fun n hn => ?_
  have e : T.zig.φ^[n] (T.zig.ψ^[1478] (T.t ^ i * d)) = T.zig.ψ^[1478 - n] (T.t ^ i * d) := by
    rw [show 1478 = n + (1478 - n) by omega, Function.iterate_add_apply, T.φψi]
    congr 1; omega
  rw [e]
  exact h _ (by omega) (by omega)

/-- The darts of `X` at sites are counted by their kind and by a run. -/
lemma sites_count {X : Finset G} (hXV : X ⊆ T.zig.V) (S : Finset (G ⧸ T.Dp)) (n : ℕ)
    (h : ∀ d ε, T.Base d ε → ∀ l : ℤ, T.t ^ l * T.zig.ψ d ∈ X → ∃ j < n, T.pt (T.t ^ (l + (j : ℕ)) * d) ∈ S) :
    (cut T.zig Finset.univ X).card ≤ (cut T.zig T.zig.V X).card + 2 * (S.card * n) := by
  classical
  have hsub : cut T.zig Finset.univ X ⊆ cut T.zig T.zig.V X ∪ T.zig.sites X := by
    intro g hg
    rw [mem_cut] at hg
    by_cases hv : T.zig.α g ∈ T.zig.V
    · exact Finset.mem_union_left _ (mem_cut.2 ⟨hg.1, hv, hg.2.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg.1, hv⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left ?_ _
  have one : ∀ d ε, T.Base d ε → ((T.zig.sites X).filter fun g => ∃ l : ℤ, g = T.t ^ l * T.zig.ψ d).card
      ≤ S.card * n := by
    intro d ε D
    have hch : ∀ g ∈ (T.zig.sites X).filter (fun g => ∃ l : ℤ, g = T.t ^ l * T.zig.ψ d),
        ∃ (l : ℤ) (j : ℕ), g = T.t ^ l * T.zig.ψ d ∧ j < n ∧ T.pt (T.t ^ (l + (j : ℕ)) * d) ∈ S := by
      intro g hg
      obtain ⟨h1, l, rfl⟩ := Finset.mem_filter.1 hg
      obtain ⟨j, hj, hj'⟩ := h d ε D l (Finset.mem_filter.1 h1).1
      exact ⟨l, j, rfl, hj, hj'⟩
    choose! l j h1 h2 h3 using hch
    have := Finset.card_le_card_of_injOn (t := S ×ˢ Finset.range n)
      (fun g => (T.pt (T.t ^ (l g + (j g : ℕ)) * d), j g)) (fun g hg => by
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
        exact ⟨h3 g hg, h2 g hg⟩) (by
        intro g hg g' hg' e
        simp only [Prod.mk.injEq] at e
        have e1 := pt_walk B D e.1
        rw [e.2, zpow_add, zpow_add, mul_right_cancel_iff] at e1
        rw [h1 g hg, h1 g' hg', e1])
    rwa [Finset.card_product, Finset.card_range] at this
  have hu : T.zig.sites X ⊆
      ((T.zig.sites X).filter fun g => ∃ l : ℤ, g = T.t ^ l * T.zig.ψ 1) ∪
      ((T.zig.sites X).filter fun g => ∃ l : ℤ, g = T.t ^ l * T.zig.ψ T.b) := by
    intro g hg
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hg
    rw [Zig.mem_V, not_not] at h2
    obtain ⟨l, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := T.site_kind (T.zig.mem_V.1 (hXV h1)) h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hg, l, h3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hg, l, h3⟩)
  have h1 := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have h2 := one 1 1 (Or.inl ⟨rfl, rfl⟩)
  have h3 := one T.b (-1) (Or.inr ⟨rfl, rfl⟩)
  omega

end Trio
end Order3
