import Shifts.Parts

/-!
# From an action of a subgroup to an action of the whole group

A transitive set for a subgroup `G'` of `G` sits inside a set on which all of `G` acts. Tours found
there come back to the first set.
-/

open Equiv

universe u v w

namespace Shifts

variable {G' : Type u} {G : Type w} [Group G'] [Group G] {S : Set G}

/-- Every transitive `G'`-set is an orbit of `G'` in some `G`-set. -/
lemma exists_extension (φ : G' →* G) (hφ : Function.Injective φ) {V : Type v} [MulAction G' V]
    [MulAction.IsPretransitive G' V] (x₀ : V) :
    ∃ (L : Subgroup G) (i : V → G ⧸ L), Function.Injective i ∧ ∀ (g : G') v, i (g • v) = φ g • i v := by
  let L := (MulAction.stabilizer G' x₀).map φ
  choose c hc using fun v : V => MulAction.exists_smul_eq G' x₀ v
  have key : ∀ g h : G', ((φ g : G) : G ⧸ L) = (φ h : G) ↔ g • x₀ = h • x₀ := by
    intro g h
    rw [QuotientGroup.eq, ← map_inv, ← map_mul]
    constructor
    · rintro ⟨k, hk, e⟩
      rw [hφ e, SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hk
      exact hk.symm
    · intro e
      exact ⟨g⁻¹ * h, by
        rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul, ← e, inv_smul_smul], rfl⟩
  refine ⟨L, fun v => (φ (c v) : G), fun v w h => ?_, fun g v => ?_⟩
  · have := (key _ _).1 h
    rwa [hc, hc] at this
  · show ((φ (c (g • v)) : G) : G ⧸ L) = ((φ g * φ (c v) : G) : G ⧸ L)
    rw [← map_mul, key, hc, mul_smul, hc]

/-- Tours of an orbit of `G'` in a `G`-set are tours of the `G'`-set that it comes from. -/
theorem AllEdges.of_edgeFull {V : Type v} [MulAction G' V] [MulAction.IsPretransitive G' V]
    {V' : Type*} [Finite V'] [MulAction G V'] (φ : G' →* G) (i : V → V')
    (hi : Function.Injective i) (he : ∀ g v, i (g • v) = φ g • i v)
    (h : EdgeFull S φ.range V') : AllEdges (φ ⁻¹' S) V := by
  intro x r hr hrx
  obtain ⟨σ, s1, s2⟩ := h (i x) (φ r) hr ⟨r, rfl⟩ (by rw [← he]; exact fun h => hrx (hi h))
  have horb : ∀ v, i v ∈ MulAction.orbit φ.range (i x) := by
    intro v
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G' x v
    exact ⟨⟨φ g, g, rfl⟩, (he g x).symm⟩
  have hinv : ∀ w ∈ MulAction.orbit φ.range (i x), ∃ v, i v = w := by
    rintro _ ⟨⟨_, g, rfl⟩, rfl⟩
    exact ⟨g • x, he g x⟩
  choose f hf using fun v => hinv _ (s1.mem (horb v))
  choose f' hf' using fun v => hinv _ (s1.mem_inv (horb v))
  let κ : Perm V := ⟨f, f', fun v => hi (by rw [hf', hf]; exact σ.symm_apply_apply _),
    fun v => hi (by rw [hf, hf']; exact σ.apply_symm_apply _)⟩
  have h1 : ∀ v, i (κ v) = σ (i v) := hf
  have h2 : ∀ (n : ℕ) v, i ((κ ^ n) v) = (σ ^ n) (i v) := by
    intro n
    induction n with
    | zero => intro v; rfl
    | succ n ih => intro v; rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, ih, h1]
  refine ⟨κ, ⟨fun y hy => absurd trivial hy, fun y _ => ?_, fun y _ z => ⟨fun _ => ?_, fun _ => trivial⟩⟩,
    hi (by rw [h1, s2, he])⟩
  · obtain ⟨_, hs, ⟨g, rfl⟩, e⟩ := s1.arc _ (horb y)
    exact ⟨g, hs, trivial, hi (by rw [h1, e, he])⟩
  · obtain ⟨n, hn⟩ := ((s1.one _ (horb y) _).1 (horb z)).exists_nat_pow_eq
    exact ⟨n, hi (by rw [zpow_natCast, h2, hn])⟩

/-- Tours of the cosets of `1` show that the steps generate `H`. -/
lemma gen_of_edgeFull {H : Subgroup G} (h : EdgeFull S H G) (hr : ∃ r ∈ S, r ∈ H ∧ r ≠ 1) :
    H ≤ Subgroup.closure (S ∩ H) := by
  obtain ⟨r, hr, hrH, hr1⟩ := hr
  obtain ⟨σ, s1, -⟩ := h 1 r hr hrH (by rwa [smul_eq_mul, mul_one])
  have hstep : ∀ y ∈ MulAction.orbit H (1 : G), y ∈ Subgroup.closure (S ∩ H) →
      σ y ∈ Subgroup.closure (S ∩ H) := by
    intro y hy hyc
    obtain ⟨t, ht, htH, e⟩ := s1.arc y hy
    rw [e]; exact mul_mem (Subgroup.subset_closure ⟨ht, htH⟩) hyc
  have hstep' : ∀ y ∈ MulAction.orbit H (1 : G), y ∈ Subgroup.closure (S ∩ H) →
      σ⁻¹ y ∈ Subgroup.closure (S ∩ H) := by
    intro y hy hyc
    obtain ⟨t, ht, htH, e⟩ := s1.arc _ (s1.mem_inv hy)
    rw [show σ (σ⁻¹ y) = y from σ.apply_symm_apply y] at e
    have : σ⁻¹ y = t⁻¹ * y := by rw [eq_inv_mul_iff_mul_eq]; exact e.symm
    rw [this]; exact mul_mem (inv_mem (Subgroup.subset_closure ⟨ht, htH⟩)) hyc
  intro k hk
  have hko : k ∈ MulAction.orbit H (1 : G) := ⟨⟨k, hk⟩, mul_one k⟩
  obtain ⟨n, hn⟩ := (s1.one 1 (MulAction.mem_orbit_self 1) k).1 hko
  have hall : ∀ n : ℤ, (σ ^ n) 1 ∈ MulAction.orbit H (1 : G) ∧
      (σ ^ n) 1 ∈ Subgroup.closure (S ∩ H) := by
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨MulAction.mem_orbit_self 1, one_mem _⟩
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      exact ⟨s1.mem ih.1, hstep _ ih.1 ih.2⟩
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Perm.mul_apply]
      exact ⟨s1.mem_inv ih.1, hstep' _ ih.1 ih.2⟩
  rw [← hn]; exact (hall n).2

end Shifts
