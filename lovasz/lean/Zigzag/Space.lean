import Zigzag.Cuts
import Mathlib.LinearAlgebra.Trace

/-! Flows on the hexagon graph. An edge function is `ψ : G → ℚ`; `ψ g` belongs to the edge from the
hexagon of `g` to the hexagon of `ga`. -/

set_option linter.unusedSectionVars false

open Module

namespace Zigzag

universe u
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a x : G}

lemma finrank_of_proj (p : Submodule ℚ (G → ℚ)) (f : (G → ℚ) →ₗ[ℚ] (G → ℚ))
    (h : LinearMap.IsProj p f) : (finrank ℚ p : ℚ) = ∑ g, f (Pi.single g 1) g := by
  rw [← h.trace, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ G), Matrix.trace]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp

/-- Edge functions on the edges `L`; they are antisymmetric on edges inside `Q`. -/
def lam (a : G) (L Q : Finset G) : Submodule ℚ (G → ℚ) where
  carrier := {ψ | (∀ g, g ∉ L → ψ g = 0) ∧ ∀ g ∈ L, g * a ∈ Q → ψ (g * a) = - ψ g}
  add_mem' := by
    rintro ψ φ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun g hg => by simp [h1 g hg, h3 g hg], fun g hg hq => by
      simp only [Pi.add_apply, h2 g hg hq, h4 g hg hq]; ring⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => by simp⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2⟩
    exact ⟨fun g hg => by simp [h1 g hg], fun g hg hq => by
      simp only [Pi.smul_apply, h2 g hg hq, smul_eq_mul]; ring⟩

/-- Functions on the hexagons of `Q`. -/
def hexf (a x : G) (Q : Finset G) : Submodule ℚ (G → ℚ) where
  carrier := {μ | (∀ g, g ∉ Q → μ g = 0) ∧ ∀ g, μ (g * (a * x)) = μ g}
  add_mem' := by
    rintro ψ φ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun g hg => by simp [h1 g hg, h3 g hg], fun g => by simp [h2 g, h4 g]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2⟩
    exact ⟨fun g hg => by simp [h1 g hg], fun g => by simp [h2 g]⟩

/-- Sum of the three values at a hexagon. -/
def cst (a x : G) : (G → ℚ) →ₗ[ℚ] (G → ℚ) where
  toFun ψ g := ψ g + ψ (g * (a * x)) + ψ (g * (a * x) * (a * x))
  map_add' ψ φ := by funext g; simp only [Pi.add_apply]; ring
  map_smul' c ψ := by funext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Fintype G] [DecidableEq G] in
lemma cst_apply (ψ : G → ℚ) (g : G) :
    cst a x ψ g = ψ g + ψ (g * (a * x)) + ψ (g * (a * x) * (a * x)) := rfl

/-- Flows: the values at each hexagon add up to zero. -/
def flow (a x : G) (L Q : Finset G) : Submodule ℚ (G → ℚ) := lam a L Q ⊓ LinearMap.ker (cst a x)

/-- `L` is a set of edges of `Q`, symmetric inside `Q`. -/
structure Edges (a : G) (L Q : Finset G) : Prop where
  sub : L ⊆ Q
  symm : ∀ g ∈ L, g * a ∈ Q → g * a ∈ L

/-- Edges of `L` that leave `Q`. -/
def out (a : G) (L Q : Finset G) : Finset G := L.filter (fun g => g * a ∉ Q)

/-- The hexagon functions that do not change along `L`, and vanish where `L` leaves `Q`. -/
def con (a x : G) (L Q : Finset G) : Submodule ℚ (G → ℚ) where
  carrier := {μ | μ ∈ hexf a x Q ∧ ∀ g ∈ L, (g * a ∈ Q → μ (g * a) = μ g) ∧ (g * a ∉ Q → μ g = 0)}
  add_mem' := by
    rintro ψ φ ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨Submodule.add_mem _ h1 h3, fun g hg => ⟨fun h => by
      simp [(h2 g hg).1 h, (h4 g hg).1 h], fun h => by simp [(h2 g hg).2 h, (h4 g hg).2 h]⟩⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  smul_mem' := by
    rintro c ψ ⟨h1, h2⟩
    exact ⟨Submodule.smul_mem _ _ h1, fun g hg => ⟨fun h => by simp [(h2 g hg).1 h], fun h => by
      simp [(h2 g hg).2 h]⟩⟩

namespace Setup
variable (H : Setup a x)
include H

lemma finrank_lam {L Q : Finset G} (hL : Edges a L Q) :
    2 * finrank ℚ (lam a L Q) = L.card + (out a L Q).card := by
  let f : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun ψ g => if g ∈ L then (if g * a ∈ Q then (ψ g - ψ (g * a)) / 2 else ψ g) else 0
      map_add' := fun ψ φ => by
        funext g; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c ψ => by
        funext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hf : ∀ ψ g, f ψ g
      = if g ∈ L then (if g * a ∈ Q then (ψ g - ψ (g * a)) / 2 else ψ g) else 0 := fun _ _ => rfl
  have hproj : LinearMap.IsProj (lam a L Q) f := by
    refine ⟨fun ψ => ⟨fun g hg => by rw [hf]; simp [hg], fun g hg hq => ?_⟩, fun ψ hψ => ?_⟩
    · rw [hf, hf]
      simp only [hg, hq, hL.symm g hg hq, H.aa, hL.sub hg, ite_true]; ring
    · funext g
      rw [hf]
      by_cases hg : g ∈ L
      · by_cases hq : g * a ∈ Q
        · simp only [hg, hq, ite_true, hψ.2 g hg hq]; ring
        · simp [hg, hq]
      · simp [hg, hψ.1 g hg]
  have h1 := finrank_of_proj _ f hproj
  have h2 : ∀ g, f (Pi.single g 1) g
      = ((if g ∈ L then 1 else 0) + (if g ∈ out a L Q then 1 else 0)) / 2 := by
    intro g
    have hga : g * a ≠ g := fun h => H.a1 (by simpa using h)
    rw [hf]
    by_cases hg : g ∈ L <;> by_cases hq : g * a ∈ Q <;> simp [hg, hq, out, hga]
  rw [Finset.sum_congr rfl fun g _ => h2 g, ← Finset.sum_div, Finset.sum_add_distrib] at h1
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have : (2 * finrank ℚ (lam a L Q) : ℚ) = L.card + (out a L Q).card := by rw [h1]; ring
  exact_mod_cast this

omit [Fintype G] [DecidableEq G] in
lemma gt_ne (g : G) : g * (a * x) ≠ g ∧ g * (a * x) * (a * x) ≠ g := by
  refine ⟨fun h => H.t1 (by simpa using h), fun h => H.t1 ?_⟩
  have h1 := H.ttt g
  rw [h] at h1
  simpa using h1

lemma finrank_hexf {Q : Finset G} (hQ : TC a x Q) : 3 * finrank ℚ (hexf a x Q) = Q.card := by
  let f : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun ψ g => if g ∈ Q then cst a x ψ g / 3 else 0
      map_add' := fun ψ φ => by
        funext g; simp only [map_add, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c ψ => by
        funext g; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  have hf : ∀ ψ g, f ψ g = if g ∈ Q then cst a x ψ g / 3 else 0 := fun _ _ => rfl
  have hproj : LinearMap.IsProj (hexf a x Q) f := by
    refine ⟨fun ψ => ⟨fun g hg => by rw [hf]; simp [hg], fun g => ?_⟩, fun ψ hψ => ?_⟩
    · rw [hf, hf]
      simp only [H.TC_iff hQ, cst_apply, H.ttt]
      split_ifs <;> ring
    · funext g
      rw [hf]
      by_cases hg : g ∈ Q
      · simp only [hg, ite_true, cst_apply, hψ.2]; ring
      · simp [hg, hψ.1 g hg]
  have h1 := finrank_of_proj _ f hproj
  have h2 : ∀ g, f (Pi.single g 1) g = (if g ∈ Q then 1 else 0) / 3 := by
    intro g
    obtain ⟨h3, h4⟩ := H.gt_ne g
    rw [hf, cst_apply, Pi.single_eq_same, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun g _ => h2 g, ← Finset.sum_div] at h1
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  have : (3 * finrank ℚ (hexf a x Q) : ℚ) = Q.card := by rw [h1]; ring
  exact_mod_cast this

omit [DecidableEq G] in
lemma sum_t (f : G → ℚ) : ∑ g, f (g * (a * x)) = ∑ g, f g :=
  Equiv.sum_comp (Equiv.mulRight (a * x)) f

omit [DecidableEq G] in
lemma sum_a (f : G → ℚ) : ∑ g, f (g * a) = ∑ g, f g := Equiv.sum_comp (Equiv.mulRight a) f

omit H in
lemma flow_add (L Q : Finset G) :
    finrank ℚ (lam a L Q) = finrank ℚ ((lam a L Q).map (cst a x)) + finrank ℚ (flow a x L Q) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((cst a x).domRestrict (lam a L Q))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h]
  congr 1
  rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
  rfl

lemma map_cst_le {L Q : Finset G} (hL : Edges a L Q) (hQ : TC a x Q) :
    (lam a L Q).map (cst a x) ≤ hexf a x Q := by
  rintro _ ⟨ψ, hψ, rfl⟩
  refine ⟨fun g hg => ?_, fun g => ?_⟩
  · have h : ∀ g, g ∉ Q → ψ g = 0 := fun g hg => hψ.1 g fun h => hg (hL.sub h)
    have h1 : g * (a * x) ∉ Q := fun h' => hg ((H.TC_iff hQ).1 h')
    have h2 : g * (a * x) * (a * x) ∉ Q := fun h' => h1 ((H.TC_iff hQ).1 h')
    rw [cst_apply, h _ hg, h _ h1, h _ h2]; simp
  · simp only [cst_apply, H.ttt]; ring

lemma flow_lower {L Q : Finset G} (hL : Edges a L Q) (hQ : TC a x Q) :
    3 * (L.card + (out a L Q).card) ≤ 6 * finrank ℚ (flow a x L Q) + 2 * Q.card := by
  have h1 := flow_add (a := a) (x := x) L Q
  have h2 := Submodule.finrank_mono (H.map_cst_le hL hQ)
  have h3 := H.finrank_lam hL
  have h4 := H.finrank_hexf hQ
  omega

lemma flow_lower' {L Q : Finset G} (hL : Edges a L Q) (hQ : TC a x Q) (hne : Q.Nonempty)
    (hout : out a L Q = ∅) : 3 * L.card + 6 ≤ 6 * finrank ℚ (flow a x L Q) + 2 * Q.card := by
  have h1 := flow_add (a := a) (x := x) L Q
  have h3 := H.finrank_lam hL
  have h4 := H.finrank_hexf hQ
  have h2 : (lam a L Q).map (cst a x) < hexf a x Q := by
    refine lt_of_le_of_ne (H.map_cst_le hL hQ) fun heq => ?_
    have hind : (fun g => if g ∈ Q then (1 : ℚ) else 0) ∈ hexf a x Q :=
      ⟨fun g hg => by simp [hg], fun g => by simp only [H.TC_iff hQ]⟩
    rw [← heq] at hind
    obtain ⟨ψ, hψ, h5⟩ := hind
    have h6 : ∑ g, ψ g = 0 := by
      have h7 : ∀ g, ψ (g * a) = - ψ g := by
        intro g
        by_cases hg : g ∈ L
        · refine hψ.2 g hg ?_
          by_contra h8
          have : g ∈ out a L Q := by simp [out, hg, h8]
          rw [hout] at this; simp at this
        · rw [hψ.1 g hg, neg_zero]
          refine hψ.1 _ fun h8 => hg ?_
          have h9 : g * a * a ∈ Q := by
            by_contra h9
            have : g * a ∈ out a L Q := by simp [out, h8, h9]
            rw [hout] at this; simp at this
          have := hL.symm _ h8 h9
          rwa [H.aa] at this
      have h8 := H.sum_a ψ
      rw [Finset.sum_congr rfl fun g _ => h7 g, Finset.sum_neg_distrib] at h8
      linarith
    have h9 : ∑ g, cst a x ψ g = 0 := by
      simp only [cst_apply, Finset.sum_add_distrib]
      rw [H.sum_t (fun g => ψ (g * (a * x))), H.sum_t ψ, h6]; simp
    rw [h5] at h9
    simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one] at h9
    have := hne.card_pos
    have h10 : Q.card = 0 := by exact_mod_cast h9
    omega
  have h5 := Submodule.finrank_lt_finrank_of_lt h2
  omega

lemma flow_upper {L Q : Finset G} (hL : Edges a L Q) (hQ : TC a x Q) :
    6 * finrank ℚ (flow a x L Q) + 2 * Q.card
      ≤ 3 * (L.card + (out a L Q).card) + 6 * finrank ℚ (con a x L Q) := by
  have h1 := flow_add (a := a) (x := x) L Q
  have h3 := H.finrank_lam hL
  have h4 := H.finrank_hexf hQ
  let N : (G → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun μ g => if g ∈ L then (if g * a ∈ Q then μ g - μ (g * a) else μ g) else 0
      map_add' := fun ψ φ => by
        funext g; simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c ψ => by
        funext g; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hN : ∀ μ g, N μ g
      = if g ∈ L then (if g * a ∈ Q then μ g - μ (g * a) else μ g) else 0 := fun _ _ => rfl
  have hNl : ∀ μ, N μ ∈ lam a L Q := by
    intro μ
    refine ⟨fun g hg => by rw [hN]; simp [hg], fun g hg hq => ?_⟩
    rw [hN, hN]
    simp only [hg, hq, hL.symm g hg hq, H.aa, hL.sub hg, ite_true]; ring
  have h5 := LinearMap.finrank_range_add_finrank_ker (((cst a x).comp N).domRestrict (hexf a x Q))
  have h6 : finrank ℚ (LinearMap.range (((cst a x).comp N).domRestrict (hexf a x Q)))
      ≤ finrank ℚ ((lam a L Q).map (cst a x)) := by
    apply Submodule.finrank_mono
    rintro _ ⟨μ, rfl⟩
    exact ⟨N μ, hNl _, rfl⟩
  have h7 : finrank ℚ (LinearMap.ker (((cst a x).comp N).domRestrict (hexf a x Q)))
      ≤ finrank ℚ (con a x L Q) := by
    rw [← Submodule.finrank_map_subtype_eq]
    apply Submodule.finrank_mono
    rintro _ ⟨⟨μ, hμ⟩, h0, rfl⟩
    refine ⟨hμ, ?_⟩
    have h0 : cst a x (N μ) = 0 := h0
    have e1 : ∑ g, μ g * N μ g = 0 := by
      have e2 : ∑ g, μ g * cst a x (N μ) g = 3 * ∑ g, μ g * N μ g := by
        have s1 := H.sum_t (fun g => μ g * N μ g)
        have s2 := H.sum_t (fun g => μ (g * (a * x)) * N μ (g * (a * x)))
        simp only [hμ.2] at s1 s2
        simp only [cst_apply, mul_add, Finset.sum_add_distrib]
        rw [s2, s1]; ring
      rw [h0] at e2
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at e2
      linarith
    let c : G → ℚ := fun g => if g ∈ L ∧ g * a ∈ Q then 1 else 0
    let o : G → ℚ := fun g => if g ∈ L ∧ g * a ∉ Q then 1 else 0
    have hc : ∀ g, c (g * a) = c g := by
      intro g
      have : (g * a ∈ L ∧ g * a * a ∈ Q) ↔ (g ∈ L ∧ g * a ∈ Q) := by
        rw [H.aa]
        exact ⟨fun h => ⟨by have := hL.symm _ h.1 (by rw [H.aa]; exact h.2); rwa [H.aa] at this,
          hL.sub h.1⟩, fun h => ⟨hL.symm g h.1 h.2, hL.sub h.1⟩⟩
      simp only [c, this]
    have e3 : ∀ g, μ g * N μ g = c g * (μ g * (μ g - μ (g * a))) + o g * (μ g * μ g) := by
      intro g
      rw [hN]
      by_cases hg : g ∈ L <;> by_cases hq : g * a ∈ Q <;> simp [c, o, hg, hq]
    have e4 : 2 * ∑ g, c g * (μ g * (μ g - μ (g * a)))
        = ∑ g, c g * (μ g - μ (g * a)) ^ 2 := by
      have s1 := H.sum_a (fun g => c g * (μ g * (μ g - μ (g * a))))
      simp only [hc, H.aa] at s1
      rw [two_mul]
      nth_rw 1 [← s1]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by ring
    have e5 : ∑ g, (c g * (μ g - μ (g * a)) ^ 2 + 2 * (o g * μ g ^ 2)) = 0 := by
      rw [Finset.sum_add_distrib, ← e4, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun g _ => e3 g] at e1
      have : ∀ g, o g * μ g ^ 2 = o g * (μ g * μ g) := fun g => by ring
      simp only [this, e1, mul_zero]
    have hc0 : ∀ g, 0 ≤ c g := fun g => by simp only [c]; split_ifs <;> norm_num
    have ho0 : ∀ g, 0 ≤ o g := fun g => by simp only [o]; split_ifs <;> norm_num
    rw [Finset.sum_eq_zero_iff_of_nonneg fun g _ => add_nonneg (mul_nonneg (hc0 g) (sq_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg (ho0 g) (sq_nonneg _)))] at e5
    intro g hg
    have e6 := e5 g (Finset.mem_univ _)
    show (g * a ∈ Q → μ (g * a) = μ g) ∧ (g * a ∉ Q → μ g = 0)
    constructor
    · intro hq
      simp only [c, o, hg, hq, and_self, not_true, and_false, ite_true, ite_false] at e6
      have e7 : (μ g - μ (g * a)) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 e7
      linarith
    · intro hq
      simp only [c, o, hg, hq, and_false, not_false_iff, and_self, ite_true, ite_false] at e6
      have e7 : μ g ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 e7
  omega

end Setup
end Zigzag
