import PathTheorem.Symmetry
import PathTheorem.Rank
import Mathlib.GroupTheory.QuotientGroup.Finite

/-! A sum of forms over the triples of a flag-transitive system has a kernel of dimension at most two
for suitable weights. -/

open Module

namespace PathTheorem

open Parity

universe u v
variable {F : Type v} [Field F] {G : Type*} [Group G] {W : Type u} [AddCommGroup W] [Module F W]

/-- Pairs of functionals indexed by the elements of `G`. On functions on the points `G ⧸ D`
(embedded by `J`) they are the differences along the triple `{gD, gaD, gbaD}`. -/
structure Sys (a b : G) (D : Subgroup G) (α β : G → Dual F W) (J : (G ⧸ D → F) →ₗ[F] W) : Prop where
  a2 : a * a = 1
  b2 : b * b = 1
  braid : a * b * a = b * a * b
  b_mem : b ∈ D
  a_notMem : a ∉ D
  gen : ∀ S : Subgroup G, D ≤ S → a ∈ S → S = ⊤
  three : (3 : F) ≠ 0
  αJ : ∀ (g : G) f, α g (J f) = f (g * a : G) - f (g : G)
  βJ : ∀ (g : G) f, β g (J f) = f (g * b * a : G) - f (g : G)
  αb : ∀ g, α (g * b) = β g
  βb : ∀ g, β (g * b) = α g
  αa : ∀ g, α (g * a) = - α g
  βa : ∀ g, β (g * a) = β g - α g
  sym : ∀ h, ∃ σ, Sym α β (Equiv.mulLeft h) σ

namespace Sys
variable {a b : G} {D : Subgroup G} {α β : G → Dual F W} {J : (G ⧸ D → F) →ₗ[F] W}
variable (H : Sys a b D α β J)
include H

lemma pb (g : G) : ((g * b : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.b_mem

lemma ne1 (g : G) : (g : G ⧸ D) ≠ (g * a : G) := fun h =>
  H.a_notMem (by simpa using QuotientGroup.eq.1 h)

lemma ne2 (g : G) : (g : G ⧸ D) ≠ (g * b * a : G) := fun h =>
  H.ne1 (g * b) ((H.pb g).trans h)

lemma ne3 (g : G) : ((g * a : G) : G ⧸ D) ≠ (g * b * a : G) := by
  have h1 : ((g * b * a : G) : G ⧸ D) = (g * a * b * a : G) := by
    rw [← H.pb (g * b * a)]
    have : g * b * a * b = g * a * b * a := by
      have := congrArg (g * ·) H.braid
      simpa [mul_assoc] using this.symm
    rw [this]
  rw [h1]
  exact H.ne2 (g * a)

lemma flag_ind (P : G → Prop) (ha : ∀ g, P g → P (g * a)) (hD : ∀ g, ∀ d ∈ D, P g → P (g * d))
    (h1 : P 1) (g : G) : P g := by
  have h3 : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  let S : Subgroup G :=
    { carrier := {x | ∀ g, P g ↔ P (g * x)}
      one_mem' := fun g => by simp
      mul_mem' := fun {x y} hx hy g => by rw [← mul_assoc]; exact (hx g).trans (hy _)
      inv_mem' := fun {x} hx g => by
        have := hx (g * x⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hS : S = ⊤ := H.gen S (fun d hd g => ⟨hD g d hd, fun h => by
    simpa using hD _ _ (D.inv_mem hd) h⟩) fun g => ⟨ha g, fun h => by
    have := ha _ h
    rwa [mul_assoc, H.a2, mul_one] at this⟩
  have hg : g ∈ S := by rw [hS]; trivial
  have := (hg 1).1 h1
  rwa [one_mul] at this

variable [Fintype G]

lemma core_transport {p q : F} {g : G} (h : p • α g + q • β g ∈ core α β) (g' : G) :
    p • α g' + q • β g' ∈ core α β := by
  obtain ⟨σ, hσ⟩ := H.sym (g * g'⁻¹)
  have h1 := hσ.core_mem h
  have h2 : (p • α g + q • β g).comp σ.toLinearMap = p • α g' + q • β g' := by
    ext f
    have e1 := hσ.left g' f
    have e2 := hσ.right g' f
    simp only [Equiv.coe_mulLeft, inv_mul_cancel_right] at e1 e2
    simp [e1, e2]
  rwa [h2] at h1

/-- A triple meets the core in nothing or in everything. -/
lemma core_all {p q : F} {g : G} (h : p • α g + q • β g ∈ core α β) (hpq : ¬ (p = 0 ∧ q = 0))
    (g' : G) : α g' ∈ core α β ∧ β g' ∈ core α β := by
  have hb := H.core_transport h (g * b)
  have ha := H.core_transport h (g * a)
  rw [H.αb, H.βb] at hb
  rw [H.αa, H.βa] at ha
  -- one of the two functionals is enough
  have one : ∀ k, α k ∈ core α β → ∀ g', α g' ∈ core α β ∧ β g' ∈ core α β := by
    intro k hk g'
    have h1 : ∀ g', α g' ∈ core α β := fun g' => by
      simpa using H.core_transport (p := 1) (q := 0) (g := k) (by simpa using hk) g'
    exact ⟨h1 _, by rw [← H.αb]; exact h1 _⟩
  by_cases hne : p = q
  · subst hne
    have hp : p ≠ 0 := fun h => hpq ⟨h, h⟩
    refine one g ?_ g'
    -- `(pα + pβ) - (-pα + p(β - α)) = 3pα`
    have h1 := Submodule.sub_mem _ h ha
    have h2 : p • α g + p • β g - (p • -α g + p • (β g - α g)) = (3 * p) • α g := by module
    rw [h2] at h1
    exact (Submodule.smul_mem_iff _ (mul_ne_zero H.three hp)).1 h1
  · -- `α - β` lies in the core, and so does its image under `a`
    have h1 := Submodule.sub_mem _ h hb
    have h2 : p • α g + q • β g - (p • β g + q • α g) = (p - q) • (α g - β g) := by module
    rw [h2] at h1
    have h3 := (Submodule.smul_mem_iff _ (sub_ne_zero.2 hne)).1 h1
    have h4 := H.core_transport (p := 1) (q := -1) (g := g) (by
      have : (1 : F) • α g + (-1 : F) • β g = α g - β g := by module
      rwa [this]) (g * a)
    rw [H.αa, H.βa] at h4
    have h5 : (1 : F) • -α g + (-1 : F) • (β g - α g) = - α (g * b) := by rw [H.αb]; module
    rw [h5, Submodule.neg_mem_iff] at h4
    exact one _ h4 g'

variable [FiniteDimensional F W]

lemma rank_two (hT : ¬ ∀ g, α g ∈ core α β ∧ β g ∈ core α β) {T : Set G} {g : G} (hg : g ∈ T) :
    finrank F (core α β) + 2 ≤ finrank F ↥(core α β ⊔ pairSpan F α β T) := by
  let L : F × F →ₗ[F] pairSpan F α β T :=
    LinearMap.codRestrict _ ((LinearMap.fst F F F).smulRight (α g) +
      (LinearMap.snd F F F).smulRight (β g)) fun x =>
        (pairSpan F α β T).add_mem (Submodule.smul_mem _ _ (left_mem α β hg))
          (Submodule.smul_mem _ _ (right_mem α β hg))
  let M : (core α β) × (F × F) →ₗ[F] ↥(core α β ⊔ pairSpan F α β T) :=
    (Submodule.inclusion le_sup_left).comp (LinearMap.fst F _ _) +
      ((Submodule.inclusion le_sup_right).comp L).comp (LinearMap.snd F _ _)
  have hM : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, p, q⟩ h
    have h1 : (k : Dual F W) + (p • α g + q • β g) = 0 := congrArg Subtype.val h
    have h2 : p • α g + q • β g ∈ core α β := by
      rw [eq_neg_of_add_eq_zero_right h1]; exact Submodule.neg_mem _ k.2
    have h3 : p = 0 ∧ q = 0 := by
      by_contra hpq
      exact hT (H.core_all h2 hpq)
    obtain ⟨rfl, rfl⟩ := h3
    have : k = 0 := Subtype.ext (by simpa using h1)
    rw [this]; rfl
  have := LinearMap.finrank_le_finrank_of_injective hM
  simpa using this

variable [DecidableEq G]

lemma block_iff {p : G → G} (hp : ∀ i j, p i = p j ↔ Parity.Rel (res α β α) (res α β β) i j)
    (h i j : G) (hij : p i = p j) : p (h * i) = p (h * j) := by
  obtain ⟨σ, hσ⟩ := H.sym h
  obtain ⟨σ', hσ'⟩ := hσ.exists_res
  exact (hp _ _).2 (hσ'.rel ((hp _ _).1 hij))

open Classical in
/-- **The dimension bound.** -/
theorem exists_small_kernel [Infinite F] (hW : finrank F W ≤ Nat.card (G ⧸ D) + 2)
    (hnull : finrank F (pairSpan F α β Set.univ).dualCoannihilator ≤ 1) :
    ∃ t, Opt α β t ∧ finrank F (LinearMap.ker (form α β t)) ≤ 2 := by
  rw [Nat.card_eq_fintype_card] at hW
  by_cases hT : ∀ g, α g ∈ core α β ∧ β g ∈ core α β
  · obtain ⟨t, ht⟩ := exists_opt α β
    refine ⟨t, ht, le_trans (Submodule.finrank_mono fun f hf => ?_) (hnull.trans one_le_two)⟩
    rw [Submodule.mem_dualCoannihilator]
    have : pairSpan F α β Set.univ ≤ core α β := pairSpan_le fun g _ => hT g
    exact fun m hm => this hm t ht f hf
  obtain ⟨t, p, ht, hp, hle⟩ := exists_invariant (α := α) (β := β) fun e he => hT fun g => by
    refine H.core_all (p := 1) (q := 0) (g := e) (by simpa using he.1) (by simp) g
  refine ⟨t, ht, ?_⟩
  have hinv := H.block_iff hp
  let x : G → G ⧸ D := fun g => (g : G ⧸ D)
  let y : G → G ⧸ D := fun g => ((g * a : G) : G ⧸ D)
  let z : G → G ⧸ D := fun g => ((g * b * a : G) : G ⧸ D)
  let N : G → Finset (G ⧸ D) := fun c => touched x y z (p ⁻¹' {c})
  -- the colours at a point
  let S : G ⧸ D → Finset G := fun q => Finset.univ.filter fun g => q = x g ∨ q = y g ∨ q = z g
  let B : G ⧸ D → Finset G := fun q => (S q).image p
  have hBN : ∀ q c, c ∈ B q ↔ q ∈ N c := by
    intro q c
    simp only [B, S, N, mem_touched, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩⟩
  have hBle : ∀ (h : G) q, (B (h • q)).card ≤ (B q).card := by
    intro h q
    have h1 : B (h • q) ⊆ (S q).image fun g => p (h * g) := by
      intro c hc
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hc
      refine Finset.mem_image.2 ⟨h⁻¹ * g, ?_, by simp⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, x, y, z] at hg ⊢
      have e : ∀ k : G, h • q = (k : G ⧸ D) → q = ((h⁻¹ * k : G) : G ⧸ D) := fun k hk => by
        rw [eq_inv_smul_iff.2 hk]; rfl
      rcases hg with hg | hg | hg
      · exact Or.inl (e _ hg)
      · exact Or.inr (Or.inl (by rw [mul_assoc]; exact e _ hg))
      · exact Or.inr (Or.inr (by rw [mul_assoc, mul_assoc, ← mul_assoc g]; exact e _ hg))
    exact (Finset.card_le_card h1).trans (card_image_le' _ _ _ fun i j hij => hinv h i j hij)
  set β₀ := (B ((1 : G) : G ⧸ D)).card with hβ₀
  have hB : ∀ q, (B q).card = β₀ := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply le_antisymm
    · have := hBle g ((1 : G) : G ⧸ D)
      rw [show g • ((1 : G) : G ⧸ D) = (g : G ⧸ D) from congrArg _ (mul_one g)] at this
      exact this
    · have := hBle g⁻¹ (g : G ⧸ D)
      rw [show g⁻¹ • (g : G ⧸ D) = ((1 : G) : G ⧸ D) from congrArg _ (inv_mul_cancel g)] at this
      exact this
  set K := core α β with hK
  by_cases hβ : 2 ≤ β₀
  · -- several blocks at each point
    let R : Dual F W →ₗ[F] Dual F (G ⧸ D → F) := J.dualMap
    have hRα : (fun g => R (α g)) = dl x y := by
      funext g; ext f; exact H.αJ g _
    have hRβ : (fun g => R (β g)) = dl x z := by
      funext g; ext f; exact H.βJ g _
    obtain ⟨Q, hQc, hQ⟩ := exists_pivots
      (fun q => LinearMap.applyₗ (R := F) (Pi.single q 1 : G ⧸ D → F)) _ (K.map R) rfl
      (fun m _ hm => by
        refine LinearMap.pi_ext fun q c => ?_
        have : (Pi.single q c : G ⧸ D → F) = c • Pi.single q 1 := by
          rw [← Pi.single_smul]; simp
        rw [this, map_smul]
        have h0 : m (Pi.single q 1) = 0 := hm q
        rw [h0]; simp)
    have hQk : Q.card ≤ finrank F K := hQc.trans (Submodule.finrank_map_le _ _)
    let r : G → ℕ := fun c => (finrank F ↥(K ⊔ pairSpan F α β (p ⁻¹' {c})) - finrank F K) / 2
    have hblock : ∀ c, (N c).card ≤ 4 * r c + 2 * (Q ∩ N c).card := by
      intro c
      by_cases hne : ∃ g, p g = c
      swap
      · have : N c = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
          obtain ⟨g, hg, -⟩ := mem_touched.1 hq
          exact hne ⟨g, hg⟩
        simp [this]
      obtain ⟨g, hg⟩ := hne
      have h1 := H.rank_two hT (T := p ⁻¹' {c}) (g := g) hg
      rw [← hK] at h1
      obtain ⟨d, hd, h2⟩ := rank_mod (F := F) x y z H.ne1 H.ne2 H.ne3 (p ⁻¹' {c}) (K.map R) Q hQ
      have h3 := rank_map_le R K (pairSpan F α β (p ⁻¹' {c}))
      rw [map_pairSpan, hRα, hRβ] at h3
      change 3 * d ≤ (N c).card at hd
      change (N c).card + _ ≤ _ + d + (Q ∩ N c).card at h2
      simp only [r]
      omega
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => hblock c
    have hc1 : ∀ Q' : Finset (G ⧸ D), ∑ c, (Q' ∩ N c).card = Q'.card * β₀ := by
      intro Q'
      have : ∀ c, (Q' ∩ N c).card = ∑ q ∈ Q', if c ∈ B q then 1 else 0 := by
        intro c
        rw [Finset.card_eq_sum_ones, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp [hBN]
      simp only [this]
      rw [Finset.sum_comm]
      simp [hB]
    have hc2 := hc1 Finset.univ
    simp only [Finset.univ_inter, Finset.card_univ] at hc2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc1, hc2] at hsum
    have hval : value α β K p = finrank F K + ∑ c, r c := rfl
    rw [hval] at hle
    have hfin : Fintype.card (G ⧸ D) ≤ 2 * ∑ c, r c + 2 * Q.card := by
      by_contra hlt
      push Not at hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd] at hsum
      have := Nat.mul_le_mul_left (2 * ∑ c, r c + d + 1) hβ
      linarith
    omega
  · -- one block
    have hpt : ∀ q : G ⧸ D, ∀ g ∈ S q, ∀ g' ∈ S q, p g = p g' := by
      intro q g hg g' hg'
      have h1 : (B q).card ≤ 1 := by rw [hB]; omega
      exact Finset.card_le_one.1 h1 _ (Finset.mem_image_of_mem _ hg) _ (Finset.mem_image_of_mem _ hg')
    have hall : ∀ g, p g = p 1 := by
      refine H.flag_ind _ (fun g hg => ?_) (fun g d hd hg => ?_) rfl
      · rw [← hg]
        exact hpt (g * a : G) _ (by simp [S, x]) _ (by simp [S, y])
      · rw [← hg]
        exact hpt (g : G) _ (by simp [S, x, QuotientGroup.mk_mul_of_mem g hd]) _ (by simp [S, x])
    have hT1 : p ⁻¹' {p 1} = Set.univ := by ext g; simp [hall g]
    have h1 : (finrank F ↥(K ⊔ pairSpan F α β Set.univ) - finrank F K) / 2 + finrank F K
        ≤ value α β K p := by
      rw [value, add_comm]
      refine Nat.add_le_add_left ?_ _
      have := Finset.single_le_sum (f := fun c =>
        (finrank F ↥(K ⊔ pairSpan F α β (p ⁻¹' {c})) - finrank F K) / 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (p 1))
      rwa [hT1] at this
    have h2 := Submodule.finrank_mono (le_sup_right : pairSpan F α β Set.univ ≤ K ⊔ pairSpan F α β Set.univ)
    have h3 := Submodule.finrank_mono (le_sup_left : K ≤ K ⊔ pairSpan F α β Set.univ)
    have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (pairSpan F α β Set.univ).dualCoannihilator
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq] at h4
    omega

end Sys

end PathTheorem
