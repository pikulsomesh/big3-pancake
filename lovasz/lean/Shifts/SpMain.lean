import Shifts.SpFamily

/-!
# Symplectic transvections: nondegenerate subspaces

The orbits of the stabilizer of the vector `a` are joined with `tour_of_types`. An orbit is *moved* if `a` is
neither in the minimal invariant subspace `Y v` nor orthogonal to it.
-/

open Equiv
open scoped Classical

namespace Shifts.Symp

universe v

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {B : W →ₗ[F] W →ₗ[F] F}
  {U : Submodule F W} {A : Type v} [MulAction (grp B U) A] {Y : A → Submodule F W} {a : W}

local notation "H[" a "]" => sgr B U (U ⊓ LinearMap.ker (B a))

/-- If the stabilizer of `a` fixes a point `w₀` with `a` in the totally isotropic space `Y w₀`, this space is the
line of `a`. -/
lemma line_of_fixed (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U)
    (hY : Fam B U Y) (hiso : ∀ v, Y v ≤ perpY B U Y v) (ha : a ∈ U) {w₀ : A}
    (hfix : ∀ h ∈ H[a], h • w₀ = w₀) : ∀ z ∈ Y w₀, ∃ c : F, z = c • a := by
  intro z hz
  refine mem_line hU ha ((hY.lt w₀).le hz) fun y hy hay => ?_
  by_contra hzy
  have h1 := hY.inv w₀ _ (hfix _ (Fam.T_mem_stab hB hnd hy hay 1)) z hz
  rw [T_smul] at h1
  have h2 := (Y w₀).sub_mem h1 hz
  rw [add_sub_cancel_left, one_mul] at h2
  have h3 := (Y w₀).smul_mem (B y z)⁻¹ h2
  rw [smul_smul, inv_mul_cancel₀ (form_ne hB hzy), one_smul] at h3
  exact hzy ((hiso w₀ h3).2 z hz)

/-- If the spaces `Y v` are lines and `a` is orthogonal to one of them without being in it, moved orbits have
more points than the field. -/
lemma extra [Finite A] [MulAction.IsPretransitive (grp B U) A] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hY : Fam B U Y) (ha : a ∈ U) {w₀ : A}
    (hline : ∀ z ∈ Y w₀, ∃ c : F, z = c • a) {w₁ : A} (h1 : a ∈ perpY B U Y w₁) (h2 : a ∉ Y w₁) {v : A}
    (hv : a ∉ Y v) (hv' : a ∉ perpY B U Y v) : Nat.card F + 1 ≤ (MulAction.orbit H[a] v).ncard := by
  obtain ⟨z₁, hz₁, hz₁0⟩ := hY.exists_ne w₁
  have hz₁a : ∀ c : F, z₁ ≠ c • a := by
    intro c h
    have hc : c ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact hz₁0 h
    have h3 := (Y w₁).smul_mem c⁻¹ hz₁
    rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    exact h2 h3
  obtain ⟨z, hz, haz⟩ := Fam.not_orth hB ha hv'
  have hz0 : z ≠ 0 := by rintro rfl; exact haz (map_zero _)
  have hlineY : ∀ y ∈ Y v, ∃ c : F, y = c • z := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (grp B U) w₀ v
    intro y hy
    obtain ⟨d, hd⟩ := hline (g⁻¹ • z) (by rw [← hY.smul g, smul_inv_smul]; exact hz)
    obtain ⟨e, he⟩ := hline (g⁻¹ • y) (by rw [← hY.smul g, smul_inv_smul]; exact hy)
    rw [inv_smul_eq_iff, smul_scalar] at hd he
    have hd0 : d ≠ 0 := by rintro rfl; rw [zero_smul] at hd; exact hz0 hd
    exact ⟨e * d⁻¹, by rw [hd, smul_smul, mul_assoc, inv_mul_cancel₀ hd0, mul_one, he]⟩
  obtain ⟨b, hb, hab, hba, hbz⟩ : ∃ b ∈ U, B a b = 0 ∧ (∀ c : F, b ≠ c • a) ∧ B b z ≠ 0 := by
    have h3 : B a z₁ = 0 := form_zero hB (h1.2 z₁ hz₁)
    by_cases h : B z₁ z = 0
    · refine ⟨z₁ + a, U.add_mem ((hY.lt w₁).le hz₁) ha, ?_, fun c hc => hz₁a (c - 1) ?_, ?_⟩
      · rw [map_add, h3, hB a, add_zero]
      · rw [sub_smul, one_smul, ← hc, add_sub_cancel_right]
      · rw [map_add, LinearMap.add_apply, h, zero_add]; exact haz
    · exact ⟨z₁, (hY.lt w₁).le hz₁, h3, hz₁a, h⟩
  have hne : ∀ μ : F, T hB hb 1 • v ≠ T hB ha μ • v := by
    intro μ h
    have h3 : ((T hB ha μ)⁻¹ * T hB hb 1) • v = v := by rw [mul_smul, h, inv_smul_smul]
    obtain ⟨c, hc⟩ := hlineY _ (hY.inv v _ h3 z hz)
    rw [mul_smul, inv_smul_eq_iff, T_smul, T_smul, one_mul] at hc
    have h4 := congrArg (B a) hc
    rw [map_add, map_add, map_smul, map_smul, map_smul, hab, hB a, smul_zero, smul_zero, add_zero,
      add_zero, smul_eq_mul] at h4
    have h5 : c = 1 := (mul_right_cancel₀ haz ((one_mul _).trans h4)).symm
    rw [h5, one_smul, add_right_inj] at hc
    apply hba ((B b z)⁻¹ * (μ * B a z))
    rw [mul_smul, ← hc, smul_smul, inv_mul_cancel₀ hbz, one_smul]
  have hF : Finite F := by
    refine Finite.of_injective (fun μ : F => T hB ha μ • v) fun μ ν h => ?_
    have h4 := hY.free hB ha hv hv' (μ := ν - μ) (by
      rw [← Fam.T_inv_mul, mul_smul, ← show T hB ha μ • v = T hB ha ν • v from h, inv_smul_smul])
    exact (sub_eq_zero.1 h4).symm
  rw [← Finite.card_option]
  refine Nat.card_le_card_of_injective (fun o : Option F => (o.elim
    ⟨T hB hb 1 • v, ⟨⟨T hB hb 1, Fam.T_mem_stab hB hnd hb hab 1⟩, rfl⟩⟩
    (fun μ => ⟨T hB ha μ • v, ⟨⟨T hB ha μ, Fam.T_mem_stab hB hnd ha (hB a) μ⟩, rfl⟩⟩) :
      MulAction.orbit H[a] v)) ?_
  rintro (_ | μ) (_ | ν) h
  · rfl
  · exact absurd (congrArg Subtype.val h) (hne ν)
  · exact absurd (congrArg Subtype.val h).symm (hne μ)
  · have h3 : T hB ha μ • v = T hB ha ν • v := congrArg Subtype.val h
    have h4 := hY.free hB ha hv hv' (μ := ν - μ) (by
      rw [← Fam.T_inv_mul, mul_smul, ← h3, inv_smul_smul])
    rw [(sub_eq_zero.1 h4).symm]

/-- **Counting.** In the totally isotropic case there are at most as many orbits of points `v` with `a ∈ Y v`
as of moved points. -/
lemma count_central [Finite F] [FiniteDimensional F W] [Finite A]
    [MulAction.IsPretransitive (grp B U) A] (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hU : NonDeg B U) (hY : Fam B U Y) (hiso : ∀ v, Y v ≤ perpY B U Y v) (ha : a ∈ U) (ha0 : a ≠ 0)
    (x : A) :
    Nat.card {q : Quotient (MulAction.orbitRel H[a] A) // ∃ v, Quotient.mk'' v = q ∧ a ∈ Y v} ≤
      Nat.card {q : Quotient (MulAction.orbitRel H[a] A) // ∃ v, Quotient.mk'' v = q ∧
        (a ∉ Y v ∧ a ∉ perpY B U Y v)} := by
  have hmk : ∀ v w : A, (Quotient.mk'' v : Quotient (MulAction.orbitRel H[a] A)) = Quotient.mk'' w ↔
      v ∈ MulAction.orbit H[a] w := fun v w => by
    rw [Quotient.eq'']; exact MulAction.orbitRel_apply
  have : Finite W := Module.finite_of_finite F
  have : Finite (W ≃ₗ[F] W) := Finite.of_injective (fun g => (g : W → W)) DFunLike.coe_injective
  let ρ : MulAction.stabilizer (grp B U) x →* (Y x ≃ₗ[F] Y x) :=
    { toFun := fun l =>
        { toFun := fun z => ⟨(l : grp B U) • (z : W), hY.inv x l l.2 z z.2⟩
          map_add' := fun y z => Subtype.ext (smul_add _ _ _)
          map_smul' := fun c z => Subtype.ext (smul_scalar _ _ _)
          invFun := fun z => ⟨(l : grp B U)⁻¹ • (z : W), hY.inv x _ (inv_fix l.2) z z.2⟩
          left_inv := fun z => Subtype.ext (inv_smul_smul _ _)
          right_inv := fun z => Subtype.ext (smul_inv_smul _ _) }
      map_one' := LinearEquiv.ext fun z => Subtype.ext (one_smul _ _)
      map_mul' := fun l k => LinearEquiv.ext fun z => Subtype.ext (mul_smul _ _ _) }
  have hρ : ∀ l z, ((ρ l z : Y x) : W) = (l : grp B U) • (z : W) := fun _ _ => rfl
  have h1 : ∀ q : {q : Quotient (MulAction.orbitRel H[a] A) // ∃ v, Quotient.mk'' v = q ∧ a ∈ Y v},
      ∃ g : grp B U, Quotient.mk'' (g • x) = q.1 ∧ a ∈ Y (g • x) := by
    rintro ⟨q, v, h, hv⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (grp B U) x v
    exact ⟨g, h, hv⟩
  choose g hg1 hg2 using h1
  have h2 : ∀ f : Module.Dual F (Y x), f ≠ 0 → ∃ g : grp B U, (∀ z : Y x, B (g⁻¹ • a) z = f z) ∧
      (a ∉ Y (g • x) ∧ a ∉ perpY B U Y (g • x)) := by
    intro f hf
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f
    obtain ⟨b, hb, h3⟩ := rep hU φ
    have h4 : ∀ z : Y x, B b z = f z := fun z => by
      rw [h3 z ((hY.lt x).le z.2), ← hφ]; rfl
    obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf (LinearMap.ext hc)
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [← h4, map_zero] at hz
      exact hz rfl
    obtain ⟨k, -, hk⟩ := move_two hB (U := U) (U.sub_mem ha hb) (exists_pair hU hb hb0)
      (exists_pair hU ha ha0)
    have h5 : k⁻¹ • a = b := inv_smul_eq_iff.2 hk.symm
    have h6 : a ∉ perpY B U Y (k • x) := by
      rw [← smul_inv_smul k a, hY.smul', h5]
      intro h
      exact hz (by rw [← h4]; exact form_zero hB (h.2 z z.2))
    exact ⟨k, fun z => by rw [h5, h4], fun h => h6 (hiso _ h), h6⟩
  choose g' hg1' hg2' using h2
  have key := card_le_of_dual ρ (fun o : Option {q : Quotient (MulAction.orbitRel H[a] A) //
      ∃ v, Quotient.mk'' v = q ∧ a ∈ Y v} => (o.elim 0 (fun q => ⟨(g q)⁻¹ • a, by
        rw [← hY.smul (g q), smul_inv_smul]; exact hg2 q⟩) : Y x)) ?_
    (fun f : Module.Dual F (Y x) => if h : f = 0 then (none : Option {q : Quotient
      (MulAction.orbitRel H[a] A) // ∃ v, Quotient.mk'' v = q ∧ (a ∉ Y v ∧ a ∉ perpY B U Y v)}) else
        some ⟨Quotient.mk'' (g' f h • x), _, rfl, hg2' f h⟩) ?_
  · rw [Finite.card_option, Finite.card_option] at key
    omega
  · have hne : ∀ k : grp B U, k⁻¹ • a ≠ 0 := fun k h => ha0 (by rw [← smul_inv_smul k a, h, smul_zero])
    rintro (_ | q) (_ | q') l h
    · rfl
    · have h3 := congrArg Subtype.val h
      rw [hρ] at h3
      have h3 : (l : grp B U) • (0 : W) = (g q')⁻¹ • a := h3
      rw [smul_zero] at h3
      exact absurd h3.symm (hne _)
    · have h3 := congrArg Subtype.val h
      rw [hρ] at h3
      have h3 : (l : grp B U) • (g q)⁻¹ • a = 0 := h3
      rw [← mul_smul] at h3
      exact absurd (by rw [mul_inv_rev, inv_inv]; exact h3) (hne (g q * (l : grp B U)⁻¹))
    · have h3 := congrArg Subtype.val h
      rw [hρ] at h3
      have h3 : (l : grp B U) • (g q)⁻¹ • a = (g q')⁻¹ • a := h3
      have h4 : g q' • x ∈ MulAction.orbit H[a] (g q • x) := by
        refine ⟨⟨g q' * l * (g q)⁻¹, ?_⟩, ?_⟩
        · rw [mem_sgr_of_fix hnd, mul_smul, mul_smul, h3, smul_inv_smul]
        · show (g q' * l * (g q)⁻¹) • g q • x = g q' • x
          rw [mul_smul, mul_smul, inv_smul_smul, show (l : grp B U) • x = x from l.2]
      have h5 := (hmk _ _).2 h4
      rw [hg1, hg1] at h5
      rw [Subtype.ext h5]
  · intro f f' h
    by_cases hf : f = 0
    · by_cases hf' : f' = 0
      · exact ⟨1, by rw [hf, hf', LinearMap.zero_comp]⟩
      · rw [dite_eq_left hf, dite_eq_right hf'] at h
        exact absurd h (by simp)
    · by_cases hf' : f' = 0
      · rw [dite_eq_right hf, dite_eq_left hf'] at h
        exact absurd h (by simp)
      · rw [dite_eq_right hf, dite_eq_right hf'] at h
        have h3 : (Quotient.mk'' (g' f hf • x) : Quotient (MulAction.orbitRel H[a] A)) =
            Quotient.mk'' (g' f' hf' • x) := congrArg Subtype.val (Option.some_injective _ h)
        obtain ⟨⟨k, hk⟩, hkx⟩ := (hmk _ _).1 h3
        have hkx : k • g' f' hf' • x = g' f hf • x := hkx
        have hka : k • a = a := (mem_sgr_of_fix hnd).1 hk
        refine ⟨⟨(g' f' hf')⁻¹ * k⁻¹ * g' f hf, ?_⟩, LinearMap.ext fun z => ?_⟩
        · show ((g' f' hf')⁻¹ * k⁻¹ * g' f hf) • x = x
          rw [mul_smul, mul_smul, ← hkx, inv_smul_smul, inv_smul_smul]
        · show f' (ρ _ z) = f z
          rw [← hg1' f' hf', ← hg1' f hf, hρ]
          show B ((g' f' hf')⁻¹ • a) (((g' f' hf')⁻¹ * k⁻¹ * g' f hf) • (z : W)) = _
          rw [mul_smul, mul_smul, form, ← form k, smul_inv_smul, hka, form_inv]

/-- **The reducible case.** There are minimal invariant subspaces `Y v`, and the groups of invariant subspaces
smaller than `U` fix their points. -/
theorem tour_red [Finite F] [FiniteDimensional F W] [Finite A] [MulAction.IsPretransitive (grp B U) A]
    (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U) (hq : 3 ≤ Nat.card F)
    (hY : Fam B U Y) (hst : ∀ v : A, ∀ M < U, Inv B U v M → ∀ g ∈ sgr B U M, g • v = v)
    (ha : a ∈ U) (ha0 : a ≠ 0) (hgenH : H[a] ≤ Subgroup.closure (trv B U ∩ H[a]))
    (hfull : EdgeFull (trv B U) H[a] A) {r : grp B U} (hr : r ∈ trv B U) {μ : F}
    (hra : ∀ y : W, r • y = y + (μ * B a y) • a) {x : A} (hrx : r • x ≠ x) :
    ∃ σ : Perm A, Tour (trv B U) ⊤ (Set.univ : Set A) σ ∧ σ x = r • x := by
  have hst1 : ∀ v : A, ∀ g ∈ sgr B U (Y v), g • v = v := fun v => hst v _ (hY.lt v) (hY.inv v)
  have hst2 : ∀ v : A, ∀ g ∈ sgr B U (perpY B U Y v), g • v = v := fun v =>
    hst v _ (hY.lt' hU v) (hY.inv' v)
  have hrH : r ∈ H[a] := by
    rw [mem_sgr_of_fix hnd, hra, hB a, mul_zero, zero_smul, add_zero]
  have hMov : ∀ h ∈ H[a], ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) →
      (a ∉ Y (h • v) ∧ a ∉ perpY B U Y (h • v)) := by
    intro h hh v hv
    have h1 : h • a = a := (mem_sgr_of_fix hnd).1 hh
    have h2 := hY.smul h v a
    have h3 := hY.smul' h v a
    rw [h1] at h2 h3
    exact ⟨fun h => hv.1 (h2.1 h), fun h => hv.2 (h3.1 h)⟩
  have hxM : a ∉ Y x ∧ a ∉ perpY B U Y x := by
    constructor
    · intro h
      exact hrx (hst1 x r fun y => by rw [hra, add_sub_cancel_left]; exact Submodule.smul_mem _ _ h)
    · intro h
      exact hrx (hst2 x r fun y => by rw [hra, add_sub_cancel_left]; exact Submodule.smul_mem _ _ h)
  have hMbig : ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) → ∃ h ∈ H[a], h • v ≠ v := fun v hv =>
    ⟨T hB ha 1, Fam.T_mem_stab hB hnd ha (hB a) 1, fun h =>
      one_ne_zero (hY.free hB ha hv.1 hv.2 h)⟩
  have hgen : ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) → ∀ M ≤ U, Inv B U v M → a ∈ M → M = U :=
    fun v hv => hY.gen hB hU (hst v) ha hv.1 hv.2
  have hadj : ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) → ∀ w,
      ∃ s ∈ trv B U, s • v ∈ MulAction.orbit H[a] w := fun v hv w =>
    adj_of_gen hB hnd hU ha ha0 (hgen v hv) w
  -- inserting orbits
  have hins1 : ∀ w, a ∈ Y w → (∃ c ∈ Y w, B a c ≠ 0) → ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) →
      ∀ t ∈ trv B U, t ∈ H[a] → ∃ ν, Tour (trv B U) ⊤ (MulAction.orbit H[a] w) ν ∧
        ∃ b ∈ MulAction.orbit H[a] w, (∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ ν b = s • v) ∧
          ∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ t • v = s • b :=
    fun w h1 h2 v hv t ht htH => insert_orbit hB hnd hU ha ha0 hfull (hgen v hv) (hst v) (hY.lt w)
      (hY.inv w) h1 h2 ht htH
  have hins2 : ∀ w, a ∈ perpY B U Y w → a ∉ Y w → ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) →
      ∀ t ∈ trv B U, t ∈ H[a] → ∃ ν, Tour (trv B U) ⊤ (MulAction.orbit H[a] w) ν ∧
        ∃ b ∈ MulAction.orbit H[a] w, (∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ ν b = s • v) ∧
          ∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ t • v = s • b :=
    fun w h1 h2 v hv t ht htH => insert_orbit hB hnd hU ha ha0 hfull (hgen v hv) (hst v)
      (hY.lt' hU w) (hY.inv' w) h1 (hY.sep' hB hU ha h2) ht htH
  -- two points of the same kind are in the same orbit
  have hsame2 : ∀ w w', a ∈ perpY B U Y w → a ∉ Y w → a ∈ perpY B U Y w' → a ∉ Y w' →
      w ∈ MulAction.orbit H[a] w' := fun w w' h1 h2 h1' h2' =>
    Fam.same hB hnd (fun _ => inf_le_left) hY.smul' hst2 h1' h1 (hY.sep' hB hU ha h2')
      (hY.sep' hB hU ha h2)
  have hcard : ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) → Nat.card F ≤ (MulAction.orbit H[a] v).ncard :=
    fun v hv => hY.card_le hB hnd ha hv.1 hv.2
  have hnone : Nat.card {q : Quotient (MulAction.orbitRel H[a] A) //
      ∃ v, Quotient.mk'' v = q ∧ False} = 0 := by
    have : IsEmpty {q : Quotient (MulAction.orbitRel H[a] A) // ∃ v, Quotient.mk'' v = q ∧ False} :=
      ⟨fun ⟨_, _, _, h⟩ => h⟩
    exact Nat.card_of_isEmpty
  have hfalse : (if ∃ _ : A, False then 1 else 0) = 0 := ite_eq_right fun ⟨_, h⟩ => h
  by_cases hA : ∀ v : A, ∀ y ∈ Y v, y ≠ 0 → ∃ c ∈ Y v, B y c ≠ 0
  · -- the spaces `Y v` are nondegenerate
    refine tour_of_types trv_one (trv_inv hB) trv_conj hgenH hfull hr hrH hrx
      (fun v => a ∉ Y v ∧ a ∉ perpY B U Y v) (fun _ => False) hMov (fun _ _ _ h => h) hxM hMbig
      (fun _ h => h.elim) hadj ?_ (by rw [hnone]; exact Nat.zero_le _) ?_
    · intro w hw _ _
      by_cases h : a ∈ Y w
      · exact hins1 w h (hA w a h ha0)
      · exact hins2 w (by by_contra h'; exact hw ⟨h, h'⟩) h
    · intro v hv
      refine ⟨Bool, inferInstance, fun w => decide (a ∈ Y w), ?_, ?_⟩
      · intro w w' hw _ hw' _ he
        have he : a ∈ Y w ↔ a ∈ Y w' := by simpa using he
        by_cases h : a ∈ Y w
        · exact Fam.same hB hnd (fun v => (hY.lt v).le) hY.smul hst1 (he.1 h) h (hA _ a (he.1 h) ha0)
            (hA _ a h ha0)
        · have h' : a ∉ Y w' := fun h' => h (he.2 h')
          exact hsame2 w w' (by by_contra h2; exact hw ⟨h, h2⟩) h (by by_contra h2; exact hw' ⟨h', h2⟩) h'
      · rw [hfalse, Nat.card_eq_fintype_card, Fintype.card_bool]
        exact hq.trans (hcard v hv)
  -- the spaces `Y v` are totally isotropic
  push Not at hA
  obtain ⟨v₀, y₀, hy₀, hy₀0, h0⟩ := hA
  have hiso : ∀ v, Y v ≤ perpY B U Y v := by
    have h1 : Y v₀ ≤ perpY B U Y v₀ := by
      have h2 := hY.min v₀ _ ((hY.inv v₀).inf (hY.inv' v₀)) inf_le_left fun h => by
        have h3 : y₀ ∈ Y v₀ ⊓ perpY B U Y v₀ := ⟨hy₀, (hY.lt v₀).le hy₀, fun m hm => form_zero hB (h0 m hm)⟩
        rw [h, Submodule.mem_bot] at h3
        exact hy₀0 h3
      exact inf_eq_left.1 h2
    intro v y hy
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (grp B U) v₀ v
    rw [← smul_inv_smul g y, hY.smul'] 
    rw [← smul_inv_smul g y, hY.smul] at hy
    exact h1 hy
  by_cases hfix : ∀ w : A, a ∈ Y w → ∃ h ∈ H[a], h • w ≠ w
  · -- central orbits are matched with moved ones
    refine tour_of_types trv_one (trv_inv hB) trv_conj hgenH hfull hr hrH hrx
      (fun v => a ∉ Y v ∧ a ∉ perpY B U Y v) (fun v => a ∈ Y v) hMov ?_ hxM hMbig hfix hadj ?_
      (count_central hB hnd hU hY hiso ha ha0 x) ?_
    · intro h hh v hv
      have h2 := hY.smul h v a
      rw [(mem_sgr_of_fix hnd).1 hh] at h2
      exact h2.2 hv
    · intro w hw hc _
      exact hins2 w (by by_contra h'; exact hw ⟨hc, h'⟩) hc
    · intro v hv
      refine ⟨Unit, inferInstance, fun _ => (), fun w w' hw hc hw' hc' _ =>
        hsame2 w w' (by by_contra h2; exact hw ⟨hc, h2⟩) hc (by by_contra h2; exact hw' ⟨hc', h2⟩) hc', ?_⟩
      refine le_trans ?_ (hcard v hv)
      have h1 : (if ∃ w : A, a ∈ Y w then 1 else 0) ≤ 1 := by split_ifs <;> omega
      rw [Nat.card_unique]
      omega
  -- the spaces `Y v` are lines
  push Not at hfix
  obtain ⟨w₀, haw₀, hw₀⟩ := hfix
  have hline := line_of_fixed hB hnd hU hY hiso ha hw₀
  have hg : ∀ w : A, ∃ g : grp B U, g • w₀ = w := fun w => MulAction.exists_smul_eq _ _ _
  choose g hg using hg
  have hc : ∀ w : A, a ∈ Y w → ∃ c : F, c ≠ 0 ∧ (g w)⁻¹ • a = c • a := by
    intro w hw
    obtain ⟨c, hc⟩ := hline ((g w)⁻¹ • a) (by rw [← hY.smul (g w), smul_inv_smul, hg]; exact hw)
    refine ⟨c, ?_, hc⟩
    rintro rfl
    rw [zero_smul, inv_smul_eq_iff, smul_zero] at hc
    exact ha0 hc
  have hYline : ∀ w : A, a ∈ Y w → ∀ y ∈ Y w, ∃ c : F, y = c • a := by
    intro w hw y hy
    obtain ⟨c, hc0, hc⟩ := hc w hw
    obtain ⟨d, hd⟩ := hline ((g w)⁻¹ • y) (by rw [← hY.smul (g w), smul_inv_smul, hg]; exact hy)
    refine ⟨d * c⁻¹, ?_⟩
    rw [inv_smul_eq_iff, smul_scalar] at hc hd
    rw [hd, mul_smul, (inv_smul_eq_iff₀ hc0).2 hc]
  have hfixed : ∀ w : A, a ∈ Y w → ∀ h ∈ H[a], h • w = w := by
    intro w hw h hh
    refine hst2 w h fun y => ?_
    obtain ⟨h1, h2⟩ := hh y
    refine ⟨h1, fun m hm => ?_⟩
    obtain ⟨c, rfl⟩ := hYline w hw m hm
    rw [map_smul, LinearMap.smul_apply, show B a (h • y - y) = 0 from h2, smul_zero]
  have hinsL : ∀ w, ¬ (a ∉ Y w ∧ a ∉ perpY B U Y w) → ¬ False → (∃ h ∈ H[a], h • w ≠ w) →
      ∀ v, (a ∉ Y v ∧ a ∉ perpY B U Y v) →
      ∀ t ∈ trv B U, t ∈ H[a] → ∃ ν, Tour (trv B U) ⊤ (MulAction.orbit H[a] w) ν ∧
        ∃ b ∈ MulAction.orbit H[a] w, (∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ ν b = s • v) ∧
          ∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ t • v = s • b := by
    rintro w hw - ⟨h, hh, hhw⟩
    have h1 : a ∉ Y w := fun h1 => hhw (hfixed w h1 h hh)
    exact hins2 w (by by_contra h'; exact hw ⟨h1, h'⟩) h1
  choose! c hc0 hc using hc
  have hsame1 : ∀ w w', a ∈ Y w → a ∈ Y w' → c w = c w' → w ∈ MulAction.orbit H[a] w' := by
    intro w w' hw hw' he
    refine ⟨⟨g w * (g w')⁻¹, ?_⟩, ?_⟩
    · rw [mem_sgr_of_fix hnd, mul_smul, hc w' hw', ← he, ← hc w hw, smul_inv_smul]
    · show (g w * (g w')⁻¹) • w' = w
      rw [mul_smul, inv_smul_eq_iff.2 (hg w').symm, hg]
  refine tour_of_types trv_one (trv_inv hB) trv_conj hgenH hfull hr hrH hrx
    (fun v => a ∉ Y v ∧ a ∉ perpY B U Y v) (fun _ => False) hMov (fun _ _ _ h => h) hxM hMbig
    (fun _ h => h.elim) hadj hinsL (by rw [hnone]; exact Nat.zero_le _) ?_
  intro v hv
  by_cases hex : ∃ w₁ : A, a ∈ perpY B U Y w₁ ∧ a ∉ Y w₁
  · obtain ⟨w₁, h1, h2⟩ := hex
    refine ⟨F, inferInstance, fun w => if a ∈ Y w then c w else 0, ?_, ?_⟩
    · intro w w' hw _ hw' _ he
      have he : (if a ∈ Y w then c w else 0) = if a ∈ Y w' then c w' else 0 := he
      by_cases h : a ∈ Y w
      · by_cases h' : a ∈ Y w'
        · rw [ite_eq_left h, ite_eq_left h'] at he
          exact hsame1 w w' h h' he
        · rw [ite_eq_left h, ite_eq_right h'] at he
          exact absurd he (hc0 w h)
      · by_cases h' : a ∈ Y w'
        · rw [ite_eq_right h, ite_eq_left h'] at he
          exact absurd he.symm (hc0 w' h')
        · exact hsame2 w w' (by by_contra h2; exact hw ⟨h, h2⟩) h (by by_contra h2; exact hw' ⟨h', h2⟩) h'
    · rw [hfalse, add_zero]
      exact extra hB hnd hY ha hline h1 h2 hv.1 hv.2
  · push Not at hex
    refine ⟨Fˣ, inferInstance, fun w => if h : a ∈ Y w then Units.mk0 (c w) (hc0 w h) else 1,
      ?_, ?_⟩
    · intro w w' hw _ hw' _ he
      have h : a ∈ Y w := by
        by_contra h
        exact hw ⟨h, fun h' => h (hex w h')⟩
      have h' : a ∈ Y w' := by
        by_contra h
        exact hw' ⟨h, fun h' => h (hex w' h')⟩
      have he := congrArg (fun z : Fˣ => (z : F)) he
      simp only [h, h', dite_true, Units.val_mk0] at he
      exact hsame1 w w' h h' he
    · rw [hfalse, add_zero, Nat.card_units]
      have := hcard v hv
      omega

/-- **The irreducible case.** No subspace other than `0` and `U` is invariant at any point. -/
theorem tour_irr [Finite A] [MulAction.IsPretransitive (grp B U) A]
    (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U)
    (hirr : ∀ v : A, ∀ M < U, Inv B U v M → M = ⊥) (ha : a ∈ U) (ha0 : a ≠ 0)
    (hgenH : H[a] ≤ Subgroup.closure (trv B U ∩ H[a]))
    (hfull : EdgeFull (trv B U) H[a] A) {r : grp B U} (hr : r ∈ trv B U) {μ : F}
    (hra : ∀ y : W, r • y = y + (μ * B a y) • a) {x : A} (hrx : r • x ≠ x) :
    ∃ σ : Perm A, Tour (trv B U) ⊤ (Set.univ : Set A) σ ∧ σ x = r • x := by
  have h := tour_of_adjacent (K := ⊤) trv_one (trv_inv hB) trv_conj le_top hgenH hfull (x := x)
    (fun v _ w _ _ => by
      obtain ⟨s, hs, h⟩ := adj_of_gen hB hnd hU ha ha0 (v := v) (fun M hM hinv haM => by
        by_contra hne
        have := hirr v M (lt_of_le_of_ne hM hne) hinv
        rw [this, Submodule.mem_bot] at haM
        exact ha0 haM) w
      exact ⟨s, hs, trivial, h⟩) hr
    (by rw [mem_sgr_of_fix hnd, hra, hB a, mul_zero, zero_smul, add_zero]) hrx
  rwa [orbit_top_eq] at h

lemma T_conj (hB : B.IsAlt) (g : grp B U) {b : W} (hb : b ∈ U) (μ : F) :
    g * T hB hb μ * g⁻¹ = T hB (smul_mem g hb) μ := by
  refine grp_ext fun y => ?_
  rw [mul_smul, mul_smul, T_smul, T_smul, smul_add, smul_inv_smul, smul_scalar, ← form g b,
    smul_inv_smul]

lemma T_comm (hB : B.IsAlt) {b c : W} (hb : b ∈ U) (hc : c ∈ U) (h : B b c = 0) (μ ν : F) :
    Commute (T hB hb μ) (T hB hc ν) := by
  have h' := form_zero hB h
  refine grp_ext fun y => ?_
  simp only [mul_smul, T_smul, map_add, map_smul, h, h', smul_zero, add_zero]
  abel

/-- Over the field with two elements the transvections are 3-transpositions of symplectic type. -/
lemma sympl_two (hB : B.IsAlt) (h2 : Nat.card F = 2) : Sympl (trv B U) := by
  have : Finite F := Nat.finite_of_card_ne_zero (by omega)
  have h01 : ∀ c : F, c = 0 ∨ c = 1 := by
    intro c
    by_contra hc
    push Not at hc
    have h3 : ({0, 1, c} : Set F).ncard = 3 := Set.ncard_eq_three.2
      ⟨0, 1, c, zero_ne_one, hc.1.symm, hc.2.symm, rfl⟩
    have h4 := Set.ncard_le_card ({0, 1, c} : Set F)
    omega
  have h11 : (1 : F) + 1 = 0 := (h01 (1 + 1)).resolve_right fun h => one_ne_zero (add_eq_left.1 h)
  have hform : ∀ s ∈ trv B U, s = 1 ∨ ∃ (b : W) (hb : b ∈ U), s = T hB hb 1 := by
    rintro s ⟨b, hb, μ, hs⟩
    rcases h01 μ with rfl | rfl
    · exact Or.inl (grp_ext fun y => by rw [hs, zero_mul, zero_smul, add_zero, one_smul])
    · exact Or.inr ⟨b, hb, grp_ext fun y => by rw [hs, T_smul]⟩
  have hsq : ∀ s ∈ trv B U, s * s = 1 := by
    rintro s ⟨b, hb, μ, hs⟩
    refine grp_ext fun y => ?_
    rw [mul_smul, hs, hs, map_add, map_smul, hB b, smul_zero, add_zero, add_assoc, ← add_smul,
      ← mul_one (μ * B b y), ← mul_add, h11, mul_zero, zero_smul, add_zero, one_smul]
  have hinv : ∀ s ∈ trv B U, s⁻¹ = s := fun s hs => inv_eq_of_mul_eq_one_left (hsq s hs)
  have hbraid : ∀ {b c : W} (hb : b ∈ U) (hc : c ∈ U), B b c = 1 →
      T hB hb 1 * T hB hc 1 * T hB hb 1 = T hB (U.add_mem hb hc) 1 := by
    intro b c hb hc h
    have h1 := T_conj hB (T hB hb 1) hc 1
    rw [hinv _ (T_mem hB hb 1)] at h1
    rw [h1]
    refine grp_ext fun y => ?_
    have h2 : c + (1 * B b c) • b = b + c := by rw [h, mul_one, one_smul, add_comm]
    rw [T_smul, T_smul, h2, T_smul]
  have hone : ∀ {b c : W} (hb : b ∈ U) (hc : c ∈ U), ¬ Commute (T hB hb 1) (T hB hc 1) → B b c = 1 :=
    fun hb hc h => (h01 _).resolve_left fun h' => h (T_comm hB hb hc h' 1 1)
  have hsymm : ∀ {b c : W}, B b c = 1 → B c b = 1 := fun h =>
    (h01 _).resolve_left fun h' => one_ne_zero (h.symm.trans (form_zero hB h'))
  refine ⟨trv_conj, hsq, ?_, ?_⟩
  · intro d hd e he hde
    rcases hform d hd with rfl | ⟨b, hb, rfl⟩
    · exact absurd (Commute.one_left e) hde
    rcases hform e he with rfl | ⟨c, hc, rfl⟩
    · exact absurd (Commute.one_right _) hde
    have h := hone hb hc hde
    rw [hbraid hb hc h, hbraid hc hb (hsymm h)]
    exact grp_ext fun y => by rw [T_smul, T_smul, add_comm c b]
  · intro d hd e he f hf hde
    rcases hform d hd with rfl | ⟨b, hb, rfl⟩
    · exact absurd (Commute.one_left e) hde
    rcases hform e he with rfl | ⟨c, hc, rfl⟩
    · exact absurd (Commute.one_right _) hde
    rcases hform f hf with rfl | ⟨a, ha, rfl⟩
    · exact Or.inl (Commute.one_left _)
    have h := hone hb hc hde
    rw [hbraid hb hc h]
    rcases h01 (B a b) with h1 | h1
    · exact Or.inl (T_comm hB ha hb h1 1 1)
    rcases h01 (B a c) with h3 | h3
    · exact Or.inr (Or.inl (T_comm hB ha hc h3 1 1))
    · exact Or.inr (Or.inr (T_comm hB ha _ (by rw [map_add, h1, h3, h11]) 1 1))

/-- **Nondegenerate subspaces.** -/
theorem good_of_nondeg [Finite F] [FiniteDimensional F W] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U)
    (ih : ∀ U' < U, Good.{v} B U') : Good.{v} B U := by
  have hlt : ∀ a ∈ U, a ≠ 0 → U ⊓ LinearMap.ker (B a) < U := by
    intro a ha ha0
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    obtain ⟨y, hy, hay⟩ := exists_pair hU ha ha0
    rw [← h] at hy
    exact hay hy.2
  have hgen : Subgroup.closure (trv B U) = ⊤ := by
    rw [eq_top_iff]
    intro k _
    by_cases h : ∃ a ∈ U, a ≠ 0
    · obtain ⟨a, ha, ha0⟩ := h
      have hka : k • a ∈ U := smul_mem k ha
      have hka0 : k • a ≠ 0 := fun h => ha0 (by rw [← inv_smul_smul k a, h, smul_zero])
      obtain ⟨g, hg, hga⟩ := move_two hB (U := U) (U.sub_mem ha hka) (exists_pair hU hka hka0)
        (exists_pair hU ha ha0)
      have h1 : g * k ∈ sgr B U (U ⊓ LinearMap.ker (B a)) := by rw [mem_sgr_of_fix hnd, mul_smul, hga]
      have h2 := (sgr_full hB (hlt a ha ha0).le (ih _ (hlt a ha ha0))).1 h1
      have h3 := mul_mem (inv_mem hg) (Subgroup.closure_mono Set.inter_subset_left h2)
      rwa [inv_mul_cancel_left] at h3
    · push Not at h
      have : k = 1 := grp_ext fun y => by rw [one_smul, ← sub_eq_zero]; exact h _ (diff k y)
      rw [this]; exact one_mem _
  refine ⟨hgen, ?_⟩
  -- the field with two elements
  by_cases hq : Nat.card F = 2
  · intro A _ _ _
    have h := allEdges_of_classwise (V := A) (sympl_two (U := U) hB hq).classwise hgen
    rwa [Set.insert_eq_of_mem trv_one] at h
  have hq : 3 ≤ Nat.card F := by
    have h1 : 1 < Nat.card F := Finite.one_lt_card
    omega
  suffices H : ∀ n, ∀ (A : Type v) [MulAction (grp B U) A] [Finite A]
      [MulAction.IsPretransitive (grp B U) A], Nat.card A = n → AllEdges (trv B U) A from
    fun A _ _ _ => H _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro A _ _ _ hn x r hr hrx
  by_cases hbl : ∃ M < U, Inv B U x M ∧ ∃ g ∈ sgr B U M, g • x ≠ x
  · obtain ⟨M, hM, hinv, hmove⟩ := hbl
    exact block_red hB hU hgen ih (fun Q _ _ _ hQ => IH _ (hn ▸ hQ) Q rfl) hM hinv hmove hr hrx
  push Not at hbl
  have hst : ∀ v : A, ∀ M < U, Inv B U v M → ∀ g ∈ sgr B U M, g • v = v := by
    intro v M hM hinv g hg
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq (grp B U) x v
    have h1 := hinv.mv k⁻¹
    rw [inv_smul_smul] at h1
    have h2 := hbl _ (mv_lt k⁻¹ hM) h1 (k⁻¹ * g * k) fun y => by
      have h3 : (k⁻¹ * g * k) • y - y = k⁻¹ • (g • k • y - k • y) := by
        rw [mul_smul, mul_smul, smul_sub, inv_smul_smul]
      rw [h3, smul_mem_mv]; exact hg _
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at h2
    exact h2
  obtain ⟨a, ha, μ, hra⟩ := id hr
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hrx
    have : r = 1 := grp_ext fun y => by rw [hra, smul_zero, add_zero, one_smul]
    rw [this, one_smul]
  obtain ⟨h1, h2⟩ := sgr_full hB (hlt a ha ha0).le (ih _ (hlt a ha ha0))
  by_cases hred : ∃ M < U, Inv B U x M ∧ M ≠ ⊥
  · obtain ⟨M, hM, hinv, h0⟩ := hred
    obtain ⟨Y, hY⟩ := exists_fam hinv h0 hM
    exact tour_red hB hnd hU hq hY hst ha ha0 h1 (h2 A) hr hra hrx
  · push Not at hred
    refine tour_irr hB hnd hU (fun v M hM hinv => ?_) ha ha0 h1 (h2 A) hr hra hrx
    obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq (grp B U) x v
    have h3 := hinv.mv k⁻¹
    rw [inv_smul_smul] at h3
    have h4 := hred _ (mv_lt k⁻¹ hM) h3
    refine (Submodule.eq_bot_iff _).2 fun m hm => ?_
    have h5 : k⁻¹ • m ∈ mv k⁻¹ M := smul_mem_mv.2 hm
    rw [h4, Submodule.mem_bot, inv_smul_eq_iff, smul_zero] at h5
    exact h5

/-- **All subspaces.** -/
theorem sp_good [Finite F] [FiniteDimensional F W] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (U : Submodule F W) : Good.{v} B U := by
  induction U using WellFoundedLT.induction with
  | _ U ih =>
  by_cases hU : NonDeg B U
  · exact good_of_nondeg hB hnd hU ih
  · unfold NonDeg at hU
    push Not at hU
    obtain ⟨r₀, hr₀, h1, h0⟩ := hU
    exact good_of_rad hB hnd hr₀ h0 h1 ih

end Shifts.Symp
