import Shifts.SpPoints
import Shifts.SpCount

/-!
# Symplectic transvections: minimal invariant subspaces

`Fam B U Y`: at each point `v`, `Y v` is a minimal nonzero subspace that the stabilizer of `v` maps to itself,
and `Y (g • v)` is the image of `Y v`. The set of the vectors of `U` orthogonal to `Y v` is `perpY B U Y v`.
-/

open Equiv

namespace Shifts.Symp

universe v

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {B : W →ₗ[F] W →ₗ[F] F}
  {U M : Submodule F W} {A : Type v} [MulAction (grp B U) A]

/-- Minimal invariant subspaces at all points. -/
structure Fam (B : W →ₗ[F] W →ₗ[F] F) (U : Submodule F W) [MulAction (grp B U) A]
    (Y : A → Submodule F W) : Prop where
  lt : ∀ v, Y v < U
  ne : ∀ v, Y v ≠ ⊥
  smul : ∀ (g : grp B U) (v : A) (y : W), g • y ∈ Y (g • v) ↔ y ∈ Y v
  min : ∀ v M, Inv B U v M → M ≤ Y v → M ≠ ⊥ → M = Y v

/-- An invariant subspace at one point gives minimal ones at all points. -/
lemma exists_fam [FiniteDimensional F W] [MulAction.IsPretransitive (grp B U) A] {x : A}
    (hM : Inv B U x M) (h0 : M ≠ ⊥) (hlt : M < U) : ∃ Y : A → Submodule F W, Fam B U Y := by
  obtain ⟨Z, ⟨h1, h2, h3⟩, h4⟩ := (wellFounded_lt (α := Submodule F W)).has_min
    {Z | Inv B U x Z ∧ Z ≤ M ∧ Z ≠ ⊥} ⟨M, hM, le_rfl, h0⟩
  choose γ hγ using fun v : A => MulAction.exists_smul_eq (grp B U) x v
  have hinv : ∀ v, (γ v)⁻¹ • v = x := fun v => inv_smul_eq_iff.2 (hγ v).symm
  refine ⟨fun v => mv (γ v) Z, fun v => mv_lt _ (h2.trans_lt hlt), fun v h => ?_, fun g v y => ?_,
    fun v N hN hNY hN0 => ?_⟩
  · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
    have h5 : γ v • z ∈ mv (γ v) Z := smul_mem_mv.2 hz
    rw [h, Submodule.mem_bot] at h5
    exact hz0 (by rw [← inv_smul_smul (γ v) z, h5, smul_zero])
  · have hl : ((γ (g • v))⁻¹ * g * γ v) • x = x := by rw [mul_smul, mul_smul, hγ, hinv]
    have h5 : (γ (g • v))⁻¹ • g • y = ((γ (g • v))⁻¹ * g * γ v) • (γ v)⁻¹ • y := by
      rw [mul_smul, mul_smul, smul_inv_smul]
    rw [mem_mv, mem_mv, h5]
    constructor
    · intro h
      have h6 := h1 _ (inv_fix hl) _ h
      rwa [inv_smul_smul] at h6
    · exact h1 _ hl _
  · have h5 : mv (γ v)⁻¹ N = Z := by
      have h6 : mv (γ v)⁻¹ N ≤ Z := by
        intro y hy
        have h7 : γ v • y ∈ N := by rw [mem_mv, inv_inv] at hy; exact hy
        exact smul_mem_mv.1 (hNY h7)
      refine (eq_of_le_of_not_lt h6 (h4 _ ⟨?_, h6.trans h2, fun h => ?_⟩))
      · have := hN.mv (γ v)⁻¹
        rwa [hinv] at this
      · obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN0
        have h7 : (γ v)⁻¹ • z ∈ mv (γ v)⁻¹ N := smul_mem_mv.2 hz
        rw [h, Submodule.mem_bot] at h7
        exact hz0 (by rw [← smul_inv_smul (γ v) z, h7, smul_zero])
    refine le_antisymm hNY fun y hy => ?_
    have h6 : (γ v)⁻¹ • y ∈ mv (γ v)⁻¹ N := by rw [h5]; exact hy
    exact smul_mem_mv.1 h6

/-- The vectors of `U` orthogonal to `Y v`. -/
def perpY (B : W →ₗ[F] W →ₗ[F] F) (U : Submodule F W) (Y : A → Submodule F W) (v : A) :
    Submodule F W := U ⊓ orth B (Y v)

namespace Fam
variable {Y : A → Submodule F W}

lemma inv (hY : Fam B U Y) (v : A) : Inv B U v (Y v) := fun l hl m hm => by
  have := (hY.smul l v m).2 hm
  rwa [hl] at this

lemma inv' (hY : Fam B U Y) (v : A) : Inv B U v (perpY B U Y v) := (hY.inv v).orth

lemma exists_ne (hY : Fam B U Y) (v : A) : ∃ z ∈ Y v, z ≠ 0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (hY.ne v)

lemma lt' (hY : Fam B U Y) (hU : NonDeg B U) (v : A) : perpY B U Y v < U := by
  refine lt_of_le_of_ne inf_le_left fun h => ?_
  obtain ⟨z, hz, hz0⟩ := hY.exists_ne v
  refine hz0 (hU z ((hY.lt v).le hz) fun y hy => ?_)
  rw [← h] at hy
  exact hy.2 z hz

lemma smul' (hY : Fam B U Y) (g : grp B U) (v : A) (y : W) :
    g • y ∈ perpY B U Y (g • v) ↔ y ∈ perpY B U Y v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun m hm => ?_⟩
    · rw [← inv_smul_smul g y]; exact smul_mem _ h1
    · rw [← form g]; exact h2 _ ((hY.smul g v m).2 hm)
  · rintro ⟨h1, h2⟩
    refine ⟨smul_mem g h1, fun m hm => ?_⟩
    rw [← form_inv]
    refine h2 _ ?_
    rw [← hY.smul g v, smul_inv_smul]; exact hm

/-- A vector of `U` outside `Y v` is not orthogonal to some vector of `perpY B U Y v`. -/
lemma sep' [FiniteDimensional F W] (hY : Fam B U Y) (hB : B.IsAlt) (hU : NonDeg B U) {v : A} {y : W}
    (hy : y ∈ U) (h : y ∉ Y v) : ∃ c ∈ perpY B U Y v, B y c ≠ 0 := sep hB hU (hY.lt v).le hy h

omit [MulAction (grp B U) A] in
lemma not_orth (hB : B.IsAlt) {v : A} {y : W} (hy : y ∈ U) (h : y ∉ perpY B U Y v) :
    ∃ z ∈ Y v, B y z ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h ⟨hy, fun m hm => form_zero hB (hc m hm)⟩

/-- If `a` is in neither of the two subspaces, no invariant subspace other than `U` contains `a`. -/
lemma gen [FiniteDimensional F W] (hY : Fam B U Y) (hB : B.IsAlt) (hU : NonDeg B U) {v : A}
    (hst : ∀ M < U, Inv B U v M → ∀ g ∈ sgr B U M, g • v = v) {a : W} (ha : a ∈ U) (h1 : a ∉ Y v)
    (h2 : a ∉ perpY B U Y v) : ∀ M ≤ U, Inv B U v M → a ∈ M → M = U := by
  intro M hMU hM haM
  have h4 : perpY B U Y v ≤ M := by
    obtain ⟨c, hc, hac⟩ := hY.sep' hB hU ha h1
    exact absorb hB inf_le_left (hst _ (hY.lt' hU v) (hY.inv' v)) hM haM ⟨c, hc, form_ne hB hac⟩
  by_contra hne
  obtain ⟨y, hy, hyM⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hMU hne)
  obtain ⟨b, hb, hyb⟩ := sep hB hU hMU hy hyM
  have h5 : U ⊓ orth B M ≤ Y v := by
    intro c hc
    by_contra hcY
    obtain ⟨d, hd, hcd⟩ := hY.sep' hB hU hc.1 hcY
    exact hcd (form_zero hB (hc.2 d (h4 hd)))
  have h6 : U ⊓ orth B M = Y v := hY.min v _ hM.orth h5 fun h => by
    rw [h, Submodule.mem_bot] at hb
    rw [hb, map_zero] at hyb
    exact hyb rfl
  refine h2 ⟨ha, fun m hm => ?_⟩
  rw [← h6] at hm
  exact form_zero hB (hm.2 a haM)

/-- Two points for which `a` is in the same part of an invariant subspace are in the same orbit of the
stabilizer of `a`. -/
lemma same [MulAction.IsPretransitive (grp B U) A] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {a : W} {K : A → Submodule F W} (hKU : ∀ v, K v ≤ U)
    (hK : ∀ (g : grp B U) (v : A) (y : W), g • y ∈ K (g • v) ↔ y ∈ K v)
    (hst : ∀ v, ∀ g ∈ sgr B U (K v), g • v = v) {w w' : A} (h1 : a ∈ K w) (h1' : a ∈ K w')
    (h2 : ∃ c ∈ K w, B a c ≠ 0) (h2' : ∃ c ∈ K w', B a c ≠ 0) :
    w' ∈ MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) w := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (grp B U) w w'
  have h3 : g⁻¹ • a ∈ K w := by rw [← hK g, smul_inv_smul]; exact h1'
  have h4 : ∃ c ∈ K w, B (g⁻¹ • a) c ≠ 0 := by
    obtain ⟨c, hc, hac⟩ := h2'
    refine ⟨g⁻¹ • c, by rw [← hK g, smul_inv_smul]; exact hc, by rw [form]; exact hac⟩
  obtain ⟨k, -, hk⟩ := move_two hB (U := K w) ((K w).sub_mem h3 h1) h2 h4
  let k' : grp B U := ⟨k, k.2.1, fun y => hKU w (k.2.2 y)⟩
  have h5 : k' • w = w := hst w k' fun y => k.2.2 y
  have h6 : k' • a = g⁻¹ • a := hk
  refine ⟨⟨g * k', ?_⟩, ?_⟩
  · rw [mem_sgr_of_fix hnd, mul_smul, h6, smul_inv_smul]
  · show (g * k') • w = g • w
    rw [mul_smul, h5]

/-- The transvections along `a` move a point without fixed points, if `a` is in neither subspace. -/
lemma free (hY : Fam B U Y) (hB : B.IsAlt) {v : A} {a : W} (ha : a ∈ U) (h1 : a ∉ Y v)
    (h2 : a ∉ perpY B U Y v) {μ : F} (h : T hB ha μ • v = v) : μ = 0 := by
  obtain ⟨z, hz, haz⟩ := not_orth hB ha h2
  have h3 := hY.inv v _ h z hz
  rw [T_smul] at h3
  have h4 := (Y v).sub_mem h3 hz
  rw [add_sub_cancel_left] at h4
  by_contra hμ
  have h5 := (Y v).smul_mem (μ * B a z)⁻¹ h4
  rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hμ haz), one_smul] at h5
  exact h1 h5

lemma T_inv_mul (hB : B.IsAlt) {a : W} (ha : a ∈ U) (μ ν : F) : (T hB ha μ)⁻¹ * T hB ha ν = T hB ha (ν - μ) := by
  refine grp_ext fun y => ?_
  rw [mul_smul, inv_smul_eq_iff, T_smul, T_smul, T_smul, map_add, map_smul, hB a, smul_zero, add_zero,
    add_assoc, ← add_smul]
  congr 2; ring

lemma T_mem_stab (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {a b : W} (hb : b ∈ U)
    (hab : B a b = 0) (μ : F) : T hB hb μ ∈ sgr B U (U ⊓ LinearMap.ker (B a)) := by
  rw [mem_sgr_of_fix hnd, T_smul, form_zero hB hab, mul_zero, zero_smul, add_zero]

lemma card_le [Finite A] (hY : Fam B U Y) (hB : B.IsAlt) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {v : A}
    {a : W} (ha : a ∈ U) (h1 : a ∉ Y v) (h2 : a ∉ perpY B U Y v) :
    Nat.card F ≤ (MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) v).ncard := by
  refine Nat.card_le_card_of_injective (fun μ : F => (⟨T hB ha μ • v,
    ⟨⟨T hB ha μ, T_mem_stab hB hnd ha (hB a) μ⟩, rfl⟩⟩ :
      MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) v)) fun μ ν h => ?_
  have h3 : T hB ha μ • v = T hB ha ν • v := congrArg Subtype.val h
  have h4 := hY.free hB ha h1 h2 (μ := ν - μ) (by rw [← T_inv_mul, mul_smul, ← h3, inv_smul_smul])
  exact (sub_eq_zero.1 h4).symm

end Fam

end Shifts.Symp
