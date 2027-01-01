import Shifts.SpRad

/-!
# Symplectic transvections: subspaces invariant under the stabilizer of a point

`grp B U` acts on `A`. `Inv v M` says that the stabilizer of the point `v` maps the subspace `M` to itself.
Here are the steps of the proof for nondegenerate `U`:

* `block_red`: if the group of some invariant `M < U` moves the point `x`, blocks give a tour.
* `adj_of_gen`: if no invariant subspace other than `U` contains `a`, the orbit of `v` under the stabilizer
  of `a` is adjacent to all others.
* `insert_orbit`: inserting the orbit of a point `w` for which `a` is in the non-radical part of some
  invariant subspace.
-/

open Equiv

namespace Shifts.Symp

universe v

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W] {B : W →ₗ[F] W →ₗ[F] F}
  {U M P : Submodule F W}

/-- The vectors orthogonal to `M`. -/
def orth (B : W →ₗ[F] W →ₗ[F] F) (M : Submodule F W) : Submodule F W where
  carrier := {y | ∀ m ∈ M, B m y = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {a b} ha hb m hm => by rw [map_add, ha m hm, hb m hm, add_zero]
  smul_mem' := fun c y hy m hm => by rw [map_smul, hy m hm, smul_zero]

/-- A functional is given on a nondegenerate subspace `U` by a vector of `U`. -/
lemma rep [FiniteDimensional F W] (hU : NonDeg B U) (φ : W →ₗ[F] F) :
    ∃ b ∈ U, ∀ y ∈ U, B b y = φ y := by
  let L : U →ₗ[F] Module.Dual F U :=
    { toFun := fun b => (B b).comp U.subtype
      map_add' := fun b c => by ext y; simp
      map_smul' := fun c b => by ext y; simp }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    apply Subtype.ext
    refine hU b b.2 fun y hy => ?_
    have := LinearMap.congr_fun hb ⟨y, hy⟩
    exact this
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨b, hb⟩ := hsurj (φ.comp U.subtype)
  exact ⟨b, b.2, fun y hy => LinearMap.congr_fun hb ⟨y, hy⟩⟩

/-- A vector of `U` outside `M` is not orthogonal to some vector of `U` orthogonal to `M`. -/
lemma sep [FiniteDimensional F W] (hB : B.IsAlt) (hU : NonDeg B U) (hM : M ≤ U) {y : W} (hy : y ∈ U)
    (hyM : y ∉ M) : ∃ b ∈ U ⊓ orth B M, B y b ≠ 0 := by
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hyM
  obtain ⟨b, hb, h3⟩ := rep hU φ
  refine ⟨b, ⟨hb, fun m hm => form_zero hB ?_⟩, form_ne hB ?_⟩
  · rw [h3 m (hM hm)]; exact h2 hm
  · rw [h3 y hy]; exact h1

section points
variable {A : Type v} [MulAction (grp B U) A]

/-- The stabilizer of the point `v` maps `M` to itself. -/
def Inv (B : W →ₗ[F] W →ₗ[F] F) (U : Submodule F W) [MulAction (grp B U) A] (v : A)
    (M : Submodule F W) : Prop := ∀ l : grp B U, l • v = v → ∀ m ∈ M, l • m ∈ M

lemma inv_fix {v : A} {l : grp B U} (h : l • v = v) : l⁻¹ • v = v := inv_smul_eq_iff.2 h.symm

lemma Inv.orth {v : A} (h : Inv B U v M) : Inv B U v (U ⊓ orth B M) := fun l hl y hy =>
  ⟨smul_mem l hy.1, fun m hm => by rw [← form_inv]; exact hy.2 _ (h _ (inv_fix hl) m hm)⟩

lemma Inv.inf {v : A} (h : Inv B U v M) (h' : Inv B U v P) : Inv B U v (M ⊓ P) := fun l hl y hy =>
  ⟨h l hl y hy.1, h' l hl y hy.2⟩

/-- The image of `M` under `g`. -/
def mv (g : grp B U) (M : Submodule F W) : Submodule F W :=
  M.comap ((g⁻¹ : grp B U) : W ≃ₗ[F] W).toLinearMap

lemma mem_mv {g : grp B U} {y : W} : y ∈ mv g M ↔ g⁻¹ • y ∈ M := Iff.rfl

lemma smul_mem_mv {g : grp B U} {y : W} : g • y ∈ mv g M ↔ y ∈ M := by rw [mem_mv, inv_smul_smul]

lemma mv_le (g : grp B U) (h : M ≤ U) : mv g M ≤ U := fun y hy => by
  rw [← smul_inv_smul g y]; exact smul_mem g (h hy)

lemma mv_lt (g : grp B U) (h : M < U) : mv g M < U :=
  lt_of_le_of_ne (mv_le g h.le) fun e => h.not_ge fun y hy => by
    rw [← smul_mem_mv (g := g), e]; exact smul_mem g hy

lemma Inv.mv {v : A} (h : Inv B U v M) (g : grp B U) : Inv B U (g • v) (mv g M) := fun l hl m hm => by
  have h1 : (g⁻¹ * l * g) • v = v := by rw [mul_smul, mul_smul, hl, inv_smul_smul]
  have h2 := h _ h1 _ (mem_mv.1 hm)
  rw [mul_smul, mul_smul, smul_inv_smul] at h2
  exact h2

variable [Finite A] [MulAction.IsPretransitive (grp B U) A]

/-- **Blocks.** If the group of some invariant subspace `M < U` moves the point `x`, each edge at `x` is on a
tour. -/
theorem block_red (hB : B.IsAlt) (hU : NonDeg B U) (hgen : Subgroup.closure (trv B U) = ⊤)
    (ih : ∀ U' < U, Good.{v} B U')
    (ihA : ∀ (Q : Type v) [MulAction (grp B U) Q] [Finite Q] [MulAction.IsPretransitive (grp B U) Q],
      Nat.card Q < Nat.card A → AllEdges (trv B U) Q)
    {x : A} (hM : M < U) (hinv : Inv B U x M) (hmove : ∃ g ∈ sgr B U M, g • x ≠ x) {r : grp B U}
    (hr : r ∈ trv B U) (hrx : r • x ≠ x) :
    ∃ σ : Perm A, Tour (trv B U) ⊤ (Set.univ : Set A) σ ∧ σ x = r • x := by
  have hnorm : ∀ M' : Submodule F W, Inv B U x M' → ∀ l : grp B U, l • x = x → ∀ h ∈ sgr B U M',
      l * h * l⁻¹ ∈ sgr B U M' := by
    intro M' hM' l hl h hh y
    have h1 : (l * h * l⁻¹) • y - y = l • (h • l⁻¹ • y - l⁻¹ • y) := by
      rw [mul_smul, mul_smul, smul_sub, smul_inv_smul]
    rw [h1]; exact hM' l hl _ (hh _)
  obtain ⟨a, ha, μ, hra⟩ := id hr
  by_cases haM : r ∈ sgr B U M ∨ r • x ∉ MulAction.orbit (sgr B U M) x
  · obtain ⟨h1, h2⟩ := sgr_full hB hM.le (ih M hM)
    exact tour_of_normalized (trv_inv hB) trv_conj hgen h1 (h2 A) (hnorm M hinv) hmove ihA hr hrx haM
  · push Not at haM
    obtain ⟨⟨γ, hγ⟩, hγx⟩ := haM.2
    have hγx : γ • x = r • x := hγx
    have hl : (γ⁻¹ * r) • x = x := by rw [mul_smul, ← hγx, inv_smul_smul]
    -- `r` maps `M` to itself
    have hrM : ∀ m ∈ M, (μ * B a m) • a ∈ M := by
      intro m hm
      have h1 := hinv _ hl m hm
      have h2 := M.add_mem h1 (hγ ((γ⁻¹ * r) • m))
      rw [add_sub_cancel, mul_smul, smul_inv_smul, hra] at h2
      have h3 := M.sub_mem h2 hm
      rwa [add_sub_cancel_left] at h3
    have hzero : ∀ m ∈ M, μ * B a m = 0 := by
      intro m hm
      by_contra h0
      have h1 := M.smul_mem (μ * B a m)⁻¹ (hrM m hm)
      rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at h1
      exact haM.1 fun y => by rw [hra, add_sub_cancel_left]; exact M.smul_mem _ h1
    have hμ : μ ≠ 0 := by
      rintro rfl
      exact haM.1 fun y => by rw [hra, zero_mul, zero_smul, add_zero, sub_self]; exact M.zero_mem
    have haM' : a ∈ U ⊓ orth B M := ⟨ha, fun m hm =>
      form_zero hB ((mul_eq_zero.1 (hzero m hm)).resolve_left hμ)⟩
    have hlt : U ⊓ orth B M < U := by
      refine lt_of_le_of_ne inf_le_left fun e => ?_
      obtain ⟨g, hg, hgx⟩ := hmove
      apply hgx
      have : g = 1 := grp_ext fun y => by
        rw [one_smul, ← sub_eq_zero]
        refine hU _ (hM.le (hg y)) fun u hu => ?_
        rw [← e] at hu
        exact hu.2 _ (hg y)
      rw [this, one_smul]
    have hrH : r ∈ sgr B U (U ⊓ orth B M) := fun y => by
      rw [hra, add_sub_cancel_left]; exact Submodule.smul_mem _ _ haM'
    obtain ⟨h1, h2⟩ := sgr_full hB hlt.le (ih _ hlt)
    exact tour_of_normalized (trv_inv hB) trv_conj hgen h1 (h2 A) (hnorm _ hinv.orth) ⟨r, hrH, hrx⟩ ihA hr
      hrx (Or.inl hrH)

end points

section adj
variable {A : Type v} [MulAction (grp B U) A]

/-- **Adjacent orbits.** If only `U` contains `a` among the invariant subspaces at `v`, then `v` has an edge to
each orbit of the stabilizer of `a`. -/
lemma adj_of_gen [MulAction.IsPretransitive (grp B U) A] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U) {a : W} (ha : a ∈ U) (ha0 : a ≠ 0) {v : A}
    (hgen : ∀ M ≤ U, Inv B U v M → a ∈ M → M = U) (w : A) :
    ∃ s ∈ trv B U, s • v ∈ MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) w := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (grp B U) v w
  have hu : g⁻¹ • a ∈ U := smul_mem _ ha
  have hu0 : g⁻¹ • a ≠ 0 := by rw [Ne, inv_smul_eq_iff, smul_zero]; exact ha0
  let M₀ : Submodule F W := Submodule.span F {y | ∃ l : grp B U, l • v = v ∧ y = l • a}
  have h1 : M₀ ≤ U := Submodule.span_le.2 (by rintro _ ⟨l, -, rfl⟩; exact smul_mem l ha)
  have h2 : Inv B U v M₀ := by
    intro l hl m hm
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      exact Submodule.subset_span ⟨l * k, by rw [mul_smul, hk, hl], (mul_smul _ _ _).symm⟩
    | zero => rw [smul_zero]; exact M₀.zero_mem
    | add y z _ _ h h' => rw [smul_add]; exact M₀.add_mem h h'
    | smul c y _ h => rw [smul_scalar]; exact M₀.smul_mem c h
  have h3 : M₀ = U := hgen M₀ h1 h2 (Submodule.subset_span ⟨1, one_smul _ _, (one_smul _ _).symm⟩)
  obtain ⟨l, hl, h4⟩ : ∃ l : grp B U, l • v = v ∧ B (g⁻¹ • a) (l • a) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hu0 (hU _ hu fun y hy => ?_)
    rw [← h3] at hy
    have : M₀ ≤ LinearMap.ker (B (g⁻¹ • a)) :=
      Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hc l hl)
    exact this hy
  rw [← form_inv] at h4
  obtain ⟨s, hs, h5⟩ := move_one hB (U := U) (u := l⁻¹ • g⁻¹ • a) (v := a)
    (U.sub_mem ha (smul_mem _ hu)) h4
  refine ⟨s, hs, ⟨⟨s * l⁻¹ * g⁻¹, ?_⟩, ?_⟩⟩
  · rw [mem_sgr_of_fix hnd, mul_smul, mul_smul]; exact h5
  · show (s * l⁻¹ * g⁻¹) • g • v = s • v
    rw [mul_smul, mul_smul, inv_smul_smul, inv_fix hl]

/-- **Inserting an orbit.** `a` is in an invariant subspace `M < U` at `w`, and not orthogonal to `M`. At `v`
the only invariant subspace that contains `a` is `U`, and the groups of invariant subspaces smaller than `U`
fix the point. Then the orbit of `w` can be inserted between `v` and `t • v`. -/
lemma insert_orbit [MulAction.IsPretransitive (grp B U) A] (hB : B.IsAlt)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hU : NonDeg B U) {a : W} (ha : a ∈ U) (ha0 : a ≠ 0)
    (hfull : EdgeFull (trv B U) (sgr B U (U ⊓ LinearMap.ker (B a))) A) {v w : A}
    (hgen : ∀ M ≤ U, Inv B U v M → a ∈ M → M = U)
    (hst : ∀ M < U, Inv B U v M → ∀ g ∈ sgr B U M, g • v = v)
    (hM : M < U) (hinv : Inv B U w M) (haM : a ∈ M) (hc : ∃ c ∈ M, B a c ≠ 0) {t : grp B U}
    (ht : t ∈ trv B U) (htH : t ∈ sgr B U (U ⊓ LinearMap.ker (B a))) :
    ∃ ν, Tour (trv B U) ⊤ (MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) w) ν ∧
      ∃ b ∈ MulAction.orbit (sgr B U (U ⊓ LinearMap.ker (B a))) w,
        (∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ ν b = s • v) ∧
          ∃ s ∈ trv B U, s ∈ (⊤ : Subgroup (grp B U)) ∧ t • v = s • b := by
  obtain ⟨s, hs, hsv⟩ := adj_of_gen hB hnd hU ha ha0 hgen w
  obtain ⟨⟨h, hh⟩, hhw⟩ := id hsv
  have hhw : h • w = s • v := hhw
  have hha : h • a = a := (mem_sgr_of_fix hnd).1 hh
  obtain ⟨c, hcM, hac⟩ := hc
  -- the subspace at `v`
  have hv : (s⁻¹ * h) • w = v := by rw [mul_smul, hhw, inv_smul_smul]
  have hinv' : Inv B U v (mv (s⁻¹ * h) M) := hv ▸ hinv.mv (s⁻¹ * h)
  have hlt := mv_lt (s⁻¹ * h) hM
  have hsa : (s⁻¹ * h) • a = s⁻¹ • a := by rw [mul_smul, hha]
  set N := mv (s⁻¹ * h) M with hN
  have hu : s⁻¹ • a ∈ N := by rw [← hsa]; exact smul_mem_mv.2 haM
  have hc1 : (s⁻¹ * h) • c ∈ N := smul_mem_mv.2 hcM
  have huc : B (s⁻¹ • a) ((s⁻¹ * h) • c) ≠ 0 := by rw [← hsa, form]; exact hac
  have haN : a ∉ N := fun h' => hlt.ne (hgen N hlt.le hinv' h')
  obtain ⟨d, hd, μ, hsd⟩ := id hs
  generalize hu' : s⁻¹ • a = u at hu huc
  generalize (s⁻¹ * h) • c = c₁ at hc1 huc
  have hsu : s • u = a := by rw [← hu', smul_inv_smul]
  have hau : a = u + (μ * B d u) • d := by rw [← hsd, hsu]
  have hdu : μ * B d u ≠ 0 := fun h' => haN (by rw [hau, h', zero_smul, add_zero]; exact hu)
  have hBau : B a u ≠ 0 := by
    rw [hau, map_add, LinearMap.add_apply, hB u, zero_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_ne_zero hdu (right_ne_zero_of_mul hdu)
  -- a vector `b` of `N` orthogonal to `a` but not to `u`
  obtain ⟨b, hbN, hab, hub⟩ : ∃ b ∈ N, B a b = 0 ∧ B u b ≠ 0 := by
    refine ⟨c₁ - (B a c₁ * (B a u)⁻¹) • u, N.sub_mem hc1 (N.smul_mem _ hu), ?_, ?_⟩
    · rw [map_sub, map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hBau, mul_one, sub_self]
    · rw [map_sub, map_smul, hB u, smul_zero, sub_zero]; exact huc
  have hbU : b ∈ U := hlt.le hbN
  have hdb : μ * B d u * B d b = - B u b := by
    have h1 := hab
    rw [hau, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    linear_combination h1
  have hdb0 : μ * B d u * B d b ≠ 0 := by rw [hdb]; exact neg_ne_zero.2 hub
  have hBdb : B d b ≠ 0 := right_ne_zero_of_mul hdb0
  have hμ : μ ≠ 0 := left_ne_zero_of_mul hdu
  refine insert_of_move (trv_inv hB) trv_conj hfull hs hsv (T_mem hB hbU 1) ?_ ?_ ?_ ht htH
  · rw [mem_sgr_of_fix hnd, T_smul, form_zero hB hab, mul_zero, zero_smul, add_zero]
  · refine hst N hlt hinv' _ fun y => ?_
    rw [T_smul, add_sub_cancel_left]; exact N.smul_mem _ hbN
  · intro hfix
    have h1 : (s⁻¹ * T hB hbU 1 * s) • v = v := by rw [mul_smul, mul_smul, hfix, inv_smul_smul]
    have h2 := hinv' _ h1 b hbN
    have h3 : s⁻¹ • b = b - (μ * B d b) • d := by
      rw [inv_smul_eq_iff, hsd, map_sub, map_smul, hB d, smul_zero, sub_zero, sub_add_cancel]
    have h4 : s⁻¹ • s • b = b := inv_smul_smul s b
    rw [mul_smul, mul_smul, T_smul, smul_add, smul_scalar, h4, h3, hsd, map_add, hB b, zero_add, map_smul,
      one_mul, smul_eq_mul] at h2
    have h5 := N.sub_mem h2 hbN
    rw [add_sub_cancel_left] at h5
    have hk : μ * B d b * B b d ≠ 0 := mul_ne_zero (mul_ne_zero hμ hBdb) (form_ne hB hBdb)
    have h6 := N.smul_mem (μ * B d b * B b d)⁻¹ h5
    rw [smul_smul, inv_mul_cancel₀ hk, one_smul] at h6
    have h7 := N.sub_mem hbN h6
    rw [sub_sub_cancel] at h7
    have h8 := N.smul_mem (μ * B d b)⁻¹ h7
    rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hμ hBdb), one_smul] at h8
    exact haN (by rw [hau]; exact N.add_mem hu (N.smul_mem _ h8))

/-- If the group of an invariant subspace `P` fixes the point, each invariant subspace that contains a vector
`a` not orthogonal to `P` contains `P`. -/
lemma absorb (hB : B.IsAlt) {v : A} (hPU : P ≤ U) (hP : ∀ g ∈ sgr B U P, g • v = v) (hM : Inv B U v M)
    {a : W} (haM : a ∈ M) (h0 : ∃ b ∈ P, B b a ≠ 0) : P ≤ M := by
  have key : ∀ b ∈ P, B b a ≠ 0 → b ∈ M := by
    intro b hb hba
    have h1 := hM (T hB (hPU hb) 1) (hP _ fun y => by
      rw [T_smul, add_sub_cancel_left]; exact P.smul_mem _ hb) a haM
    rw [T_smul] at h1
    have h2 := M.sub_mem h1 haM
    rw [add_sub_cancel_left, one_mul] at h2
    have h3 := M.smul_mem (B b a)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hba, one_smul] at h3
  obtain ⟨b₀, hb₀, h0⟩ := h0
  intro b hb
  by_cases hba : B b a = 0
  · have h1 := key (b + b₀) (P.add_mem hb hb₀) (by
      rw [map_add, LinearMap.add_apply, hba, zero_add]; exact h0)
    have h2 := M.sub_mem h1 (key b₀ hb₀ h0)
    rwa [add_sub_cancel_right] at h2
  · exact key b hb hba

end adj

end Shifts.Symp
