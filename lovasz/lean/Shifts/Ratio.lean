import Shifts.Spectral
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# From characters to eigenvalues

`G` acts on a finite set `V`, `N` is a normal subgroup, and `T` is a finite set of elements of `G` that
is closed under conjugation and inverses. If `|tr ρ(s)| ≤ ε dim ρ` for all `s ∈ T` and all irreducible
complex representations `ρ` of `G` that are not trivial on `N`, then averaging over `T` shrinks each
function on `V` whose sum over every orbit of `N` is zero by the factor `ε`.
-/

open Finset

namespace Shifts

section rep
variable {G : Type*} [Group G]

/-- `ρ` is irreducible: the space is not zero, and the only invariant subspaces are the two obvious
ones. -/
def IsIrrep {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : G →* (E →ₗ[ℂ] E)) : Prop :=
  (∃ x : E, x ≠ 0) ∧
    ∀ U : Submodule ℂ E, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

/-- The character ratio of `s` is at most `ε` in absolute value, for every irreducible complex
representation of `G` that is not trivial on `N`. -/
def RatioBound (N : Subgroup G) (s : G) (ε : ℝ) : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (ρ : G →* (E →ₗ[ℂ] E)),
    IsIrrep ρ → (∃ g ∈ N, ρ g ≠ 1) → ‖LinearMap.trace ℂ E (ρ s)‖ ≤ ε * Module.finrank ℂ E

lemma RatioBound.mono {N : Subgroup G} {s : G} {ε ε' : ℝ} (h : RatioBound N s ε) (hε : ε ≤ ε') :
    RatioBound N s ε' := fun E _ _ _ ρ h1 h2 =>
  (h E ρ h1 h2).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-- The restriction of a representation to an invariant subspace. -/
def subRep {E : Type*} [AddCommGroup E] [Module ℂ E] (ρ : G →* (E →ₗ[ℂ] E)) (U : Submodule ℂ E)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) : G →* (U →ₗ[ℂ] U) where
  toFun g := (ρ g).restrict (hU g)
  map_one' := by ext x; simp [LinearMap.restrict_apply]
  map_mul' g h := by ext x; simp [LinearMap.restrict_apply]

/-- `G` acts on functions on `V`. -/
def funRep (G V : Type*) [Group G] [MulAction G V] : G →* ((V → ℂ) →ₗ[ℂ] (V → ℂ)) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_smul]

lemma funRep_apply {V : Type*} [MulAction G V] (g : G) (f : V → ℂ) (x : V) :
    funRep G V g f x = f (g⁻¹ • x) := rfl

variable {V : Type} [Fintype V] [MulAction G V] {N : Subgroup G} [N.Normal] {T : Finset G} {ε : ℝ}

open Classical in
/-- Sums over the orbits of a normal subgroup, moved by `g`. -/
lemma orbit_sum_smul {M : Type*} [AddCommMonoid M] (f : V → M) (g : G) (x : V) :
    ∑ y, (if y ∈ MulAction.orbit N x then f (g • y) else 0) =
      ∑ y, if y ∈ MulAction.orbit N (g • x) then f y else 0 := by
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun y => ?_
  have : y ∈ MulAction.orbit N x ↔ g • y ∈ MulAction.orbit N (g • x) := by
    constructor
    · rintro ⟨⟨n, hn⟩, rfl⟩
      refine ⟨⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n hn g⟩, ?_⟩
      simp [Subgroup.mk_smul, mul_smul]
    · rintro ⟨⟨n, hn⟩, h⟩
      refine ⟨⟨g⁻¹ * n * g, by simpa using ‹N.Normal›.conj_mem n hn g⁻¹⟩, ?_⟩
      have h : n • g • x = g • y := h
      simp [Subgroup.mk_smul, mul_smul, h]
  simp only [MulAction.toPerm_apply, this]

open Classical in
/-- **Eigenvalues are averages of character ratios.** -/
theorem eigen_le (hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) (hTi : ∀ s ∈ T, s⁻¹ ∈ T) (hT : T.Nonempty)
    (hr : ∀ s ∈ T, RatioBound N s ε) {f : V → ℂ} (hf0 : f ≠ 0)
    (hfN : ∀ x, ∑ y, (if y ∈ MulAction.orbit N x then f y else 0) = 0) {t : ℂ}
    (ht : ∀ x, ∑ s ∈ T, f (s • x) = T.card * t * f x) : ‖t‖ ≤ ε := by
  let ρ := funRep G V
  -- the eigenspace
  let W : Submodule ℂ (V → ℂ) :=
    { carrier := {F | (∀ x, ∑ y, (if y ∈ MulAction.orbit N x then F y else 0) = 0) ∧
        ∀ x, ∑ s ∈ T, F (s • x) = T.card * t * F x}
      add_mem' := by
        rintro F F' ⟨h1, h2⟩ ⟨h1', h2'⟩
        refine ⟨fun x => ?_, fun x => ?_⟩
        · have e : ∀ y, (if y ∈ MulAction.orbit N x then (F + F') y else 0) =
              (if y ∈ MulAction.orbit N x then F y else 0) +
                if y ∈ MulAction.orbit N x then F' y else 0 := fun y => by
            split_ifs <;> simp
          rw [sum_congr rfl fun y _ => e y, sum_add_distrib, h1, h1', add_zero]
        · simp only [Pi.add_apply, sum_add_distrib, h2, h2']; ring
      zero_mem' := by simp
      smul_mem' := by
        rintro c F ⟨h1, h2⟩
        refine ⟨fun x => ?_, fun x => ?_⟩
        · have e : ∀ y, (if y ∈ MulAction.orbit N x then (c • F) y else 0) =
              c * if y ∈ MulAction.orbit N x then F y else 0 := fun y => by split_ifs <;> simp
          rw [sum_congr rfl fun y _ => e y, ← mul_sum, h1, mul_zero]
        · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h2]; ring }
  have hWinv : ∀ g, ∀ F ∈ W, ρ g F ∈ W := by
    rintro g F ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · show ∑ y, (if y ∈ MulAction.orbit N x then F (g⁻¹ • y) else 0) = 0
      rw [orbit_sum_smul]; exact h1 _
    · show ∑ s ∈ T, F (g⁻¹ • s • x) = T.card * t * F (g⁻¹ • x)
      rw [← h2]
      refine sum_bij' (fun s _ => g⁻¹ * s * g) (fun s _ => g * s * g⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro s hs; simpa using hTc g⁻¹ s hs
      · intro s hs; exact hTc g s hs
      · intro s _; group
      · intro s _; group
      · intro s _
        simp only [mul_smul, smul_inv_smul]
  -- a smallest invariant subspace of it
  let P : Set (Submodule ℂ (V → ℂ)) := {U | U ≤ W ∧ (∀ g, ∀ F ∈ U, ρ g F ∈ U) ∧ U ≠ ⊥}
  have hWne : W ≠ ⊥ := fun h => hf0 ((Submodule.mem_bot ℂ).1 (h ▸ (⟨hfN, ht⟩ : f ∈ W)))
  obtain ⟨U, ⟨hUW, hUinv, hUne⟩, hmin⟩ :=
    (wellFounded_lt (α := Submodule ℂ (V → ℂ))).has_min P ⟨W, le_rfl, hWinv, hWne⟩
  let τ := subRep ρ U hUinv
  have hτ : ∀ g (F : U) x, (τ g F : V → ℂ) x = (F : V → ℂ) (g⁻¹ • x) := fun g F x => rfl
  have hirr : IsIrrep τ := by
    constructor
    · obtain ⟨F, hF, hF0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hUne
      exact ⟨⟨F, hF⟩, fun h => hF0 (congrArg Subtype.val h)⟩
    · intro Z hZ
      by_cases hbot : Z = ⊥
      · exact Or.inl hbot
      right
      have h1 : Z.map U.subtype ∈ P := by
        refine ⟨?_, ?_, ?_⟩
        · rintro _ ⟨F, -, rfl⟩; exact hUW F.2
        · rintro g _ ⟨F, hF, rfl⟩
          exact ⟨τ g F, hZ g F hF, rfl⟩
        · intro h
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro F hF
          have h2 : U.subtype F ∈ Z.map U.subtype := ⟨F, hF, rfl⟩
          rw [h, Submodule.mem_bot] at h2
          exact Subtype.ext h2
      have h2 : Z.map U.subtype ≤ U := by rintro _ ⟨F, -, rfl⟩; exact F.2
      have h3 : Z.map U.subtype = U := by
        by_contra h
        exact hmin _ h1 (lt_of_le_of_ne h2 h)
      rw [eq_top_iff]
      intro F _
      have : (F : V → ℂ) ∈ Z.map U.subtype := by rw [h3]; exact F.2
      obtain ⟨F', hF', h⟩ := this
      rwa [← Subtype.ext (show (F' : V → ℂ) = F from h)]
  have hnt : ∃ g ∈ N, τ g ≠ 1 := by
    by_contra h
    push Not at h
    obtain ⟨⟨F, hF⟩, hF0⟩ := hirr.1
    apply hF0
    apply Subtype.ext
    funext x
    have h1 : ∀ y ∈ MulAction.orbit N x, F y = F x := by
      rintro _ ⟨⟨n, hn⟩, rfl⟩
      have h2 := congrFun (congrArg Subtype.val (LinearMap.congr_fun (h n⁻¹ (N.inv_mem hn)) ⟨F, hF⟩)) x
      rw [hτ, inv_inv] at h2
      exact h2
    have h2 := (hUW hF).1 x
    have h3 : ∑ y, (if y ∈ MulAction.orbit N x then F y else 0) =
        ((univ.filter fun y => y ∈ MulAction.orbit N x).card : ℂ) * F x := by
      rw [← sum_filter, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun y hy => h1 y (mem_filter.1 hy).2
    rw [h3, mul_eq_zero] at h2
    refine h2.resolve_left ?_
    exact Nat.cast_ne_zero.2 (card_pos.2
      ⟨x, mem_filter.2 ⟨mem_univ _, MulAction.mem_orbit_self x⟩⟩).ne'
  -- the trace of the average
  have hsum : ∑ s ∈ T, τ s = (T.card * t : ℂ) • (1 : U →ₗ[ℂ] U) := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext x
    rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
    have h1 := (hUW F.2).2 x
    have h2 : ∑ s ∈ T, (τ s F : V → ℂ) x = ∑ s ∈ T, (F : V → ℂ) (s • x) := by
      refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) ?_ ?_ ?_ ?_ ?_
      · intro s hs; exact hTi s hs
      · intro s hs; exact hTi s hs
      · intro s _; exact inv_inv s
      · intro s _; exact inv_inv s
      · intro s _; rfl
    rw [h2, h1]; rfl
  have htr : ∑ s ∈ T, LinearMap.trace ℂ U (τ s) = T.card * t * Module.finrank ℂ U := by
    rw [← map_sum, hsum, map_smul, LinearMap.trace_one, smul_eq_mul]
  have hdim : 0 < (Module.finrank ℂ U : ℝ) := by
    have : Nontrivial U := ⟨by
      obtain ⟨F, hF⟩ := hirr.1
      exact ⟨F, 0, hF⟩⟩
    exact_mod_cast Module.finrank_pos
  have hcard : 0 < (T.card : ℝ) := by exact_mod_cast card_pos.2 hT
  have h1 : (T.card : ℝ) * ‖t‖ * Module.finrank ℂ U ≤ T.card * (ε * Module.finrank ℂ U) := by
    calc (T.card : ℝ) * ‖t‖ * Module.finrank ℂ U = ‖∑ s ∈ T, LinearMap.trace ℂ U (τ s)‖ := by
          rw [htr, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      _ ≤ ∑ s ∈ T, ‖LinearMap.trace ℂ U (τ s)‖ := norm_sum_le _ _
      _ ≤ ∑ _s ∈ T, ε * Module.finrank ℂ U := sum_le_sum fun s hs => hr s hs U τ hirr hnt
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h2 : (T.card : ℝ) * ‖t‖ * Module.finrank ℂ U = (T.card * Module.finrank ℂ U) * ‖t‖ := by ring
  have h3 : (T.card : ℝ) * (ε * Module.finrank ℂ U) = (T.card * Module.finrank ℂ U) * ε := by ring
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 (mul_pos hcard hdim)

/-- The average of a function over the steps of `T`. -/
noncomputable def avg (T : Finset G) (V : Type*) [MulAction G V] : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun f x := (T.card : ℝ)⁻¹ * ∑ s ∈ T, f (s • x)
  map_add' f g := by funext x; simp [sum_add_distrib, mul_add]
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, RingHom.id_apply]
    ring

omit [Fintype V] in
lemma avg_apply (f : V → ℝ) (x : V) : avg T V f x = (T.card : ℝ)⁻¹ * ∑ s ∈ T, f (s • x) := rfl

open Classical in
/-- **Averaging over `T` shrinks the functions with sum zero on every orbit of `N`.** -/
theorem avg_sq_le (hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) (hTi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hT : T.Nonempty) (hr : ∀ s ∈ T, RatioBound N s ε) {f : V → ℝ}
    (hf : ∀ x, ∑ y, (if y ∈ MulAction.orbit N x then f y else 0) = 0) :
    ∑ x, avg T V f x ^ 2 ≤ ε ^ 2 * ∑ x, f x ^ 2 := by
  have hcard : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hT).ne'
  let U : Submodule ℝ (V → ℝ) :=
    { carrier := {F | ∀ x, ∑ y, (if y ∈ MulAction.orbit N x then F y else 0) = 0}
      add_mem' := by
        intro F F' h1 h1' x
        have e : ∀ y, (if y ∈ MulAction.orbit N x then (F + F') y else 0) =
            (if y ∈ MulAction.orbit N x then F y else 0) +
              if y ∈ MulAction.orbit N x then F' y else 0 := fun y => by split_ifs <;> simp
        rw [sum_congr rfl fun y _ => e y, sum_add_distrib, h1, h1', add_zero]
      zero_mem' := by intro x; simp
      smul_mem' := by
        intro c F h1 x
        have e : ∀ y, (if y ∈ MulAction.orbit N x then (c • F) y else 0) =
            c * if y ∈ MulAction.orbit N x then F y else 0 := fun y => by split_ifs <;> simp
        rw [sum_congr rfl fun y _ => e y, ← mul_sum, h1, mul_zero] }
  refine sq_le_of_eigen (avg T V) ?_ U ?_ ?_ ?_ ?_ hf
  · exact continuous_pi fun x => continuous_const.mul
      (continuous_finsetSum _ fun s _ => continuous_apply (s • x))
  · have : (U : Set (V → ℝ)) =
        ⋂ x, {F | ∑ y, (if y ∈ MulAction.orbit N x then F y else 0) = 0} := by
      ext F; simp [U]
    rw [this]
    refine isClosed_iInter fun x => isClosed_eq (continuous_finsetSum _ fun y _ => ?_)
      continuous_const
    split_ifs
    · exact continuous_apply y
    · exact continuous_const
  · intro F hF x
    have e : ∀ y, (if y ∈ MulAction.orbit N x then avg T V F y else 0) =
        (T.card : ℝ)⁻¹ * ∑ s ∈ T, if y ∈ MulAction.orbit N x then F (s • y) else 0 := fun y => by
      split_ifs <;> simp [avg_apply]
    rw [sum_congr rfl fun y _ => e y, ← mul_sum, sum_comm,
      sum_eq_zero fun s _ => by rw [orbit_sum_smul]; exact hF _, mul_zero]
  · intro F F'
    simp only [avg_apply, mul_assoc, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_bij' (fun s _ => s⁻¹) (fun s _ => s⁻¹) (fun s hs => hTi s hs) (fun s hs => hTi s hs)
      (fun s _ => inv_inv s) (fun s _ => inv_inv s) fun s _ => ?_
    refine Fintype.sum_equiv (MulAction.toPerm s) _ _ fun x => ?_
    simp only [MulAction.toPerm_apply, inv_smul_smul]
    ring
  · intro F hF hF0 t ht
    have h1 := eigen_le (N := N) (f := fun x => (F x : ℂ)) (t := (t : ℂ)) hTc hTi hT hr
      (fun h => hF0 (funext fun x => Complex.ofReal_eq_zero.1 (congrFun h x)))
      (fun x => by
        have h2 : ((∑ y, (if y ∈ MulAction.orbit N x then F y else 0) : ℝ) : ℂ) = 0 := by
          rw [hF x, Complex.ofReal_zero]
        rw [Complex.ofReal_sum] at h2
        exact (sum_congr rfl fun y _ => by split_ifs <;> simp).trans h2)
      (fun x => by
        have h2 := congrFun ht x
        rw [avg_apply, Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hcard] at h2
        rw [mul_assoc]
        exact_mod_cast h2)
    rwa [Complex.norm_real, Real.norm_eq_abs] at h1

open Classical in
/-- **Two sets without a step between them cannot both be large.** -/
theorem card_mul_card_le (hTc : ∀ g : G, ∀ s ∈ T, g * s * g⁻¹ ∈ T) (hTi : ∀ s ∈ T, s⁻¹ ∈ T)
    (hT : T.Nonempty) (hTN : ∀ s ∈ T, s ∈ N) (hr : ∀ s ∈ T, RatioBound N s ε) {x₀ : V} {n : ℝ}
    (hn : ((univ.filter fun y => y ∈ MulAction.orbit N x₀).card : ℝ) = n) {X Y : Finset V}
    (hX : ∀ x ∈ X, x ∈ MulAction.orbit N x₀) (hY : ∀ y ∈ Y, y ∈ MulAction.orbit N x₀)
    (hno : ∀ x ∈ X, ∀ s ∈ T, s • x ∉ Y) :
    (X.card : ℝ) * Y.card ≤ ε ^ 2 * n * (n - Y.card) := by
  have hcard : (T.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hT).ne'
  have hnpos : 0 < n := by
    rw [← hn]; exact_mod_cast card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, MulAction.mem_orbit_self x₀⟩⟩
  let k : ℝ := Y.card
  have hYn : k ≤ n := by
    rw [← hn]
    show (Y.card : ℝ) ≤ _
    exact_mod_cast card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, hY y hy⟩
  by_cases hk : k = 0
  · show (X.card : ℝ) * k ≤ _ * (n - k)
    rw [hk, mul_zero, sub_zero]; positivity
  have hkpos : 0 < k := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hk)
  let f : V → ℝ := fun y =>
    (if y ∈ Y then 1 else 0) - if y ∈ MulAction.orbit N x₀ then k / n else 0
  have hYsum : ∑ y, (if y ∈ Y then (1 : ℝ) else 0) = k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext y; simp
  have hOsum : ∀ c : ℝ, ∑ y, (if y ∈ MulAction.orbit N x₀ then c else 0) = n * c := by
    intro c
    rw [← sum_filter, sum_const, nsmul_eq_mul, hn]
  have hfsum : ∑ y, f y = 0 := by
    rw [sum_sub_distrib, hYsum, hOsum, mul_div_cancel₀ _ hnpos.ne', sub_self]
  have hfU : ∀ x, ∑ y, (if y ∈ MulAction.orbit N x then f y else 0) = 0 := by
    intro x
    by_cases hx : x ∈ MulAction.orbit N x₀
    · refine (sum_congr rfl fun y _ => ?_).trans hfsum
      rw [MulAction.orbit_eq_iff.2 hx]
      split_ifs with hy
      · rfl
      · have : y ∉ Y := fun h => hy (hY y h)
        simp [f, hy, this]
    · refine sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have h1 : y ∉ MulAction.orbit N x₀ := fun h => hx (by
          rw [← MulAction.orbit_eq_iff.2 h, MulAction.orbit_eq_iff.2 hy]
          exact MulAction.mem_orbit_self x)
        have h2 : y ∉ Y := fun h => h1 (hY y h)
        simp [f, h1, h2]
      · rfl
  have hmain := avg_sq_le hTc hTi hT hr hfU
  have hfsq : ∑ y, f y ^ 2 = k * (n - k) / n := by
    have e : ∀ y, f y ^ 2 = (1 - 2 * (k / n)) * (if y ∈ Y then 1 else 0) +
        if y ∈ MulAction.orbit N x₀ then (k / n) ^ 2 else 0 := by
      intro y
      by_cases hy : y ∈ Y
      · simp only [f, hy, hY y hy, ite_true]; ring
      · simp only [f, hy, ite_false]; split_ifs <;> ring
    rw [sum_congr rfl fun y _ => e y, sum_add_distrib, ← mul_sum, hYsum, hOsum]
    field_simp
    ring
  have hleft : (X.card : ℝ) * (k / n) ^ 2 ≤ ∑ x, avg T V f x ^ 2 := by
    have e : ∀ x ∈ X, avg T V f x ^ 2 = (k / n) ^ 2 := by
      intro x hx
      have h1 : ∀ s ∈ T, f (s • x) = -(k / n) := by
        intro s hs
        have h2 : s • x ∈ MulAction.orbit N x₀ := by
          rw [← MulAction.orbit_eq_iff.2 (hX x hx)]
          exact ⟨⟨s, hTN s hs⟩, rfl⟩
        simp only [f, hno x hx s hs, h2, ite_false, ite_true, zero_sub]
      rw [avg_apply, sum_congr rfl h1, sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard, neg_sq]
    calc (X.card : ℝ) * (k / n) ^ 2 = ∑ x ∈ X, avg T V f x ^ 2 := by
          rw [sum_congr rfl e, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have h1 := hleft.trans hmain
  rw [hfsq] at h1
  show (X.card : ℝ) * k ≤ ε ^ 2 * n * (n - k)
  have h2 : (X.card : ℝ) * k * (k / n ^ 2) ≤ ε ^ 2 * n * (n - k) * (k / n ^ 2) := by
    calc (X.card : ℝ) * k * (k / n ^ 2) = X.card * (k / n) ^ 2 := by ring
      _ ≤ _ := h1
      _ = _ := by field_simp
  exact le_of_mul_le_mul_right h2 (by positivity)

end rep

end Shifts
