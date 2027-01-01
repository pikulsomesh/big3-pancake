import OddLift.Main

/-! Lifting one circle through a symmetry of odd order, with weights in place of states, and the reduction
to the eigenvalues of a larger symmetry (`STRAIGHT_OVERLAP.md`, section 3). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] {Y : Sys E}

/-! ### Classes of free hexagons under a symmetry -/

/-- One step inside a free hexagon, or along `σ`. -/
def Nb (Y : Sys E) (σ : E → E) (x y : E) : Prop := (Y.Fr x ∧ (y = Y.α x ∨ y = Y.β x)) ∨ y = σ x

/-- The vertices that are reached by such steps. -/
def cla (Y : Sys E) (σ : E → E) (x : E) : Set E := {y | Relation.EqvGen (Y.Nb σ) x y}

lemma cla_eq {σ : E → E} {x y : E} (h : Y.Nb σ x y) : Y.cla σ x = Y.cla σ y := by
  ext u
  exact ⟨fun h' => .trans _ _ _ (.symm _ _ (.rel _ _ h)) h', fun h' => .trans _ _ _ (.rel _ _ h) h'⟩

/-- A function that does not change by such steps is a function of the class. -/
lemma cla_fac {M : Type*} {σ : E → E} (w : E → M) (hw : ∀ x y, Y.Nb σ x y → w x = w y) (d : M) :
    ∃ w' : Set E → M, ∀ x, w' (Y.cla σ x) = w x := by
  have key : ∀ x y, Relation.EqvGen (Y.Nb σ) x y → w x = w y := fun x y h => by
    induction h with
    | rel x y h => exact hw x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ h1 h2 => exact h1.trans h2
  refine ⟨fun h => if h' : ∃ x, Y.cla σ x = h then w h'.choose else d, fun x => ?_⟩
  have h' : ∃ y, Y.cla σ y = Y.cla σ x := ⟨x, rfl⟩
  simp only [h', dite_true]
  refine key _ _ ?_
  have h2 : x ∈ Y.cla σ h'.choose := by rw [h'.choose_spec]; exact .refl x
  exact h2

variable {P : E → Prop}

/-- A symmetry of the system, without a name for the classes of hexagons. -/
lemma Symm.of_cla {σ : E → E} (ζτ : ∀ x, σ (Y.τ x) = Y.τ (σ x)) (ζα : ∀ x, σ (Y.α x) = Y.α (σ x))
    (ζβ : ∀ x, σ (Y.β x) = Y.β (σ x)) (ζb : ∀ x, σ (Y.b x) = Y.b (σ x)) (ζF : ∀ x, Y.Fr (σ x) ↔ Y.Fr x)
    (ζP : ∀ x, P (σ x) ↔ P x) (Pτ : ∀ x, P (Y.τ x) ↔ P x) (Pb : ∀ x, ¬ Y.Fr x → (P (Y.b x) ↔ P x))
    (PF : ∀ x, Y.Fr x → ¬ P x) : Y.Symm P σ (Y.cla σ) where
  ζτ := ζτ
  ζα := ζα
  ζβ := ζβ
  ζb := ζb
  ζF := ζF
  ζP := ζP
  ζκ _ := (cla_eq (Or.inr rfl)).symm
  κα _ h := (cla_eq (Or.inl ⟨h, Or.inl rfl⟩)).symm
  κβ _ h := (cla_eq (Or.inl ⟨h, Or.inr rfl⟩)).symm
  Pτ := Pτ
  Pb := Pb
  PF := PF

variable {F : Type*} [Field F] [CharP F 2]

/-- The functions `f` with `f ∘ σ = ν f` that vanish on `P`. -/
def eigs (P : E → Prop) (σ : E → E) (ν : F) : Submodule F (E → F) where
  carrier := {f | (∀ x, f (σ x) = ν * f x) ∧ ∀ x, P x → f x = 0}
  add_mem' {f g} hf hg := ⟨fun x => by simp only [Pi.add_apply, hf.1, hg.1]; ring, fun x hx => by
    simp only [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
  zero_mem' := ⟨fun x => by simp, fun _ _ => rfl⟩
  smul_mem' k f hf := ⟨fun x => by simp only [Pi.smul_apply, smul_eq_mul, hf.1]; ring, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 x hx, mul_zero]⟩

/-- **From a power of a symmetry to the symmetry.** Let the weights be constant along `σ`. If for every `ν`
with `ν^r = c` only zero satisfies `f ∘ σ = ν f`, then only zero satisfies `f ∘ σ^r = c f`. -/
lemma Symm.eig [IsAlgClosed F] {H : Type*} [Fintype H] {κ : E → H} {σ ζ : E → E} (S : Y.Symm P σ κ) {r : ℕ}
    (hσ : ∀ x, σ^[r] x = ζ x) {c : F} {w : H → F × F}
    (h : ∀ ν : F, ν ^ r = c → ∀ f ∈ eigs P σ ν, Y.Sol (fun x => w (κ x)) (fun _ => True) f → f = 0)
    {f : E → F} (hf : f ∈ eigs P ζ c) (hs : Y.Sol (fun x => w (κ x)) (fun _ => True) f) : f = 0 := by
  let V : Submodule F (E → F) := eigs P ζ c ⊓ Y.sol (fun x => w (κ x)) fun _ => True
  have hcomm : ∀ x, σ (ζ x) = ζ (σ x) := fun x => by
    rw [← hσ, ← hσ, ← Function.iterate_succ_apply' σ, Function.iterate_succ_apply]
  let T : V →ₗ[F] V :=
    { toFun := fun f => ⟨fun x => f.1 (σ x), ⟨fun x => by
          change f.1 (σ (ζ x)) = _
          rw [hcomm]; exact f.2.1.1 _, fun x hx => f.2.1.2 _ ((S.ζP x).2 hx)⟩, S.sol f.2.2⟩
      map_add' := fun f g => rfl
      map_smul' := fun k f => rfl }
  by_contra hf0
  have : Nontrivial V := ⟨⟨⟨f, hf, hs⟩, 0, fun h => hf0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨ν, hev⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v, hv, hv0⟩ := hev.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  have v0 : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
  have h1 : ∀ x, v.1 (σ x) = ν * v.1 x := fun x => congrFun (congrArg Subtype.val hv) x
  have h2 : ∀ (j : ℕ) x, v.1 (σ^[j] x) = ν ^ j * v.1 x := fun j x => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', h1, ih]; ring
  obtain ⟨x, hx⟩ := Function.ne_iff.1 v0
  have h3 := h2 r x
  rw [hσ, v.2.1.1] at h3
  exact v0 (h ν (mul_right_cancel₀ hx h3).symm v.1 ⟨h1, v.2.1.2⟩ v.2.2)

/-- **Weights from finitely many conditions.** If for every `ν` with `ν^r = c` some weights leave only zero
among the functions with `f ∘ σ = ν f`, then some weights leave only zero among the functions with
`f ∘ σ^r = c f`. All weights are constant along `σ`. -/
lemma Symm.weights [IsAlgClosed F] {H : Type*} [Fintype H] {κ : E → H} {σ ζ : E → E} (S : Y.Symm P σ κ)
    {r : ℕ} (hr : 0 < r) (hσ : ∀ x, σ^[r] x = ζ x) {c : F}
    (h : ∀ ν : F, ν ^ r = c → ∃ w : H → F × F, ∀ f ∈ eigs P σ ν,
      Y.Sol (fun x => w (κ x)) (fun _ => True) f → f = 0) :
    ∃ w : H → F × F, ∀ f ∈ eigs P ζ c, Y.Sol (fun x => w (κ x)) (fun _ => True) f → f = 0 := by
  have hfin : Finite {ν : F // ν ^ r = c} := by
    refine Set.Finite.to_subtype (s := {ν : F | ν ^ r = c}) ?_
    refine ((Polynomial.nthRoots r c).toFinset.finite_toSet).subset fun ν hν => ?_
    simpa [Polynomial.mem_nthRoots hr] using hν
  choose p hp using h
  have : Infinite F := IsAlgClosed.instInfinite
  obtain ⟨l, hl⟩ := generic (Y := Y) (F := F) κ (fun ν : {ν : F // ν ^ r = c} => eigs P σ ν.1)
    (fun ν => p ν.1 ν.2) fun ν => hp ν.1 ν.2
  exact ⟨fun h => (1, l h), fun f hf hs => S.eig (w := fun h => (1, l h)) hσ (fun ν hν => hl ⟨ν, hν⟩) hf hs⟩

/-- **Lifting one circle through a symmetry of odd order, with weights.** This is `Sys.odd_lift` of the folder
`OddLift` with weights in place of states in the second condition; the proof is the same. -/
theorem Symm.odd_lift_wt [IsAlgClosed F] {H : Type*} [Fintype H] {κ : E → H} {ζ : E → E}
    (S : Y.Symm P ζ κ) {q : ℕ} (hq : Odd q) (hζ : ∀ x, ζ^[q] x = x)
    (h1 : ∃ st : H → Fin 3, ∀ f : E → F, (∀ x, f (Y.τ x) = f x) →
      (∀ x, f (Y.pair (fun x => st (κ x)) x) = f x) → (∀ x, f (ζ x) = f x) →
      ∀ x y, ¬ P x → ¬ P y → f x = f y)
    (hc : ∀ c : F, c ^ q = 1 → c ≠ 1 → ∃ w : H → F × F, ∀ f ∈ eigs P ζ c,
      Y.Sol (fun x => w (κ x)) (fun _ => True) f → f = 0) :
    ∃ st, Y.Inv st ∧ Y.OC P st ∧ ∀ x, Y.Fr x → st x ≠ 2 := by
  have h2 := two_F (F := F)
  have hq0 : 0 < q := hq.pos
  have hqF : (q : F) = 1 := by
    obtain ⟨k, rfl⟩ := hq
    push_cast; rw [h2]; ring
  have hinv : ∀ st : H → Fin 3, Y.Inv fun x => st (κ x) := fun st x hx => by
    simp only [S.κα x hx, S.κβ x hx, and_self]
  -- the functions that are constant off `P`
  by_cases hne : ∃ x₀, ¬ P x₀
  swap
  · push Not at hne
    exact ⟨fun _ => 0, fun x _ => ⟨rfl, rfl⟩, fun f _ _ x y hx _ => absurd (hne x) hx, fun _ _ => (by decide : (0 : Fin 3) ≠ 2)⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hk : ∀ (w : H → F × F) (k : F), Y.Sol (fun x => w (κ x)) (fun _ => True) fun x => if P x then 0 else k := by
    intro w k
    refine ⟨fun x => by simp only [S.Pτ], fun x hx => by simp only [S.Pb x hx], fun x hx => ?_, fun x hx _ => ?_⟩
    all_goals
      have hα := Y.Frα _ hx
      have hβ := Y.Frβ _ hx
      have e1 := S.PF _ hx
      have e2 := S.PF _ hα
      have e3 := S.PF _ hβ
      have e4 := S.PF _ (Y.Frα _ hβ)
      have e5 := S.PF _ (Y.Frβ _ hα)
      have e6 := S.PF _ (Frb hx)
      simp only [e1, e2, e3, e4, e5, e6, ite_false]
    · linear_combination 3 * k * h2
    · linear_combination ((w (κ x)).1 * k - (w (κ x)).2 * k) * h2
  -- the spaces for the values `c`
  let W : F → Submodule F (E → F) := fun c =>
    { carrier := {f | (∀ x, f (ζ x) = c * f x) ∧ (∀ x, P x → f x = 0) ∧ (c = 1 → f x₀ = 0)}
      add_mem' := fun {f g} hf hg => ⟨fun x => by
          simp only [Pi.add_apply, hf.1, hg.1]; ring, fun x hx => by
          simp only [Pi.add_apply, hf.2.1 x hx, hg.2.1 x hx, add_zero], fun h => by
          simp only [Pi.add_apply, hf.2.2 h, hg.2.2 h, add_zero]⟩
      zero_mem' := ⟨fun x => by simp, fun _ _ => rfl, fun _ => rfl⟩
      smul_mem' := fun k f hf => ⟨fun x => by
          simp only [Pi.smul_apply, smul_eq_mul, hf.1]; ring, fun x hx => by
          simp only [Pi.smul_apply, smul_eq_mul, hf.2.1 x hx, mul_zero], fun h => by
          simp only [Pi.smul_apply, smul_eq_mul, hf.2.2 h, mul_zero]⟩ }
  have hst : ∀ c : F, c ^ q = 1 → ∃ p : H → F × F, ∀ f ∈ W c,
      Y.Sol (fun x => p (κ x)) (fun _ => True) f → f = 0 := by
    intro c hcq
    by_cases hc1 : c = 1
    · obtain ⟨st, hst⟩ := h1
      refine ⟨fun h => wt F (st h), fun f hf hs => funext fun x => ?_⟩
      obtain ⟨s1, s2⟩ := (sol_state (hinv st)).1 hs
      by_cases hx : P x
      · exact hf.2.1 x hx
      · rw [hst f s1 s2 (fun x => by rw [hf.1, hc1, one_mul]) x x₀ hx hx₀, hf.2.2 hc1]; rfl
    · obtain ⟨p, hp⟩ := hc c hcq hc1
      exact ⟨p, fun f hf hs => hp f ⟨hf.1, hf.2.1⟩ hs⟩
  have hfin : Finite {c : F // c ^ q = 1} := by
    refine Set.Finite.to_subtype (s := {c : F | c ^ q = 1}) ?_
    refine ((Polynomial.nthRoots q (1 : F)).toFinset.finite_toSet).subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hq0] using hc
  choose st hst using hst
  obtain ⟨l, hl⟩ := generic (Y := Y) (F := F) κ (fun c : {c : F // c ^ q = 1} => W c.1)
    (fun c => st c.1 c.2) fun c => hst c.1 c.2
  let w : H → F × F := fun h => (1, l h)
  -- every solution is constant along `ζ`
  let V : Submodule F (E → F) :=
    { carrier := {f | Y.Sol (fun x => w (κ x)) (fun _ => True) f ∧ ∀ x, P x → f x = 0}
      add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun x hx => by
        simp only [Pi.add_apply, hf.2 x hx, hg.2 x hx, add_zero]⟩
      zero_mem' := ⟨Sol.zero, fun _ _ => rfl⟩
      smul_mem' := fun k f hf => ⟨hf.1.smul k, fun x hx => by
        simp only [Pi.smul_apply, smul_eq_mul, hf.2 x hx, mul_zero]⟩ }
  let T : V →ₗ[F] V :=
    { toFun := fun f => ⟨fun x => f.1 (ζ x), S.sol f.2.1, fun x hx => f.2.2 _ ((S.ζP x).2 hx)⟩
      map_add' := fun f g => rfl
      map_smul' := fun k f => rfl }
  have hT : ∀ (j : ℕ) (f : V) (x : E), ((T ^ j) f).1 x = f.1 (ζ^[j] x) := by
    intro j
    induction j with
    | zero => intro f x; rfl
    | succ j ih =>
      intro f x
      rw [pow_succ, Module.End.mul_apply, ih]
      change f.1 (ζ (ζ^[j] x)) = _
      rw [Function.iterate_succ_apply']
  have hTq : ∀ f : V, (T ^ q) f = f := fun f => Subtype.ext (funext fun x => by rw [hT, hζ])
  have hT1 : ∀ f : V, T f = f := by
    let N : V →ₗ[F] V := T - 1
    by_contra hcon
    have hR : LinearMap.range N ≠ ⊥ := fun h => hcon fun f => by
      have h3 : N f ∈ LinearMap.range N := LinearMap.mem_range_self N f
      rw [h, Submodule.mem_bot] at h3
      exact sub_eq_zero.1 h3
    have : Nontrivial (LinearMap.range N) := Submodule.nontrivial_iff_ne_bot.2 hR
    have hmap : ∀ f ∈ LinearMap.range N, T f ∈ LinearMap.range N := by
      rintro _ ⟨g, rfl⟩
      exact ⟨T g, by simp only [N, LinearMap.sub_apply, Module.End.one_apply, map_sub]⟩
    obtain ⟨c, hev⟩ := Module.End.exists_eigenvalue (T.restrict hmap)
    obtain ⟨v, hv, hv0⟩ := hev.exists_hasEigenvector
    rw [Module.End.mem_eigenspace_iff] at hv
    have hv' : T v.1 = c • v.1 := congrArg Subtype.val hv
    have v0 : v.1 ≠ 0 := fun h => hv0 (Subtype.ext h)
    have hpow : ∀ j : ℕ, (T ^ j) v.1 = c ^ j • v.1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv', smul_smul, pow_succ]
    have hcq : c ^ q = 1 := by
      have h3 := hpow q
      rw [hTq] at h3
      have h4 : (c ^ q - 1) • v.1 = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right v0)
    by_cases hc1 : c = 1
    · -- a Jordan block is impossible, because `q` is odd
      obtain ⟨g, hg⟩ := v.2
      have hg' : T g = g + v.1 := by
        rw [← hg]; simp only [N, LinearMap.sub_apply, Module.End.one_apply]; abel
      have h3 : ∀ j : ℕ, (T ^ j) g = g + (j : F) • v.1 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_add, map_smul, hv', hc1, one_smul, hg']
          push_cast; rw [add_smul, one_smul]; abel
      have h4 := h3 q
      rw [hTq, hqF, one_smul] at h4
      exact v0 (left_eq_add.1 h4)
    · refine v0 (Subtype.ext (hl ⟨c, hcq⟩ v.1.1 ⟨fun x => ?_, v.1.2.2, fun h => absurd h hc1⟩ v.1.2.1))
      exact congrFun (congrArg Subtype.val hv') x
  -- so only the constant functions are left, and the weights can be replaced by states
  refine exists_state_of_weights (P := P) (w := fun x => w (κ x)) S.PF S.Pτ S.Pb
    (fun x hx => by simp only [S.κα x hx, S.κβ x hx, and_self])
    (fun x _ h => one_ne_zero (congrArg Prod.fst h)) fun f hf fP x y hx hy => ?_
  have hζf : ∀ x, f (ζ x) = f x := fun x => congrFun (congrArg Subtype.val (hT1 ⟨f, hf, fP⟩)) x
  have h3 := hl ⟨1, one_pow q⟩ (f + (fun x => if P x then 0 else f x₀)) ⟨fun x => ?_, fun x hx => ?_, fun _ => ?_⟩
    (hf.add (hk w _))
  · have hz : ∀ z, ¬ P z → f z = f x₀ := fun z hz => by
      have := congrFun h3 z
      simp only [Pi.add_apply, hz, ite_false, Pi.zero_apply] at this
      linear_combination this - f x₀ * h2
    rw [hz x hx, hz y hy]
  · simp only [Pi.add_apply, hζf, S.ζP, one_mul]
  · simp only [Pi.add_apply, fP x hx, hx, ite_true, add_zero]
  · simp only [Pi.add_apply, hx₀, ite_false, addF]

end Sys

end Straight
