import OddLift.Generic

/-! Lifting one circle through a symmetry of odd order (`THREE_ORDERS.md`, section 7). -/

open Finset
open Classical

set_option linter.unusedSectionVars false

namespace Straight

namespace Sys

variable {E : Type*} [Fintype E] [DecidableEq E] {Y : Sys E}

/-- A symmetry `ζ` of the system. The left-out vertices are `P`, and `κ` is constant on free hexagons and on
the orbits of `ζ`. -/
structure Symm {H : Type*} (Y : Sys E) (P : E → Prop) (ζ : E → E) (κ : E → H) : Prop where
  ζτ : ∀ x, ζ (Y.τ x) = Y.τ (ζ x)
  ζα : ∀ x, ζ (Y.α x) = Y.α (ζ x)
  ζβ : ∀ x, ζ (Y.β x) = Y.β (ζ x)
  ζb : ∀ x, ζ (Y.b x) = Y.b (ζ x)
  ζF : ∀ x, Y.Fr (ζ x) ↔ Y.Fr x
  ζP : ∀ x, P (ζ x) ↔ P x
  ζκ : ∀ x, κ (ζ x) = κ x
  κα : ∀ x, Y.Fr x → κ (Y.α x) = κ x
  κβ : ∀ x, Y.Fr x → κ (Y.β x) = κ x
  Pτ : ∀ x, P (Y.τ x) ↔ P x
  Pb : ∀ x, ¬ Y.Fr x → (P (Y.b x) ↔ P x)
  PF : ∀ x, Y.Fr x → ¬ P x

variable {H : Type*} [Fintype H] {P : E → Prop} {ζ : E → E} {κ : E → H} (S : Y.Symm P ζ κ)
  {F : Type*} [Field F] [CharP F 2]
include S

/-- The symmetry maps solutions to solutions. -/
lemma Symm.sol {w : H → F × F} {f : E → F} (hf : Y.Sol (fun x => w (κ x)) (fun _ => True) f) :
    Y.Sol (fun x => w (κ x)) (fun _ => True) fun x => f (ζ x) where
  lk x := by rw [S.ζτ, hf.lk]
  out x hx := by rw [S.ζb, hf.out _ fun h => hx ((S.ζF x).1 h)]
  sum x hx := by
    have := hf.sum _ ((S.ζF x).2 hx)
    simpa only [S.ζα, S.ζβ, S.ζb] using this
  eq x hx _ := by
    have := hf.eq _ ((S.ζF x).2 hx) trivial
    simpa only [S.ζα, S.ζβ, S.ζb, S.ζκ] using this

/-- **Lifting one circle through a symmetry of odd order.** Let `ζ` be a symmetry with `ζ^q = 1`, `q` odd. Assume
that in some state every function that is constant on links, on pairs and along `ζ` is constant off `P`. Assume also
that for every `c ≠ 1` with `c^q = 1` in an algebraically closed field of characteristic two, some state admits only
the function zero among the functions that vanish on `P`, are constant on links and pairs and are multiplied by `c`
under `ζ`. All these states are constant along `ζ`. Then some choice of `α` or `β` on every free hexagon leaves one
circle. -/
theorem odd_lift [IsAlgClosed F] {q : ℕ} (hq : Odd q) (hζ : ∀ x, ζ^[q] x = x)
    (h1 : ∃ st : H → Fin 3, ∀ f : E → F, (∀ x, f (Y.τ x) = f x) →
      (∀ x, f (Y.pair (fun x => st (κ x)) x) = f x) → (∀ x, f (ζ x) = f x) →
      ∀ x y, ¬ P x → ¬ P y → f x = f y)
    (hc : ∀ c : F, c ^ q = 1 → c ≠ 1 → ∃ st : H → Fin 3, ∀ f : E → F, (∀ x, f (Y.τ x) = f x) →
      (∀ x, f (Y.pair (fun x => st (κ x)) x) = f x) → (∀ x, f (ζ x) = c * f x) → (∀ x, P x → f x = 0) →
      ∀ x, f x = 0) :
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
  have hst : ∀ c : F, c ^ q = 1 → ∃ st : H → Fin 3, ∀ f ∈ W c,
      Y.Sol (fun x => wt F (st (κ x))) (fun _ => True) f → f = 0 := by
    intro c hcq
    by_cases hc1 : c = 1
    · obtain ⟨st, hst⟩ := h1
      refine ⟨st, fun f hf hs => funext fun x => ?_⟩
      obtain ⟨s1, s2⟩ := (sol_state (hinv st)).1 hs
      by_cases hx : P x
      · exact hf.2.1 x hx
      · rw [hst f s1 s2 (fun x => by rw [hf.1, hc1, one_mul]) x x₀ hx hx₀, hf.2.2 hc1]; rfl
    · obtain ⟨st, hst⟩ := hc c hcq hc1
      refine ⟨st, fun f hf hs => funext fun x => ?_⟩
      obtain ⟨s1, s2⟩ := (sol_state (hinv st)).1 hs
      exact hst f s1 s2 hf.1 hf.2.1 x
  have hfin : Finite {c : F // c ^ q = 1} := by
    refine Set.Finite.to_subtype (s := {c : F | c ^ q = 1}) ?_
    refine ((Polynomial.nthRoots q (1 : F)).toFinset.finite_toSet).subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hq0] using hc
  choose st hst using hst
  obtain ⟨l, hl⟩ := generic (Y := Y) (F := F) κ (fun c : {c : F // c ^ q = 1} => W c.1)
    (fun c h => wt F (st c.1 c.2 h)) fun c => hst c.1 c.2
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
