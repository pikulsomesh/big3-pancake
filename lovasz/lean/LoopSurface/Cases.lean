import LoopSurface.TheoremP
import Parity.Rank
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The dimension of the homology, and the small cases of section 3 of `lovasz/LOOP_SURFACE.md`. -/

namespace LoopSurface

open TheoremD hiding Good Good.const Good.connected
open ShortestLoop ShortRings Equiv Module

universe u
variable {G : Type u} [Group G] [Fintype G] {a b c : G}

/-- Two steps visit the same point. -/
def SamePt (a b c : G) (g h : G) : Prop := ((g * a : G) : Pt b c) = (h * a : G)

/-- The number `λ` of points that are visited. -/
noncomputable def visited (b c : G) (π : Perm G) : ℕ := Nat.card {p : Pt b c // OnLoop b c π p}

/-! ### The dimension of the homology -/

section
variable {χ : G →* ℤˣ} (P : Odd3 a b c χ) {π : Perm G} (hπ : IsLoops a b c χ π)

lemma sum_ite_one {α : Type*} [Fintype α] (x : α) (f : α → ZMod 2) [∀ y, Decidable (x = y)] :
    ∑ y, (if x = y then f y else 0) = f x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ h; rw [if_neg (Ne.symm h)]
  · simp

lemma rel_same {R : Setoid G} (hR : ∀ g, R g (π g)) {g h : G} (e : π.SameCycle g h) : R g h := by
  obtain ⟨n, -, rfl⟩ := e.exists_pow_eq'
  clear e
  induction n with
  | zero => exact R.refl _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact R.trans ih (hR _)

include P hπ

/-- **Dimension of the homology**: `r - λ - ℓ + 1` for a connected surface, where `r` is the number
of steps, `λ` the number of points that are visited and `ℓ` the number of loops. -/
theorem finrank_H1 [DecidableEq G] (hS : Conn a b c π) :
    finrank (ZMod 2) (H1 a b c π) + visited b c π + Multiset.card π.cycleType =
      π.support.card + 1 := by
  classical
  let U := {σ // σ ∈ π.cycleFactorsFinset}
  let V := {p : Pt b c // OnLoop b c π p}
  let M := {g // π g ≠ g}
  let _ : Fintype V := Fintype.ofFinite _
  let u : M → U := fun g => ⟨π.cycleOf g.1, Perm.cycleOf_mem_cycleFactorsFinset_iff.2
    (Perm.mem_support.2 g.2)⟩
  let v : M → V := fun g => ⟨((g.1 * a : G) : Pt b c), (onLoop_step P hπ g.2).2⟩
  have hu : Function.Surjective u := by
    rintro ⟨σ, hσ⟩
    obtain ⟨h1, h2⟩ := Perm.mem_cycleFactorsFinset_iff.1 hσ
    obtain ⟨g, hg, -⟩ := id h1
    have hg' : g ∈ σ.support := Perm.mem_support.2 hg
    refine ⟨⟨g, by rw [← h2 g hg']; exact hg⟩, Subtype.ext ?_⟩
    exact (Perm.cycle_is_cycleOf hg' hσ).symm
  have hv : Function.Surjective v := by
    rintro ⟨p, g, hg, rfl⟩
    obtain ⟨k, rfl⟩ := π.surjective g
    have hk : π k ≠ k := fun hk => hg (by rw [hk, hk])
    exact ⟨⟨k, hk⟩, Subtype.ext (pt_next P hπ hk).symm⟩
  let A : Matrix M (U ⊕ V) (ZMod 2) := Matrix.of fun g j =>
    Sum.elim (fun σ => if u g = σ then 1 else 0) (fun p => if v g = p then 1 else 0) j
  have hA : ∀ w g, A.mulVec w g = w (Sum.inl (u g)) + w (Sum.inr (v g)) := by
    intro w g
    simp only [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, ite_mul, one_mul, zero_mul]
    rw [sum_ite_one, sum_ite_one]
  -- the kernel of `A`
  have hker : finrank (ZMod 2) (LinearMap.ker A.mulVecLin) = 1 := by
    have hne : (fun _ => 1 : U ⊕ V → ZMod 2) ≠ 0 := fun h => by
      obtain ⟨⟨o, ho⟩, -⟩ := hS
      exact absurd (congrFun h (Sum.inl (u ⟨o, ho⟩))) (by simp)
    have : LinearMap.ker A.mulVecLin = Submodule.span (ZMod 2) {fun _ => (1 : ZMod 2)} := by
      apply le_antisymm
      · intro w hw
        have h0 : ∀ g : M, w (Sum.inl (u g)) = w (Sum.inr (v g)) := fun g => by
          refine ShortestLoop.eq_of_add ?_
          rw [← hA]; exact congrFun (LinearMap.mem_ker.1 hw) g
        obtain ⟨⟨o, ho⟩, hR⟩ := hS
        let f : G → ZMod 2 := fun g => if h : π g ≠ g then w (Sum.inl (u ⟨g, h⟩)) else 0
        have hall : ∀ g (hg : π g ≠ g), w (Sum.inl (u ⟨g, hg⟩)) = w (Sum.inl (u ⟨o, ho⟩)) := by
          intro g hg
          have := hR (Setoid.ker f) (fun g => by
              change f g = f (π g)
              by_cases hg : π g = g
              · rw [hg]
              · simp only [f, dif_pos (show π g ≠ g from hg),
                  dif_pos (show π (π g) ≠ π g from moved π hg)]
                congr 2
                exact Subtype.ext ((Perm.SameCycle.cycleOf_eq
                  (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))))
            (fun g h hg hh e => by
              change f g = f h
              simp only [f, dif_pos hg, dif_pos hh, h0]
              congr 2
              exact Subtype.ext e) g o hg ho
          change f g = f o at this
          simpa only [f, dif_pos hg, dif_pos ho] using this
        rw [Submodule.mem_span_singleton]
        refine ⟨w (Sum.inl (u ⟨o, ho⟩)), funext fun j => ?_⟩
        change w (Sum.inl (u ⟨o, ho⟩)) * 1 = w j
        rw [mul_one]
        rcases j with σ | p
        · obtain ⟨g, rfl⟩ := hu σ; exact (hall g.1 g.2).symm
        · obtain ⟨g, rfl⟩ := hv p; rw [← h0]; exact (hall g.1 g.2).symm
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        refine funext fun g => ?_
        rw [Matrix.mulVecLin_apply, hA]; exact two_smul' 1
    rw [this, finrank_span_singleton hne]
  have h1 := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hker, finrank_fintype_fun_eq_card, Fintype.card_sum] at h1
  have h2 := A.transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 : finrank (ZMod 2) (LinearMap.range A.transpose.mulVecLin) =
      finrank (ZMod 2) (LinearMap.range A.mulVecLin) := A.rank_transpose
  rw [h3, finrank_fintype_fun_eq_card] at h2
  -- the homology is the kernel of the transpose
  have hAt : ∀ (y : M → ZMod 2), A.transpose.mulVec y = Sum.elim
      (fun σ => ∑ g, if u g = σ then y g else 0) (fun p => ∑ g, if v g = p then y g else 0) := by
    intro y
    ext (σ | p) <;> simp [A, Matrix.mulVec, dotProduct]
  have hsum : ∀ (x : G → ZMod 2) (q : G → Prop) [DecidablePred q], (∀ g, π g = g → x g = 0) →
      ∑ g : M, (if q g.1 then x g.1 else 0) = ∑ g with q g, x g := by
    intro x q _ h0
    rw [Finset.sum_filter, ← Finset.sum_subtype (Finset.univ.filter fun g => π g ≠ g) (by simp)
      fun g => if q g then x g else 0]
    refine Finset.sum_filter_of_ne fun g _ hne h => hne ?_
    simp [h0 g h]
  have s1 : ∀ x ∈ H1 a b c π, ∀ g, ∑ k : M, (if π.SameCycle g k.1 then x k.1 else 0) = 0 :=
    fun x hx g => (hsum x _ hx.1).trans (by convert hx.2.1 g)
  have s2 : ∀ x ∈ H1 a b c π, ∀ p : Pt b c,
      ∑ k : M, (if ((k.1 * a : G) : Pt b c) = p then x k.1 else 0) = 0 :=
    fun x hx p => (hsum x (fun k => ((k * a : G) : Pt b c) = p) hx.1).trans (by convert hx.2.2 p)
  have hUu : ∀ k l : M, u k = u l ↔ π.SameCycle l.1 k.1 := by
    intro k l
    rw [Subtype.ext_iff]
    change π.cycleOf k.1 = π.cycleOf l.1 ↔ _
    constructor
    · intro h
      by_contra h'
      have h1 := Perm.cycleOf_apply_of_not_sameCycle h'
      rw [← h, Perm.cycleOf_apply_self] at h1
      exact k.2 h1
    · exact fun h => (Perm.SameCycle.cycleOf_eq h).symm
  let e : H1 a b c π ≃ₗ[ZMod 2] LinearMap.ker A.transpose.mulVecLin :=
    { toFun := fun x => ⟨fun g => x.1 g.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hAt]
        ext (σ | p)
        · obtain ⟨l, rfl⟩ := hu σ
          exact (Finset.sum_congr rfl fun k _ => if_congr (hUu k l) rfl rfl).trans (s1 _ x.2 l.1)
        · refine Eq.trans (Finset.sum_congr rfl fun k _ => if_congr ?_ rfl rfl) (s2 _ x.2 p.1)
          rw [Subtype.ext_iff]⟩
      map_add' := fun x y => rfl
      map_smul' := fun t x => rfl
      invFun := fun y => ⟨fun g => if h : π g ≠ g then y.1 ⟨g, h⟩ else 0, by
        have h0 : ∀ g, π g = g → (if h : π g ≠ g then y.1 ⟨g, h⟩ else 0) = 0 := fun g hg =>
          dif_neg (not_not.2 hg)
        have hy := LinearMap.mem_ker.1 y.2
        rw [Matrix.mulVecLin_apply, hAt] at hy
        refine ⟨h0, fun g => ?_, fun p => ?_⟩
        · by_cases hg : π g = g
          · refine Finset.sum_eq_zero fun k hk => h0 k ?_
            have : π.SameCycle g k := by simpa using hk
            rw [← this.eq_of_left hg, hg]
          · refine Eq.trans ?_ (congrFun hy (Sum.inl (u ⟨g, hg⟩)))
            refine Eq.trans ?_ ((hsum _ (fun k => π.SameCycle g k) h0).symm.trans
              (Finset.sum_congr rfl fun k _ => ?_))
            · convert rfl
            · rw [dif_pos k.2]
              exact if_congr (hUu k ⟨g, hg⟩).symm rfl rfl
        · refine Eq.trans ?_ ((hsum _ (fun k => ((k * a : G) : Pt b c) = p) h0).symm.trans ?_)
          · convert rfl
          by_cases hp : OnLoop b c π p
          · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (congrFun hy (Sum.inr ⟨p, hp⟩))
            rw [dif_pos k.2]
            exact if_congr (by rw [Subtype.ext_iff]) rfl rfl
          · refine Finset.sum_eq_zero fun k _ => if_neg fun h => hp ?_
            rw [← h]; exact (onLoop_step P hπ k.2).2⟩
      left_inv := fun x => by
        refine Subtype.ext (funext fun g => ?_)
        change (if h : π g ≠ g then x.1 g else 0) = x.1 g
        split_ifs with h
        · rfl
        · exact (x.2.1 g (not_not.1 h)).symm
      right_inv := fun y => by
        refine Subtype.ext (funext fun g => ?_)
        exact dif_pos g.2 }
  rw [e.finrank_eq]
  have c1 : Fintype.card U = Multiset.card π.cycleType := by
    rw [Fintype.card_coe, Perm.cycleType_def, Multiset.card_map]; rfl
  have c2 : Fintype.card V = visited b c π := by rw [visited, Nat.card_eq_fintype_card]
  have c3 : Fintype.card M = π.support.card := by
    rw [Fintype.card_subtype]; congr 1
  rw [c1, c2] at h1
  rw [c3] at h2
  omega

end

end LoopSurface
