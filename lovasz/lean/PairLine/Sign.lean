import Mathlib.Tactic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A sign lemma. `M` is a perfect matching of the points other than `t`, and `θ` orients its edges. A signed
permutation `(P, E)` that commutes with the signed matching has sign 1. -/

namespace PairLine

open Classical Equiv

variable {X : Type*} [Fintype X]

lemma prod_sign {H : Type*} (s : Finset H) (c : H → ZMod 2) :
    (∏ h ∈ s, (if c h = 0 then (1 : ℤˣ) else -1)) = if ∑ h ∈ s, c h = 0 then 1 else -1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    generalize c a = u; generalize ∑ h ∈ s, c h = v
    revert u v; decide

theorem sign_flip (M : X → X) (MM : ∀ x, M (M x) = x) (t : X) (Mt : M t = t) (θ : X → ZMod 2)
    (hθ : ∀ x, x ≠ t → θ (M x) = θ x + 1) (P : Perm X) (E : X → ZMod 2) (Pt : P t = t) (Et : E t = 0)
    (hP : ∀ x, P (M x) = M (P x)) (hE : ∀ x, E (M x) + θ x = θ (P x) + E x) (h0 : ∑ x, E x = 0) :
    Perm.sign P = 1 := by
  have z2 : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
  have Mne : ∀ x, x ≠ t → M x ≠ t := fun x hx h => hx (by rw [← MM x, h, Mt])
  have Pne : ∀ x, x ≠ t → P x ≠ t := fun x hx h => hx (P.injective (by rw [h, Pt]))
  let H := {x : X // x ≠ t ∧ θ x = 0}
  let e : H × Bool ≃ {x : X // x ≠ t} :=
    { toFun := fun p => if p.2 then ⟨M p.1.1, Mne _ p.1.2.1⟩ else ⟨p.1.1, p.1.2.1⟩
      invFun := fun x => if h : θ x.1 = 0 then (⟨x.1, x.2, h⟩, false)
        else (⟨M x.1, Mne _ x.2, by
          rw [hθ _ x.2]; rcases z2 (θ x.1) with h' | h'
          · exact absurd h' h
          · rw [h']; decide⟩, true)
      left_inv := by
        rintro ⟨⟨x, h1, h2⟩, b⟩
        cases b
        · simp [h2]
        · have : θ (M x) ≠ 0 := by rw [hθ x h1, h2]; decide
          simp [this, MM]
      right_inv := by
        rintro ⟨x, hx⟩
        by_cases h : θ x = 0
        · simp [h]
        · simp [h, MM] }
  have e0 : ∀ h : H, (e (h, false)).1 = h.1 := fun h => rfl
  have e1 : ∀ h : H, (e (h, true)).1 = M h.1 := fun h => rfl
  -- the sign of `P` away from `t`
  have h1 : ∀ x, P x ≠ t ↔ x ≠ t := fun x => ⟨fun h h' => h (by rw [h', Pt]), Pne x⟩
  have s1 : Perm.sign (P.subtypePerm h1) = Perm.sign P :=
    Perm.sign_subtypePerm (p := fun x => x ≠ t) P h1 fun x h (h' : x = t) => h (by rw [h', Pt])
  let Q : Perm (H × Bool) := e.symm.permCongr (P.subtypePerm h1)
  have s2 : Perm.sign Q = Perm.sign P := by rw [Perm.sign_permCongr, s1]
  have hQ : ∀ p, e (Q p) = P.subtypePerm h1 (e p) := fun p => by
    simp [Q, Equiv.permCongr_apply]
  have hQ' : ∀ p, (e (Q p)).1 = P (e p).1 := fun p => by rw [hQ]; rfl
  let c : H → ZMod 2 := fun h => θ (P h.1)
  -- the points of `H` are permuted
  let π : H → H := fun h => (Q (h, false)).1
  have Q0 : ∀ h, Q (h, false) = (π h, if c h = 0 then false else true) := by
    intro h
    refine Prod.ext rfl ?_
    have h2 := hQ' (h, false)
    rw [e0] at h2
    rcases hq : Q (h, false) with ⟨h', b⟩
    rw [hq] at h2
    cases b
    · rw [e0] at h2; simp [c, ← h2, h'.2.2]
    · rw [e1] at h2; simp [c, ← h2, hθ _ h'.2.1, h'.2.2]
  have Q1 : ∀ h, Q (h, true) = (π h, if c h = 0 then true else false) := by
    intro h
    apply e.injective
    apply Subtype.ext
    rw [hQ', e1, hP]
    have h2 := hQ' (h, false)
    rw [e0, Q0] at h2
    rw [← h2]
    by_cases h3 : c h = 0
    · rw [ite_eq_left h3, ite_eq_left h3, e0, e1]
    · rw [ite_eq_right h3, ite_eq_right h3, e0, e1, MM]
  have πi : Function.Injective π := by
    intro h h' hh
    by_cases h3 : c h = c h'
    · have : Q (h, false) = Q (h', false) := by rw [Q0, Q0, hh, h3]
      exact (Prod.ext_iff.1 (Q.injective this)).1
    · have : Q (h, false) = Q (h', true) := by
        rw [Q0, Q1, hh]
        rcases z2 (c h) with u | u <;> rcases z2 (c h') with v | v <;> rw [u, v] at h3 ⊢ <;> simp_all
      exact absurd (Prod.ext_iff.1 (Q.injective this)).2 (by simp)
  let π' : Perm H := Equiv.ofBijective π (Finite.injective_iff_bijective.1 πi)
  have hd : Q = prodCongrLeft (fun _ : Bool => π') *
      prodCongrRight (fun h : H => if c h = 0 then (1 : Perm Bool) else Equiv.swap false true) := by
    ext1 ⟨h, b⟩
    rw [Perm.mul_apply]
    cases b
    · rw [Q0]; by_cases h3 : c h = 0 <;> simp [h3, π']
    · rw [Q1]; by_cases h3 : c h = 0 <;> simp [h3, π']
  rw [← s2, hd, map_mul, Perm.sign_prodCongrLeft, Perm.sign_prodCongrRight]
  have n1 : Perm.sign (Equiv.swap false true) = -1 := Perm.sign_swap (by simp)
  have : ∀ h : H, Perm.sign (if c h = 0 then (1 : Perm Bool) else Equiv.swap false true) =
      if c h = 0 then (1 : ℤˣ) else -1 := fun h => by split_ifs <;> simp [n1]
  simp only [this, prod_sign]
  have sum : ∑ h : H, c h = 0 := by
    have k1 : ∑ x, E x = ∑ x : {x : X // x ≠ t}, E x.1 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ≠ t),
        Finset.sum_eq_zero (s := Finset.univ.filter fun x => ¬ x ≠ t) (by
          intro x hx; rw [Finset.mem_filter, not_not] at hx; rw [hx.2, Et]), add_zero]
      exact Finset.sum_subtype _ (by simp) _
    rw [k1, ← e.sum_comp, Fintype.sum_prod_type] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_bool, e0, e1]
    have := hE h.1
    rw [h.2.2, add_zero] at this
    rw [this, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [ite_eq_left sum, mul_one]
  simp

end PairLine
