import Obstructions.SymmetryCuts
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.ZMod.Basic

open Finset Equiv

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace CliqueBlocks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Joining two cycles of a permutation -/

lemma sameCycle_step {X : Type*} (σ : Perm X) (x : X) : σ.SameCycle x (σ x) := ⟨1, by simp⟩

lemma join_aux {σ : Perm V} {p r : V} (h : ¬ σ.SameCycle p r) :
    (σ * swap p r).SameCycle p r := by
  set τ := σ * swap p r with hτ
  have hp : τ p = σ r := by simp [hτ]
  have hx : ∀ x, x ≠ p → x ≠ r → τ x = σ x := fun x a b => by
    simp [hτ, swap_apply_of_ne_of_ne a b]
  have key : ∀ j : ℕ, τ.SameCycle (σ r) ((σ ^ j) (σ r)) ∨ τ.SameCycle (σ r) r := by
    intro j
    induction j with
    | zero => left; exact Perm.SameCycle.refl _ _
    | succ j ih =>
      rcases ih with ih | ih
      · by_cases h1 : (σ ^ j) (σ r) = r
        · right; rwa [h1] at ih
        · left
          have h2 : (σ ^ j) (σ r) ≠ p := by
            intro h2
            apply h
            refine Perm.SameCycle.symm ⟨(j + 1 : ℕ), ?_⟩
            rw [zpow_natCast, pow_succ, Perm.mul_apply, h2]
          rw [pow_succ', Perm.mul_apply, ← hx _ h2 h1]
          exact ih.trans (sameCycle_step τ _)
      · right; exact ih
  have h3 : τ.SameCycle (σ r) r := by
    rcases key (orderOf σ - 1) with h4 | h4
    · have : (σ ^ (orderOf σ - 1)) (σ r) = r := by
        rw [← Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ), pow_orderOf_eq_one]
        rfl
      rwa [this] at h4
    · exact h4
  exact (hp ▸ sameCycle_step τ p).trans h3

lemma join {σ : Perm V} {p r : V} (h : ¬ σ.SameCycle p r) {u v : V} (huv : σ.SameCycle u v) :
    (σ * swap p r).SameCycle u v := by
  set τ := σ * swap p r with hτ
  have hpr : τ.SameCycle p r := join_aux h
  have hp : τ p = σ r := by simp [hτ]
  have hr : τ r = σ p := by simp [hτ]
  have hstep : ∀ x, τ.SameCycle x (σ x) := by
    intro x
    by_cases a : x = p
    · subst a; exact hpr.trans (hr ▸ sameCycle_step τ r)
    · by_cases b : x = r
      · subst b; exact hpr.symm.trans (hp ▸ sameCycle_step τ p)
      · have : τ x = σ x := by simp [hτ, swap_apply_of_ne_of_ne a b]
        exact this ▸ sameCycle_step τ x
  obtain ⟨n, hn⟩ := (huv.exists_pow_eq' : ∃ i < _, (σ ^ i) u = v)
  rw [← hn.2]
  clear hn
  induction n with
  | zero => exact Perm.SameCycle.refl _ _
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact ih.trans (hstep _)

/-! ### Two perfect matchings can be coloured alternately -/

lemma alternate {U : Type*} [Finite U] (M π : U → U) (hM : ∀ x, M (M x) = x) (hM' : ∀ x, M x ≠ x)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) :
    ∃ c : U → Bool, (∀ x, c (M x) = !c x) ∧ ∀ x, c (π x) = !c x := by
  classical
  let m : Perm U := ⟨M, M, hM, hM⟩
  let q : Perm U := ⟨π, π, hπ, hπ⟩
  have hm : ∀ x, m x = M x := fun _ => rfl
  have hq : ∀ x, q x = π x := fun _ => rfl
  let ρ : Perm U := q * m
  have hmm : m * m = 1 := Equiv.ext fun x => hM x
  have hqq : q * q = 1 := Equiv.ext fun x => hπ x
  have hminv : m⁻¹ = m := inv_eq_of_mul_eq_one_right hmm
  have hqinv : q⁻¹ = q := inv_eq_of_mul_eq_one_right hqq
  have hconj : m * ρ * m⁻¹ = ρ⁻¹ := by
    simp only [ρ, mul_inv_rev, hminv, hqinv]; rw [mul_assoc, mul_assoc, hmm, mul_one]
  have hconj' : ∀ k : ℤ, m * ρ ^ k = ρ ^ (-k) * m := by
    intro k
    have : (m * ρ * m⁻¹) ^ k = m * ρ ^ k * m⁻¹ := conj_zpow
    rw [hconj] at this
    rw [zpow_neg, ← inv_zpow, this]; group
  have hqm : q = ρ * m := by simp only [ρ]; rw [mul_assoc, hmm, mul_one]
  have hne : ∀ x, ¬ ρ.SameCycle x (M x) := by
    rintro x ⟨k, hk⟩
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · apply hM' ((ρ ^ j) x)
      rw [← hm, ← Perm.mul_apply, hconj', Perm.mul_apply, hm, ← hk, ← Perm.mul_apply, ← zpow_add]
      congr 2; ring
    · apply hπ' ((ρ ^ (j + 1)) x)
      rw [← hq, hqm, ← Perm.mul_apply, mul_assoc, hconj', ← mul_assoc, Perm.mul_apply, hm, ← hk,
        ← Perm.mul_apply, mul_assoc, ← zpow_add, ← zpow_one_add]
      congr 2; ring
  let Q := Quotient (Perm.SameCycle.setoid ρ)
  let i : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  let r : U → Fin (Nat.card Q) := fun x => i (Quotient.mk _ x)
  have hr : ∀ x y, r x = r y ↔ ρ.SameCycle x y := fun x y => by
    simp only [r, i.injective.eq_iff]; exact Quotient.eq
  have h1 : ∀ x, r (π x) = r (M x) := fun x => by
    rw [hr]
    have : π x = ρ (M x) := by
      simp only [ρ, Perm.mul_apply, hm, hq, hM]
    rw [this]; exact (sameCycle_step ρ _).symm
  have h2 : ∀ x, r (M (π x)) = r x := fun x => by
    rw [hr]
    have : x = ρ (M (π x)) := by simp only [ρ, Perm.mul_apply, hm, hq, hM, hπ]
    nth_rewrite 2 [this]
    exact sameCycle_step ρ _
  have h3 : ∀ x, r x ≠ r (M x) := fun x h => hne x ((hr _ _).1 h)
  have h4 : ∀ x, decide (r (M x) < r x) = !decide (r x < r (M x)) := by
    intro x
    rcases lt_or_gt_of_ne (h3 x) with h | h
    · simp [h, h.le]
    · simp [h, h.le]
  refine ⟨fun x => decide (r x < r (M x)), fun x => ?_, fun x => ?_⟩
  · show decide (r (M x) < r (M (M x))) = _
    rw [hM]; exact h4 x
  · show decide (r (π x) < r (M (π x))) = _
    rw [h1, h2]; exact h4 x

lemma pair_up (S : Finset V) (h : Even S.card) :
    ∃ π : V → V, ∀ x ∈ S, π x ∈ S ∧ π x ≠ x ∧ π (π x) = x := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨id, by simp⟩
    · have hc : (S.erase x).card + 1 = S.card := card_erase_add_one hx
      have hpos : (S.erase x).Nonempty := by
        rw [← card_pos]; obtain ⟨m, hm⟩ := h; omega
      obtain ⟨y, hy⟩ := hpos
      have hc' := card_erase_add_one hy
      have hyx : y ≠ x := (mem_erase.1 hy).1
      have hyS : y ∈ S := (mem_erase.1 hy).2
      obtain ⟨π, hπ⟩ := ih ((S.erase x).erase y)
        ((erase_ssubset hy).trans (erase_ssubset hx)) (by
          obtain ⟨m, hm⟩ := h; exact ⟨m - 1, by omega⟩)
      refine ⟨fun v => if v = x then y else if v = y then x else π v, fun v hv => ?_⟩
      by_cases h1 : v = x
      · subst h1; simp [hyS, hyx]
      · by_cases h2 : v = y
        · subst h2; simp [hx, hyx, hyx.symm]
        · have := hπ v (by simp [h1, h2, hv])
          have h3 : π v ≠ y ∧ π v ≠ x ∧ π v ∈ S := by simpa using this.1
          simp [h1, h2, h3, this.2]

/-! ### Gluing cliques -/

/-- `k` and `k'` are linked by the edges `{v, M v}`, `v ∈ U`, after contracting the classes of
`cl`. -/
def Linked {K : Type*} (cl : V → K) (M : V → V) (U : Set V) (k k' : K) : Prop :=
  Relation.ReflTransGen (fun a b => ∃ v ∈ U, cl v = a ∧ cl (M v) = b) k k'

theorem exists_cycle {K : Type*} (cl : V → K) (M : V → V)
    (hM : ∀ v, M (M v) = v) (hcl : ∀ v, cl (M v) ≠ cl v) (U : Set V) (hU : ∀ v ∈ U, M v ∈ U)
    (heven : ∀ k, Even (Nat.card {v // v ∈ U ∧ cl v = k})) (hconn : ∀ k k', Linked cl M U k k') :
    ∃ σ : Perm V, (∀ v, cl (σ v) = cl v ∨ σ v = M v) ∧ ∀ u v, σ.SameCycle u v := by
  classical
  -- the starting permutation
  have hpair : ∀ k, ∃ π : V → V, ∀ x ∈ univ.filter (fun v => v ∈ U ∧ cl v = k),
      π x ∈ univ.filter (fun v => v ∈ U ∧ cl v = k) ∧ π x ≠ x ∧ π (π x) = x := fun k =>
    pair_up _ (by have := heven k; rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this)
  choose P hP using hpair
  have hP1 : ∀ v ∈ U, P (cl v) v ∈ U ∧ cl (P (cl v) v) = cl v ∧ P (cl v) v ≠ v ∧
      P (cl v) (P (cl v) v) = v := fun v hv => by
    have := hP (cl v) v (by simp [hv])
    simp only [mem_filter, mem_univ, true_and] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  let π : V → V := fun v => P (cl v) v
  have hπ : ∀ v ∈ U, π v ∈ U ∧ cl (π v) = cl v ∧ π v ≠ v ∧ π (π v) = v := fun v hv => by
    obtain ⟨a, b, c, d⟩ := hP1 v hv
    exact ⟨a, b, c, by simp only [π]; rw [b]; exact d⟩
  obtain ⟨c, hc1, hc2⟩ := alternate (U := U) (fun v => ⟨M v, hU v v.2⟩)
    (fun v => ⟨π v, (hπ v v.2).1⟩) (fun v => Subtype.ext (hM v))
    (fun v h => hcl v (congrArg cl (Subtype.ext_iff.1 h))) (fun v => Subtype.ext (hπ v v.2).2.2.2)
    (fun v h => (hπ v v.2).2.2.1 (Subtype.ext_iff.1 h))
  let C : V → Bool := fun v => if h : v ∈ U then c ⟨v, h⟩ else false
  have hC1 : ∀ v ∈ U, C (M v) = !C v := fun v hv => by
    simp only [C, hv, hU v hv, dite_eq_left]; exact hc1 ⟨v, hv⟩
  have hC2 : ∀ v ∈ U, C (π v) = !C v := fun v hv => by
    simp only [C, hv, (hπ v hv).1, dite_eq_left]; exact hc2 ⟨v, hv⟩
  let σ₀ : Perm V :=
    { toFun := fun v => if v ∈ U then (if C v then M v else π v) else v
      invFun := fun v => if v ∈ U then (if C v then π v else M v) else v
      left_inv := fun v => by
        by_cases h : v ∈ U
        · cases h' : C v <;> simp [h, h', hU v h, hC1 v h, hC2 v h, hM, hπ v h]
        · simp [h]
      right_inv := fun v => by
        by_cases h : v ∈ U
        · cases h' : C v <;> simp [h, h', hU v h, hC1 v h, hC2 v h, hM, hπ v h]
        · simp [h] }
  have hσ₀ : ∀ v, σ₀ v = if v ∈ U then (if C v then M v else π v) else v := fun _ => rfl
  let Good : Perm V → Prop := fun σ => (∀ v, cl (σ v) = cl v ∨ σ v = M v) ∧
    (∀ v, σ v = M v → σ (M v) ≠ v) ∧ ∀ v ∈ U, σ.SameCycle v (M v)
  have hgood₀ : Good σ₀ := by
    refine ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [hσ₀]
      by_cases h : v ∈ U
      · cases h' : C v <;> simp [h, h', hπ v h]
      · simp [h]
    · by_cases h : v ∈ U
      · cases h' : C v
        · rw [hσ₀] at hv; simp only [h, h', ite_true] at hv
          exact absurd (by rw [← hv]; exact (hπ v h).2.1) (hcl v)
        · rw [hσ₀]; simp only [hU v h, hC1 v h, h', ite_true]
          intro h3
          apply hcl v
          have := (hπ (M v) (hU v h)).2.1
          simp at h3
          rw [← this, h3]
      · rw [hσ₀] at hv; simp only [h, ite_false] at hv
        exact absurd (by rw [← hv]) (hcl v)
    · cases h' : C v
      · have : σ₀ (M v) = v := by rw [hσ₀]; simp [hU v hv, hC1 v hv, h', hM]
        have h2 := sameCycle_step σ₀ (M v)
        rw [this] at h2; exact h2.symm
      · have : σ₀ v = M v := by rw [hσ₀]; simp [hv, h']
        rw [← this]; exact sameCycle_step σ₀ v
  -- a good permutation with as many pairs on a common cycle as possible
  obtain ⟨σ, hσ, hmax⟩ := (univ.filter Good).exists_max_image
    (fun σ => (univ.filter fun x : V × V => σ.SameCycle x.1 x.2).card) ⟨σ₀, by simp [hgood₀]⟩
  have hσ : Good σ := by simpa using hσ
  obtain ⟨g1, g2, g3⟩ := hσ
  have inner : ∀ p, ∃ p', σ.SameCycle p p' ∧ cl p' = cl p ∧ cl (σ p') = cl p := by
    intro p
    by_cases h : cl (σ p) = cl p
    · exact ⟨p, Perm.SameCycle.refl _ _, rfl, h⟩
    · have h1 := (g1 p).resolve_left h
      have h2 : σ (σ⁻¹ p) = p := by simp
      have h3 : σ.SameCycle p (σ⁻¹ p) := by
        have := sameCycle_step σ (σ⁻¹ p); rw [h2] at this; exact this.symm
      rcases g1 (σ⁻¹ p) with h4 | h4
      · rw [h2] at h4; exact ⟨_, h3, h4.symm, by rw [h2]⟩
      · rw [h2] at h4
        have h5 : M p = σ⁻¹ p := by nth_rewrite 1 [h4]; exact hM _
        exact absurd (by rw [h5, h2]) (g2 p h1)
  have hclique : ∀ u v, cl u = cl v → σ.SameCycle u v := by
    intro u v huv
    by_contra hnot
    obtain ⟨p, a1, a2, a3⟩ := inner u
    obtain ⟨r, b1, b2, b3⟩ := inner v
    have hpr : ¬ σ.SameCycle p r := fun h => hnot (a1.trans (h.trans b1.symm))
    have hτp : (σ * swap p r) p = σ r := by simp
    have hτr : (σ * swap p r) r = σ p := by simp
    have hτx : ∀ x, x ≠ p → x ≠ r → (σ * swap p r) x = σ x := fun x a b => by
      simp [swap_apply_of_ne_of_ne a b]
    have cp : cl ((σ * swap p r) p) = cl p := by rw [hτp, b3, a2, huv]
    have cr : cl ((σ * swap p r) r) = cl r := by rw [hτr, a3, b2, huv]
    have hg : Good (σ * swap p r) := by
      refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => join hpr (g3 x hx)⟩
      · by_cases a : x = p
        · subst a; exact Or.inl cp
        · by_cases b : x = r
          · subst b; exact Or.inl cr
          · rw [hτx x a b]; exact g1 x
      · have a : x ≠ p := by
          rintro rfl; rw [hx] at cp; exact hcl _ cp
        have b : x ≠ r := by
          rintro rfl; rw [hx] at cr; exact hcl _ cr
        rw [hτx x a b] at hx
        by_cases a' : M x = p
        · rw [a']; intro h; rw [h, ← a'] at cp; exact hcl x cp.symm
        · by_cases b' : M x = r
          · rw [b']; intro h; rw [h, ← b'] at cr; exact hcl x cr.symm
          · rw [hτx _ a' b']; exact g2 x hx
    have hle := hmax _ (by simp [hg] : σ * swap p r ∈ univ.filter Good)
    refine absurd hle (not_le.2 (card_lt_card ?_))
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact join hpr hx
    · have : (p, r) ∈ univ.filter fun x : V × V => (σ * swap p r).SameCycle x.1 x.2 := by
        simp [join_aux hpr]
      rw [← h] at this
      exact hpr (by simpa using this)
  refine ⟨σ, g1, fun u v => ?_⟩
  have : ∀ k, Linked cl M U (cl u) k → ∀ w, cl w = k → σ.SameCycle u w := by
    intro k hk
    induction hk with
    | refl => intro w hw; exact hclique _ _ hw.symm
    | tail _ h ih =>
      obtain ⟨x, hx, rfl, rfl⟩ := h
      intro w hw
      exact (ih x rfl).trans ((g3 x hx).trans (hclique _ _ hw.symm))
  exact this _ (hconn _ _) v rfl

/-! ### Parity correction along a connected set of edges -/

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Edge sets as functions to `ZMod 2`, with prescribed degree parities at the classes. -/
lemma tjoin (cl : V → K) (M : V → V) (hM : ∀ v, M (M v) = v) (hcl : ∀ v, cl (M v) ≠ cl v)
    (A : Set V) (hA : ∀ v ∈ A, M v ∈ A) (hconn : ∀ k k', Linked cl M A k k')
    (T : K → ZMod 2) (hT : ∑ k, T k = 0) :
    ∃ f : V → ZMod 2, (∀ v, f (M v) = f v) ∧ (∀ v ∉ A, f v = 0) ∧
      ∀ k, ∑ v ∈ univ.filter (fun v => cl v = k), f v = T k := by
  classical
  let R : (K → ZMod 2) → Prop := fun T => ∃ f : V → ZMod 2, (∀ v, f (M v) = f v) ∧
    (∀ v ∉ A, f v = 0) ∧ ∀ k, ∑ v ∈ univ.filter (fun v => cl v = k), f v = T k
  have hadd : ∀ T T', R T → R T' → R (T + T') := by
    rintro T T' ⟨f, a, b, c⟩ ⟨f', a', b', c'⟩
    refine ⟨f + f', fun v => by simp [a, a'], fun v hv => by simp [b v hv, b' v hv], fun k => ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, c, c']
  have hzero : R 0 := ⟨0, by simp, by simp, by simp⟩
  have hedge : ∀ v ∈ A, R (Pi.single (cl v) 1 + Pi.single (cl (M v)) 1) := by
    intro v hv
    have hne : v ≠ M v := fun h => hcl v (congrArg cl h.symm)
    refine ⟨fun x => (if x = v then 1 else 0) + (if x = M v then 1 else 0), fun x => ?_,
      fun x hx => ?_, fun k => ?_⟩
    · have e1 : (M x = v) ↔ (x = M v) := ⟨fun h => by rw [← h, hM], fun h => by rw [h, hM]⟩
      have e2 : (M x = M v) ↔ (x = v) := ⟨fun h => by rw [← hM x, h, hM], fun h => by rw [h]⟩
      simp only [e1, e2, add_comm]
    · have e1 : x ≠ v := fun h => hx (h ▸ hv)
      have e2 : x ≠ M v := fun h => hx (h ▸ hA v hv)
      simp [e1, e2]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [mem_filter, mem_univ, true_and, Pi.add_apply, Pi.single_apply, eq_comm]
  have hpath : ∀ k k', Linked cl M A k k' → R (Pi.single k 1 + Pi.single k' 1) := by
    intro k k' h
    induction h with
    | refl => convert hzero using 1; ext i; simp [CharTwo.add_self_eq_zero]
    | tail _ h ih =>
      obtain ⟨v, hv, rfl, rfl⟩ := h
      convert hadd _ _ ih (hedge v hv) using 1
      ext i
      have := CharTwo.add_self_eq_zero ((Pi.single (cl v) 1 : K → ZMod 2) i)
      simp only [Pi.add_apply]
      linear_combination -this
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k0⟩⟩
  · exact ⟨0, by simp, by simp, fun k => hK.elim k⟩
  have hsm : ∀ (c : ZMod 2) T, R T → R (c • T) := by
    intro c T h
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl | rfl
    · simpa using hzero
    · simpa using h
  have hsum : ∀ S : Finset K, R (∑ k ∈ S, T k • (Pi.single k 1 + Pi.single k0 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hzero
    | insert a S ha ih => rw [Finset.sum_insert ha]; exact hadd _ _ (hsm _ _ (hpath _ _ (hconn _ _))) ih
  have : T = ∑ k, T k • (Pi.single k 1 + Pi.single k0 1) := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, ← Finset.sum_mul, hT, Pi.single_apply]
    simp
  have h := hsum univ
  rw [← this] at h
  exact h

lemma Linked.mono {cl : V → K} {M : V → V} {A B : Set V} (h : A ⊆ B) {k k' : K}
    (hk : Linked cl M A k k') : Linked cl M B k k' :=
  Relation.ReflTransGen.mono (fun _ _ ⟨v, hv, h'⟩ => ⟨v, h hv, h'⟩) _ _ hk

/-- Two disjoint connected edge sets give a connected edge set with even degrees. -/
lemma even_set (cl : V → K) (M : V → V) (hM : ∀ v, M (M v) = v) (hcl : ∀ v, cl (M v) ≠ cl v)
    (A : Set V) (hA : ∀ v ∈ A, M v ∈ A) (h1 : ∀ k k', Linked cl M A k k')
    (h2 : ∀ k k', Linked cl M Aᶜ k k') :
    ∃ U : Set V, (∀ v ∈ U, M v ∈ U) ∧ (∀ k, Even (Nat.card {v // v ∈ U ∧ cl v = k})) ∧
      ∀ k k', Linked cl M U k k' := by
  classical
  have hsum : ∑ k, (∑ v ∈ univ.filter (fun v => cl v = k), (1 : ZMod 2)) = 0 := by
    rw [Finset.sum_fiberwise]
    refine Finset.sum_involution (fun v _ => M v) (fun v _ => CharTwo.add_self_eq_zero _)
      (fun v _ _ h => hcl v (congrArg cl h)) (fun _ _ => mem_univ _) (fun v _ => hM v)
  obtain ⟨f, f1, f2, f3⟩ := tjoin cl M hM hcl A hA h1 _ hsum
  refine ⟨{v | f v = 0}, fun v hv => by simpa [f1] using hv, fun k => ?_,
    fun k k' => (h2 k k').mono fun v hv => f2 v hv⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ZMod.natCast_eq_zero_iff_even]
  have hz : ∀ z : ZMod 2, (if z = 0 then (1 : ZMod 2) else 0) = 1 - z := by decide
  have : univ.filter (fun v => v ∈ {v | f v = 0} ∧ cl v = k)
      = (univ.filter fun v => cl v = k).filter fun v => f v = 0 := by
    ext v; simp [and_comm]
  rw [this, Finset.card_filter]
  push_cast
  simp only [hz, Finset.sum_sub_distrib, f3, sub_self]

/-! ### Hamilton cycles -/

section Ham
open List
variable {G : SimpleGraph V}

/-- The walk `f k, f (k+1), ..., f (k+i)`. -/
def seqWalk (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k : ℕ) :
    (i : ℕ) → G.Walk (f k) (f (k + i))
  | 0 => .nil
  | i + 1 => (seqWalk f hf k i).concat (hf (k + i))

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_support (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).support = (range' k (i + 1)).map f := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.support_concat, ih, range'_1_concat (n := i + 1)]; simp

omit [Fintype V] [DecidableEq V] in
theorem seqWalk_edges (f : ℕ → V) (hf : ∀ i, G.Adj (f i) (f (i + 1))) (k i : ℕ) :
    (seqWalk f hf k i).edges = (range' k i).map fun j => s(f j, f (j + 1)) := by
  induction i with
  | zero => simp [seqWalk]
  | succ i ih => rw [seqWalk, SimpleGraph.Walk.edges_concat, ih, range'_1_concat]; simp [show k + (i + 1) = k + i + 1 by omega]

theorem ham_of_seq (f : ℕ → V) (N : ℕ) (hN : 3 ≤ N) (hcard : Fintype.card V = N)
    (hf : ∀ i, G.Adj (f i) (f (i + 1))) (hclose : f N = f 0)
    (hinj : ∀ i j, i < N → j < N → f i = f j → i = j) :
    ∃ w : G.Walk (f 0) (f 0), w.IsHamiltonianCycle := by
  have hinj' : ∀ i j, 1 ≤ i → i ≤ N → 1 ≤ j → j ≤ N → f i = f j → i = j := by
    intro i j h1 h2 h3 h4 h
    rcases Nat.eq_or_lt_of_le h2 with rfl | h2 <;> rcases Nat.eq_or_lt_of_le h4 with rfl | h4
    · rfl
    · rw [hclose] at h; have := hinj _ _ (by omega) h4 h; omega
    · rw [hclose] at h; have := hinj _ _ h2 (by omega) h; omega
    · exact hinj _ _ h2 h4 h
  have e : f (1 + (N - 1)) = f 0 := by rw [show 1 + (N - 1) = N by omega, hclose]
  let q : G.Walk (f 1) (f 0) := (seqWalk f hf 1 (N - 1)).copy rfl e
  have hqs : q.support = (range' 1 N).map f := by
    simp only [q, SimpleGraph.Walk.support_copy, seqWalk_support]
    rw [show N - 1 + 1 = N by omega]
  have hqe : q.edges = (range' 1 (N - 1)).map fun j => s(f j, f (j + 1)) := by
    simp only [q, SimpleGraph.Walk.edges_copy, seqWalk_edges]
  have hnd : q.support.Nodup := by
    rw [hqs]; refine Nodup.map_on ?_ nodup_range'
    intro i hi j hj h
    simp at hi hj
    exact hinj' i j (by omega) (by omega) (by omega) (by omega) h
  have hpath : q.IsPath := SimpleGraph.Walk.isPath_def _ |>.2 hnd
  refine ⟨.cons (hf 0) q, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨?_, fun v => ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff]
    refine ⟨hpath, ?_⟩
    rw [hqe]
    intro hc
    simp only [List.mem_map, mem_range'_1, Sym2.eq_iff] at hc
    obtain ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hc
    · have := hinj _ _ (by omega) (by omega) h1; omega
    · have := hinj _ _ (by omega) (by omega) h1
      subst this
      have := hinj 2 0 (by omega) (by omega) h2; omega
  · rw [SimpleGraph.Walk.support_cons, tail_cons]
    refine count_eq_one_of_mem hnd ?_
    have : q.support.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [toFinset_card_of_nodup hnd, hqs, hcard]; simp
    have h := Finset.mem_univ v
    rw [← this] at h; simpa using h
end Ham

lemma ham_of_perm {G : SimpleGraph V} (σ : Perm V) (hcard : 3 ≤ Fintype.card V)
    (hadj : ∀ v, σ v ≠ v → G.Adj v (σ v)) (hσ : ∀ u v, σ.SameCycle u v) :
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hmove : ∀ v, σ v ≠ v := by
    intro v h
    obtain ⟨u, hu⟩ := exists_ne v
    obtain ⟨n, hn⟩ := hσ v u
    exact hu (by rw [← hn, Perm.zpow_apply_eq_self_of_apply_eq_self h])
  obtain ⟨v0, -⟩ := exists_ne (Classical.arbitrary V)
  have hcyc : σ.IsCycle := ⟨v0, hmove v0, fun y _ => hσ v0 y⟩
  have hsupp : σ.support = univ := by ext v; simp [hmove v]
  have hord : orderOf σ = Fintype.card V := by rw [hcyc.orderOf, hsupp, card_univ]
  refine ⟨_, ham_of_seq (G := G) (fun i => (σ ^ i) v0) _ hcard rfl (fun i => ?_) ?_ ?_⟩
  · simp only [pow_succ', Perm.mul_apply]; exact hadj _ (hmove _)
  · simp [← hord, pow_orderOf_eq_one]
  · intro i j hi hj h
    have : σ ^ i = σ ^ j := (hcyc.pow_eq_pow_iff).2 ⟨v0, hmove v0, h⟩
    rw [← hord] at hi hj
    exact pow_injOn_Iio_orderOf hi hj this

/-- **Published theorem, used as a hypothesis and not proved here** (Nash-Williams 1961,
Tutte 1961, two trees). A finite multigraph in which every edge cut has at least four edges
splits into two connected spanning edge sets. The multigraph has vertex set `K`; its edges are the
pairs `{v, M v}`, joining `cl v` to `cl (M v)`. -/
def TwoTrees (V K : Type*) [Fintype V] [Fintype K] [DecidableEq K] : Prop :=
  ∀ (cl : V → K) (M : V → V), (∀ v, M (M v) = v) →
    (∀ S : Finset K, S.Nonempty → S ≠ univ →
      4 ≤ (univ.filter fun v => cl v ∈ S ∧ cl (M v) ∉ S).card) →
    ∃ A : Set V, (∀ v ∈ A, M v ∈ A) ∧ (∀ k k', Linked cl M A k k') ∧ ∀ k k', Linked cl M Aᶜ k k'

/-- The vertices fall into cliques (the classes of `cl`), and each vertex has exactly one
neighbour outside its own clique. -/
structure Blocks (G : SimpleGraph V) (cl : V → K) : Prop where
  surj : Function.Surjective cl
  clique : ∀ u v, u ≠ v → cl u = cl v → G.Adj u v
  ext : ∀ v, ∃! w, G.Adj v w ∧ cl w ≠ cl v

variable {G : SimpleGraph V} [DecidableRel G.Adj] {cl : V → K}

lemma Blocks.matching (B : Blocks G cl) : ∃ M : V → V, (∀ v, M (M v) = v) ∧
    (∀ v, cl (M v) ≠ cl v) ∧ (∀ v, G.Adj v (M v)) ∧ ∀ v w, G.Adj v w → cl w ≠ cl v → w = M v := by
  choose M hM hu using B.ext
  refine ⟨M, fun v => ?_, fun v => (hM v).2, fun v => (hM v).1, fun v w a b => hu v w ⟨a, b⟩⟩
  exact (hu (M v) v ⟨(hM v).1.symm, (hM v).2.symm⟩).symm

lemma Blocks.hamiltonian (B : Blocks G cl) (hcard : 3 ≤ Fintype.card V) (M : V → V)
    (hM : ∀ v, M (M v) = v) (hcl : ∀ v, cl (M v) ≠ cl v) (hadj : ∀ v, G.Adj v (M v))
    (U : Set V) (hU : ∀ v ∈ U, M v ∈ U) (heven : ∀ k, Even (Nat.card {v // v ∈ U ∧ cl v = k}))
    (hconn : ∀ k k', Linked cl M U k k') : ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨σ, h1, h2⟩ := exists_cycle cl M hM hcl U hU heven hconn
  refine ham_of_perm σ hcard (fun v hv => ?_) h2
  rcases h1 v with h | h
  · exact B.clique _ _ hv.symm h.symm
  · rw [h]; exact hadj v

/-- **Even valency, no assumption.** A connected graph whose vertices fall into cliques of even
size, each vertex having exactly one neighbour outside its clique, has a Hamilton cycle.
(Vertex-transitivity is not needed.) -/
theorem hamiltonian_of_even (hc : G.Connected) (B : Blocks G cl) (hcard : 3 ≤ Fintype.card V)
    (heven : ∀ k, Even (Nat.card {v // cl v = k})) :
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨M, m1, m2, m3, m4⟩ := B.matching
  refine B.hamiltonian hcard M m1 m2 m3 Set.univ (fun _ _ => trivial)
    (by simpa using heven) fun k k' => ?_
  obtain ⟨u, rfl⟩ := B.surj k
  obtain ⟨v, rfl⟩ := B.surj k'
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b c h _ ih =>
    by_cases hab : cl b = cl a
    · rw [← hab]; exact ih
    · exact Relation.ReflTransGen.head ⟨a, trivial, rfl, by rw [← m4 a b h hab]⟩ ih

/-- **Every valency `d ≥ 4`,** given the two-trees theorem. A connected vertex-transitive graph of
valency `d` whose vertices fall into cliques, each vertex having exactly one neighbour outside its
clique, has a Hamilton cycle. So replacing vertices by cliques, which makes the exceptions of
order 30 and 84 from the Petersen and Coxeter graphs, makes no exception of valency above 3. -/
theorem hamiltonian_of_blocks (hNW : TwoTrees V K) {d : ℕ} (hd4 : 4 ≤ d) (hc : G.Connected)
    (hd : G.IsRegularOfDegree d) (ht : SymmetryCuts.VertexTransitive G) (B : Blocks G cl) :
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  obtain ⟨M, m1, m2, m3, m4⟩ := B.matching
  obtain ⟨v0⟩ := hc.nonempty
  have hcard : 3 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts v0
    rw [hd v0] at this; omega
  obtain ⟨A, a1, a2, a3⟩ := hNW cl M m1 (by
    intro S hS hSu
    have hne : (univ.filter fun v => cl v ∈ S).Nonempty := by
      obtain ⟨k, hk⟩ := hS
      obtain ⟨v, rfl⟩ := B.surj k
      exact ⟨v, by simp [hk]⟩
    have hnu : (univ.filter fun v => cl v ∈ S) ≠ univ := by
      intro h; apply hSu; ext k
      obtain ⟨v, rfl⟩ := B.surj k
      have : v ∈ univ.filter fun v => cl v ∈ S := by rw [h]; simp
      simpa using this
    refine hd4.trans ((SymmetryCuts.mader hc hd ht hne hnu).trans ?_)
    rw [SymmetryCuts.cut, SymmetryCuts.e_eq, Finset.card_filter]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : cl u ∈ S
    · have : ∀ v, (if (u ∈ univ.filter (fun v => cl v ∈ S) ∧
          v ∈ (univ.filter fun v => cl v ∈ S)ᶜ ∧ G.Adj u v) then 1 else 0)
          ≤ if v = M u then (if cl (M u) ∉ S then 1 else 0) else 0 := by
        intro v
        by_cases h : u ∈ univ.filter (fun v => cl v ∈ S) ∧
          v ∈ (univ.filter fun v => cl v ∈ S)ᶜ ∧ G.Adj u v
        · have hv : cl v ∉ S := by simpa using h.2.1
          have := m4 u v h.2.2 fun h' => hv (h' ▸ hu)
          subst this
          simp [hv, hu, h.2.2]
        · rw [ite_eq_right h]; exact Nat.zero_le _
      refine (Finset.sum_le_sum fun v _ => this v).trans ?_
      simp [hu]
    · simp [hu])
  obtain ⟨U, u1, u2, u3⟩ := even_set cl M m1 m2 A a1 a2 a3
  exact B.hamiltonian hcard M m1 m2 m3 U u1 u2 u3

end CliqueBlocks

#print axioms CliqueBlocks.exists_cycle
#print axioms CliqueBlocks.hamiltonian_of_even
#print axioms CliqueBlocks.hamiltonian_of_blocks
