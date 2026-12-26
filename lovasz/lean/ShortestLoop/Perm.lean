import ShortestLoop.Cycle
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! Sets of disjoint loops as permutations of the vertices of one class, and their value. -/

open Finset Equiv

namespace ShortestLoop

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- `π` moves only vertices of the class `true`, each along an edge of colour `x` and then an edge
of the colour `y v`. Its cycles are disjoint closed walks. -/
def IsSw (r : Fin 3 → V → V) (χ : V → Bool) (x : Fin 3) (y : V → Fin 3) (π : Perm V) : Prop :=
  ∀ v, π v ≠ v → χ v = true ∧ y v ≠ x ∧ π v = r (y v) (r x v)

/-- The edges used by `π`. -/
def swE (r : Fin 3 → V → V) (x : Fin 3) (y : V → Fin 3) (π : Perm V) (u : V) (k : Fin 3) : ZMod 2 :=
  ∑ g ∈ π.support, (dl g x u k + dl (r x g) x u k + dl (r x g) (y g) u k + dl (π g) (y g) u k)

variable {c : V × Fin 3 → V × Fin 3 → ZMod 2} {r : Fin 3 → V → V} {χ : V → Bool}
  {x : Fin 3} {y : V → Fin 3}

lemma dl_ne {w u : V} {x k : Fin 3} (h : dl w x u k ≠ 0) : u = w := by
  by_contra h'; exact h (by simp [dl, h'])

lemma swE_ne (h : Col3 r χ) {π : Perm V} {u : V} {k : Fin 3}
    (hu : swE r x y π u k ≠ 0) : π u ≠ u ∨ π (r x u) ≠ r x u := by
  obtain ⟨g, hg, h1⟩ := exists_ne_zero_of_sum_ne_zero hu
  have hg' : π g ≠ g := Perm.mem_support.1 hg
  by_cases h2 : dl g x u k = 0
  · by_cases h3 : dl (r x g) x u k = 0
    · by_cases h4 : dl (r x g) (y g) u k = 0
      · rw [h2, h3, h4, zero_add, zero_add, zero_add] at h1
        have := dl_ne h1
        left; rw [this]; exact fun h' => hg' (π.injective h')
      · right; rw [dl_ne h4, h.inv]; exact hg'
    · right; rw [dl_ne h3, h.inv]; exact hg'
  · left; rw [dl_ne h2]; exact hg'

/-- One cycle as a closed walk. -/
lemma cyc_of_isCycle (h : Col3 r χ) {π : Perm V} (hπ : π.IsCycle) (hs : IsSw r χ x y π) {g : V}
    (hg : π g ≠ g) :
    Cyc r (fun i => if i % 2 = 0 then (π ^ (i / 2)) g else r x ((π ^ (i / 2)) g))
      (fun i => if i % 2 = 0 then x else y ((π ^ (i / 2)) g)) (2 * π.support.card) := by
  have mv : ∀ i : ℕ, π ((π ^ i) g) ≠ (π ^ i) g := fun i h' => hg <| by
    rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at h'
    exact (π ^ i).injective h'
  have ho : π.support.card = orderOf π := hπ.orderOf.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hπ.two_le_card_support; omega
  · intro i
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have a1 : (2 * j + 1) % 2 = 1 := by omega
      have a2 : (2 * j + 1) / 2 = j := by omega
      simp [a1, a2]
    · have a1 : (2 * j + 1) % 2 = 1 := by omega
      have a2 : (2 * j + 1) / 2 = j := by omega
      have a3 : (2 * j + 1 + 1) % 2 = 0 := by omega
      have a4 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      simp only [a1, a2, a3, a4, if_true, one_ne_zero, if_false]
      rw [pow_succ', Perm.mul_apply, (hs _ (mv j)).2.2]
  · intro i
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have a1 : (2 * j + 1) % 2 = 1 := by omega
      have a2 : (2 * j + 1) / 2 = j := by omega
      simpa [a1, a2] using (hs _ (mv j)).2.1
    · have a1 : (2 * j + 1) % 2 = 1 := by omega
      have a2 : (2 * j + 1) / 2 = j := by omega
      have a3 : (2 * j + 1 + 1) % 2 = 0 := by omega
      simpa only [a1, a2, a3, if_true, one_ne_zero, if_false] using (hs _ (mv j)).2.1.symm
  · simp [ho, pow_orderOf_eq_one]
  · simp
  · have key : ∀ i < π.support.card, ∀ j < π.support.card, (π ^ i) g = (π ^ j) g → i = j := by
      intro i hi j hj hij
      have h1 : π ^ i = π ^ j := hπ.pow_eq_pow_iff.2 ⟨g, hg, hij⟩
      rw [ho] at hi hj
      exact pow_injOn_Iio_orderOf hi hj h1
    intro i hi j hj hij
    have hcl : ∀ i : ℕ, χ ((π ^ i) g) = true := fun i => (hs _ (mv i)).1
    rcases Nat.even_or_odd' i with ⟨i', rfl | rfl⟩ <;>
    rcases Nat.even_or_odd' j with ⟨j', rfl | rfl⟩ <;>
    simp only [Nat.mul_mod_right, Nat.mul_add_mod, Nat.one_mod, one_ne_zero, if_true, if_false,
      Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num),
      show ∀ n, (2 * n + 1) / 2 = n from fun n => by omega] at hij
    · rw [key i' (by omega) j' (by omega) hij]
    · have := congrArg χ hij; rw [h.flip, hcl, hcl] at this; simp at this
    · have := congrArg χ hij; rw [h.flip, hcl, hcl] at this; simp at this
    · rw [key i' (by omega) j' (by omega) (by rw [← h.inv x ((π ^ i') g), hij, h.inv])]

lemma edgesOf_isCycle {π : Perm V} (hπ : π.IsCycle) {g : V}
    (hg : π g ≠ g) :
    edgesOf (fun i => if i % 2 = 0 then (π ^ (i / 2)) g else r x ((π ^ (i / 2)) g))
      (fun i => if i % 2 = 0 then x else y ((π ^ (i / 2)) g)) (2 * π.support.card)
      = swE r x y π := by
  have ho : π.support.card = orderOf π := hπ.orderOf.symm
  funext u k
  unfold edgesOf swE
  rw [sum_range_two_mul]
  symm
  refine (sum_bij (fun i _ => (π ^ i) g) ?_ ?_ ?_ ?_).symm
  · intro i _
    rw [Perm.mem_support]
    intro h'
    rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at h'
    exact hg ((π ^ i).injective h')
  · intro i hi j hj hij
    have h1 : π ^ i = π ^ j := hπ.pow_eq_pow_iff.2 ⟨g, hg, hij⟩
    rw [mem_range, ho] at hi hj
    exact pow_injOn_Iio_orderOf hi hj h1
  · intro w hw
    obtain ⟨i, hi⟩ := hπ.exists_pow_eq hg (Perm.mem_support.1 hw)
    refine ⟨i % orderOf π, ?_, ?_⟩
    · rw [mem_range, ho]; exact Nat.mod_lt _ (orderOf_pos π)
    · rw [pow_mod_orderOf, hi]
  · intro i _
    have a1 : (2 * i + 1) % 2 = 1 := by omega
    have a2 : (2 * i + 1) / 2 = i := by omega
    have a3 : (2 * i + 1 + 1) % 2 = 0 := by omega
    have a4 : (2 * i + 1 + 1) / 2 = i + 1 := by omega
    simp only [Nat.mul_mod_right, if_true, a1, a2, a3, a4, one_ne_zero, if_false,
      Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num)]
    rw [pow_succ', Perm.mul_apply]
    ring

/-- **The value on a set of disjoint loops** is the number of steps plus the number of loops. -/
theorem swE_QF (hc : Ord c) (h : Col3 r χ) (hx : x ≠ 2) (π : Perm V) (hs : IsSw r χ x y π) :
    IsZ r (swE r x y π) ∧
      QF c r χ (swE r x y π) = π.support.card + Multiset.card π.cycleType := by
  revert hs
  refine Perm.cycle_induction_on (P := fun π => IsSw r χ x y π → IsZ r (swE r x y π) ∧
      QF c r χ (swE r x y π) = π.support.card + Multiset.card π.cycleType) π ?_ ?_ ?_
  · intro _
    have : swE r x y (1 : Perm V) = 0 := by funext u k; simp [swE]
    rw [this]
    exact ⟨IsZ.zero, by rw [QF_zero]; simp⟩
  · intro σ hσ hs
    obtain ⟨g, hg, -⟩ := id hσ
    have C := cyc_of_isCycle h hσ hs hg
    rw [← edgesOf_isCycle hσ hg]
    refine ⟨C.isZ h, ?_⟩
    rw [C.QF_eq hc h, hσ.cycleType, sum_eq_zero]
    · simp
    · intro i _
      unfold left
      rw [if_neg]
      have mv : ∀ i : ℕ, σ ((σ ^ i) g) ≠ (σ ^ i) g := fun i h' => hg <| by
        rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply] at h'
        exact (σ ^ i).injective h'
      have hcl : ∀ i : ℕ, χ ((σ ^ i) g) = true := fun i => (hs _ (mv i)).1
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · have a1 : (2 * j + 1) % 2 = 1 := by omega
        have a2 : (2 * j + 1) / 2 = j := by omega
        simp [a1, a2, h.flip, hcl, hx]
      · have a1 : (2 * j + 1) % 2 = 1 := by omega
        have a3 : (2 * j + 1 + 1) % 2 = 0 := by omega
        simp [a1, a3, hcl, hx]
  · intro σ τ hd hσ h1 h2 hs
    have hσs : ∀ v, σ v ≠ v → τ v = v ∧ (σ * τ) v = σ v := fun v hv => by
      have := (hd v).resolve_left hv
      exact ⟨this, by rw [Perm.mul_apply, this]⟩
    have hτs : ∀ v, τ v ≠ v → (σ * τ) v = τ v := fun v hv => by
      rw [Perm.mul_apply]
      exact (hd (τ v)).resolve_right fun h' => hv (τ.injective h')
    have s1 : IsSw r χ x y σ := fun v hv => by
      have := hs v (by rw [(hσs v hv).2]; exact hv)
      rwa [(hσs v hv).2] at this
    have s2 : IsSw r χ x y τ := fun v hv => by
      have := hs v (by rw [hτs v hv]; exact hv)
      rwa [hτs v hv] at this
    obtain ⟨z1, q1⟩ := h1 s1
    obtain ⟨z2, q2⟩ := h2 s2
    have e : swE r x y (σ * τ) = swE r x y σ + swE r x y τ := by
      funext u k
      unfold swE
      rw [hd.support_mul, sum_union hd.disjoint_support]
      rw [Pi.add_apply, Pi.add_apply]
      congr 1
      · exact sum_congr rfl fun g hg => by rw [(hσs g (Perm.mem_support.1 hg)).2]
      · exact sum_congr rfl fun g hg => by rw [hτs g (Perm.mem_support.1 hg)]
    have i0 : I (swE r x y σ) (swE r x y τ) = 0 := by
      refine sum_eq_zero fun u _ => ?_
      by_contra hne
      have n1 := swE_ne h (left_ne_zero_of_mul hne)
      have n2 := swE_ne h (right_ne_zero_of_mul hne)
      rcases n1 with n1 | n1 <;> rcases n2 with n2 | n2
      · exact n2 (hσs u n1).1
      · have a1 := (s1 u n1).1
        have a2 := (s2 _ n2).1
        rw [h.flip, a1] at a2; simp at a2
      · have a1 := (s2 u n2).1
        have a2 := (s1 _ n1).1
        rw [h.flip, a1] at a2; simp at a2
      · exact n2 (hσs _ n1).1
    rw [e]
    refine ⟨z1.add z2, ?_⟩
    rw [QF_add hc h z1 z2, i0, q1, q2, hd.card_support_mul, hd.cycleType_mul, Multiset.card_add]
    push_cast; ring

end ShortestLoop
