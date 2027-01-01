import ReflReduce.Main
import ReflReduce.Lift2

/-! No condition on the holonomy of the curve, if the quotient has a tree with a good hexagon at the curve. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb ReflEvenCore
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
include ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2

/-- **No condition on `k`.** The reduction to the quotient by `⟨x, axa⟩`, without the condition `Cop`: it is enough that the
quotient has a tree of untouched hexagons as in `Rainy2`. -/
theorem hamilton_cycle_of_rainy2 {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hm : 3 ≤ orderOf (b * c) / orderOf x)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hJ : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      ∀ p, ¬ Cm (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) p)
    (hR : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) →
      Rainy2 (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  rcases setting ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg with h | ⟨S, hd, χ, xa, xb, xc⟩
  · exact h
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have ie : (b * c)⁻¹ = c * b := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2, inv_eq_of_mul_eq_one_left I.c2]
  have hx' : x ∈ Subgroup.zpowers (c * b) := by rwa [← ie, Subgroup.zpowers_inv]
  have ho : orderOf (c * b) = orderOf (b * c) := by rw [← ie, orderOf_inv]
  have hdx : orderOf x ∣ orderOf (c * b) := by
    rw [← Nat.card_zpowers, ← Nat.card_zpowers]
    exact Subgroup.card_dvd_of_le ((Subgroup.zpowers_le).2 hx')
  have hoX : orderOf (Xx b c (orderOf (b * c) / orderOf x)) = orderOf x := by
    rw [← ho]
    rw [Xx, orderOf_pow_of_dvd (by rw [ho]; omega) (Nat.div_dvd_of_dvd hdx), Nat.div_div_self hdx (orderOf_pos _).ne']
  -- the two subgroups of order `|x|`
  have hzz : Subgroup.zpowers (Xx b c (orderOf (b * c) / orderOf x)) = Subgroup.zpowers x := by
    obtain ⟨-, j, hj⟩ := ReflAbel.root hx'
    rw [← ho]
    refine Subgroup.eq_of_le_of_card_ge ?_ (by rw [Nat.card_zpowers, Nat.card_zpowers, ho, hoX])
    rw [Subgroup.zpowers_le, Xx, hj]; exact Subgroup.zpow_mem_zpowers _ _
  have hkN : φ.ker = S.N := by
    rw [hker]
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hzz ▸ Subgroup.mem_zpowers x)
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (hzz.symm ▸ Subgroup.mem_zpowers (Xx b c (orderOf (b * c) / orderOf x)))
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro y (hy | hy)
      · have h := S.XN j
        rw [hj] at h; rw [hy]; exact h
      · rw [Set.mem_singleton_iff] at hy
        have h := S.ZN j
        rw [S.Zpow, hj] at h; rw [hy]; exact h
    · have m1 : x ∈ Subgroup.closure {x, a * x * a} := Subgroup.subset_closure (by simp)
      have m2 : a * x * a ∈ Subgroup.closure {x, a * x * a} := Subgroup.subset_closure (by simp)
      have hX : Xx b c (orderOf (b * c) / orderOf x) ∈ Subgroup.closure {x, a * x * a} := by
        rw [← hl]; exact Subgroup.zpow_mem _ m1 l
      have hZ : Zz a b c (orderOf (b * c) / orderOf x) ∈ Subgroup.closure {x, a * x * a} := by
        have e : Zz a b c (orderOf (b * c) / orderOf x) = (a * x * a) ^ l := by
          have h1 : a * (c * b) ^ (orderOf (b * c) / orderOf x) * a = a * x ^ l * a := by rw [hl]
          rw [Zz, h1]
          have := conj_zpow (i := l) (a := a) (b := x)
          rw [S.ia] at this; exact this.symm
        rw [e]; exact Subgroup.zpow_mem _ m2 l
      rintro _ ⟨i, j, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ hX i) (Subgroup.zpow_mem _ hZ j)
  obtain ⟨χ', n, N, nP, e, T⟩ := quot_data S hd hkN hφ xa xb xc hm
  have hcp := card_points S hkN hφ
  rw [hoX] at hcp
  have hev : Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) := by
    rw [hcp, Nat.even_mul] at hv
    exact hv.resolve_right (Nat.not_even_iff_odd.2 hodd)
  have one : Xx b c (orderOf (b * c) / orderOf x) ≠ 1 := fun h => hx1 (orderOf_eq_one_iff.1 (by rw [← hoX, h, orderOf_one]))
  have N0 := T.N0
  obtain ⟨col, h4, h5⟩ := lift_switch I T.H T.I' T.xa T.xb T.xc T.E T.R S hkN T.ord one hφ (hJ _ _ _ _ _ T) (by rwa [hoX]) (N := N) T.N0
    (fun _ => by omega) (nP := nP) (fun _ => Iff.rfl) T.pos T.ne (hR _ _ _ _ _ T hev)
  exact I.hamiltonian h4 h5

end

end ReflReduce
