import ReflReduce.Setup
import ReflLiftAb.NegFinal

/-! Hamilton cycles from the curve in the quotient by `⟨x, axa⟩`, for a commuting power `x` of `bc` of odd order. -/

namespace ReflReduce

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflLiftAb ReflEvenCore
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Finite G] [Group Q] [Finite Q] {a b c r : G} {φ : G →* Q} {k : ℤ} {d : ℕ}
  {χ' : Q →* ℤˣ} {n N : ℕ} {nP : Prop} {e : ℤ}

/-- the condition on the curve: its lifts are not closed too early -/
def Cop (k : ℤ) (d t : ℕ) : Prop :=
  ∀ κ e : ℤ, k = κ + d * e → 2 * |κ| < d → IsCoprime (if 0 < κ then e + 1 else e - 3) (t : ℤ)

theorem cycle_of_rainy (I : Invs a b c) (S : Set' a b c r (Subgroup.closure {b, c}) k d) (hk : φ.ker = S.N)
    (hφ : Function.Surjective φ) (T : Dat a b c r φ k d χ' n N nP e) (hodd : Odd (orderOf (Xx b c d)))
    (hJ : ∀ p, ¬ Cm (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) p)
    (hco : Cop k d (orderOf (Xx b c d)))
    (hR : Rainy (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  obtain ⟨T', t1, t2, t3, f, hf, hfs⟩ := hR
  have N0 := T.N0
  have N2 := T.N2
  have h := curve_hol I T.H T.I' T.xa T.xb T.xc T.E T.R S hk T.ord (N := N) T.N0 (by omega) (fun _ => by omega) (e := e)
    (nP := nP) (fun _ => Iff.rfl) (fun h => ⟨T.pos h, by
      have := hco N e (T.pos h) (by rw [Nat.abs_cast]; omega)
      rwa [if_pos (by omega)] at this⟩) (fun h => ⟨T.ne h, by
      have := hco (-N) e (T.ne h) (by rw [abs_neg, Nat.abs_cast]; omega)
      rwa [if_neg (by omega)] at this⟩)
  exact lift_curve I T.H T.I' T.xa T.xb T.xc T.E T.R S hk T.ord S.braid hφ hJ hodd h
    (v := cyl (φ a) (φ b) (φ c) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP)
    (fun z => z.exists_rep) (fun x y => cyl_eq) t1 t2 t3 hf hfs

/-- With at most two common neighbours no point is on both bands. -/
lemma no_cm (T : Dat a b c r φ k d χ' n N nP e) (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) 2) :
    ∀ p, ¬ Cm (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) p := by
  have : Fintype Q := Fintype.ofFinite _
  intro p hp
  have h1 := ReflFine.card_J2 T.H T.I' T.xa T.xb T.xc T.E T.R hL
  have h2 := Finset.card_eq_zero.1 (by omega : (ReflMap.Mf (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ)
    (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) 0 ∩ ReflMap.Mf (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ)
    (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) 1).card = 0)
  have h3 := ReflMap.mem_J.2 hp
  rw [h2] at h3
  simp at h3

/-- even numbers from 26 on are covered for two common neighbours -/
lemma nice_even {m : ℕ} (h : Even m) (h26 : 26 ≤ m) : ReflTiny.Nice m 2 ∨ ReflMini.Nice m 2 := by
  by_cases h41 : 41 ≤ m
  · exact Or.inl (Or.inl ⟨le_rfl, h41⟩)
  · obtain ⟨q, hq⟩ := h
    right; unfold ReflMini.Nice; omega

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

/-- The reduction to the quotient, with the condition that no point is on both bands. -/
theorem reduce_gen {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) (hm : 3 ≤ orderOf (b * c) / orderOf x)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hJ : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      ∀ p, ¬ Cm (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) p)
    (hR : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) →
      Nat.card (G ⧸ Subgroup.closure {b, c}) = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) * orderOf x →
      Even (orderOf (b * c) / orderOf x) → Rainy (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP) :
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
  obtain ⟨col, h4, h5⟩ := cycle_of_rainy I S hkN hφ T (by rwa [hoX]) (hJ _ _ _ _ _ T) (by rwa [hoX]) (hR _ _ _ _ _ T hev hcp
    (S.even_d fun h => hx1 (orderOf_eq_one_iff.1 (by rw [← hoX, h, orderOf_one]))))
  exact I.hamiltonian h4 h5

/-- The reduction to the quotient. -/
theorem reduce {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) (hm : 3 ≤ orderOf (b * c) / orderOf x)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) 2)
    (hR : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      Even (Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ)) →
      Nat.card (G ⧸ Subgroup.closure {b, c}) = Nat.card (Q ⧸ (Subgroup.closure {b, c}).map φ) * orderOf x →
      Even (orderOf (b * c) / orderOf x) → Rainy (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) fun _ => nP) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  exact reduce_gen ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg hodd hco hm hφ hker
    (fun _ _ _ _ _ T => no_cm T hL) hR

/-- **Commuting powers of odd order, no bound on the order.** A finite group is generated by distinct involutions `a, b, c`
with `(ab)³ = 1`; `D = ⟨b, c⟩`, and `D ∩ aDa = {1, r}` for a reflection `r = (cb)ᵏ b` of `D` with `(rb)² ≠ 1`. A power `x ≠ 1` of
`bc` has odd order, commutes with `axa`, and `(xba)³ = 1`; `g = |bc|/|x|` is prime to `k`. Let `Q` be the quotient by
`⟨x, axa⟩`. If two points of `Q` on a common hexagon have at most two common neighbours, `g ≥ 26`, the condition `Cop` holds, and
the number of points of `Q`, that is `|G : D|/|x|`, is more than `4g² + 2g`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_many {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) (hm : 26 ≤ orderOf (b * c) / orderOf x)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) 2)
    (hv : orderOf x * (4 * (orderOf (b * c) / orderOf x) ^ 2 + 2 * (orderOf (b * c) / orderOf x)) < Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine reduce ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg hodd hco (by omega) hφ hker hL ?_
  intro χ' n N nP e T hev hcp hde
  have : Fintype Q := Fintype.ofFinite _
  have N2 := T.N2
  have N0 := T.N0
  refine rainy_many T.H T.I' T.xa T.xb T.xc T.E T.R (N := N) hL T.cD (by rw [T.ord]; exact nice_even hde hm) hev
    (fun _ => by omega) ?_
  rw [T.ord]
  rw [hcp, mul_comm] at hv
  have h1 := Nat.lt_of_mul_lt_mul_right hv
  refine lt_of_le_of_lt ?_ h1
  generalize orderOf (b * c) / orderOf x = d at *
  nlinarith
/-- **More common neighbours.** As `hamilton_cycle_of_many`, with at most `L` common neighbours, `ReflTiny.Nice g L`, if no point is
on both bands of the curve. -/
theorem hamilton_cycle_of_many_gen {k : ℤ} (hk : r = (c * b) ^ k * b) {x : G} (hx : x ∈ Subgroup.zpowers (b * c)) (hx1 : x ≠ 1)
    (hcom : Commute x (a * x * a)) (hp : (x * (b * a)) ^ 3 = 1)
    (hg : IsCoprime k ((orderOf (b * c) / orderOf x : ℕ) : ℤ)) (hodd : Odd (orderOf x))
    (hco : Cop k (orderOf (b * c) / orderOf x) (orderOf x)) {L : ℕ} (hm : ReflTiny.Nice (orderOf (b * c) / orderOf x) L ∨ ReflMini.Nice (orderOf (b * c) / orderOf x) L)
    {Q : Type u} [Group Q] [Finite Q] {φ : G →* Q} (hφ : Function.Surjective φ) (hker : φ.ker = Subgroup.closure {x, a * x * a})
    (hL : ColCommon (φ a) ((Subgroup.closure {b, c}).map φ) L)
    (hJ : ∀ (χ' : Q →* ℤˣ) (n N : ℕ) (nP : Prop) (e : ℤ), Dat a b c r φ k (orderOf (b * c) / orderOf x) χ' n N nP e →
      ∀ p, ¬ Cm (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) (dat (φ a) (φ b) (φ r) nP) (fun _ => N - 1) p)
    (hv : orderOf x * (4 * (orderOf (b * c) / orderOf x) ^ 2 + 2 * (orderOf (b * c) / orderOf x)) < Nat.card (G ⧸ Subgroup.closure {b, c})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hm3 : 3 ≤ orderOf (b * c) / orderOf x := by
    rcases hm with (h | h | h | h) | h
    · omega
    · omega
    · omega
    · omega
    · have := h.2; omega
  refine reduce_gen ha hb hc hab hac hbc hgen h3 hr hrot har hfree h2 hk hx hx1 hcom hp hg hodd hco hm3 hφ hker hJ ?_
  intro χ' n N nP e T hev hcp _
  have : Fintype Q := Fintype.ofFinite _
  have N2 := T.N2
  have N0 := T.N0
  refine rainy_many T.H T.I' T.xa T.xb T.xc T.E T.R (N := N) hL T.cD (by rw [T.ord]; exact hm) hev
    (fun _ => by omega) ?_
  rw [T.ord]
  rw [hcp, mul_comm] at hv
  have h1 := Nat.lt_of_mul_lt_mul_right hv
  refine lt_of_le_of_lt ?_ h1
  generalize orderOf (b * c) / orderOf x = d at *
  nlinarith
end

end ReflReduce
