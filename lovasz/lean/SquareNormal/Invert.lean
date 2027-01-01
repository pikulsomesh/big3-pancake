import SquareNormal.More
import SquareNormal.Avoid

/-! The third theorem: `c` inverts `(a * b) ^ 2`.

Then the key equation for an odd prime `p` only counts: the number of switched `ab`-cycles plus `i₀` times the
number of lines must not be 0 modulo `p`. We may switch `n - 1, n + 1, n + 3, …` cycles, up to twice the genus
of the map behind the group, and one of these numbers is right for all odd primes that divide the order. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open TwoPower (E Tog form)
open Finset
open scoped Classical

universe u
variable {G : Type u} [Group G]

namespace Setup
variable {a b c : G} (H : Setup a b c)
include H

local notation "ρ" => b * c
local notation "t" => a * b * a * b

/-- If all three generators invert `t`, and `t ≠ t⁻¹`, then the action on the powers of `t` is a sign for which
they are odd. -/
lemma sign_of_invert (hinv : c * t * c⁻¹ = t⁻¹) (o3 : 3 ≤ orderOf t) :
    ∃ σ : G →* ℤˣ, σ a = -1 ∧ σ b = -1 ∧ σ c = -1 := by
  have hne : t ≠ t⁻¹ := by
    intro h
    have h1 : t ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [h]; exact mul_inv_cancel _
    have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one h1)
    omega
  have aux : ∀ x y z : G, x * z * y * (x * z)⁻¹ = x * (z * y * z⁻¹) * x⁻¹ := by intro x y z; group
  have aux' : ∀ x y : G, x * y⁻¹ * x⁻¹ = (x * y * x⁻¹)⁻¹ := by intro x y; group
  have conj : ∀ y : G, y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹ := by
    intro y
    have : y ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top y
    have key : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ s * t * s⁻¹ = t⁻¹ := by
      rintro s (h | h | h) <;> rw [h]
      exacts [⟨H.ai, H.ata⟩, ⟨H.bi, H.btb⟩, ⟨H.ci, hinv⟩]
    have step : ∀ s ∈ ({a, b, c} : Set G), ∀ y, (y * t * y⁻¹ = t ∨ y * t * y⁻¹ = t⁻¹) →
        (y * s * t * (y * s)⁻¹ = t ∨ y * s * t * (y * s)⁻¹ = t⁻¹) := by
      intro s hs y hy
      rw [aux, (key s hs).2, aux']
      rcases hy with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl (inv_inv _)]
    induction this using Subgroup.closure_induction_right with
    | one => left; simp
    | mul_right x _ s hs ih => exact step s hs x ih
    | mul_inv_cancel x _ s hs ih => rw [(key s hs).1]; exact step s hs x ih
  refine ⟨MonoidHom.mk' (fun y => if y * t * y⁻¹ = t then 1 else -1) fun x y => ?_, ?_, ?_, ?_⟩
  · rw [aux]
    rcases conj y with h | h <;> rw [h]
    · simp
    · rw [aux', ite_eq_right (Ne.symm hne)]
      rcases conj x with h' | h' <;> rw [h']
      · rw [ite_eq_right (Ne.symm hne), ite_eq_left rfl]; decide
      · rw [inv_inv, ite_eq_left rfl, ite_eq_right (Ne.symm hne)]; decide
  · rw [MonoidHom.mk'_apply, H.ata, ite_eq_right (Ne.symm hne)]
  · rw [MonoidHom.mk'_apply, H.btb, ite_eq_right (Ne.symm hne)]
  · rw [MonoidHom.mk'_apply, hinv, ite_eq_right (Ne.symm hne)]

/-- The key equation if `c` inverts `t`. -/
lemma count_eq_zero [Fintype G] (hinv : c * t * c⁻¹ = t⁻¹) {I : Finset ℕ} {g : ℕ → G} (S : Simple a b I g)
    {p : ℕ} (hp : p.Prime) (hpo : p ∣ orderOf t) {s : ℕ} (s0 : 0 < s)
    (hs : ∀ k : ℤ, ρ ^ k ∈ E a b ↔ (s : ℤ) ∣ k) {i₀ : ℤ} (hi₀ : ρ ^ (s : ℤ) = t ^ i₀)
    (f : G → ZMod p) (hf : Good a b c I g f) (ft : ∀ u, f (t * u) = f u + 1) :
    (p : ℤ) ∣ I.card + i₀ * Fintype.card (Line a b c) := by
  have := Fact.mk hp
  obtain ⟨e, he, ea, eb, -, hj⟩ := H.exists_e hpo
  have ec : e c = -1 := (hj c (-1) (by rw [hinv, zpow_neg_one])).trans (by simp)
  have hz : ∀ (k : ℤ) u, f (t ^ k * u) = f u + k := by
    intro k
    induction k using Int.induction_on with
    | zero => intro u; simp
    | succ k ih => intro u; rw [zpow_add_one, mul_assoc, ih, ft]; push_cast; ring
    | pred k ih =>
      intro u
      have := ft (t ^ (-(k : ℤ) - 1) * u)
      rw [← mul_assoc, ← zpow_one_add, add_sub_cancel, ih] at this
      rw [eq_sub_of_add_eq this.symm]; push_cast; ring
  have ft' : ∀ u, f (u * t) = f u + e u * 1 := by
    intro u
    obtain ⟨j, hj'⟩ := H.t_conj u
    have e1 : u * t = t ^ j * u := by rw [← hj']; group
    rw [e1, hz, hj u j hj', mul_one]
  have ho : Orient a b c I g e :=
    ⟨fun u => by rw [he, eb]; ring, fun u => by rw [he, ec]; ring,
      fun u => by rw [he, he _ b, he _ a, he a b, ea, eb]; ring, fun u _ => by rw [he, ea]; ring⟩
  have e1 : e 1 = 1 := (hj 1 1 (by simp)).trans (by simp)
  have sq : ∀ u, e u * e u = 1 := by
    intro u
    have : u ∈ Subgroup.closure ({a, b, c} : Set G) := H.gen ▸ Subgroup.mem_top u
    have key : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s ∧ e s = -1 := by
      rintro s (h | h | h) <;> rw [h]
      exacts [⟨H.ai, ea⟩, ⟨H.bi, eb⟩, ⟨H.ci, ec⟩]
    induction this using Subgroup.closure_induction_right with
    | one => rw [e1, mul_one]
    | mul_right x _ s hs ih => rw [he, (key s hs).2]; linear_combination ih
    | mul_inv_cancel x _ s hs ih => rw [(key s hs).1, he, (key s hs).2]; linear_combination ih
  have key := H.total hf ho he ea eb ft' S s0 hs hi₀
  simp only [sq, sum_const, card_univ, nsmul_eq_mul, mul_one] at key
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; exact key

theorem ham_of_invert [Fintype G] (hinv : c * t * c⁻¹ = t⁻¹) (o3 : 3 ≤ orderOf t)
    (hE : (Subgroup.closure ({a, c, a * b * a * b} : Set G)).index + Fintype.card (Line a b c) +
      2 * 2 ^ ((orderOf t).primeFactors.erase 2).card ≤ (Subgroup.closure ({a, b} : Set G)).index + 4) :
    Ham a b c := by
  obtain ⟨σ, σa, σb, σc⟩ := H.sign_of_invert hinv o3
  obtain ⟨s, s0, hs⟩ := H.exists_s
  obtain ⟨i₀, hi₀⟩ := H.ρs_form hs
  obtain ⟨j, hj, hp⟩ := exists_avoid ((orderOf t).primeFactors.erase 2)
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp), ne_of_mem_erase hp⟩)
    (Fintype.card (Line a b c) - 1 + i₀ * Fintype.card (Line a b c))
  obtain ⟨I, g, S, h1, h2⟩ := H.exists_many σa σb σc j (by omega)
  have h3 : (I.card : ℤ) = Fintype.card (Line a b c) + 2 * j - 1 := by omega
  refine H.ham_of_conn I g (H.conn h1 fun p hpp hpo f hf ft => ?_)
  by_cases hp2 : p = 2
  · subst hp2
    refine H.tree_two S ?_ hpo f hf ft
    have h4 : ((I.card + 1 : ℕ) : ZMod 2) = ((Fintype.card (Line a b c) + 2 * j : ℕ) : ZMod 2) := by rw [h2]
    push_cast at h4 ⊢
    rw [h4, show (2 : ZMod 2) = 0 by decide, zero_mul, add_zero]
  · refine hp p (mem_erase.2 ⟨hp2, Nat.mem_primeFactors.2 ⟨hpp, hpo, (orderOf_pos _).ne'⟩⟩) ?_
    have := H.count_eq_zero hinv S hpp hpo s0 hs hi₀ f hf ft
    rw [h3] at this
    convert this using 1; ring

end Setup

/-- **Theorem.** Let a finite group be generated by three distinct involutions `a, b, c`, let the order of `a * b`
be even, and let `c` invert `(a * b) ^ 2`. Let `r` be the number of odd primes that divide the order of `a * b`. Let
`E`, `V`, `F` be the indices of `⟨a, b⟩`, `⟨b, c, (a * b) ^ 2⟩` and `⟨a, c, (a * b) ^ 2⟩`. If
`F + V + 2 * 2 ^ r ≤ E + 4`, then the Cayley graph has a Hamilton cycle. (`V - E + F = 2 - 2 * γ` is the Euler
characteristic of a map, so the condition is `2 ^ r ≤ γ + 1`. For `r ≤ 1` it says that the map is not a
sphere.) -/
theorem hamilton_invert [Fintype G] (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2)
    (hc : orderOf c = 2) (hab : a ≠ b) (hac : a ≠ c)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (heven : Even (orderOf (a * b)))
    (hinv : c * (a * b) ^ 2 * c = ((a * b) ^ 2)⁻¹)
    (hE : (Subgroup.closure ({a, c, (a * b) ^ 2} : Set G)).index +
      (Subgroup.closure ({b, c, (a * b) ^ 2} : Set G)).index +
      2 * 2 ^ ((orderOf (a * b)).primeFactors.erase 2).card ≤ (Subgroup.closure ({a, b} : Set G)).index + 4) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hN : c * (a * b) ^ 2 * c ∈ Subgroup.zpowers ((a * b) ^ 2) := by
    rw [hinv]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  rcases setup_or_ham ha hb hc hab hac hgen heven hN with H | h
  swap
  · exact h
  have et : (a * b) ^ 2 = a * b * a * b := by rw [pow_two]; simp only [mul_assoc]
  have h2 : orderOf ((a * b) ^ 2) * 2 = orderOf (a * b) := by
    rw [orderOf_pow, Nat.gcd_eq_right heven.two_dvd]; exact Nat.div_mul_cancel heven.two_dvd
  have hpos := orderOf_pos ((a * b) ^ 2)
  by_cases h3 : 3 ≤ orderOf ((a * b) ^ 2)
  · have hD : Subgroup.closure ({b, c, (a * b) ^ 2} : Set G) = D a b c := by
      refine le_antisymm ?_ ?_
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl | rfl)
        exacts [H.bD, H.cD, by rw [et]; exact H.tD]
      · rw [Subgroup.closure_le]
        have h4 : b ∈ Subgroup.closure ({b, c, (a * b) ^ 2} : Set G) := Subgroup.subset_closure (by simp)
        have h5 : (a * b) ^ 2 ∈ Subgroup.closure ({b, c, (a * b) ^ 2} : Set G) :=
          Subgroup.subset_closure (by simp)
        rintro x (rfl | rfl | rfl)
        · exact h4
        · exact Subgroup.subset_closure (by simp)
        · have h6 := Subgroup.mul_mem _ h5 h4
          have e6 : (a * b) ^ 2 * b = a * b * a := by rw [et, H.rbb]
          rwa [e6] at h6
    have hr : ((orderOf (a * b * a * b)).primeFactors.erase 2).card ≤ ((orderOf (a * b)).primeFactors.erase 2).card := by
      refine card_le_card (erase_subset_erase _ (Nat.primeFactors_mono ?_ (orderOf_pos _).ne'))
      rw [← et]; exact ⟨2, h2.symm⟩
    have hr' := Nat.pow_le_pow_right (n := 2) (by norm_num) hr
    refine H.ham_of_invert ?_ (et ▸ h3) ?_
    · have h4 := hinv
      rw [et] at h4
      rw [H.ci]; exact h4
    · have hV : (D a b c).index = Fintype.card (Line a b c) := by
        rw [Subgroup.index_eq_card]; exact Nat.card_eq_fintype_card
      rw [hD, et, hV] at hE
      omega
  · have h4 : orderOf ((a * b) ^ 2) = 1 ∨ orderOf ((a * b) ^ 2) = 2 := by omega
    rcases h4 with h4 | h4
    · exact hamilton_power_of_two a b c ha hb hc hab hac hgen (m := 1) (by omega) hN
    · exact hamilton_power_of_two a b c ha hb hc hab hac hgen (m := 2) (by omega) hN

end SquareNormal

#print axioms SquareNormal.hamilton_invert
