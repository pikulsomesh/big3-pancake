import ReflMini.Cases
import ReflMini.Final

/-! The reflection case with `|bc|/|K₀|` equal to 3 or 5, and all odd numbers that are settled. -/

namespace ReflMini

open HardCase PathTheorem CoreLoop
open ReflEvenCore (mem_rot ker_form)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- **Three or five.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its subgroup of rotations,
`(rb)² ∉ K₀`, and `|bc|/|K₀|` is 3 or 5. Then the Cayley graph has a Hamilton cycle.
(The value 1 does not occur.) -/
theorem hamilton_cycle_of_three_or_five {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hm : orderOf (b * c) / Nat.card K₀ = 1 ∨ orderOf (b * c) / Nat.card K₀ = 3 ∨ orderOf (b * c) / Nat.card K₀ = 5) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left I.c2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  have hbci : b * c = (c * b)⁻¹ := by rw [mul_inv_rev, ib, ic]
  have hzz : Subgroup.zpowers (b * c) = Subgroup.zpowers (c * b) := by rw [hbci, Subgroup.zpowers_inv]
  have bD : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cD : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have cbD := mul_mem cD bD
  obtain ⟨m, m0, hn, e⟩ := ker_form (fun x hx => ((hK x).1 hx).1)
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  rw [hn, Nat.mul_div_cancel_left _ hq] at hm
  have hord : orderOf (c * b) = Nat.card K₀ * m := by rw [← hn, hbci, orderOf_inv]
  have hKm : K₀ = Subgroup.zpowers ((c * b) ^ m) := by
    rw [e]
    first
    | rfl
    | (unfold OddOverlap.Ker; rfl)
    | (unfold OddOverlap.Ker; rw [hbci, inv_pow, Subgroup.zpowers_inv])
  clear e
  -- the reflection is `(cb)^i b`
  have xr : χ r = -1 := by
    rcases Int.units_eq_one_or (χ r) with h6 | h6
    · exact absurd (mem_rot H I xa xb xc hr h6) hrot
    · exact h6
  obtain ⟨i, hi⟩ : ∃ i : ℤ, (c * b) ^ i = r * b := by
    have := mem_rot H I xa xb xc (mul_mem hr bD) (by rw [map_mul, xr, xb]; decide)
    rw [hzz] at this
    exact Subgroup.mem_zpowers_iff.1 this
  have hi' : r = (c * b) ^ i * b := by rw [hi, mul_assoc, I.b2, mul_one]
  have hwq : ((c * b) ^ m) ^ (Nat.card K₀ : ℤ) = 1 := by
    rw [zpow_natCast, ← pow_mul, mul_comm, ← hord, pow_orderOf_eq_one]
  -- the facts for the reflection with a small number
  have key : ∀ i' t : ℤ, i = m * t + i' → ∀ ρ, ρ = (c * b) ^ i' * b →
      (ρ * b) ^ m = ((c * b) ^ m) ^ i' ∧ χ ρ = -1 ∧ ρ ∈ Subgroup.closure ({b, c} : Set G) ∧
      ∃ e : ℤ, (a * ρ) ^ 2 = ((c * b) ^ m) ^ e := by
    rintro i' t hit ρ rfl
    have hρD : (c * b) ^ i' * b ∈ Subgroup.closure ({b, c} : Set G) := mul_mem (Subgroup.zpow_mem _ cbD _) bD
    have hχρ : χ ((c * b) ^ i' * b) = -1 := by rw [map_mul, map_zpow, map_mul, xb, xc]; simp
    refine ⟨?_, hχρ, hρD, ?_⟩
    · rw [mul_assoc, I.b2, mul_one, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    · have h4 : ((c * b) ^ m) ^ (-t) ∈ K₀ := by rw [hKm]; exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
      have h5 : (c * b) ^ i' * b = ((c * b) ^ m) ^ (-t) * r := by
        rw [hi', ← mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_add]
        congr 2; rw [hit]; ring
      have h6 : a * ((c * b) ^ i' * b) * a ∈ Subgroup.closure ({b, c} : Set G) := by
        have := mul_mem ((hK _).1 h4).2 har
        rw [h5]
        convert this using 1
        calc a * (((c * b) ^ m) ^ (-t) * r) * a = a * ((c * b) ^ m) ^ (-t) * (1 * (r * a)) := by rw [one_mul]; simp only [mul_assoc]
          _ = _ := by rw [← I.a2]; simp only [mul_assoc]
      set ρ := (c * b) ^ i' * b
      have h7 : (a * ρ) ^ 2 ∈ Subgroup.closure ({b, c} : Set G) := by
        rw [pow_two, ← mul_assoc]; exact mul_mem h6 hρD
      have h8 : (a * ρ) ^ 2 ∈ K₀ := by
        refine (hK _).2 ⟨mem_rot H I xa xb xc h7 (by rw [map_pow, map_mul, xa, hχρ]; decide), ?_⟩
        have : a * (a * ρ) ^ 2 * a = ρ * (a * ρ * a) := by
          rw [pow_two]
          calc a * (a * ρ * (a * ρ)) * a = (a * a) * (ρ * (a * ρ * a)) := by simp only [mul_assoc]
            _ = _ := by rw [I.a2, one_mul]
        rw [this]; exact mul_mem hρD h6
      rw [hKm] at h8
      obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 h8
      exact ⟨e, he.symm⟩
  have i0 : i % m ≠ 0 := fun h => h2 (by
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero h
    rw [← hi, ht, zpow_mul, zpow_natCast, hKm]
    exact Subgroup.pow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _) _)
  have hρ1 : c = (c * b) ^ (1 : ℤ) * b := by rw [zpow_one, mul_assoc, I.b2, mul_one]
  have hρ1' : b * c * b = (c * b) ^ (-1 : ℤ) * b := by rw [zpow_neg_one, ← hbci]
  have hρ2 : c * b * c = (c * b) ^ (2 : ℤ) * b := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two]; simp only [mul_assoc, I.b2, mul_one]
  have hρ2' : b * c * b * c * b = (c * b) ^ (-2 : ℤ) * b := by
    rw [zpow_neg, ← inv_zpow, ← hbci, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_two]; simp only [mul_assoc]
  have conv : ∀ (x : G) (d : ℕ) (e f : ℤ), x = ((c * b) ^ m) ^ e → e = d * f → x = ((c * b) ^ (m * d)) ^ f := by
    rintro x d e f h rfl
    rw [h, pow_mul, zpow_mul, zpow_natCast]
  have shift : ∀ (x : G) (e : ℤ), x = ((c * b) ^ m) ^ e → x = ((c * b) ^ m) ^ (e + Nat.card K₀) := fun x e h => by
    rw [zpow_add, hwq, mul_one]; exact h
  set q := Nat.card K₀ with hqdef
  clear_value q
  rcases hm with rfl | rfl | rfl
  · exact absurd (Int.emod_one i) i0
  · rcases (by omega : i % (3 : ℕ) = 1 ∨ i % (3 : ℕ) = 2) with h | h
    · obtain ⟨k1, k2, k3, e, he⟩ := key 1 (i / 3) (by omega) c hρ1
      rcases Int.emod_two_eq_zero_or_one e with h' | h'
      · exact case_t31a H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) h'
      · exact case_t31b H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) h'
    · obtain ⟨k1, k2, k3, e, he⟩ := key (-1) (i / 3 + 1) (by omega) _ hρ1'
      by_cases ho : ∃ e : ℤ, (a * (b * c * b)) ^ 2 = ((c * b) ^ 3) ^ e ∧ e % 2 = 1
      · obtain ⟨e, he, h'⟩ := ho
        exact case_t32a H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) h'
      have o1 : e % 2 = 0 := by by_contra h'; exact ho ⟨e, he, by omega⟩
      have o2 : q % 2 = 0 := by by_contra h'; exact ho ⟨e + q, shift _ _ he, by omega⟩
      rcases Int.emod_two_eq_zero_or_one (e / 2) with h' | h'
      · exact case_t32c H I xa xb xc h3 hK hKm ⟨q / 2, by omega⟩ rfl k1 k2 k3 (conv _ 2 e (e / 2) he (by push_cast; omega)) h'
      · exact case_t32b H I xa xb xc h3 hK hKm ⟨q / 2, by omega⟩ rfl k1 k2 k3 (conv _ 2 e (e / 2) he (by push_cast; omega)) h'
  · rcases (by omega : i % (5 : ℕ) = 1 ∨ i % (5 : ℕ) = 4 ∨ i % (5 : ℕ) = 2 ∨ i % (5 : ℕ) = 3) with h | h | h | h
    · obtain ⟨k1, k2, k3, e, he⟩ := key 1 (i / 5) (by omega) c hρ1
      by_cases ho : ∃ e : ℤ, (a * c) ^ 2 = ((c * b) ^ 5) ^ e ∧ e % 2 = 1
      · obtain ⟨e, he, h'⟩ := ho
        by_cases h'' : e % 3 = 0
        · exact case_t51b H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) ⟨h', h''⟩
        · exact case_t51a H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) ⟨h', h''⟩
      have o1 : e % 2 = 0 := by by_contra h'; exact ho ⟨e, he, by omega⟩
      have o2 : q % 2 = 0 := by by_contra h'; exact ho ⟨e + q, shift _ _ he, by omega⟩
      by_cases h'' : e % 3 = 0
      · exact case_t51d H I xa xb xc h3 hK hKm ⟨q / 2, by omega⟩ rfl k1 k2 k3
          (conv _ 2 e (e / 2) he (by push_cast; omega)) (by omega)
      · exact case_t51c H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) ⟨o1, h''⟩
    · obtain ⟨k1, k2, k3, e, he⟩ := key (-1) (i / 5 + 1) (by omega) _ hρ1'
      by_cases ho : ∃ e : ℤ, (a * (b * c * b)) ^ 2 = ((c * b) ^ 5) ^ e ∧ e % 2 = 1
      · obtain ⟨e, he, h'⟩ := ho
        exact case_t54a H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring)) h'
      have o1 : e % 2 = 0 := by by_contra h'; exact ho ⟨e, he, by omega⟩
      have o2 : q % 2 = 0 := by by_contra h'; exact ho ⟨e + q, shift _ _ he, by omega⟩
      by_cases ho' : ∃ e : ℤ, (a * (b * c * b)) ^ 2 = ((c * b) ^ 5) ^ e ∧ e % 4 = 2
      · obtain ⟨e, he, h'⟩ := ho'
        exact case_t54b H I xa xb xc h3 hK hKm ⟨q / 2, by omega⟩ rfl k1 k2 k3
          (conv _ 2 e (e / 2) he (by push_cast; omega)) (by omega)
      have o3 : e % 4 = 0 := by by_contra h'; exact ho' ⟨e, he, by omega⟩
      have o4 : q % 4 = 0 := by by_contra h'; exact ho' ⟨e + q, shift _ _ he, by omega⟩
      exact case_t54c H I xa xb xc h3 hK hKm ⟨q / 4, by omega⟩ rfl k1 k2 k3 (conv _ 4 e (e / 4) he (by push_cast; omega))
    · obtain ⟨k1, k2, k3, e, he⟩ := key 2 (i / 5) (by omega) _ hρ2
      exact case_t52 H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring))
    · obtain ⟨k1, k2, k3, e, he⟩ := key (-2) (i / 5 + 1) (by omega) _ hρ2'
      exact case_t53 H I xa xb xc h3 hK hKm ⟨q, by omega⟩ rfl k1 k2 k3 (conv _ 1 e e he (by ring))

end ReflMini
