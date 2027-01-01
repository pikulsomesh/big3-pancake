import ReflCells.Col
import ReflCells.Main
import ReflLow.Alg

/-! Common neighbours: if `|bc|` is odd, `r = (cb)ⁿ b`, and two points on a common hexagon have a common neighbour number
`e`, then `e² ≡ n²` modulo `|bc|`. So there are at most two common neighbours if `n` is not prime to `|bc|`, for most small
orders `|bc|` with two prime divisors. -/

namespace ReflCellsSmall
open ReflCells

set_option linter.unusedSectionVars false

/-- The numbers that can be common neighbours. -/
lemma key_col : ∀ m ∈ ({6, 8, 10, 12} : Finset ℕ), ∀ n < m, 0 < n → ¬ Nat.Coprime n m → (m = 12 → 4 ∣ n) → 2 * n ≠ m →
    ((Finset.range m).filter fun z => z ≠ 0 ∧ ((z + n) % 2 = 1 → z * z % m = n * n % m) ∧
      (∀ u < m, (u * (z + m - n)) % m = n → z + n = m ∨ z + n = 2 * m) ∧
      (∀ u < m, (u * (z + n) + n) % m = 0 → z = n)).card ≤ 2 := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> intro n hn h0 hc h12 h2 <;> revert h2 h12 hc <;> interval_cases n <;> decide +kernel

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open ReflDense (Sol solZ)
open ReflCubic (zp)
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Reflection.Fl a b c D χ r n)
include H xa xb xc E

/-- Two solutions `e`, `f`, where `f` is a multiple of `e - f`, are opposite. -/
lemma sol_opp {e f u : ℤ} (h : Sol (c * b) (a * r) e) (hf : Sol (c * b) (a * r) f)
    (hu : (orderOf (c * b) : ℤ) ∣ u * (e - f) - f) : (orderOf (c * b) : ℤ) ∣ e + f := by
  have xx := E.xx H
  have c1 := (ReflLow.sol_pair xx h hf).zpow_left u
  rw [← zpow_mul, mul_comm] at c1
  have e1 : (c * b) ^ (u * (e - f)) = (c * b) ^ f := (zp H xa xb xc E).2 hu
  rw [e1] at c1
  exact orderOf_dvd_iff_zpow_eq_one.2 (ReflLow.one_of_commute xx (hr_rot H xa xb xc E) hf c1)

/-- **At most two common neighbours** for the orders 6, 8 and 10, if `n` is not prime to the order, and for 12 if `4 ∣ n`. -/
theorem col_two (ho : orderOf (c * b) ∈ ({6, 8, 10, 12} : Finset ℕ)) (hn : ¬ Nat.Coprime n (orderOf (c * b)))
    (h12 : orderOf (c * b) = 12 → 4 ∣ n) : ColCommon a D 2 := by
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ReflLift.col_mono (ReflDense.col_sol H xa xb xc E) ?_
  have hs := sol_nn H xa xb xc E
  have h0 := E.n0
  have hm := E.nm
  have hhalf := E.n2
  have mem : ∀ z ∈ solZ (c * b) (a * r) (orderOf (c * b)), Sol (c * b) (a * r) (z.val : ℤ) := fun z hz =>
    (Finset.mem_filter.1 hz).2
  have lt : ∀ z : ZMod (orderOf (c * b)), z.val < orderOf (c * b) := ZMod.val_lt
  have hcard : (solZ (c * b) (a * r) (orderOf (c * b))).card ≤
      ((Finset.range (orderOf (c * b))).filter fun z => z ≠ 0 ∧
        ((z + n) % 2 = 1 → z * z % orderOf (c * b) = n * n % orderOf (c * b)) ∧
        (∀ u < orderOf (c * b), (u * (z + orderOf (c * b) - n)) % orderOf (c * b) = n → z + n = orderOf (c * b) ∨ z + n = 2 * orderOf (c * b)) ∧
        (∀ u < orderOf (c * b), (u * (z + n) + n) % orderOf (c * b) = 0 → z = n)).card := by
    rw [← Finset.card_image_of_injective _ (ZMod.val_injective (orderOf (c * b)))]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    have h1 := lt z
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 h1, fun h => sol_ne H xa xb xc E (mem z hz) (by rw [h]; simp), fun h => ?_, fun u _ h => ?_, fun u _ h => ?_⟩
    · have h3 : (orderOf (c * b) : ℤ) ∣ ((z.val : ℤ) - n) * (z.val + n) :=
        orderOf_dvd_iff_zpow_eq_one.2 (ReflLow.one_of_odd (E.xx H) (hr_rot H xa xb xc E) (mem z hz) hs
          (Int.odd_iff.2 (by omega)))
      have h2 : (orderOf (c * b) : ℤ) ∣ ((z.val * z.val : ℕ) : ℤ) - ((n * n : ℕ) : ℤ) := by
        push_cast; convert h3 using 1; ring
      exact ((Nat.modEq_iff_dvd.2 h2).symm)
    · have h2 := sol_opp H xa xb xc E (u := u) (mem z hz) hs (by
        have h4 := Nat.mod_add_div (u * (z.val + orderOf (c * b) - n)) (orderOf (c * b))
        rw [h] at h4
        have h5 : ((u * (z.val + orderOf (c * b) - n) : ℕ) : ℤ) = u * ((z.val : ℤ) + orderOf (c * b) - n) := by
          push_cast [Nat.cast_sub (by omega : n ≤ z.val + orderOf (c * b))]; ring
        have h6 := congrArg (fun x : ℕ => (x : ℤ)) h4
        rw [h5] at h6
        push_cast at h6
        refine ⟨((u * (z.val + orderOf (c * b) - n) / orderOf (c * b) : ℕ) : ℤ) - u, ?_⟩
        push_cast
        linear_combination -h6)
      have h3 : orderOf (c * b) ∣ z.val + n := by exact_mod_cast h2
      obtain ⟨q, hq⟩ := h3
      have q2 : q < 2 := by
        by_contra h7
        have := Nat.mul_le_mul_left (orderOf (c * b)) (not_lt.1 h7)
        omega
      interval_cases q
      · omega
      · left; omega
    · have h2 := sol_opp H xa xb xc E (u := u) (mem z hz) (hs.neg (E.xx H)) (by
        have h3 : orderOf (c * b) ∣ u * (z.val + n) + n := Nat.dvd_of_mod_eq_zero h
        have h4 : ((orderOf (c * b) : ℕ) : ℤ) ∣ ((u * (z.val + n) + n : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h3
        push_cast at h4
        convert h4 using 1; ring)
      obtain ⟨q, hq⟩ := h2
      have q1 : q < 1 := by by_contra h7; nlinarith
      have q2 : -1 < q := by by_contra h7; nlinarith
      obtain rfl : q = 0 := by omega
      omega
  refine hcard.trans ?_
  generalize orderOf (c * b) = m at *
  convert key_col m ho n hm h0 hn h12 hhalf

end

end ReflCellsSmall
