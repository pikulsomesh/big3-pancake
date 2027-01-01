import ReflCells.Main
import ReflLow.Alg

/-! Common neighbours: if `|bc|` is odd, `r = (cb)ⁿ b`, and two points on a common hexagon have a common neighbour number
`e`, then `e² ≡ n²` modulo `|bc|`. So there are at most two common neighbours if `n` is not prime to `|bc|`, for most small
orders `|bc|` with two prime divisors. -/

namespace ReflCells

set_option linter.unusedSectionVars false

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

lemma hr_rot : ∀ z w : ℤ, a * r * (c * b) ^ z * (a * r) = (c * b) ^ w → (c * b) ^ z = 1 := fun z w h => by
  have h1 := E.conj_a H z
  rw [h] at h1
  have h2 := E.rot H xa xb xc (-z) (by
    rw [← h1]; exact Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.c_mem H.b_mem) _)
  rwa [zpow_neg, inv_eq_one] at h2

lemma sol_cg {e f : ℤ} (h : Sol (c * b) (a * r) e) (hd : (orderOf (c * b) : ℤ) ∣ f - e) : Sol (c * b) (a * r) f := by
  have e1 : (c * b) ^ f = (c * b) ^ e := (zp H xa xb xc E).2 hd
  have e2 : (c * b) ^ (-f) = (c * b) ^ (-e) := by rw [zpow_neg, zpow_neg, e1]
  unfold ReflDense.Sol at h ⊢
  rw [e1, e2]; exact h

/-- `n` is a solution. -/
lemma sol_nn : Sol (c * b) (a * r) n := by
  have h := ReflCubic.nb_n H xa xb xc E 1
  rw [ReflCubic.pt_zero H xa xb xc E, ReflCubic.pt, one_mul, one_mul] at h
  have h4 := E.tri H xa xb xc (u := (1 : G)) (e := n) (by rw [one_mul, one_mul]; exact h)
  exact h4

/-- **The squares.** -/
lemma sol_sq (ho : Odd (orderOf (c * b))) {e f : ℤ} (h : Sol (c * b) (a * r) e) (hf : Sol (c * b) (a * r) f) :
    (orderOf (c * b) : ℤ) ∣ (e - f) * (e + f) := by
  have xx := E.xx H
  have key : ∀ e, Sol (c * b) (a * r) e → Odd (e + f) → (orderOf (c * b) : ℤ) ∣ (e - f) * (e + f) := fun e h o =>
    orderOf_dvd_iff_zpow_eq_one.2 (ReflLow.one_of_odd xx (hr_rot H xa xb xc E) h hf o)
  rcases Int.even_or_odd (e + f) with o | o
  · have h1 := key (e + orderOf (c * b)) (sol_cg H xa xb xc E h ⟨1, by ring⟩) (by
      have h2 : Odd (orderOf (c * b) : ℤ) := by exact_mod_cast ho
      have := o.add_odd h2
      rwa [show e + f + (orderOf (c * b) : ℤ) = e + orderOf (c * b) + f by ring] at this)
    have h2 : (e - f) * (e + f) = (e + orderOf (c * b) - f) * (e + orderOf (c * b) + f) -
        orderOf (c * b) * (2 * e + orderOf (c * b)) := by ring
    rw [h2]; exact dvd_sub h1 (dvd_mul_right _ _)
  · exact key e h o

/-- The number 0 is no solution. -/
lemma sol_ne {e : ℤ} (h : Sol (c * b) (a * r) e) : ¬ (orderOf (c * b) : ℤ) ∣ e := by
  intro hd
  have h1 := sol_cg H xa xb xc E h (f := 0) (by rw [zero_sub]; exact (dvd_neg).2 hd)
  unfold Sol at h1
  simp only [zpow_zero, mul_one, neg_zero, one_mul] at h1
  have h2 : a * r = 1 := by have xx := E.xx H; simp_all
  have h3 : a = r := by
    have := congrArg (· * r) h2
    simp only [mul_assoc, E.sq, mul_one, one_mul] at this
    exact this
  exact H.a_notMem (h3 ▸ E.mem)

/-- For order 45 and `9 ∣ f`, solutions that differ by a multiple of 15 are equal. -/
lemma sol_fifteen (h45 : orderOf (c * b) = 45) {f j : ℤ} (hf : Sol (c * b) (a * r) f) (h9 : 9 ∣ f)
    (h : Sol (c * b) (a * r) (f + 15 * j)) : 3 ∣ j := by
  have xx := E.xx H
  have hrr := hr_rot H xa xb xc E
  by_contra h3
  obtain ⟨t, rfl⟩ := h9
  have h5 : ¬ 5 ∣ t := fun ⟨q, hq⟩ => sol_ne H xa xb xc E hf (by rw [h45]; exact ⟨q, by rw [hq]; push_cast; ring⟩)
  have c1 := ReflLow.sol_pair xx h hf
  rw [show 9 * t + 15 * j - 9 * t = 15 * j by ring, show 9 * t + 15 * j + 9 * t = 3 * (6 * t + 5 * j) by ring] at c1
  -- a multiple of the second exponent
  have hco : IsCoprime (6 * t + 5 * j) 15 := by
    have a1 : IsCoprime (6 * t + 5 * j) 3 := ((Int.prime_three.coprime_iff_not_dvd).2 (by omega)).symm
    have a2 : IsCoprime (6 * t + 5 * j) 5 := (((Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (5 : ℤ).natAbs)).coprime_iff_not_dvd).2 (by omega)).symm
    have := a1.mul_right a2
    norm_num at this; exact this
  obtain ⟨u, v, huv⟩ := hco
  have ov : (a * r * (c * b) * (a * r)) ^ (45 : ℤ) = 1 := by
    rw [← ReflDense.conj_pow xx, show ((45 : ℤ)) = ((orderOf (c * b) : ℕ) : ℤ) by rw [h45]; rfl, zpow_natCast,
      pow_orderOf_eq_one, mul_one, xx]
  have c2 : Commute ((c * b) ^ (15 * j)) ((a * r * (c * b) * (a * r)) ^ (9 * t)) := by
    have := c1.zpow_right (3 * t * u)
    rw [← zpow_mul] at this
    have e1 : 9 * t = 3 * (6 * t + 5 * j) * (3 * t * u) + 45 * (3 * t * v) := by linear_combination (-9 * t) * huv
    rw [e1, zpow_add, zpow_mul _ 45, ov, one_zpow, mul_one]; exact this
  -- conjugate by `ar`
  have c3 : Commute ((c * b) ^ (9 * t)) ((a * r * (c * b) * (a * r)) ^ (15 * j)) := by
    have cj : ∀ z : ℤ, a * r * (a * r * (c * b) * (a * r)) ^ z * (a * r) = (c * b) ^ z := fun z => by
      rw [← ReflDense.conj_pow xx]
      calc _ = (a * r * (a * r)) * (c * b) ^ z * (a * r * (a * r)) := by simp only [mul_assoc]
        _ = _ := by rw [xx, one_mul, mul_one]
    rw [Commute, SemiconjBy, ← cj (9 * t), ← ReflDense.conj_pow xx (15 * j)]
    have := congrArg (fun y => a * r * y * (a * r)) c2.eq
    have sp : ∀ y z : G, a * r * y * (a * r) * (a * r * z * (a * r)) = a * r * (y * z) * (a * r) := fun y z => by
      calc _ = a * r * y * (a * r * (a * r)) * z * (a * r) := by simp only [mul_assoc]
        _ = _ := by rw [xx]; simp only [mul_assoc, one_mul]
    rw [sp, sp]; exact this.symm
  have c4 := ReflLow.one_of_commute xx hrr hf c3
  have c5 := orderOf_dvd_iff_zpow_eq_one.2 c4
  rw [h45] at c5
  omega

/-- **At most two common neighbours.** -/
theorem col_two (ho : orderOf (c * b) ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ)) (hn : ¬ Nat.Coprime n (orderOf (c * b)))
    (h45 : orderOf (c * b) = 45 → 5 ∣ n ∨ 9 ∣ n) : ColCommon a D 2 := by
  have hodd : Odd (orderOf (c * b)) := by
    have : ∀ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ), Odd m := by decide
    exact this _ ho
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ReflLift.col_mono (ReflDense.col_sol H xa xb xc E) ?_
  have hs := sol_nn H xa xb xc E
  have h0 := E.n0
  have hm := E.nm
  have mem : ∀ z ∈ solZ (c * b) (a * r) (orderOf (c * b)), Sol (c * b) (a * r) (z.val : ℤ) := fun z hz =>
    (Finset.mem_filter.1 hz).2
  have lt : ∀ z : ZMod (orderOf (c * b)), z.val < orderOf (c * b) := ZMod.val_lt
  have nz : ∀ z ∈ solZ (c * b) (a * r) (orderOf (c * b)), z.val ≠ 0 := fun z hz h =>
    sol_ne H xa xb xc E (mem z hz) (by rw [h]; simp)
  have sq : ∀ z ∈ solZ (c * b) (a * r) (orderOf (c * b)), z.val * z.val % orderOf (c * b) = n * n % orderOf (c * b) := by
    intro z hz
    have h1 := sol_sq H xa xb xc E hodd (mem z hz) hs
    have h2 : (orderOf (c * b) : ℤ) ∣ ((z.val * z.val : ℕ) : ℤ) - ((n * n : ℕ) : ℤ) := by
      push_cast; convert h1 using 1; ring
    exact ((Nat.modEq_iff_dvd.2 h2).symm)
  have hcard : (solZ (c * b) (a * r) (orderOf (c * b))).card ≤
      ((Finset.range (orderOf (c * b))).filter fun z => z ≠ 0 ∧ z * z % orderOf (c * b) = n * n % orderOf (c * b) ∧
        (orderOf (c * b) = 45 → 9 ∣ n → z % 15 = n % 15 → z = n) ∧
        (orderOf (c * b) = 45 → 9 ∣ n → (z + n) % 15 = 0 → z + n = 45)).card := by
    rw [← Finset.card_image_of_injective _ (ZMod.val_injective (orderOf (c * b)))]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt z), nz z hz, sq z hz, fun h h9 h15 => ?_, fun h h9 h15 => ?_⟩
    · have h1 := lt z
      have h2 := sol_fifteen H xa xb xc E h hs (by exact_mod_cast h9) (j := ((z.val : ℤ) - n) / 15) (by
        rw [show (n : ℤ) + 15 * (((z.val : ℤ) - n) / 15) = z.val by omega]; exact mem z hz)
      omega
    · have h1 := lt z
      have h2 := sol_fifteen H xa xb xc E h (hs.neg (E.xx H)) (by rw [dvd_neg]; exact_mod_cast h9)
        (j := ((z.val : ℤ) + n) / 15) (by
        rw [show -(n : ℤ) + 15 * (((z.val : ℤ) + n) / 15) = z.val by omega]; exact mem z hz)
      have := nz z hz
      omega
  refine hcard.trans ?_
  generalize orderOf (c * b) = m at *
  have key : ∀ m ∈ ({9, 15, 21, 33, 35, 39, 45} : Finset ℕ), ∀ n < m, 0 < n → ¬ Nat.Coprime n m → (m = 45 → 5 ∣ n ∨ 9 ∣ n) →
      ((Finset.range m).filter fun z => z ≠ 0 ∧ z * z % m = n * n % m ∧
        (m = 45 → 9 ∣ n → z % 15 = n % 15 → z = n) ∧ (m = 45 → 9 ∣ n → (z + n) % 15 = 0 → z + n = 45)).card ≤ 2 := by
    decide +kernel
  convert key m ho n hm h0 hn h45

end

end ReflCells
