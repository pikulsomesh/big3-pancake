import ReflMini.Small
import ReflMini.Table3
import ReflMini.Table5
import ReflMini.Table5b

/-! Three or five neighbours: `D ∩ aDa` contains a reflection `r`, `K₀` is its subgroup of rotations, `(rb)² ∉ K₀`, and
`|bc|/|K₀|` is 3 or 5. Then `G/K₀` has 24 or 120 elements, and `K₀` can be any cyclic group that fits. -/

namespace ReflMini

open HardCase PathTheorem CoreLoop
open ReflEvenCore (mem_rot normal_K normal_sub)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

lemma cop235 {u : ℤ} (i j l : ℕ) (h2 : i = 0 ∨ u % 2 ≠ 0) (h3 : j = 0 ∨ u % 3 ≠ 0) (h5 : l = 0 ∨ u % 5 ≠ 0) :
    IsCoprime u (2 ^ i * 3 ^ j * 5 ^ l) := by
  have key : ∀ q : ℕ, q.Prime → ∀ i : ℕ, (i = 0 ∨ u % q ≠ 0) → IsCoprime u ((q : ℤ) ^ i) := fun q hq i h => by
    rcases h with rfl | h
    · rw [pow_zero]; exact isCoprime_one_right
    · refine IsCoprime.pow_right ?_
      rw [isCoprime_comm]
      exact ((Nat.prime_iff_prime_int.1 hq).coprime_iff_not_dvd).2 fun h' => h (Int.emod_eq_zero_of_dvd h')
  exact ((key 2 Nat.prime_two i (by exact_mod_cast h2)).mul_right (key 3 Nat.prime_three j (by exact_mod_cast h3))).mul_right
    (key 5 Nat.prime_five l (by exact_mod_cast h5))

lemma cop_of {u R p q D : ℤ} (h : p * u + q * R = D) (hu : IsCoprime u D) : IsCoprime u R := by
  have h1 : IsCoprime u (q * R) := by
    have h2 : q * R = D + u * (-p) := by rw [← h]; ring
    rw [h2]; exact IsCoprime.add_mul_left_right hu _
  exact h1.of_mul_right_right

lemma t31a_rel0 : t31a.rel = relOf 3 1 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t31a_ys : ysOk (3 * 1) t31aY = true := by decide +kernel

lemma t31b_rel0 : t31b.rel = relOf 3 1 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t31b_ys : ysOk (3 * 1) t31bY = true := by decide +kernel

lemma t32a_rel0 : t32a.rel = relOf 3 1 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t32a_ys : ysOk (3 * 1) t32aY = true := by decide +kernel

lemma t32b_rel0 : t32b.rel = relOf 3 2 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t32b_ys : ysOk (3 * 2) t32bY = true := by decide +kernel

lemma t32c_rel0 : t32c.rel = relOf 3 2 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t32c_ys : ysOk (3 * 2) t32cY = true := by decide +kernel

lemma t51a_rel0 : t51a.rel = relOf 5 1 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t51a_ys : ysOk (5 * 1) t51aY = true := by decide +kernel

lemma t51b_rel0 : t51b.rel = relOf 5 1 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t51b_ys : ysOk (5 * 1) t51bY = true := by decide +kernel

lemma t51c_rel0 : t51c.rel = relOf 5 1 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t51c_ys : ysOk (5 * 1) t51cY = true := by decide +kernel

lemma t51d_rel0 : t51d.rel = relOf 5 2 (1) (0) [2, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t51d_ys : ysOk (5 * 2) t51dY = true := by decide +kernel

lemma t52_rel0 : t52.rel = relOf 5 1 (2) (-1) [2, 3, 1, 3, 1, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t52_ys : ysOk (5 * 1) t52Y = true := by decide +kernel

lemma t53_rel0 : t53.rel = relOf 5 1 (-2) (1) [2, 3, 1, 3] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t53_ys : ysOk (5 * 1) t53Y = true := by decide +kernel

lemma t54a_rel0 : t54a.rel = relOf 5 1 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t54a_ys : ysOk (5 * 1) t54aY = true := by decide +kernel

lemma t54b_rel0 : t54b.rel = relOf 5 2 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t54b_ys : ysOk (5 * 2) t54bY = true := by decide +kernel

lemma t54c_rel0 : t54c.rel = relOf 5 4 (-1) (0) [2, 1, 3, 1] := by decide +kernel
set_option maxRecDepth 100000 in
lemma t54c_ys : ysOk (5 * 4) t54cY = true := by decide +kernel

section
variable {G : Type u} [Group G] {a b c r : G} [Fintype G] [DecidableEq G] {χ : G →* ℤˣ}
  (H : Pts a b c (Subgroup.closure {b, c})) (I : Invs a b c)
  (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (h3 : (a * b) ^ 3 = 1) {K₀ : Subgroup G}
  (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
include H I xa xb xc h3 hK

lemma case_t31a (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 3)) (hmd : 3 * 1 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 3 = ((c * b) ^ 3) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (3 * 1)) ^ f) (hc : f % 2 = 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t31a_rel0 t31a_good t31a_shape t31a_free
    (ys := t31aY) t31a_ys t31a_last (by decide +kernel) t31a_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := 6) (q := -1) (D := 2 ^ 1 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t31b (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 3)) (hmd : 3 * 1 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 3 = ((c * b) ^ 3) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (3 * 1)) ^ f) (hc : f % 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t31b_rel0 t31b_good t31b_shape t31b_free
    (ys := t31bY) t31b_ys t31b_last (by decide +kernel) t31b_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := 2) (q := -1) (D := 2 ^ 2 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t32a (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 3)) (hmd : 3 * 1 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 3 = ((c * b) ^ 3) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (3 * 1)) ^ f) (hc : f % 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t32a_rel0 t32a_good t32a_shape t32a_free
    (ys := t32aY) t32a_ys t32a_last (by decide +kernel) t32a_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := -6) (q := -1) (D := 2 ^ 3 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t32b (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 3)) (hmd : 3 * 2 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 3 = ((c * b) ^ 3) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (3 * 2)) ^ f) (hc : f % 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t32b_rel0 t32b_good t32b_shape t32b_free
    (ys := t32bY) t32b_ys t32b_last (by decide +kernel) t32b_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := 6) (q := -1) (D := 2 ^ 1 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t32c (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 3)) (hmd : 3 * 2 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 3 = ((c * b) ^ 3) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (3 * 2)) ^ f) (hc : f % 2 = 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t32c_rel0 t32c_good t32c_shape t32c_free
    (ys := t32cY) t32c_ys t32c_last (by decide +kernel) t32c_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := -6) (q := -1) (D := 2 ^ 3 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t51a (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) (hc : f % 2 = 1 ∧ f % 3 ≠ 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t51a_rel0 t51a_good t51a_shape t51a_free
    (ys := t51aY) t51a_ys t51a_last (by decide +kernel) t51a_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := 30) (q := -5) (D := 2 ^ 2 * 3 ^ 1 * 5 ^ 2) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t51b (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) (hc : f % 2 = 1 ∧ f % 3 = 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t51b_rel0 t51b_good t51b_shape t51b_free
    (ys := t51bY) t51b_ys t51b_last (by decide +kernel) t51b_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := -30) (q := -13) (D := 2 ^ 4 * 3 ^ 2 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t51c (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) (hc : f % 2 = 0 ∧ f % 3 ≠ 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t51c_rel0 t51c_good t51c_shape t51c_free
    (ys := t51cY) t51c_ys t51c_last (by decide +kernel) t51c_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := 30) (q := 23) (D := 2 ^ 1 * 3 ^ 1 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t51d (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 2 ∣ orderOf (c * b)) (hr : r = c)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 2)) ^ f) (hc : f % 3 = 0) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 1) (v := 0) (cr := [2, 3]) hKm hmd ?_ xr rD rb ?_ hz t51d_rel0 t51d_good t51d_shape t51d_free
    (ys := t51dY) t51d_ys t51d_last (by decide +kernel) t51d_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [I.c2]
  · exact cop_of (p := 30) (q := -28) (D := 2 ^ 1 * 3 ^ 4 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t52 (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = c * b * c)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (2 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := 2) (v := -1) (cr := [2, 3, 1, 3, 1, 3]) hKm hmd ?_ xr rD rb ?_ hz t52_rel0 t52_good t52_shape t52_free
    (ys := t52Y) t52_ys t52_last (by decide +kernel) t52_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    rw [zpow_neg_one, eq_inv_iff_mul_eq_one]; simp only [pow_succ, pow_zero, one_mul, mul_one, ev_cons, ev_nil, Matrix.cons_val_one, Matrix.cons_val, mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := 1) (q := 0) (D := 2 ^ 0 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t53 (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = b * c * b * c * b)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (-2 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -2) (v := 1) (cr := [2, 3, 1, 3]) hKm hmd ?_ xr rD rb ?_ hz t53_rel0 t53_good t53_shape t53_free
    (ys := t53Y) t53_ys t53_last (by decide +kernel) t53_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    rw [zpow_one]; simp only [pow_succ, pow_zero, one_mul, mul_one, ev_cons, ev_nil, Matrix.cons_val_one, Matrix.cons_val, mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := 1) (q := 0) (D := 2 ^ 0 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t54a (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 1 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 1)) ^ f) (hc : f % 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t54a_rel0 t54a_good t54a_shape t54a_free
    (ys := t54aY) t54a_ys t54a_last (by decide +kernel) t54a_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := 30) (q := 27) (D := 2 ^ 3 * 3 ^ 1 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t54b (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 2 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 2)) ^ f) (hc : f % 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t54b_rel0 t54b_good t54b_shape t54b_free
    (ys := t54bY) t54b_ys t54b_last (by decide +kernel) t54b_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := -30) (q := -9) (D := 2 ^ 1 * 3 ^ 1 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

lemma case_t54c (hKm : K₀ = Subgroup.zpowers ((c * b) ^ 5)) (hmd : 5 * 4 ∣ orderOf (c * b)) (hr : r = b * c * b)
    (rb : (r * b) ^ 5 = ((c * b) ^ 5) ^ (-1 : ℤ)) (xr : χ r = -1) (rD : r ∈ Subgroup.closure {b, c}) {f : ℤ}
    (hz : (a * r) ^ 2 = ((c * b) ^ (5 * 4)) ^ f) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have cb' : ∀ y, c * (c * y) = y := fun y => by rw [← mul_assoc, I.c2, one_mul]
  have bb' : ∀ y, b * (b * y) = y := fun y => by rw [← mul_assoc, I.b2, one_mul]
  refine of_table H I xa xb xc h3 hK (k := -1) (v := 0) (cr := [2, 1, 3, 1]) hKm hmd ?_ xr rD rb ?_ hz t54c_rel0 t54c_good t54c_shape t54c_free
    (ys := t54cY) t54c_ys t54c_last (by decide +kernel) t54c_rel ?_
  · rw [hr]; simp only [mul_assoc, cb', bb', I.b2, I.c2]
  · rw [hr]
    simp [mul_assoc, cb', bb', I.b2, I.c2]
  · exact cop_of (p := 1) (q := -1) (D := 2 ^ 0 * 3 ^ 0 * 5 ^ 0) (by ring) (cop235 _ _ _ (by omega) (by omega) (by omega))

end

end ReflMini
