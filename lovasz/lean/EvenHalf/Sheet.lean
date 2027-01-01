import EvenHalf.Sum
import OddOverlap.Quot
import ReflEvenCore.Quot

/-! A Hamilton cycle of `G/⟨ζ⟩`, `ζ` a power of `bc` of order 3, that leaves out the `c`-edges exactly on
`D`. If the number of points is divisible by 3, its preimage in `G` is one cycle.

If it is not, the preimage has three cycles, which `ζ` permutes. They are numbered by a function `f` with
values modulo 3 and `f (ζx) = f x + 1`. Differences of `f` along an edge depend only on the image in the
quotient, and their sums over the circles of the points and over the hexagons contradict each other. -/

namespace EvenHalf

open HardCase PathTheorem CoreLoop Finset
open OddOverlap (pull pull_valid pull_iff pull_ker pull_same reach_mul)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}

/-- The numbering of the three cycles. -/
lemma exists_sheet (I : Invs a b c) (Iq : Invs (π a) (π b) (π c)) {cq : Q → Q}
    (h0 : Valid (π a) (π b) (π c) cq) (h1 : ∀ q, (fac (π a) (π b) (π c) cq).Reachable 1 q) {ζ : G}
    (z3 : ζ ^ 3 = 1) (hk : π.ker = Subgroup.zpowers ζ)
    (hn : ¬ (fac a b c (pull π a b c cq)).Reachable 1 ζ) :
    ∃ f : G → ZMod 3, (∀ x y, (fac a b c (pull π a b c cq)).Reachable x y → f x = f y) ∧
      ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i := by
  set F := fac a b c (pull π a b c cq) with hF
  have tr : ∀ (i : ℤ) {x y}, F.Reachable x y → F.Reachable (ζ ^ i * x) (ζ ^ i * y) := fun i x y h =>
    reach_mul (pull_ker (by rw [← MonoidHom.mem_ker, hk]; exact Subgroup.zpow_mem_zpowers _ _)) h
  have ex : ∀ x, ∃ i : ℤ, F.Reachable (ζ ^ i) x := by
    intro x
    obtain ⟨κ, h2, h3⟩ := pull_same (x := 1) (y := x) Iq h0 I (by rw [map_one]; exact h1 _)
    rw [hk] at h2
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 h2
    exact ⟨i, by rwa [mul_one] at h3⟩
  have zz : ∀ i : ℤ, ζ ^ (3 * i) = 1 := fun i => by
    rw [zpow_mul, show ζ ^ (3 : ℤ) = 1 by exact_mod_cast z3, one_zpow]
  have un : ∀ {i j : ℤ}, F.Reachable (ζ ^ i) (ζ ^ j) → (i : ZMod 3) = j := by
    intro i j h
    have h2 := tr (-i) h
    rw [← zpow_add, ← zpow_add, neg_add_cancel, zpow_zero] at h2
    by_contra hne
    have hne' : ¬ (3 : ℤ) ∣ j - i := fun h3 => hne ((ZMod.intCast_eq_intCast_iff_dvd_sub i j 3).2 h3)
    obtain ⟨q, hq | hq⟩ : ∃ q, -i + j = 3 * q + 1 ∨ -i + j = 3 * q + 2 :=
      ⟨(-i + j) / 3, by omega⟩
    · rw [hq, zpow_add, zz, one_mul, zpow_one] at h2
      exact hn h2
    · rw [hq, zpow_add, zz, one_mul] at h2
      have h3 := tr 2 h2
      rw [mul_one, ← zpow_add, show (2 : ℤ) + 2 = 3 * 1 + 1 by norm_num, zpow_add, zz, one_mul, zpow_one] at h3
      exact hn (h2.trans h3)
  have val : ∀ {i : ℤ} {x}, F.Reachable (ζ ^ i) x → (((ex x).choose : ℤ) : ZMod 3) = i := fun {i x} h =>
    un ((ex x).choose_spec.trans h.symm)
  refine ⟨fun x => (((ex x).choose : ℤ) : ZMod 3), fun x y h => ?_, fun i x => ?_⟩
  · exact val ((ex y).choose_spec.trans h.symm)
  · have h2 := tr i (ex x).choose_spec
    rw [← zpow_add] at h2
    have h3 := val h2
    push_cast at h3 ⊢
    rw [h3, add_comm]

section
variable {χq : Q →* ℤˣ}

/-- The difference of `f` along a right multiplication, as a function on the quotient. -/
noncomputable def dif (hπ : Function.Surjective π) (f : G → ZMod 3) (t : G) (y : Q) : ZMod 3 :=
  f (Function.surjInv hπ y * t) - f (Function.surjInv hπ y)

lemma dif_eq (hπ : Function.Surjective π) {f : G → ZMod 3} {ζ : G} (hk : π.ker = Subgroup.zpowers ζ)
    (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (t x : G) : dif hπ f t (π x) = f (x * t) - f x := by
  have h1 : x * (Function.surjInv hπ (π x))⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hπ, mul_inv_cancel]
  rw [hk] at h1
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 h1
  have hx : x = ζ ^ i * Function.surjInv hπ (π x) := by rw [hi, inv_mul_cancel_right]
  have e1 := hf i (Function.surjInv hπ (π x))
  have e2 := hf i (Function.surjInv hπ (π x) * t)
  rw [← mul_assoc, ← hx] at e2
  rw [← hx] at e1
  unfold dif
  rw [e1, e2]; ring

lemma dif_sum (hπ : Function.Surjective π) {f : G → ZMod 3} {ζ : G} (hk : π.ker = Subgroup.zpowers ζ)
    (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (t x : G) (k : ℕ) :
    ∑ i ∈ range k, dif hπ f t (π x * π t ^ i) = f (x * t ^ k) - f x := by
  have h := sum_range_sub (fun i => f (x * t ^ i)) k
  simp only [pow_zero, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun i _ => ?_
  rw [← map_pow, ← map_mul, dif_eq hπ hk hf, mul_assoc, ← pow_succ]

/-- The contradiction. -/
lemma no_sheet [Fintype Q] (H : Pts a b c D) (I : Invs a b c) (hπ : Function.Surjective π)
    (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π)) (hKD : π.ker ≤ D)
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1) {cq : Q → Q}
    (h0 : Valid (π a) (π b) (π c) cq) (hc : ∀ q, cq q = π c ↔ q ∈ D.map π) {ζ : G}
    (hk : π.ker = Subgroup.zpowers ζ) (hζ : (c * b) ^ orderOf (π c * π b) = ζ)
    (hodd : ∀ x, χq (π x) = -1 → x * ζ = ζ⁻¹ * x) (hv : 3 ∣ Nat.card (G ⧸ D)) {f : G → ZMod 3}
    (hF : ∀ x y, (fac a b c (pull π a b c cq)).Reachable x y → f x = f y)
    (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) : False := by
  have hcq := Hq.c_mem
  have hbq := Hq.b_mem
  -- `f` is constant along the edges of the preimage
  have st : ∀ (x s : G), (s = a ∨ s = b ∨ s = c) → cq (π x) ≠ π s → f (x * s) = f x := fun x s hs h =>
    (hF _ _ (I.adj (pull_valid Iq h0) hs x fun h' =>
      h ((pull_iff Iq h0 I hs x).1 h'.symm)).reachable).symm
  -- the circles
  set k := orderOf (π c * π b) with hkdef
  have k0 : 0 < k := orderOf_pos _
  have hs : orderOf (π (c * b)) = k := by rw [map_mul]
  have circ : ∀ y, χq y = -1 → ∑ i ∈ range (orderOf (π (c * b))), dif hπ f (c * b) (y * π (c * b) ^ i) =
      (-1 : ZMod 3) := by
    intro y hy
    obtain ⟨x, rfl⟩ := hπ y
    rw [hs, dif_sum hπ hk hf, hζ, hodd x hy, show ζ⁻¹ = ζ ^ (-1 : ℤ) by simp, hf]
    push_cast; ring
  have χs : ∀ y, χq (y * π (c * b)) = χq y := fun y => by simp [yb, yc]
  have sD : ∀ y, y ∈ D.map π → y * π (c * b) ∈ D.map π := fun y hy =>
    mul_mem hy (by rw [map_mul]; exact mul_mem hcq hbq)
  have cardD : Nat.card (D.map π) = 2 * k := by
    rw [Hq.D_eq, card_dihedral Iq, hkdef, ← orderOf_inv (π c * π b), mul_inv_rev,
      inv_eq_of_mul_eq_one_left Iq.b2, inv_eq_of_mul_eq_one_left Iq.c2]
  -- all circles
  have E1 : ∑ y ∈ univ.filter (fun y => χq y = -1), dif hπ f (c * b) y = 0 := by
    obtain ⟨N, hN, h⟩ := orbit_sum (M := ZMod 3) (π (c * b)) (fun y => χq y = -1) fun y hy => by
      rw [χs, hy]
    rw [h _ _ circ]
    have h1 := card_half yc Iq.c2 (fun _ => True) fun _ _ => trivial
    simp only [true_and, filter_true] at h1
    rw [← hN, card_univ, ← Nat.card_eq_fintype_card, Subgroup.card_eq_card_quotient_mul_card_subgroup (D.map π),
      cardD, hs] at h1
    have h2 : Nat.card (Q ⧸ D.map π) = N := by
      refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos two_pos k0) (h1.trans (by ring))
    have h3 : Nat.card (Q ⧸ D.map π) = Nat.card (G ⧸ D) := by
      change (D.map π).index = D.index
      exact Subgroup.index_map_eq _ hπ hKD
    rw [← h2, h3]
    obtain ⟨j, hj⟩ := hv
    rw [hj, nsmul_eq_mul]; push_cast
    rw [show ((3 : ZMod 3)) = 0 from rfl, zero_mul, zero_mul]
  -- the circle of `D`
  have E2 : ∑ y ∈ univ.filter (fun y => y ∈ D.map π ∧ χq y = -1), dif hπ f (c * b) y = -1 := by
    obtain ⟨N, hN, h⟩ := orbit_sum (M := ZMod 3) (π (c * b)) (fun y => y ∈ D.map π ∧ χq y = -1)
      fun y hy => ⟨sD y hy.1, by rw [χs, hy.2]⟩
    rw [h _ _ fun y hy => circ y hy.2]
    have h1 := card_half yc Iq.c2 (fun y => y ∈ D.map π) fun y hy => mul_mem hy hcq
    rw [← hN, hs] at h1
    have h2 : (univ.filter fun y => y ∈ D.map π).card = 2 * k := by
      rw [← cardD, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h3 : 1 = N := Nat.eq_of_mul_eq_mul_right (Nat.mul_pos two_pos k0) (by linarith)
    rw [← h3, one_nsmul]
  have E3 := sum_filter_add_sum_filter_not (univ.filter fun y => χq y = -1) (fun y => y ∈ D.map π)
    (dif hπ f (c * b))
  rw [filter_filter, filter_filter, E1, filter_congr (q := fun y => y ∈ D.map π ∧ χq y = -1)
    fun _ _ => and_comm, E2] at E3
  -- outside `D` the `c`-edges are used
  have E4 : ∑ y ∈ univ.filter (fun y => χq y = -1 ∧ y ∉ D.map π), dif hπ f (c * b) y =
      ∑ y ∈ univ.filter (fun y => χq y = 1), if y ∈ D.map π then 0 else dif hπ f b y := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun y => χq y = 1) (fun y => y ∈ D.map π),
      sum_eq_zero fun y hy => ite_eq_left (mem_filter.1 hy).2, zero_add, filter_filter]
    refine sum_bij (fun y _ => y * π c) ?_ (fun _ _ _ _ h => mul_right_cancel h) ?_ ?_
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      exact ⟨by rw [map_mul, hy.1, yc]; decide, fun h => hy.2 ((Subgroup.mul_mem_cancel_right _ hcq).1 h)⟩
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine ⟨y * π c, ?_, by rw [mul_assoc, Iq.c2, mul_one]⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨by rw [map_mul, hy.1, yc]; decide, fun h => hy.2 ((Subgroup.mul_mem_cancel_right _ hcq).1 h)⟩
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      obtain ⟨x, rfl⟩ := hπ y
      rw [ite_eq_right fun h => hy.2 ((Subgroup.mul_mem_cancel_right _ hcq).1 h), ← map_mul,
        dif_eq hπ hk hf, dif_eq hπ hk hf, st x c (by simp) fun h => hy.2 ((hc _).1 h), mul_assoc]
  -- the hexagons
  have cqD : ∀ {y}, y ∈ D.map π → cq y = π c := fun h => (hc _).2 h
  have E5 : ∑ y ∈ univ.filter (fun y => χq y = 1), (if y ∈ D.map π then 0 else dif hπ f b y) =
      ∑ y ∈ univ.filter (fun y => χq y = 1 ∧ cq y ≠ π a), dif hπ f (b * a) y := by
    rw [← filter_filter, sum_filter (s := univ.filter fun y => χq y = 1)]
    refine sum_congr rfl fun y _ => ?_
    obtain ⟨x, rfl⟩ := hπ y
    rw [dif_eq hπ hk hf, dif_eq hπ hk hf, ← mul_assoc]
    by_cases h : π x ∈ D.map π
    · have h1 := cqD h
      have h2 : cq (π (x * b)) = π c := cqD (by rw [map_mul]; exact mul_mem h hbq)
      rw [ite_eq_left h, ite_eq_left (by rw [h1]; exact Iq.ac.symm),
        st (x * b) a (by simp) (by rw [h2]; exact Iq.ac.symm),
        st x b (by simp) (by rw [h1]; exact Iq.bc.symm), sub_self]
    · rw [ite_eq_right h]
      rcases (h0 (π x)).1 with h1 | h1 | h1
      · rw [ite_eq_right (not_not.2 h1), st x b (by simp) (by rw [h1]; exact Iq.ab), sub_self]
      · have h2 := (h0 (π x)).2
        rw [h1, ← map_mul] at h2
        rw [ite_eq_left (by rw [h1]; exact Iq.ab.symm),
          st (x * b) a (by simp) (by rw [h2]; exact Iq.ab.symm)]
      · exact absurd ((hc _).1 h1) h
  -- the elements on hexagons that are not untouched
  have ia : ∀ y, cq y ≠ π a → cq (y * π a) ≠ π a := fun y h h1 => h (by
    have h2 := (h0 (y * π a)).2
    rwa [h1, mul_assoc, Iq.a2, mul_one] at h2)
  have ib : ∀ y, cq y ≠ π a → cq (y * π b) ≠ π a := fun y h => by
    rcases (h0 y).1 with h1 | h1 | h1
    · exact absurd h1 h
    · have h2 := (h0 y).2
      rw [h1] at h2; rw [h2]; exact Iq.ab.symm
    · rw [cqD (mul_mem ((hc _).1 h1) hbq)]; exact Iq.ac.symm
  have ba3 : (b * a) ^ 3 = 1 := by
    have h1 : (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h1, ← H.braid, show a * b * a * (a * b * a) = a * b * (a * a) * b * a by simp only [mul_assoc], I.a2,
      mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  have hord : orderOf (π (b * a)) = 3 := by
    refine orderOf_eq_prime (by rw [← map_pow, ba3, map_one]) fun h => H.a_notMem ?_
    have h1 := mul_mem H.b_mem (hKD (MonoidHom.mem_ker.2 h))
    rwa [← mul_assoc, I.b2, one_mul] at h1
  have E6 : ∑ y ∈ univ.filter (fun y => χq y = 1 ∧ cq y ≠ π a), dif hπ f (b * a) y = 0 := by
    obtain ⟨N, -, h⟩ := orbit_sum (M := ZMod 3) (π (b * a)) (fun y => χq y = 1 ∧ cq y ≠ π a) fun y hy =>
      ⟨by rw [map_mul, hy.1, map_mul, map_mul, ya, yb]; decide, by
        rw [map_mul, ← mul_assoc]; exact ia _ (ib _ hy.2)⟩
    rw [h _ 0 fun y _ => ?_, smul_zero]
    obtain ⟨x, rfl⟩ := hπ y
    rw [hord, dif_sum hπ hk hf, ba3, mul_one, sub_self]
  rw [E4, E5, E6] at E3
  exact absurd E3 (by decide)

/-- **The lift.** -/
theorem lift_three [Finite G] [Fintype Q] (H : Pts a b c D) (I : Invs a b c) (hπ : Function.Surjective π)
    (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π)) (hKD : π.ker ≤ D)
    (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1) {cq : Q → Q}
    (h0 : Valid (π a) (π b) (π c) cq) (h1 : ∀ q, (fac (π a) (π b) (π c) cq).Reachable 1 q)
    (hc : ∀ q, cq q = π c ↔ q ∈ D.map π) {ζ : G} (z3 : ζ ^ 3 = 1)
    (hk : π.ker = Subgroup.zpowers ζ) (hζ : (c * b) ^ orderOf (π c * π b) = ζ)
    (hodd : ∀ x, χq (π x) = -1 → x * ζ = ζ⁻¹ * x) (hv : 3 ∣ Nat.card (G ⧸ D)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  refine ⟨_, pull_valid Iq h0, fun x => ?_⟩
  have hz : (fac a b c (pull π a b c cq)).Reachable 1 ζ := by
    by_contra hn
    obtain ⟨f, hF, hf⟩ := exists_sheet I Iq h0 h1 z3 hk hn
    exact no_sheet H I hπ Iq Hq hKD ya yb yc h0 hc hk hζ hodd hv hF hf
  obtain ⟨κ, h2, h3⟩ := pull_same (x := 1) (y := x) Iq h0 I (by rw [map_one]; exact h1 _)
  rw [hk] at h2
  obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 h2
  rw [mul_one] at h3
  refine SimpleGraph.Reachable.trans ?_ h3
  clear h2 h3
  beta_reduce
  induction i with
  | zero => rw [pow_zero]
  | succ i ih =>
    have h4 := reach_mul (pull_ker (cq := cq) (a := a) (b := b) (c := c) (π := π) (κ := ζ)
      (by rw [← MonoidHom.mem_ker, hk]; exact Subgroup.mem_zpowers _)) ih
    rw [mul_one, ← pow_succ'] at h4
    exact hz.trans h4

end

end EvenHalf
