import ReflOdd.Sheet
import ReflOdd.Final

/-! A Hamilton cycle that comes from the 2-factor of the curve by switching untouched hexagons has a
preimage without a numbering of its cycles modulo `p = 2`, and also modulo an odd prime `p` if the curve
has no `b`-turn and the number of points is divisible by `p`. -/

namespace ReflOdd

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open EvenHalf (orbit_sum card_half)
open OddOverlap (pull pull_valid pull_iff pull_ker pull_same reach_mul)
open TheoremD hiding Good Good.const Good.connected
open Reflection (t2 u1)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {cq : Q → Q} {p : ℕ}
  {f : G → ZMod p} {ζ : G}

section
variable [Fintype Q] (hπ : Function.Surjective π)
  (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
  (h0 : Valid (π a) (π b) (π c) cq) (F : Sd (π a) (π b) (π c) g i neg cq)
  (hk : π.ker = Subgroup.zpowers ζ) (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i)
  (st : ∀ (s : G), (s = a ∨ s = b ∨ s = c) → ∀ y, cq y ≠ π s → dif hπ f s y = 0)
  (a2 : a * a = 1) (b2 : b * b = 1) (c2 : c * c = 1)
include Iq Hq ya yb yc R h0 F hk hf st a2 b2 c2

/-- The `b`-edges: only those at the points `U_k` count. -/
lemma sum_b (hba : (b * a) ^ 3 = 1) :
    ∑ y ∈ univ.filter (fun y => χq y = 1), dif hπ f b y =
      ∑ k, if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0 := by
  rw [← sum_filter_add_sum_filter_not _ (fun y => Al (π a) (π b) cq y)]
  have hAl : ∀ y t, hx (π a) (π b) (y * t) = hx (π a) (π b) y → Al (π a) (π b) cq y →
      Al (π a) (π b) cq (y * t) := fun y t ht h x hx' => h x (hx'.trans ht)
  have e1 : ∑ y ∈ (univ.filter fun y => χq y = 1).filter (fun y => Al (π a) (π b) cq y), dif hπ f b y = 0 := by
    rw [filter_filter]
    have e2 : ∀ y ∈ univ.filter (fun y => χq y = 1 ∧ Al (π a) (π b) cq y),
        dif hπ f b y = dif hπ f (b * a) y := fun y hy => by
      rw [dif_mul hπ hk hf, st a (by simp) _ ((mem_filter.1 hy).2.2 _ (hx_b Hq _)), add_zero]
    rw [sum_congr rfl e2]
    obtain ⟨N, -, h⟩ := orbit_sum (M := ZMod p) (π (b * a)) (fun y => χq y = 1 ∧ Al (π a) (π b) cq y)
      fun y hy => ⟨by rw [map_mul, hy.1, map_mul, map_mul, ya, yb]; decide, by
        refine hAl y _ ?_ hy.2
        rw [map_mul, ← mul_assoc, hx_a Hq, hx_b Hq]⟩
    rw [h _ 0 fun y _ => ?_, smul_zero]
    obtain ⟨x, rfl⟩ := hπ y
    have hord : orderOf (π (b * a)) = 3 := by
      refine orderOf_eq_prime (by rw [← map_pow, hba, map_one]) fun h => Hq.a_notMem ?_
      rw [map_mul] at h
      have h1 := eq_inv_of_mul_eq_one_right h
      rw [h1]; exact inv_mem Hq.b_mem
    rw [hord, dif_sum hπ hk hf, hba, mul_one, sub_self]
  rw [e1, zero_add, filter_filter, ← sum_filter]
  symm
  rw [← sum_image (s := univ.filter neg) (g := fun k => nxt (π a) (π b) (π c) g i k)
    (f := fun y => dif hπ f b y) fun k hk' l hl h =>
      nxt_inj Hq Iq ya yb yc R F (mem_filter.1 hk').2 (mem_filter.1 hl).2 h]
  refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
  · obtain ⟨k, hk', rfl⟩ := mem_image.1 hy
    exact mem_filter.2 ⟨mem_univ _, chi_nxt Hq Iq ya yb yc R F k,
      not_al Hq Iq ya yb yc R F h0 (mem_filter.1 hk').2⟩
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    refine st b (by simp) _ fun h => ?_
    rcases even_b Hq Iq ya yb yc R F h h1 with h3 | ⟨k, h3, rfl⟩
    · exact h2 h3
    · exact hy' (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, h3⟩, rfl⟩)

/-- The `c`-edges: only those at the segments of the curve count. -/
lemma sum_c : ∑ y ∈ univ.filter (fun y => χq y = 1), dif hπ f c y =
    ∑ k, ∑ j ∈ range (i k + 1), dif hπ f c (g k * (π c * π b) ^ j) := by
  rw [Finset.sum_sigma' univ (fun k => range (i k + 1)) fun k j => dif hπ f c (g k * (π c * π b) ^ j)]
  symm
  rw [← sum_image (s := univ.sigma fun k => range (i k + 1))
    (g := fun z : (_ : ZMod 2) × ℕ => g z.1 * (π c * π b) ^ z.2) (f := fun y => dif hπ f c y) ?_]
  · refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
    · obtain ⟨k, hk', rfl⟩ := mem_image.1 hy
      exact mem_filter.2 ⟨mem_univ _, chi_g Hq Iq ya yb yc R F _ _⟩
    · refine st c (by simp) _ fun h => ?_
      obtain ⟨k, j, hj, rfl⟩ := even_c Hq Iq ya yb yc R F h (mem_filter.1 hy).2
      exact hy' (mem_image.2 ⟨⟨k, j⟩, by simp; omega, rfl⟩)
  · rintro ⟨k, j⟩ h1 ⟨l, j'⟩ h2 h
    simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, mem_range, true_and] at h1 h2
    obtain ⟨rfl, rfl⟩ := g_inj Hq Iq ya yb yc R F (Nat.lt_succ_iff.1 h1) (Nat.lt_succ_iff.1 h2) h
    rfl

/-- One step along the curve. -/
lemma sum_ste {x : G} {k : ZMod 2} (hx' : π x = g k) : f (x * ste a b c i neg) - f x =
    (∑ j ∈ range (i k + 1), dif hπ f c (g k * (π c * π b) ^ j)) +
      if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0 := by
  have hc : ∀ j ≤ i k, cq (g k * (π c * π b) ^ j) = π c ∧ cq (g k * (π c * π b) ^ j * π c) = π c :=
    fun j hj => ⟨(F.cc _).2 ⟨k, j, hj, Or.inl rfl⟩, (F.cc _).2 ⟨k, j, hj, Or.inr rfl⟩⟩
  have e : ∀ t y, f (y * t) - f y = dif hπ f t (π y) := fun t y => (dif_eq hπ hk hf t y).symm
  have h1 : ∀ n ≤ i k, f (x * (c * b) ^ n) - f x = ∑ j ∈ range n, dif hπ f c (g k * (π c * π b) ^ j) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h2 := ih (by omega)
      have h3 := e (c * b) (x * (c * b) ^ n)
      rw [dif_mul hπ hk hf] at h3
      simp only [map_mul, map_pow, hx'] at h3
      rw [st b (by simp) _ (by rw [(hc n (by omega)).2]; exact Iq.bc.symm), add_zero] at h3
      rw [sum_range_succ, ← h2, ← h3, pow_succ, ← mul_assoc]; ring
  have hik : i 0 = i k := by
    rcases t2 0 k with rfl | rfl
    exacts [rfl, (R.si 0).symm]
  have hw : w b c i = (c * b) ^ (i k) * c := by
    rw [w, hik, pow_succ]; simp only [mul_assoc, b2, mul_one]
  have pw : π (x * w b c i) = g k * (π c * π b) ^ i k * π c := by
    rw [hw]; simp only [map_mul, map_pow, hx', mul_assoc]
  have h2 : f (x * w b c i) - f x = ∑ j ∈ range (i k + 1), dif hπ f c (g k * (π c * π b) ^ j) := by
    have h3 := e c (x * (c * b) ^ i k)
    simp only [map_mul, map_pow, hx'] at h3
    rw [sum_range_succ, ← h1 _ le_rfl, ← h3, hw, ← mul_assoc]; ring
  have h3 : f (x * w b c i * a) - f (x * w b c i) = 0 := by
    rw [e, pw, st a (by simp) _ (by rw [(hc _ le_rfl).2]; exact Iq.ac.symm)]
  have pn : π (x * w b c i * a) = nxt (π a) (π b) (π c) g i k := by
    rw [map_mul, pw, nxt, pow_succ]; simp only [mul_assoc]
    rw [← mul_assoc (π b) (π b), Iq.b2, one_mul]
  have hn : neg k ↔ neg 0 := by
    rcases t2 0 k with rfl | rfl
    exacts [Iff.rfl, R.sn 0]
  by_cases h : neg 0
  · rw [ste, ite_eq_left h, ite_eq_left (hn.2 h)]
    have h4 := e b (x * w b c i * a)
    have h5 := e a (x * w b c i * a * b)
    rw [pn] at h4
    rw [map_mul, pn, st a (by simp) _ (by rw [(nxt_b Hq Iq ya yb yc R F (hn.2 h)).2]; exact Iq.ab.symm)] at h5
    rw [← h2, ← h4, show x * (w b c i * a * b * a) = x * w b c i * a * b * a by simp only [mul_assoc]]
    linear_combination h5 + h3
  · rw [ste, ite_eq_right h, ite_eq_right (fun h' => h (hn.1 h')), add_zero, ← h2, ← mul_assoc]
    linear_combination h3

/-- **The contradiction.** -/
theorem no_sheet [Fact p.Prime] (hba : (b * a) ^ 3 = 1) (hKD : π.ker ≤ D)
    (hζ : (c * b) ^ orderOf (π c * π b) = ζ) (hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x)
    {g₀ : G} (hg : π g₀ = g 0)
    (hz : ∀ κ ∈ π.ker, ∃ j : ℤ, κ = (g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹) ^ j)
    (hv : p ∣ Nat.card (G ⧸ D)) (hp : p = 2 ∨ ¬ neg 0) : False := by
  set E := univ.filter (fun y => χq y = 1) with hE
  set k := orderOf (π c * π b) with hkdef
  have k0 : 0 < k := orderOf_pos _
  have hs : orderOf (π (c * b)) = k := by rw [map_mul]
  have cardD : Nat.card (D.map π) = 2 * k := by
    rw [Hq.D_eq, card_dihedral Iq, hkdef, ← orderOf_inv (π c * π b), mul_inv_rev,
      inv_eq_of_mul_eq_one_left Iq.b2, inv_eq_of_mul_eq_one_left Iq.c2]
  -- all circles
  have E1 : ∑ y ∈ E, dif hπ f (c * b) y = 0 := by
    obtain ⟨N, hN, h⟩ := orbit_sum (M := ZMod p) (π (c * b)) (fun y => χq y = 1) fun y hy => by
      simp [hy, yb, yc]
    rw [h _ 1 fun y hy => ?_]
    · have h1 := card_half yc Iq.c2 (fun _ => True) fun _ _ => trivial
      have h1' := card_filter_add_card_filter_not (s := (univ : Finset Q)) (fun y => χq y = -1)
      have h1'' : (univ.filter fun y => ¬ χq y = -1) = E := by
        rw [hE]; refine filter_congr fun y _ => ?_
        rcases Int.units_eq_one_or (χq y) with h | h <;> rw [h] <;> decide
      simp only [true_and, filter_true] at h1
      rw [h1'', h1] at h1'
      have hN' : 2 * (N * k) = Nat.card Q := by
        have h4 : N * k = E.card := by rw [← hs, hN]
        rw [Nat.card_eq_fintype_card, ← card_univ, h1, h4]; omega
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (D.map π), cardD] at hN'
      have h2 : Nat.card (Q ⧸ D.map π) = N :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos two_pos k0) (by rw [← hN']; ring)
      have h3 : Nat.card (Q ⧸ D.map π) = Nat.card (G ⧸ D) := by
        change (D.map π).index = D.index
        exact Subgroup.index_map_eq _ hπ hKD
      rw [← h2, h3, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hv
    · obtain ⟨x, rfl⟩ := hπ y
      rw [hs, dif_sum hπ hk hf, hζ, hev x hy]
      have := hf 1 x
      rw [zpow_one] at this
      rw [this]; push_cast; ring
  have E2 : ∑ y ∈ E, dif hπ f c y - ∑ y ∈ E, dif hπ f b y = 0 := by
    have h1 : ∀ y ∈ E, dif hπ f (c * b) y = dif hπ f c y - dif hπ f b (y * π (c * b)) := fun y _ => by
      have h2 := dif_inv hπ hk hf b2 (y * π c)
      rw [dif_mul hπ hk hf, map_mul, ← mul_assoc, h2]; ring
    have h2 : ∑ y ∈ E, dif hπ f b (y * π (c * b)) = ∑ y ∈ E, dif hπ f b y := by
      have h3 : ∀ y t, χq t = 1 → y ∈ E → y * t ∈ E := fun y t ht hy => by
        rw [hE, mem_filter] at hy ⊢
        exact ⟨mem_univ _, by rw [map_mul, hy.2, ht, mul_one]⟩
      have h4 : χq (π (c * b)) = 1 := by simp [yb, yc]
      refine sum_bij (fun y _ => y * π (c * b)) (fun y hy => h3 y _ h4 hy)
        (fun _ _ _ _ h => mul_right_cancel h) (fun y hy => ?_) fun _ _ => rfl
      exact ⟨y * (π (c * b))⁻¹, h3 y _ (by rw [map_inv, h4, inv_one]) hy, inv_mul_cancel_right _ _⟩
    rw [← E1, sum_congr rfl h1, sum_sub_distrib, h2]
  have hB := sum_b hπ Iq Hq ya yb yc R h0 F hk hf st a2 b2 c2 hba
  have hC := sum_c hπ Iq Hq ya yb yc R h0 F hk hf st a2 b2 c2
  have h1 := sum_ste hπ Iq Hq ya yb yc R h0 F hk hf st a2 b2 c2 hg
  have h2 := sum_ste hπ Iq Hq ya yb yc R h0 F hk hf st a2 b2 c2 (ste_pt Hq yb yc R hg)
  have two : ∀ s : ZMod 2 → ZMod p, ∑ k, s k = s 0 + s (0 + 1) := fun s => Fin.sum_univ_two s
  have h3 : f (g₀ * ste a b c i neg * ste a b c i neg) - f g₀ =
      ∑ y ∈ E, dif hπ f c y + ∑ y ∈ E, dif hπ f b y := by
    rw [hB, hC, two, two]
    linear_combination h1 + h2
  have h4 : f (g₀ * ste a b c i neg * ste a b c i neg) = f g₀ := by
    rw [← sub_eq_zero, h3]
    rcases hp with rfl | hp
    · rw [sub_eq_zero.1 E2, CharTwo.add_self_eq_zero]
    · have h5 : ∑ y ∈ E, dif hπ f b y = 0 := by
        rw [hB]
        refine sum_eq_zero fun k _ => ite_eq_right ?_
        rcases t2 0 k with rfl | rfl
        exacts [hp, fun h => hp ((R.sn 0).1 h)]
      rw [h5] at E2 ⊢
      rw [add_zero, ← E2, sub_zero]
  set z := g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹ with hzd
  have hzk : z ∈ π.ker := by
    have h5 := ste_pt Hq yb yc R (ste_pt Hq yb yc R hg)
    rw [(u1 0).2] at h5
    rw [MonoidHom.mem_ker, hzd, map_mul, h5, map_inv, hg, mul_inv_cancel]
  rw [hk] at hzk
  obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.1 hzk
  have h5 := hf t g₀
  rw [ht, hzd, inv_mul_cancel_right, h4] at h5
  have t0 : (t : ZMod p) = 0 := by linear_combination -h5
  obtain ⟨j, hj⟩ := hz ζ (by rw [hk]; exact Subgroup.mem_zpowers _)
  have h6 := hf (t * j) 1
  have h7 := hf 1 1
  rw [zpow_mul, ht, ← hj, Int.cast_mul, t0, zero_mul, add_zero] at h6
  rw [zpow_one, h6] at h7
  push_cast at h7
  exact one_ne_zero (α := ZMod p) (by linear_combination -h7)

end

/-- **The lift.** `π : G → Q` has a cyclic kernel, generated by the element at which the lift of the curve
ends. If each prime factor of the order of the kernel is 2, or divides the number of points while the curve
has no `b`-turn, then the preimage of the Hamilton cycle is one cycle. -/
theorem lift_uniform [Finite G] [Fintype Q] (H : Pts a b c D) (I : Invs a b c)
    (hπ : Function.Surjective π) (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π))
    (hKD : π.ker ≤ D) (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
    (h0 : Valid (π a) (π b) (π c) cq) (h1 : ∀ q, (fac (π a) (π b) (π c) cq).Reachable 1 q)
    (F : Sd (π a) (π b) (π c) g i neg cq) (hk : π.ker = Subgroup.zpowers ζ)
    (hζ : (c * b) ^ orderOf (π c * π b) = ζ) (hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x)
    {g₀ : G} (hg : π g₀ = g 0)
    (hz : ∀ κ ∈ π.ker, ∃ j : ℤ, κ = (g₀ * ste a b c i neg * ste a b c i neg * g₀⁻¹) ^ j)
    (hv : Even (Nat.card (G ⧸ D)))
    (hp : ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → p = 2 ∨ ¬ neg 0 ∧ p ∣ Nat.card (G ⧸ D)) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  refine ⟨_, pull_valid Iq h0, ?_⟩
  by_contra hn
  obtain ⟨p, pp, hpo, f, hF, hf⟩ := exists_sheet I Iq h0 h1 hk hn
  haveI : Fact p.Prime := ⟨pp⟩
  have ba3 : (b * a) ^ 3 = 1 := by
    have h1 : (b * a) ^ 3 = (b * a * b) * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h1, ← H.braid, show a * b * a * (a * b * a) = a * b * (a * a) * b * a by simp only [mul_assoc], I.a2,
      mul_one, mul_assoc a b b, I.b2, mul_one, I.a2]
  refine no_sheet hπ Iq Hq ya yb yc R h0 F hk hf (fun s hs y h => ?_) I.a2 I.b2 I.c2 ba3 hKD hζ hev hg hz
    ?_ ?_
  · obtain ⟨x, rfl⟩ := hπ y
    rw [dif_eq hπ hk hf, sub_eq_zero]
    exact (hF _ _ (I.adj (pull_valid Iq h0) hs x fun h' =>
      h ((pull_iff Iq h0 I hs x).1 h'.symm)).reachable).symm
  · rcases hp p pp hpo with rfl | ⟨-, h⟩
    exacts [hv.two_dvd, h]
  · exact (hp p pp hpo).imp id fun h => h.1

end ReflOdd
