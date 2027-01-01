import ReflOdd.Sums

/-! Sums over the elements of some cycles of the curve. `P` tells which elements lie on these cycles and `T`
which elements lie at their points; `f` is a function on `G` modulo `p`, and its differences along the edges
of the 2-factor are 0 on these cycles, except that on a hexagon with all `a`-edges only the sum of the three
differences along the `b`-edges has to be 0. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore ReflOdd Finset
open EvenHalf (orbit_sum card_half)
open TheoremD hiding Good Good.const Good.connected
open Reflection (t2 u1)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {cq : Q → Q} {p : ℕ}
  {f : G → ZMod p} {ζ : G} {P T : Q → Prop} {γ δ : Prop}

/-- Some cycles, by their elements `P` and the elements `T` of their points: `γ` if the points `P_k` belong
to them, `δ` if the elements `U_k` do. -/
structure Reg (a b c : Q) (D : Subgroup Q) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ) (neg : ZMod 2 → Prop)
    (cq : Q → Q) (P T : Q → Prop) (γ δ : Prop) : Prop where
  co : ∀ y, ∀ d ∈ D, T (y * d) ↔ T y
  off : ∀ y : Q, (∀ k, (y : Q ⧸ D) ≠ g k) → (T y ↔ P y)
  at_ : ∀ (y : Q) k, (y : Q ⧸ D) = g k → (T y ↔ γ)
  out : ∀ (y : Q) k, (y : Q ⧸ D) = g k → ¬ Inner b c g i y → (P y ↔ γ)
  al : ∀ y, Al a b cq y → (P (y * (b * a)) ↔ P y)
  nx : ∀ k, neg k → (P (nxt a b c g i k) ↔ δ)

/-- The differences of `f` along the edges of the 2-factor. -/
structure Zer (hπ : Function.Surjective π) (f : G → ZMod p) (a b c : G) (g : ZMod 2 → Q) (i : ZMod 2 → ℕ)
    (neg : ZMod 2 → Prop) (cq : Q → Q) (P : Q → Prop) : Prop where
  zc : ∀ y, P y → cq y ≠ π c → dif hπ f c y = 0
  zb : ∀ y, P y → cq y ≠ π b → dif hπ f b y = 0
  za : ∀ y, P y → cq y = π c ∨ InB (π a) (π b) (π c) g i neg y → dif hπ f a y = 0
  zs : ∀ y, P y → Al (π a) (π b) cq y → ∑ j ∈ range 3, dif hπ f b (y * π (b * a) ^ j) = 0

section
variable [Fintype Q] (hπ : Function.Surjective π)
  (Iq : Invs (π a) (π b) (π c)) (Hq : Pts (π a) (π b) (π c) (D.map π))
  (ya : χq (π a) = -1) (yb : χq (π b) = -1) (yc : χq (π c) = -1)
  (R : Wk (π a) (π b) (π c) (D.map π) χq g i neg)
  (h0 : Valid (π a) (π b) (π c) cq) (F : Sd (π a) (π b) (π c) g i neg cq)
  (X : Reg (π a) (π b) (π c) (D.map π) g i neg cq P T γ δ) (Z : Zer hπ f a b c g i neg cq P)
include Iq Hq ya yb yc R h0 F X Z

/-- The `b`-edges: only those at the points `U_k` count. -/
lemma sum_b (hba : (b * a) ^ 3 = 1) :
    ∑ y ∈ univ.filter (fun y => χq y = 1 ∧ P y), dif hπ f b y =
      if δ then ∑ k, (if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0) else 0 := by
  rw [← sum_filter_add_sum_filter_not _ (fun y => Al (π a) (π b) cq y)]
  have hAl : ∀ y t, hx (π a) (π b) (y * t) = hx (π a) (π b) y → Al (π a) (π b) cq y →
      Al (π a) (π b) cq (y * t) := fun y t ht h x hx' => h x (hx'.trans ht)
  have hord : orderOf (π (b * a)) = 3 := by
    refine orderOf_eq_prime (by rw [← map_pow, hba, map_one]) fun h => Hq.a_notMem ?_
    rw [map_mul] at h
    have h1 := eq_inv_of_mul_eq_one_right h
    rw [h1]; exact inv_mem Hq.b_mem
  have e1 : ∑ y ∈ (univ.filter fun y => χq y = 1 ∧ P y).filter (fun y => Al (π a) (π b) cq y),
      dif hπ f b y = 0 := by
    rw [filter_filter]
    obtain ⟨N, -, h⟩ := orbit_sum (M := ZMod p) (π (b * a))
      (fun y => (χq y = 1 ∧ P y) ∧ Al (π a) (π b) cq y) fun y hy => ⟨⟨by
        rw [map_mul, hy.1.1, map_mul, map_mul, ya, yb]; decide, by
        rw [map_mul, X.al y hy.2]; exact hy.1.2⟩, by
        refine hAl y _ ?_ hy.2
        rw [map_mul, ← mul_assoc, hx_a Hq, hx_b Hq]⟩
    rw [h _ 0 fun y hy => ?_, smul_zero]
    rw [hord]; exact Z.zs y hy.1.2 hy.2
  rw [e1, zero_add, filter_filter]
  by_cases hδ : δ
  · rw [ite_eq_left hδ, ← sum_filter]
    symm
    rw [← sum_image (s := univ.filter neg) (g := fun k => nxt (π a) (π b) (π c) g i k)
      (f := fun y => dif hπ f b y) fun k hk' l hl h =>
        nxt_inj Hq Iq ya yb yc R F (mem_filter.1 hk').2 (mem_filter.1 hl).2 h]
    refine sum_subset (fun y hy => ?_) fun y hy hy' => ?_
    · obtain ⟨k, hk', rfl⟩ := mem_image.1 hy
      have hk' := (mem_filter.1 hk').2
      exact mem_filter.2 ⟨mem_univ _, ⟨chi_nxt Hq Iq ya yb yc R F k, (X.nx k hk').2 hδ⟩,
        not_al Hq Iq ya yb yc R F h0 hk'⟩
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
      refine Z.zb y h1.2 fun h => ?_
      rcases even_b Hq Iq ya yb yc R F h h1.1 with h3 | ⟨k, h3, rfl⟩
      · exact h2 h3
      · exact hy' (mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, h3⟩, rfl⟩)
  · rw [ite_eq_right hδ]
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hy
    refine Z.zb y h1.2 fun h => ?_
    rcases even_b Hq Iq ya yb yc R F h h1.1 with h3 | ⟨k, h3, rfl⟩
    · exact h2 h3
    · exact hδ ((X.nx k h3).1 h1.2)

/-- **The sum over the circles.** -/
theorem sum_reg (hk : π.ker = Subgroup.zpowers ζ) (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (b2 : b * b = 1)
    (hba : (b * a) ^ 3 = 1) (hζ : (c * b) ^ orderOf (π c * π b) = ζ)
    (hev : ∀ x, χq (π x) = 1 → x * ζ = ζ * x) {n : ℕ}
    (hn : (univ.filter fun y => χq y = 1 ∧ T y).card = n * orderOf (π c * π b)) :
    (n : ZMod p) = (if γ then ∑ k, ∑ j ∈ range (i k + 1),
        (dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j)) else 0) -
      if δ then ∑ k, (if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0) else 0 := by
  set E := univ.filter (fun y => χq y = 1 ∧ T y) with hE
  set m := orderOf (π c * π b) with hmdef
  have m0 : 0 < m := orderOf_pos _
  have hs : orderOf (π (c * b)) = m := by rw [map_mul]
  have cbD : π (c * b) ∈ D.map π := by rw [map_mul]; exact mul_mem Hq.c_mem Hq.b_mem
  have ccb : χq (π (c * b)) = 1 := by simp [yb, yc]
  have E1 : ∑ y ∈ E, dif hπ f (c * b) y = n := by
    obtain ⟨N, hN, h⟩ := orbit_sum (M := ZMod p) (π (c * b)) (fun y => χq y = 1 ∧ T y) fun y hy =>
      ⟨by rw [map_mul, hy.1, ccb, mul_one], (X.co y _ cbD).2 hy.2⟩
    have hNn : N = n := by
      refine Nat.eq_of_mul_eq_mul_right m0 ?_
      rw [← hn, ← hs, ← hN]
    rw [hE, h _ 1 fun y hy => ?_, hNn]
    · simp
    · obtain ⟨x, rfl⟩ := hπ y
      rw [hs, dif_sum hπ hk hf, hζ, hev x hy.1]
      have := hf 1 x
      rw [zpow_one] at this
      rw [this]; push_cast; ring
  have E2 : ∑ y ∈ E, (dif hπ f c y - dif hπ f b y) = n := by
    have h1 : ∀ y ∈ E, dif hπ f (c * b) y = dif hπ f c y - dif hπ f b (y * π (c * b)) := fun y _ => by
      have h2 := dif_inv hπ hk hf b2 (y * π c)
      rw [dif_mul hπ hk hf, map_mul, ← mul_assoc, h2]; ring
    have h2 : ∑ y ∈ E, dif hπ f b (y * π (c * b)) = ∑ y ∈ E, dif hπ f b y := by
      have h3 : ∀ y t, χq t = 1 → t ∈ D.map π → y ∈ E → y * t ∈ E := fun y t ht ht' hy => by
        rw [hE, mem_filter] at hy ⊢
        exact ⟨mem_univ _, by rw [map_mul, hy.2.1, ht, mul_one], (X.co y t ht').2 hy.2.2⟩
      refine sum_bij (fun y _ => y * π (c * b)) (fun y hy => h3 y _ ccb cbD hy)
        (fun _ _ _ _ h => mul_right_cancel h) (fun y hy => ?_) fun _ _ => rfl
      exact ⟨y * (π (c * b))⁻¹, h3 y _ (by rw [map_inv, ccb, inv_one]) (inv_mem cbD) hy,
        inv_mul_cancel_right _ _⟩
    rw [← E1, sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, h2]
  -- the segments
  let Sg : Q → Prop := fun y => ∃ k j, j ≤ i k ∧ y = g k * (π c * π b) ^ j
  have sgP : ∀ k j, ((g k * (π c * π b) ^ j : Q) : Q ⧸ D.map π) = g k := fun k j => p_pow Hq _ _
  have sgc : ∀ y, Sg y → cq y = π c := by
    rintro y ⟨k, j, hj, rfl⟩; exact (F.cc _).2 ⟨k, j, hj, Or.inl rfl⟩
  have nin : ∀ y, χq y = 1 → ¬ Sg y → ¬ Inner (π b) (π c) g i y := by
    rintro y h1 h2 ⟨k, j, -, hj, rfl | rfl⟩
    · exact h2 ⟨k, j, hj, rfl⟩
    · rw [map_mul, chi_g Hq Iq ya yb yc R F, yb] at h1; exact absurd h1 (by decide)
  have hTP : ∀ y, χq y = 1 → ¬ Sg y → (T y ↔ P y) := fun y h1 h2 => by
    by_cases h : ∃ k, (y : Q ⧸ D.map π) = g k
    · obtain ⟨k, h⟩ := h
      rw [X.at_ y k h, X.out y k h (nin y h1 h2)]
    · push Not at h; exact X.off y h
  have E3 : ∑ y ∈ E.filter (fun y => ¬ Sg y), (dif hπ f c y - dif hπ f b y) =
      - ∑ y ∈ univ.filter (fun y => χq y = 1 ∧ P y), dif hπ f b y := by
    rw [← sum_filter_add_sum_filter_not (univ.filter fun y => χq y = 1 ∧ P y) Sg,
      sum_eq_zero (s := (univ.filter fun y => χq y = 1 ∧ P y).filter Sg) fun y hy => ?_, zero_add,
      ← sum_neg_distrib]
    · have e : E.filter (fun y => ¬ Sg y) = (univ.filter fun y => χq y = 1 ∧ P y).filter fun y => ¬ Sg y := by
        ext y
        simp only [hE, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hTP y h1 h3).1 h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, (hTP y h1 h3).2 h2⟩, h3⟩
      rw [e]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨⟨h1, h2⟩, h3⟩ : (χq y = 1 ∧ P y) ∧ ¬ Sg y := by simpa using hy
      rw [Z.zc y h2 fun h => ?_, zero_sub]
      obtain ⟨k, j, hj, h4⟩ := even_c Hq Iq ya yb yc R F h h1
      exact h3 ⟨k, j, hj, h4⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hy
      exact Z.zb y (mem_filter.1 h1).2.2 (by rw [sgc y h2]; exact Iq.bc.symm)
  have E4 : ∑ y ∈ E.filter Sg, (dif hπ f c y - dif hπ f b y) = if γ then ∑ k, ∑ j ∈ range (i k + 1),
      (dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j)) else 0 := by
    by_cases hγ : γ
    · rw [ite_eq_left hγ, Finset.sum_sigma' univ (fun k => range (i k + 1)) fun k j =>
        dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j)]
      symm
      rw [← sum_image (s := univ.sigma fun k => range (i k + 1))
        (g := fun z : (_ : ZMod 2) × ℕ => g z.1 * (π c * π b) ^ z.2)
        (f := fun y => dif hπ f c y - dif hπ f b y) ?_]
      · refine sum_congr ?_ fun _ _ => rfl
        ext y
        simp only [mem_image, mem_sigma, mem_univ, true_and, mem_range, hE, mem_filter]
        constructor
        · rintro ⟨⟨k, j⟩, hj, rfl⟩
          exact ⟨⟨chi_g Hq Iq ya yb yc R F _ _, (X.at_ _ k (sgP k j)).2 hγ⟩, k, j, by simp at hj; omega, rfl⟩
        · rintro ⟨-, k, j, hj, rfl⟩
          exact ⟨⟨k, j⟩, by simp; omega, rfl⟩
      · rintro ⟨k, j⟩ h1 ⟨l, j'⟩ h2 h
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_univ, mem_range, true_and] at h1 h2
        obtain ⟨rfl, rfl⟩ := g_inj Hq Iq ya yb yc R F (Nat.lt_succ_iff.1 h1) (Nat.lt_succ_iff.1 h2) h
        rfl
    · rw [ite_eq_right hγ]
      refine sum_eq_zero fun y hy => ?_
      obtain ⟨h1, k, j, hj, rfl⟩ := mem_filter.1 hy
      exact absurd ((X.at_ _ k (sgP k j)).1 (mem_filter.1 h1).2.2) hγ
  rw [← E2, ← sum_filter_add_sum_filter_not E Sg, E3, E4, sum_b hπ Iq Hq ya yb yc R h0 F X Z hba]
  ring

/-- **One step along the curve.** -/
lemma sum_ste (hk : π.ker = Subgroup.zpowers ζ) (hf : ∀ (i : ℤ) x, f (ζ ^ i * x) = f x + i) (b2 : b * b = 1)
    (hγ : γ) (hδ : δ) {x : G} {k : ZMod 2} (hx' : π x = g k) : f (x * ste a b c i neg) - f x =
    (∑ j ∈ range (i k + 1), (dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j))) +
      if neg k then dif hπ f b (nxt (π a) (π b) (π c) g i k) else 0 := by
  have hc : ∀ j ≤ i k, cq (g k * (π c * π b) ^ j) = π c ∧ cq (g k * (π c * π b) ^ j * π c) = π c :=
    fun j hj => ⟨(F.cc _).2 ⟨k, j, hj, Or.inl rfl⟩, (F.cc _).2 ⟨k, j, hj, Or.inr rfl⟩⟩
  have e : ∀ t y, f (y * t) - f y = dif hπ f t (π y) := fun t y => (dif_eq hπ hk hf t y).symm
  have h1 : ∀ n ≤ i k, f (x * (c * b) ^ n) - f x = (∑ j ∈ range n,
      (dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j))) +
        dif hπ f b (g k) - dif hπ f b (g k * (π c * π b) ^ n) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h2 := ih (by omega)
      have h3 := e (c * b) (x * (c * b) ^ n)
      have h4 := dif_inv hπ hk hf b2 (g k * (π c * π b) ^ (n + 1))
      rw [show g k * (π c * π b) ^ (n + 1) * π b = g k * (π c * π b) ^ n * π c by
        rw [pow_succ]; simp only [mul_assoc, Iq.b2, mul_one]] at h4
      rw [dif_mul hπ hk hf] at h3
      simp only [map_mul, map_pow, hx'] at h3
      rw [sum_range_succ, show x * (c * b) ^ (n + 1) = x * (c * b) ^ n * (c * b) by rw [pow_succ, mul_assoc]]
      linear_combination h2 + h3 + h4
  have hik : i 0 = i k := by
    rcases t2 0 k with rfl | rfl
    exacts [rfl, (R.si 0).symm]
  have hw : w b c i = (c * b) ^ (i k) * c := by
    rw [w, hik, pow_succ]; simp only [mul_assoc, b2, mul_one]
  have pw : π (x * w b c i) = g k * (π c * π b) ^ i k * π c := by
    rw [hw]; simp only [map_mul, map_pow, hx', mul_assoc]
  have gP : P (g k) := (X.out _ k rfl (g_not_inner Hq yb yc R k)).2 hγ
  have b0 : dif hπ f b (g k) = 0 := Z.zb _ gP (by
    have := (hc 0 (Nat.zero_le _)).1
    rw [pow_zero, mul_one] at this
    rw [this]; exact Iq.bc.symm)
  have h2 : f (x * w b c i) - f x = ∑ j ∈ range (i k + 1),
      (dif hπ f c (g k * (π c * π b) ^ j) - dif hπ f b (g k * (π c * π b) ^ j)) := by
    have h3 := e c (x * (c * b) ^ i k)
    have h4 := h1 _ le_rfl
    simp only [map_mul, map_pow, hx'] at h3
    rw [sum_range_succ, hw, ← mul_assoc]
    linear_combination h3 + h4 + b0
  have pP : P (g k * (π c * π b) ^ i k * π c) := by
    refine (X.out _ k (by rw [pc Hq, p_pow Hq]) ?_).2 hγ
    rintro ⟨l, j, j0, hj, h3 | h3⟩
    · have h4 := congrArg χq h3
      rw [map_mul, chi_g Hq Iq ya yb yc R F, chi_g Hq Iq ya yb yc R F, yc] at h4
      exact absurd h4 (by decide)
    · obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [pow_b Hq] at h3
      obtain ⟨rfl, h4⟩ := g_inj Hq Iq ya yb yc R F le_rfl (by omega) (mul_right_cancel h3)
      omega
  have h3 : f (x * w b c i * a) - f (x * w b c i) = 0 := by
    rw [e, pw, Z.za _ pP (Or.inl (hc _ le_rfl).2)]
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
    have hk' := hn.2 h
    have h6 : dif hπ f a (nxt (π a) (π b) (π c) g i k * π b) = 0 := by
      have h7 : ∀ l, ((nxt (π a) (π b) (π c) g i k : Q) : Q ⧸ D.map π) ≠ g l := fun l =>
        (cv Hq yb yc R).third k l hk'
      have h8 := X.off _ (fun l => by rw [Hq.pb]; exact h7 l)
      have h9 := X.off _ h7
      refine Z.za _ (h8.1 ((X.co _ _ Hq.b_mem).2 (h9.2 ((X.nx k hk').2 hδ)))) (Or.inr ?_)
      exact ⟨_, Or.inr ⟨k, hk', rfl⟩, Or.inr rfl⟩
    rw [pn] at h4
    rw [map_mul, pn, h6] at h5
    rw [← h2, ← h4, show x * (w b c i * a * b * a) = x * w b c i * a * b * a by simp only [mul_assoc]]
    linear_combination h5 + h3
  · rw [ste, ite_eq_right h, ite_eq_right (fun h' => h (hn.1 h')), add_zero, ← h2, ← mul_assoc]
    linear_combination h3

end

end ReflOddAll
