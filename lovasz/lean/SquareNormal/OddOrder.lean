import SquareNormal.PowerOfTwo

/-! The easy case: `c` commutes with `a * b`, and `a * b` has odd order. Take the `ac`-cycles and switch the one
`ab`-cycle through 1. It meets every `ac`-cycle in exactly one edge. -/

set_option linter.unusedSectionVars false

namespace SquareNormal
open SimpleGraph
open scoped Classical

universe u
variable {G : Type u} [Group G]

theorem ham_of_commute_odd [Fintype G] {a b c : G} (aa : a * a = 1) (bb : b * b = 1) (cc : c * c = 1)
    (a1 : a ≠ 1) (b1 : b ≠ 1) (c1 : c ≠ 1) (hab : a ≠ b) (hac : a ≠ c)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) (hcr : Commute c (a * b))
    (ho : Odd (orderOf (a * b))) : Ham a b c := by
  by_cases hcW : c ∈ Subgroup.closure ({a, b} : Set G)
  · exact ham_of_mem aa bb a1 b1 hab hgen hcW
  have ai : a⁻¹ = a := inv_eq_of_mul_eq_one_left aa
  have bi : b⁻¹ = b := inv_eq_of_mul_eq_one_left bb
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_left cc
  set W : Subgroup G := Subgroup.closure ({a, b} : Set G) with hW
  have aW : a ∈ W := Subgroup.subset_closure (by simp)
  have bW : b ∈ W := Subgroup.subset_closure (by simp)
  have rW : ∀ i : ℤ, (a * b) ^ i ∈ W := fun i => Subgroup.zpow_mem _ (Subgroup.mul_mem _ aW bW) i
  have hbc : b ≠ c := fun h => hcW (h ▸ bW)
  have raa : ∀ u : G, u * a * a = u := fun u => by rw [mul_assoc, aa, mul_one]
  have rbb : ∀ u : G, u * b * b = u := fun u => by rw [mul_assoc, bb, mul_one]
  have rcc : ∀ u : G, u * c * c = u := fun u => by rw [mul_assoc, cc, mul_one]
  have hara : ∀ i : ℤ, a * (a * b) ^ i = (a * b) ^ (-i) * a := by
    intro i
    have h1 : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by rw [mul_inv_rev, ai, bi, ← mul_assoc, aa, one_mul]
    have h2 : a * (a * b) ^ i * a⁻¹ = (a * b) ^ (-i) := by rw [← conj_zpow, h1, inv_zpow, zpow_neg]
    rw [← h2, inv_mul_cancel_right]
  -- an element of odd order that is its own inverse
  have hodd : ∀ i : ℤ, (a * b) ^ i = (a * b) ^ (-i) → (a * b) ^ i = 1 := by
    intro i h
    have h1 := orderOf_dvd_sub_iff_zpow_eq_zpow.2 h
    rw [show i - -i = 2 * i by ring] at h1
    have h2 : IsCoprime (orderOf (a * b) : ℤ) 2 := by
      have := Nat.Coprime.isCoprime (Nat.coprime_two_right.2 ho); exact_mod_cast this
    exact orderOf_dvd_iff_zpow_eq_one.1 (h2.dvd_of_dvd_mul_left h1)
  have W_form : ∀ w ∈ W, ∃ i : ℤ, w = (a * b) ^ i ∨ w = (a * b) ^ i * a := by
    intro w hw
    induction hw using Subgroup.closure_induction_left with
    | one => exact ⟨0, Or.inl (by simp)⟩
    | mul_left x hx y _ ih =>
      obtain ⟨i, rfl | rfl⟩ := ih <;> rcases hx with rfl | rfl
      · exact ⟨-i, Or.inr (hara i)⟩
      · refine ⟨-(i + 1), Or.inr ?_⟩
        rw [← hara, add_comm, zpow_add, zpow_one]; simp only [← mul_assoc, aa, one_mul]
      · exact ⟨-i, Or.inl (by rw [← mul_assoc, hara, raa])⟩
      · refine ⟨-(i + 1), Or.inl ?_⟩
        have := hara (i + 1)
        rw [add_comm, zpow_add, zpow_one] at this
        simp only [← mul_assoc, aa, one_mul] at this
        rw [← mul_assoc, this, raa, add_comm]
    | inv_mul_cancel x hx y _ ih =>
      have hx' : x⁻¹ = x := by rcases hx with rfl | rfl; exacts [ai, bi]
      rw [hx']
      obtain ⟨i, rfl | rfl⟩ := ih <;> rcases hx with rfl | rfl
      · exact ⟨-i, Or.inr (hara i)⟩
      · refine ⟨-(i + 1), Or.inr ?_⟩
        rw [← hara, add_comm, zpow_add, zpow_one]; simp only [← mul_assoc, aa, one_mul]
      · exact ⟨-i, Or.inl (by rw [← mul_assoc, hara, raa])⟩
      · refine ⟨-(i + 1), Or.inl ?_⟩
        have := hara (i + 1)
        rw [add_comm, zpow_add, zpow_one] at this
        simp only [← mul_assoc, aa, one_mul] at this
        rw [← mul_assoc, this, raa, add_comm]
  -- the powers of `a * c` in `W` are trivial
  have hinv : ∀ k : ℤ, c * (a * c) ^ k * c⁻¹ = (a * c) ^ (-k) := by
    intro k
    have h1 : c * (a * c) * c⁻¹ = (a * c)⁻¹ := by rw [mul_inv_rev, ai, ci, ← mul_assoc, rcc]
    rw [← conj_zpow, h1, inv_zpow, zpow_neg]
  have hLW : ∀ k : ℤ, (a * c) ^ k ∈ W → (a * c) ^ k = 1 := by
    intro k hk
    obtain ⟨i, h | h⟩ := W_form _ hk
    · have h1 : c * (a * b) ^ i * c⁻¹ = (a * b) ^ i := by
        rw [(hcr.zpow_right i).eq, mul_inv_cancel_right]
      have h2 := hinv k
      rw [h, h1, zpow_neg, h, ← zpow_neg] at h2
      rw [h]; exact hodd i h2
    · exfalso
      -- then `c` normalizes, and `a` commutes with `c`
      have h1 : c * ((a * b) ^ i * a) * c⁻¹ = (a * b) ^ i * (c * a * c⁻¹) := by
        calc c * ((a * b) ^ i * a) * c⁻¹ = (c * (a * b) ^ i) * (a * c⁻¹) := by simp only [mul_assoc]
          _ = _ := by rw [(hcr.zpow_right i).eq]; simp only [mul_assoc]
      have h2 := hinv k
      rw [h, h1, zpow_neg, h, mul_inv_rev, ai, ← zpow_neg, hara, neg_neg] at h2
      have h3 : c * a * c⁻¹ = a := mul_left_cancel h2
      have h4 : a * c = c * a := (mul_inv_eq_iff_eq_mul.1 h3).symm
      have h5 : (a * c) ^ (2 : ℤ) = 1 := by
        rw [zpow_two]; nth_rw 1 [h4]; rw [mul_assoc, ← mul_assoc a, aa, one_mul, cc]
      rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
      · rw [zpow_mul, h5, one_zpow] at h
        have h6 : a = (a * b) ^ (-i) := by
          rw [zpow_neg, eq_inv_iff_mul_eq_one, hara, zpow_neg]
          have := hodd i (by
            have h7 : a = ((a * b) ^ i)⁻¹ := (inv_eq_of_mul_eq_one_right h.symm).symm
            have h8 : a * a = 1 := aa
            rw [h7, ← mul_inv_rev, inv_eq_one] at h8
            rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left h8)
          rw [this]; rw [this, one_mul] at h; exact absurd h.symm a1
        have h7 := hodd i (by
          have h8 : a * a = 1 := aa
          rw [h6, ← zpow_add] at h8
          have h9 := orderOf_dvd_iff_zpow_eq_one.2 h8
          refine orderOf_dvd_sub_iff_zpow_eq_zpow.1 ?_
          have := dvd_neg.2 h9
          rwa [show -(-i + -i) = i - -i by ring] at this)
        rw [h7, one_mul] at h; exact a1 h.symm
      · rw [zpow_add, zpow_mul, h5, one_zpow, one_mul, zpow_one] at h
        -- `a * c ∈ W`, so `c ∈ W`
        refine hcW ?_
        have h6 : a * c ∈ W := by rw [h]; exact Subgroup.mul_mem _ (rW i) aW
        have := Subgroup.mul_mem _ aW h6
        rwa [← mul_assoc, aa, one_mul] at this
  -- the 2-factor
  let F : SimpleGraph G :=
    { Adj := fun u v => v = u * c ∨ (u ∈ W ∧ v = u * b) ∨ (u ∉ W ∧ v = u * a)
      symm := ⟨by
        rintro u v (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩)
        · exact Or.inl (rcc u).symm
        · exact Or.inr (Or.inl ⟨Subgroup.mul_mem _ h bW, (rbb u).symm⟩)
        · exact Or.inr (Or.inr ⟨fun h' => h ((Subgroup.mul_mem_cancel_right _ aW).1 h'), (raa u).symm⟩)⟩
      loopless := ⟨fun u h => by
        rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact c1 (by simpa using h.symm)
        · exact b1 (by simpa using h.symm)
        · exact a1 (by simpa using h.symm)⟩ }
  refine Zigzag.ham_of_factor F _ ?_ ?_ ?_
  · intro u v h
    have hne := h.ne
    rcases h with h | ⟨-, h⟩ | ⟨-, h⟩ <;> refine (SimpleGraph.mulCayley_adj' _ _ _).2 ⟨hne, ?_⟩
    exacts [⟨c, by simp, Or.inl h.symm⟩, ⟨b, by simp, Or.inl h.symm⟩, ⟨a, by simp, Or.inl h.symm⟩]
  · intro u
    by_cases hu : u ∈ W
    · have : F.neighborSet u = {u * c, u * b} := by
        ext v; simp [SimpleGraph.mem_neighborSet, F, hu]
      rw [this, Set.ncard_pair fun h => hbc (mul_left_cancel h).symm]
    · have : F.neighborSet u = {u * c, u * a} := by
        ext v; simp [SimpleGraph.mem_neighborSet, F, hu]
      rw [this, Set.ncard_pair fun h => hac (mul_left_cancel h).symm]
  · have Rc : ∀ u, F.Reachable u (u * c) := fun u => Adj.reachable (Or.inl rfl)
    have Rb : ∀ u ∈ W, F.Reachable u (u * b) := fun u hu => Adj.reachable (Or.inr (Or.inl ⟨hu, rfl⟩))
    have Ra' : ∀ u, u ∉ W → F.Reachable u (u * a) := fun u hu => Adj.reachable (Or.inr (Or.inr ⟨hu, rfl⟩))
    -- along one `ac`-cycle
    have along : ∀ u ∈ W, ∀ n : ℕ, n < orderOf (a * c) → F.Reachable (u * (a * c)) (u * (a * c) ^ (n + 1)) := by
      intro u hu n
      induction n with
      | zero => intro _; rw [zero_add, pow_one]
      | succ n ih =>
        intro hn
        refine (ih (by omega)).trans ?_
        have h1 : u * (a * c) ^ (n + 1) ∉ W := by
          intro h
          have h2 := (Subgroup.mul_mem_cancel_left _ hu).1 h
          have h3 := hLW (n + 1 : ℕ) (by rw [zpow_natCast]; exact h2)
          rw [zpow_natCast] at h3
          have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)
          omega
        have := (Ra' _ h1).trans (Rc _)
        rwa [mul_assoc _ a c, mul_assoc u, ← pow_succ] at this
    have Ra : ∀ u, F.Reachable u (u * a) := by
      intro u
      by_cases hu : u ∈ W
      · have hpos := orderOf_pos (a * c)
        have h1 := along u hu (orderOf (a * c) - 1) (by omega)
        rw [Nat.sub_add_cancel hpos, pow_orderOf_eq_one, mul_one] at h1
        have h2 := Rc (u * a)
        rw [mul_assoc] at h2
        exact (h2.trans h1).symm
      · exact Ra' u hu
    have Rr : ∀ u ∈ W, F.Reachable u (u * (a * b)) := by
      intro u hu
      have := (Ra u).trans (Rb (u * a) (Subgroup.mul_mem _ hu aW))
      rwa [mul_assoc] at this
    have Rn : ∀ n : ℕ, F.Reachable 1 ((a * b) ^ n) := by
      intro n
      induction n with
      | zero => rw [pow_zero]
      | succ n ih =>
        refine ih.trans ?_
        rw [pow_succ]; exact Rr _ (Subgroup.pow_mem _ (Subgroup.mul_mem _ aW bW) n)
    have Rz : ∀ i : ℤ, F.Reachable 1 ((a * b) ^ i) := by
      intro i
      obtain ⟨n, hn⟩ := (isOfFinOrder_of_finite (a * b)).mem_powers_iff_mem_zpowers.2
        (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (a * b)) i)
      have := Rn n
      simp only at hn
      rwa [hn] at this
    -- every element is a power of `a * b` times an element of `⟨a, c⟩`
    have RL : ∀ l ∈ Subgroup.closure ({a, c} : Set G), ∀ u, F.Reachable u (u * l) := by
      intro l hl
      induction hl using Subgroup.closure_induction_right with
      | one => intro u; rw [mul_one]
      | mul_right x _ y hy ih =>
        intro u
        rcases hy with rfl | rfl <;> rw [← mul_assoc]
        exacts [(ih u).trans (Ra _), (ih u).trans (Rc _)]
      | mul_inv_cancel x _ y hy ih =>
        intro u
        rcases hy with rfl | rfl <;> rw [← mul_assoc]
        · rw [ai]; exact (ih u).trans (Ra _)
        · rw [ci]; exact (ih u).trans (Rc _)
    have form : ∀ v : G, ∃ i : ℤ, ∃ l ∈ Subgroup.closure ({a, c} : Set G), v = (a * b) ^ i * l := by
      intro v
      have aL : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
      have cL : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
      have step : ∀ x ∈ ({a, b, c} : Set G), ∀ v, (∃ i : ℤ, ∃ l ∈ Subgroup.closure ({a, c} : Set G),
          v = (a * b) ^ i * l) → ∃ i : ℤ, ∃ l ∈ Subgroup.closure ({a, c} : Set G), x * v = (a * b) ^ i * l := by
        rintro x (h | h | h) v ⟨i, l, hl, rfl⟩ <;> rw [h]
        · exact ⟨-i, a * l, Subgroup.mul_mem _ aL hl, by rw [← mul_assoc, hara, mul_assoc]⟩
        · refine ⟨-(1 + i), a * l, Subgroup.mul_mem _ aL hl, ?_⟩
          rw [← mul_assoc _ a, ← hara, zpow_add, zpow_one]
          simp only [← mul_assoc, aa, one_mul]
        · exact ⟨i, c * l, Subgroup.mul_mem _ cL hl, by
            rw [← mul_assoc, (hcr.zpow_right i).eq, mul_assoc]⟩
      have : v ∈ Subgroup.closure ({a, b, c} : Set G) := hgen ▸ Subgroup.mem_top v
      induction this using Subgroup.closure_induction_left with
      | one => exact ⟨0, 1, Subgroup.one_mem _, by simp⟩
      | mul_left x hx y _ ih => exact step x hx y ih
      | inv_mul_cancel x hx y _ ih =>
        have : x⁻¹ = x := by rcases hx with rfl | rfl | rfl; exacts [ai, bi, ci]
        rw [this]; exact step x hx y ih
    intro v
    obtain ⟨i, l, hl, rfl⟩ := form v
    exact (Rz i).trans (RL l hl _)

end SquareNormal
