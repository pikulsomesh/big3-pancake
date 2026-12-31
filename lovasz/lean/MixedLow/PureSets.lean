import MixedLow.Sets

/-! Pure values in a short interval: a bound for their number. -/

namespace MixedLow

open Finset Dense DenseSharp
open scoped Classical

variable {m : ℕ} [NeZero m] {G : Type*} [Group G] {a b r s u w : G}

/-- The ordered pairs of different elements of `A` whose difference has the gcd `g` with `m`. -/
noncomputable def opr (m : ℕ) (A : Finset ℕ) (g : ℕ) : Finset (ℕ × ℕ) :=
  A.offDiag.filter fun p => Int.gcd ((p.2 : ℤ) - p.1) m = g

/-- The pairs with one gcd `g` and one class of the first entry. -/
lemma card_opr_class (A : Finset ℕ) {g W B : ℕ} (hW : 0 < W) (hWB : W * B ≤ m) (g0 : 0 < g)
    (hA : ∀ x ∈ A, x < B)
    (h : ∀ d : ℤ, (Int.gcd d m = g) → ∀ x ∈ A, ∀ x' ∈ A, (∃ y ∈ A, (y : ℤ) = x + d) →
      (∃ y ∈ A, (y : ℤ) = x' + d) → x ≠ x' → (g : ℤ) ∣ (x' : ℤ) - x →
        m ≤ Int.gcd ((x' : ℤ) - x) m * W) (c : ℕ) :
    (((opr m A g).filter fun p => p.1 % g = c).card : ℝ) ≤
      (A.filter fun x => x % g = c).card * (√((2 * m : ℕ) : ℝ) * (√(g : ℝ))⁻¹) := by
  set Q := (opr m A g).filter fun p => p.1 % g = c with hQ
  set N := A.filter fun x => x % g = c with hN
  have mem : ∀ p ∈ Q, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧ Int.gcd ((p.2 : ℤ) - p.1) m = g ∧
      p.1 % g = c := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    obtain ⟨h3, h4⟩ := mem_filter.1 h1
    obtain ⟨h5, h6, h7⟩ := mem_offDiag.1 h3
    exact ⟨h5, h6, h7, h4, h2⟩
  have h1 : Q.card ≤ N.card * N.card := by
    rw [← card_product]
    refine card_le_card fun p hp => ?_
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem p hp
    refine mem_product.2 ⟨mem_filter.2 ⟨h1, h5⟩, mem_filter.2 ⟨h2, ?_⟩⟩
    rw [← h5]
    have h7 : (g : ℤ) ∣ (p.2 : ℤ) - p.1 := by rw [← h4]; exact Int.gcd_dvd_left _ _
    exact ((Nat.modEq_iff_dvd).2 h7).symm
  -- the differences
  set J := (Ico 1 B).filter fun k => g ∣ k with hJ
  have cJ : J.card ≤ B / g := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    refine card_le_card fun k hk => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    obtain ⟨h3, h4⟩ := mem_Ico.1 h1
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨h3, h4.le⟩, h2⟩
  set K : Finset ℤ := J.image (fun k : ℕ => (k : ℤ)) ∪ J.image fun k : ℕ => -(k : ℤ) with hK
  have cK : K.card ≤ 2 * (B / g) := by
    refine (card_union_le _ _).trans ?_
    have h2 := (card_image_le (s := J) (f := fun k : ℕ => (k : ℤ))).trans cJ
    have h3 := (card_image_le (s := J) (f := fun k : ℕ => -(k : ℤ))).trans cJ
    omega
  have h2 : Q.card ≤ W * (2 * (B / g)) := by
    have e : Q.card = ∑ d ∈ K, (Q.filter fun p => (p.2 : ℤ) - p.1 = d).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := mem p hp
        have b1 := hA _ h1
        have b2 := hA _ h2
        have h7 : (g : ℤ) ∣ (p.2 : ℤ) - p.1 := by rw [← h4]; exact Int.gcd_dvd_left _ _
        have h8 : g ∣ ((p.2 : ℤ) - p.1).natAbs := Int.natCast_dvd.1 h7
        have h9 : ((p.2 : ℤ) - p.1).natAbs ∈ J :=
          mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, h8⟩
        refine mem_coe.2 ?_
        rcases le_total 0 ((p.2 : ℤ) - p.1) with h | h
        · exact mem_union_left _ (mem_image.2 ⟨_, h9, by omega⟩)
        · exact mem_union_right _ (mem_image.2 ⟨_, h9, by omega⟩)
    rw [e]
    refine (Finset.sum_le_card_nsmul _ _ W fun d _ => ?_).trans ?_
    · by_cases hd : Int.gcd d m = g
      swap
      · rw [Finset.filter_eq_empty_iff.2 fun p hp h => hd (by rw [← h]; exact (mem p hp).2.2.2.1), card_empty]
        exact Nat.zero_le _
      set F := Q.filter fun p => (p.2 : ℤ) - p.1 = d with hF
      have hm : ∀ p ∈ F, p.1 ∈ A ∧ p.2 ∈ A ∧ (p.2 : ℤ) = p.1 + d ∧ p.1 % g = c := fun p hp => by
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        obtain ⟨h3, h4, -, -, h5⟩ := mem p h1
        exact ⟨h3, h4, by omega, h5⟩
      have hBm : B ≤ m := (Nat.le_mul_of_pos_left _ hW).trans hWB
      have vl : ∀ x ∈ A, ((x : ZMod m)).val = x := fun x hx =>
        ZMod.val_cast_of_lt ((hA x hx).trans_le hBm)
      have h3 : F.card ≤ (F.image fun p => ((p.1 : ℕ) : ZMod m)).card := by
        rw [card_image_of_injOn]
        intro p hp q hq h
        obtain ⟨p1, -, p3, -⟩ := hm p hp
        obtain ⟨q1, -, q3, -⟩ := hm q hq
        have h := congrArg ZMod.val h
        simp only at h
        rw [vl _ p1, vl _ q1] at h
        exact Prod.ext h (by omega)
      refine h3.trans ?_
      have h4 := card_le_classes (m := m) (g := 1) (W := W)
        (F.image fun p => ((p.1 : ℕ) : ZMod m)) one_pos hW fun x hx x' hx' hne _ => by
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
          obtain ⟨q, hq, rfl⟩ := mem_image.1 hx'
          obtain ⟨p1, p2, p3, p4⟩ := hm p hp
          obtain ⟨q1, q2, q3, q4⟩ := hm q hq
          rw [vl _ p1, vl _ q1]
          exact h d hd _ p1 _ q1 ⟨_, p2, p3⟩ ⟨_, q2, q3⟩ (fun h => hne (by rw [h]))
            ((Nat.modEq_iff_dvd).1 (p4.trans q4.symm))
      rwa [one_mul] at h4
    · rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ cK
  have gR : (0 : ℝ) < g := by exact_mod_cast g0
  have h2' : (Q.card : ℝ) ≤ ((2 * m : ℕ) : ℝ) / g := by
    have h3 : (Q.card : ℝ) ≤ W * (2 * ((B / g : ℕ) : ℝ)) := by exact_mod_cast h2
    have h4 : ((B / g : ℕ) : ℝ) ≤ (B : ℝ) / g := Nat.cast_div_le
    have h5 : (W : ℝ) * B ≤ m := by exact_mod_cast hWB
    calc (Q.card : ℝ) ≤ W * (2 * ((B : ℝ) / g)) := h3.trans (by gcongr)
      _ = 2 * (W * B) / g := by ring
      _ ≤ 2 * m / g := by gcongr
      _ = _ := by push_cast; ring
  have h3 : (Q.card : ℝ) ^ 2 ≤ (N.card * (√((2 * m : ℕ) : ℝ) * (√(g : ℝ))⁻¹)) ^ 2 := by
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h4 : (Q.card : ℝ) ≤ N.card * N.card := by exact_mod_cast h1
    calc (Q.card : ℝ) ^ 2 = Q.card * Q.card := pow_two _
      _ ≤ (N.card * N.card) * (((2 * m : ℕ) : ℝ) / g) := mul_le_mul h4 h2' (by positivity) (by positivity)
      _ = _ := by ring
  exact le_of_sq_le_sq h3 (by positivity)

/-- **Pure values in a short interval.** `A` is a set of pure values between `0` and `B`. If no coset of
a subgroup `gℤ/m` with `g W < m` consists of pure values, and `W B ≤ m`, then
`|A| ≤ 1 + √(2m) h(m)`. -/
theorem pure_interval (H : Sys a b r s u w) (hm : orderOf r = m) {W B : ℕ} (hW : 0 < W)
    (hWB : W * B ≤ m) (A : Finset ℕ) (hA : ∀ x ∈ A, x < B)
    (hp : ∀ x ∈ A, r ^ (x : ℤ) * u ^ (x : ℤ) * s ^ (x : ℤ) = 1)
    (hno : ∀ g, g ∣ m → g * W < m → ∀ x : ℤ, ∃ k : ℤ,
      r ^ (x + g * k) * u ^ (x + g * k) * s ^ (x + g * k) ≠ 1) :
    (A.card : ℝ) ≤ 1 + √((2 * m : ℕ) : ℝ) * hs m := by
  have m0 : 0 < m := NeZero.pos m
  have key : ∀ g ∈ m.divisors, ((opr m A g).card : ℝ) ≤
      A.card * (√((2 * m : ℕ) : ℝ) * (√(g : ℝ))⁻¹) := by
    intro g hg
    have g0 : 0 < g := Nat.pos_of_mem_divisors hg
    have h1 : (opr m A g).card = ∑ c ∈ range g, ((opr m A g).filter fun p => p.1 % g = c).card :=
      Finset.card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ g0))
    have h2 : A.card = ∑ c ∈ range g, (A.filter fun x => x % g = c).card :=
      Finset.card_eq_sum_card_fiberwise fun x _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ g0))
    rw [h1, h2]
    push_cast
    rw [sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    have := card_opr_class A hW hWB g0 hA (fun d hd x hx x' hx' h1 h2 hne hdv => ?_) c
    · push_cast at this; exact this
    obtain ⟨y, hy, ey⟩ := h1
    obtain ⟨y', hy', ey'⟩ := h2
    have p1 := hp x hx
    have p2 := hp x' hx'
    have p3 := hp y hy
    have p4 := hp y' hy'
    rw [ey] at p3
    rw [ey'] at p4
    obtain ⟨k, hk⟩ := bez (r := r) hm (hd ▸ hdv)
    have C : Commute (r ^ ((x' : ℤ) - x)) (s ^ ((x' : ℤ) - x)) := by
      rw [hk, zpow_mul]
      exact ((H.p2 p1 p2 p3 p4).zpow_right k).symm
    by_contra hlt
    push Not at hlt
    obtain ⟨k, hk⟩ := hno _ (by exact_mod_cast Int.gcd_dvd_right ((x' : ℤ) - x) (m : ℤ)) hlt x
    obtain ⟨j, hj⟩ := bez (r := r) (m := m) hm (e := (x' : ℤ) - x)
      (t := Int.gcd ((x' : ℤ) - x) m * k) (dvd_mul_right _ _)
    refine hk ((H.pr_congr ?_).2 (H.coset C p1 (by rw [add_sub_cancel]; exact p2) j))
    rw [zpow_add, zpow_add, hj]
  have tot : A.card * A.card - A.card = ∑ g ∈ m.divisors, (opr m A g).card := by
    rw [← offDiag_card]
    exact Finset.card_eq_sum_card_fiberwise fun p _ => mem_coe.2 (Nat.mem_divisors.2
      ⟨by exact_mod_cast Int.gcd_dvd_right ((p.2 : ℤ) - p.1) (m : ℤ), m0.ne'⟩)
  rcases Nat.eq_zero_or_pos A.card with h0 | h0
  · rw [h0]; have := hs_nonneg m; push_cast; positivity
  have h1 : (A.card : ℝ) * A.card - A.card ≤ A.card * (√((2 * m : ℕ) : ℝ) * hs m) := by
    have h2 : (A.card : ℝ) * A.card - A.card = ∑ g ∈ m.divisors, ((opr m A g).card : ℝ) := by
      have h3 : A.card * A.card = ∑ g ∈ m.divisors, (opr m A g).card + A.card := by
        have : A.card ≤ A.card * A.card := Nat.le_mul_of_pos_left _ h0
        omega
      have h4 : (A.card : ℝ) * A.card = ∑ g ∈ m.divisors, ((opr m A g).card : ℝ) + A.card := by
        exact_mod_cast h3
      linarith
    rw [h2]
    unfold hs divSum hF'
    rw [mul_sum, mul_sum]
    exact Finset.sum_le_sum key
  have c0 : (0 : ℝ) < A.card := by exact_mod_cast h0
  refine le_of_mul_le_mul_left (a := (A.card : ℝ)) ?_ c0
  linarith

end MixedLow
