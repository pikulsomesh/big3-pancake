import ReflOddAll.Three

/-! The levels for all primes: first the primes `p ≥ 5` for which the curve alone ends at a generator, then
those for which one or some hexagons are needed at the curve, and then 2 and 3 with all hexagons. For a curve
with `b`-turns: the primes `p ≥ 5` without hexagons, then 3 with a part of the tree, then 2 with all. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ReflEvenCore ReflOdd Finset
open Reflection (Cyl cyl cyl_eq t2 u1)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The prime factors in `A`, and the others. -/
lemma split_primes (A : ℕ → Prop) {q : ℕ} (hq : q ≠ 0) : ∃ m n : ℕ, q = m * n ∧
    (∀ p, p.Prime → p ∣ m → A p) ∧ ∀ p, p.Prime → p ∣ n → ¬ A p := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one => exact ⟨1, 1, rfl, fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one,
      fun p hp h => absurd (Nat.dvd_one.1 h) hp.ne_one⟩
  | prime p pp =>
    by_cases h : A p
    · exact ⟨p, 1, (mul_one _).symm, fun r hr h1 => by rwa [(Nat.prime_dvd_prime_iff_eq hr pp).1 h1],
        fun r hr h1 => absurd (Nat.dvd_one.1 h1) hr.ne_one⟩
    · exact ⟨1, p, (one_mul _).symm, fun r hr h1 => absurd (Nat.dvd_one.1 h1) hr.ne_one,
        fun r hr h1 => by rwa [(Nat.prime_dvd_prime_iff_eq hr pp).1 h1]⟩
  | mul x y hx hy =>
    obtain ⟨m, n, h1, h2, h3⟩ := hx (left_ne_zero_of_mul hq)
    obtain ⟨m', n', h1', h2', h3'⟩ := hy (right_ne_zero_of_mul hq)
    exact ⟨m * m', n * n', by rw [h1, h1']; ring,
      fun p hp h => (hp.dvd_mul.1 h).elim (h2 p hp) (h2' p hp),
      fun p hp h => (hp.dvd_mul.1 h).elim (h3 p hp) (h3' p hp)⟩

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q} {χ : G →* ℤˣ}
  {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop} {ζ g₀ : G} {t : ℤ}
  {S T : Finset Q}

section
variable [Finite G] [Fintype Q] (X : Cxt a b c D π χ χq g i neg ζ g₀ t S)
include X

/-- a class that is one cycle -/
lemma npt_off (hC : Cn (π a) (π b) (cyq π a b c g i neg) (g 0) T) {x₀ : Q}
    (h : ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0)) :
    npt π a b c D g i neg T x₀ = wtq π a b c D g i neg (cyq π a b c g i neg x₀) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    ⟨fun h1 => (hC _ _ (fun h2 => h (Setoid.symm' _ h2)) h1).symm, fun h1 => rl_v h1.symm⟩)

/-- the class of the curve -/
lemma npt_on [Fintype (Cyl (π a) (π b) (π c) g i neg)] : npt π a b c D g i neg T (g 0) =
    ∑ z ∈ Zs (π a) (π b) (cyq π a b c g i neg) (g 0) T, wtq π a b c D g i neg z := by
  rw [npt, Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_eq_sum_card_fiberwise (f := fun p => cyq π a b c g i neg (ne (π b) (π c) (D.map π) g i p))
      (t := Zs (π a) (π b) (cyq π a b c g i neg) (g 0) T) fun p hp =>
        mem_coe.2 (mem_Zs.2 (mem_filter.1 (mem_coe.1 hp)).2)]
  refine sum_congr rfl fun z hz => ?_
  rw [wtq, wt, Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨mem_Zs.1 (by rw [show cyq π a b c g i neg _ = z from h]; exact hz), h⟩⟩

/-- the class of all cycles -/
lemma npt_all (x₀ : Q) : npt π a b c D g i neg S x₀ = Nat.card (Q ⧸ D.map π) :=
  Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rl_all X.s2 _ _)

/-- **The lift for all primes.** -/
theorem exists_one_cycle (hu : ∀ p : ℕ, p.Prime → p ∣ orderOf ζ → ¬ (p : ℤ) ∣ t)
    (hv : 2 ∣ Nat.card (Q ⧸ D.map π)) (h3 : 3 ∣ orderOf ζ → 3 ∣ Nat.card (Q ⧸ D.map π))
    (hw : ∀ z, z ≠ cyq π a b c g i neg (g 0) → 1 ≤ wtq π a b c D g i neg z ∧ wtq π a b c D g i neg z ≤ 3)
    {L : ℕ} (hL : Nat.card {z // z ≠ cyq π a b c g i neg (g 0) ∧ wtq π a b c D g i neg z = 3} ≤ L)
    (hbig : 5 * L + 2 < Nat.card (Q ⧸ D.map π))
    (hn : neg 0 → 2 * Nat.card (Q ⧸ D.map π) < 3 * Nat.card (Cyl (π a) (π b) (π c) g i neg) + 5) :
    ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x := by
  have : Fintype (Cyl (π a) (π b) (π c) g i neg) := Fintype.ofFinite _
  have q0 : orderOf ζ ≠ 0 := (orderOf_pos ζ).ne'
  have hoff : ∀ T, Cn (π a) (π b) (cyq π a b c g i neg) (g 0) T → ∀ p : ℕ, 5 ≤ p → ∀ x₀,
      ¬ rl (π a) (π b) (cyq π a b c g i neg) T x₀ (g 0) → ¬ p ∣ npt π a b c D g i neg T x₀ := by
    intro T hC p hp x₀ h h1
    rw [npt_off X hC h] at h1
    have h2 := hw (cyq π a b c g i neg x₀) fun h2 => h (rl_v h2)
    have := Nat.le_of_dvd (by omega) h1
    omega
  have hall : ∀ x₀, ¬ rl (π a) (π b) (cyq π a b c g i neg) S x₀ (g 0) → False := fun x₀ h =>
    h (rl_all X.s2 _ _)
  by_cases hneg : neg 0
  · obtain ⟨T, hT, F, hF, k1, k2⟩ := exists_part3 X hneg hw (hn hneg)
    obtain ⟨m, n, hq, h1, h2⟩ := split_primes (fun p => 5 ≤ p) q0
    have m0 : 0 < m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq ▸ q0))
    have n0 : n ≠ 0 := right_ne_zero_of_mul (hq ▸ q0)
    obtain ⟨m', n', hq', h1', h2'⟩ := split_primes (fun p => p = 3) n0
    have m0' : 0 < m' := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hq' ▸ n0))
    have e : orderOf ζ = m * m' * n' := by rw [hq, hq', mul_assoc]
    have l1 : ∃ col, Lv π a b c g i neg ζ ∅ m col := by
      refine X.next (empty_subset _) one_pos (one_dvd m) (Dvd.intro _ hq.symm) (fun p pp hp x₀ h => ?_)
        (fun p pp hp => Or.inr (Or.inl ⟨hneg, rfl, hu p pp ?_⟩)) X.start
      · rw [Nat.div_one] at hp; exact hoff ∅ cn_empty p (h1 p pp hp) x₀ h
      · rw [Nat.div_one] at hp; exact hq ▸ hp.mul_right _
    have l2 : ∃ col, Lv π a b c g i neg ζ T (m * m') col := by
      refine X.next3 hT hF m0 (Dvd.intro _ rfl) (Dvd.intro _ e.symm) (fun p pp hp => ?_) k1 k2
        (X.more (empty_subset _) hT l1)
      rw [Nat.mul_div_cancel_left _ m0] at hp; exact h1' p pp hp
    refine X.finish (X.next subset_rfl (Nat.mul_pos m0 m0') (Dvd.intro _ e.symm) dvd_rfl
      (fun _ _ _ x₀ h => (hall x₀ h).elim) (fun p pp hp => ?_) (X.more hT subset_rfl l2))
    rw [e, Nat.mul_div_cancel_left _ (Nat.mul_pos m0 m0')] at hp
    have h3' := h2' p pp hp
    have h4 := h2 p pp (hq' ▸ hp.mul_left _)
    have h5 : p ≠ 4 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
    have := pp.two_le
    obtain rfl : p = 2 := by omega
    exact Or.inr (Or.inr ⟨rfl, hu 2 pp (e ▸ hp.mul_left _), by rw [npt_all X]; exact hv⟩)
  -- a curve without `b`-turns
  have ho : wtq π a b c D g i neg (cyq π a b c g i neg (g 0)) = 2 := by
    have g01 : (g 0 : Q ⧸ D.map π) ≠ g 1 := fun h => absurd (X.R.inj _ _ h) (by decide)
    have e : ∀ p : Q ⧸ D.map π, cyq π a b c g i neg (ne (π b) (π c) (D.map π) g i p) = cyq π a b c g i neg (g 0) ↔
        p ∈ ({(g 0 : Q ⧸ D.map π), (g 1 : Q ⧸ D.map π)} : Finset (Q ⧸ D.map π)) := fun p => by
      rw [ne_onC X.Hq X.Iq X.ya X.yb X.yc X.R, mem_insert, mem_singleton]
      have hk : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
      constructor
      · rintro (⟨k, rfl⟩ | ⟨k, h, -⟩)
        · rcases hk k with rfl | rfl <;> simp
        · refine absurd ?_ hneg
          rcases t2 0 k with rfl | rfl
          exacts [h, (X.R.sn 0).1 h]
      · rintro (rfl | rfl)
        exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩]
    rw [wtq, wt, Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_coe,
      card_pair g01]
  have hsum : ∑ z, wtq π a b c D g i neg z = Nat.card (Q ⧸ D.map π) := by
    rw [← wt_sum X.Hq X.Iq X.ya X.yb X.yc X.R, finsum_eq_sum_of_fintype]
  have s3 := X.s3
  rw [Nat.card_eq_fintype_card] at s3
  obtain ⟨T₁, T₂, t1, t2, c1, c2, w1, w2⟩ := exists_parts (wt := wtq π a b c D g i neg) X.s2 s3
    (fun z => z.exists_rep) ho hw (by
      refine le_trans ?_ hL
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine card_le_card fun z hz => ?_
      have := (mem_filter.1 hz).2
      exact mem_filter.2 ⟨mem_univ _, fun h => by rw [h, ho] at this; omega, this⟩) (by rw [hsum]; exact hbig)
  have n0 : npt π a b c D g i neg ∅ (g 0) = 2 := by
    rw [npt_on X]
    have : Zs (π a) (π b) (cyq π a b c g i neg) (g 0) ∅ = {cyq π a b c g i neg (g 0)} := by
      ext z
      simp only [Zs, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨y, rfl, h⟩
        exact (rl_le (s := Setoid.ker (cyq π a b c g i neg)) (fun _ _ h => h) (by simp) h).symm
      · rintro rfl; exact ⟨g 0, rfl, Setoid.refl' _ _⟩
    rw [this, sum_singleton, ho]
  obtain ⟨m1, n1, q1, h1, h1'⟩ := split_primes (fun p => 5 ≤ p ∧ ¬ (p : ℤ) ∣ t - 2) q0
  have n10 : n1 ≠ 0 := right_ne_zero_of_mul (q1 ▸ q0)
  have m10 : 0 < m1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (q1 ▸ q0))
  obtain ⟨m2, n2, q2, h2, h2'⟩ := split_primes (fun p => 7 ≤ p) n10
  have n20 : n2 ≠ 0 := right_ne_zero_of_mul (q2 ▸ n10)
  have m20 : 0 < m2 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (q2 ▸ n10))
  obtain ⟨m3, n3, q3, h3a, h3'⟩ := split_primes (fun p => p = 5) n20
  have m30 : 0 < m3 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (q3 ▸ n20))
  have e2 : orderOf ζ = m1 * m2 * n2 := by rw [q1, q2, mul_assoc]
  have e3 : orderOf ζ = m1 * m2 * m3 * n3 := by rw [e2, q3]; ring
  have l1 : ∃ col, Lv π a b c g i neg ζ ∅ m1 col := by
    refine X.next (empty_subset _) one_pos (one_dvd m1) (Dvd.intro _ q1.symm) (fun p pp hp x₀ h => ?_)
      (fun p pp hp => Or.inl ⟨hneg, ?_⟩) X.start
    · rw [Nat.div_one] at hp; exact hoff ∅ cn_empty p (h1 p pp hp).1 x₀ h
    · rw [Nat.div_one] at hp; rw [n0]; exact (h1 p pp hp).2
  have l2 : ∃ col, Lv π a b c g i neg ζ T₁ (m1 * m2) col := by
    refine X.next (t1.trans t2) m10 (Dvd.intro _ rfl) (Dvd.intro _ e2.symm) (fun p pp hp x₀ h => ?_)
      (fun p pp hp => Or.inl ⟨hneg, fun h => ?_⟩) (X.more (empty_subset _) (t1.trans t2) l1)
    · rw [Nat.mul_div_cancel_left _ m10] at hp
      exact hoff T₁ c1 p (by have := h2 p pp hp; omega) x₀ h
    · rw [Nat.mul_div_cancel_left _ m10] at hp
      have h4 := h2 p pp hp
      have h5 := h1' p pp (q2 ▸ hp.mul_right _)
      push Not at h5
      refine w1 p pp h4 ?_
      have := dvd_sub h (h5 (by omega))
      rw [npt_on X] at this
      push_cast at this
      rwa [show ∀ x : ℤ, t - x - (t - 2) = 2 - x by intro x; ring] at this
  have l3 : ∃ col, Lv π a b c g i neg ζ T₂ (m1 * m2 * m3) col := by
    refine X.next t2 (Nat.mul_pos m10 m20) (Dvd.intro _ rfl) (Dvd.intro _ e3.symm) (fun p pp hp x₀ h => ?_)
      (fun p pp hp => Or.inl ⟨hneg, fun h => ?_⟩) (X.more t1 t2 l2)
    · rw [Nat.mul_div_cancel_left _ (Nat.mul_pos m10 m20)] at hp
      exact hoff T₂ c2 p (by have := h3a p pp hp; omega) x₀ h
    · rw [Nat.mul_div_cancel_left _ (Nat.mul_pos m10 m20)] at hp
      obtain rfl := h3a p pp hp
      have h5 := h1' 5 pp (by rw [q2, q3]; exact (hp.mul_right _).mul_left _)
      push Not at h5
      refine w2 ?_
      have := dvd_sub h (h5 (by omega))
      rw [npt_on X] at this
      push_cast at this
      rwa [show ∀ x : ℤ, t - x - (t - 2) = 2 - x by intro x; ring] at this
  refine X.finish (X.next subset_rfl (Nat.mul_pos (Nat.mul_pos m10 m20) m30) (Dvd.intro _ e3.symm) dvd_rfl
    (fun _ _ _ x₀ h => (hall x₀ h).elim) (fun p pp hp => Or.inl ⟨hneg, fun h => ?_⟩) (X.more t2 subset_rfl l3))
  rw [e3, Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos m10 m20) m30)] at hp
  have hpq : p ∣ orderOf ζ := by rw [e3]; exact hp.mul_left _
  have h4 := h2' p pp (by rw [q3]; exact hp.mul_left _)
  have h5 := h3' p pp hp
  have h6 : p ≠ 4 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
  have h7 : p ≠ 6 := fun h => by rw [h] at pp; exact absurd pp (by norm_num)
  have h8 := pp.two_le
  have h9 : p ∣ Nat.card (Q ⧸ D.map π) := by
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    exacts [hv, h3 hpq]
  rw [npt_all X] at h
  refine hu p pp hpq ?_
  have := dvd_add h (Int.natCast_dvd_natCast.2 h9)
  rwa [sub_add_cancel] at this

end

end ReflOddAll
