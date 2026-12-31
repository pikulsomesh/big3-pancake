import MixedTop.End
import MixedTop.Short
import MixedLow.Main

/-! **`D ∩ aDa = 1` and `|bc| ≥ 4210850`: a Hamilton cycle.** -/

namespace MixedTop

open Finset Dense DenseSharp SmallTurns HardCase MixedLow
open ShortChains (NoChain)
open scoped Classical

/-- `V³ ≤ m V + m² f(m)` gives `35 V ≤ m`, by arithmetic. -/
lemma mixed_weak {m V : ℕ} (hodd : Odd m) (hm : 4210850 ≤ m)
    (h : (V : ℝ) ^ 3 ≤ m * V + m ^ 2 * fs m) : 35 * V ≤ m := by
  by_contra hc
  push Not at hc
  have hcR : (m : ℝ) < 35 * V := by exact_mod_cast hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hodd.pos
  have hmR : (4210850 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : (m : ℝ) / 35 ≤ V := by linarith
  have h3 : ((m : ℝ) / 35) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h0 : (4210850 : ℝ) * m ≤ m ^ 2 := by rw [sq]; gcongr
  have h4 : (m : ℝ) / 35 * ((m / 35) ^ 2 - m) ≤ V * ((V : ℝ) ^ 2 - m) :=
    mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h5 : (m : ℝ) ^ 2 * (m / 42900) ≤ m ^ 2 * fs m := by
    have h6 : (4210850 : ℝ) * m ^ 2 ≤ m ^ 3 := by
      calc _ ≤ (m : ℝ) * m ^ 2 := by gcongr
        _ = _ := by ring
    calc _ = (m : ℝ) ^ 3 / 42900 := by ring
      _ ≤ (m : ℝ) ^ 3 / 42875 - m ^ 2 / 35 := by linarith
      _ = (m : ℝ) / 35 * ((m / 35) ^ 2 - m) := by ring
      _ ≤ _ := h4
      _ = (V : ℝ) ^ 3 - m * V := by ring
      _ ≤ _ := by linarith
  have h6 := le_of_mul_le_mul_left h5 (by positivity)
  have h7 : ((m : ℝ) / 42900) ^ 5 ≤ 1902 * m := (pow_le_pow_left₀ (by positivity) h6 5).trans (fs_bound hodd)
  have h8 : (m : ℝ) * (m ^ 4 / 42900 ^ 5) ≤ m * 1902 := by
    calc _ = ((m : ℝ) / 42900) ^ 5 := by ring
      _ ≤ _ := h7
      _ = _ := by ring
  have h9 := le_of_mul_le_mul_left h8 m0
  rw [div_le_iff₀ (by positivity)] at h9
  have h10 : (4210850 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hmR 4
  have h12 : (1902 * 42900 ^ 5 : ℝ) < 4210850 ^ 4 := by norm_num
  linarith

/-- `U ≤ 1 + √(2m) h(m)` gives `150 U ≤ m`, by arithmetic. -/
lemma pure_weak {m U : ℕ} (hodd : Odd m) (hm : 4210850 ≤ m)
    (h : (U : ℝ) ≤ 1 + √((2 * m : ℕ) : ℝ) * hs m) : 150 * U ≤ m := by
  by_contra hc
  push Not at hc
  have hcR : (m : ℝ) < 150 * U := by exact_mod_cast hc
  have m0 : (0 : ℝ) < m := by exact_mod_cast hodd.pos
  have hmR : (4210850 : ℝ) ≤ m := by exact_mod_cast hm
  have hh := hs_nonneg m
  have h1 : (m : ℝ) / 151 ≤ √((2 * m : ℕ) : ℝ) * hs m := by linarith
  have h2 : (m / 151 : ℝ) ^ 16 ≤ (2 * m) ^ 8 * (1015000000 * m) := by
    calc _ ≤ (√((2 * m : ℕ) : ℝ) * hs m) ^ 16 := pow_le_pow_left₀ (by positivity) h1 16
      _ = (√((2 * m : ℕ) : ℝ) ^ 2) ^ 8 * hs m ^ 16 := by ring
      _ = (2 * m) ^ 8 * hs m ^ 16 := by rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (hs_bound hodd) (by positivity)
  have h4 : (m : ℝ) ^ 9 * (m ^ 7 / 151 ^ 16) ≤ m ^ 9 * (2 ^ 8 * 1015000000) := by
    calc _ = (m / 151 : ℝ) ^ 16 := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  rw [div_le_iff₀ (by positivity)] at h5
  have h6 : (4210850 : ℝ) ^ 7 ≤ (m : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hmR 7
  have h8 : (2 ^ 8 * 1015000000 * 151 ^ 16 : ℝ) < 4210850 ^ 7 := by norm_num
  linarith

universe u

/-- **Bounds without the number of points.** `m = |bc|` is odd and at least `4210850`, `0 < 2x ≤ m`, and
`Val y` is false for `0 < y < x`. Then `150 |US x| ≤ m` and `35 |VS δ x| ≤ m`. -/
theorem weak_short {G : Type u} [Group G] {a b c : G} {D : Subgroup G}
    (H : Pts a b c D) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hodd : Odd (orderOf (c * b))) (hm : 4210850 ≤ orderOf (c * b)) {x : ℕ} (x0 : 0 < x)
    (hx : 2 * x ≤ orderOf (c * b)) (hv : ∀ y, 0 < y → y < x → ¬ Val a b c y) (δ : Bool) :
    150 * (US a b c x).card ≤ orderOf (c * b) ∧ 35 * (VS a b c δ x).card ≤ orderOf (c * b) := by
  have S := sys_of H.a2 H.b2 H.c2 h3 hF
  obtain ⟨m, em⟩ : ∃ m, orderOf (c * b) = m := ⟨_, rfl⟩
  have m0 : 0 < m := em ▸ hodd.pos
  have : NeZero m := ⟨m0.ne'⟩
  -- the pure values
  have hU : ((US a b c x).card : ℝ) ≤ 1 + √((2 * m : ℕ) : ℝ) * hs m := by
    obtain ⟨W, W0, hW, hg⟩ := exists_width (B := x) (em ▸ hodd) x0 (by omega)
    refine pure_interval S em W0 hW _ (fun p hp => mem_range.1 (mem_filter.1 hp).1)
      (fun p hp => (S.pure_iff _).1 (pure_of_ttt H (mem_filter.1 hp).2)) fun g gm gW z => ?_
    obtain ⟨k, p, p0, pg, hk⟩ := neg_rep z (Nat.pos_of_dvd_of_pos gm m0)
    refine ⟨k, fun h => ?_⟩
    rw [hk] at h
    exact hv p p0 (by have := hg g gm gW; omega) (Or.inr (Or.inr ((S.pure_iff _).2 h)))
  -- the mixed values
  have hV : ((VS a b c δ x).card : ℝ) ^ 3 ≤ m * (VS a b c δ x).card + m ^ 2 * fs m := by
    obtain ⟨W, W0, hW, hg⟩ := exists_width (B := 2 * x) (em ▸ hodd) (by omega) (by omega)
    obtain ⟨τ, lo, inj, hτ⟩ : ∃ (τ : ℕ → ℕ) (lo : ℤ), (∀ p ∈ VS a b c δ x, ∀ q ∈ VS a b c δ x,
        τ p = τ q → p = q) ∧ ∀ p ∈ VS a b c δ x, τ p < m ∧ ∃ y : ℤ, lo ≤ y ∧ y < lo + x ∧
          MixedWith a b c (τ p) y := by
      cases δ
      · refine ⟨fun p => m - p, m - x, fun p hp q hq h => ?_, fun p hp => ?_⟩
        · obtain ⟨_, -, h1⟩ := (mem_filter.1 hp).2
          obtain ⟨_, -, h2⟩ := (mem_filter.1 hq).2
          have := h1.p1
          have := h2.p1
          simp only at h; omega
        · obtain ⟨y, hy, h1⟩ := (mem_filter.1 hp).2
          have := h1.p0
          have := h1.s0
          have := h1.s1
          have h2 := mixedWith_of_tc H (by simpa using (h1.rev H).rot)
          rw [em] at h2
          exact ⟨by show m - p < m; omega, _, by omega, by omega, h2⟩
      · refine ⟨id, 0, fun p _ q _ h => h, fun p hp => ?_⟩
        obtain ⟨h0, y, hy, h1⟩ := mem_filter.1 hp
        exact ⟨by rw [← em]; exact mem_range.1 h0, y, by omega, by omega, mixedWith_of_tc H h1⟩
    obtain ⟨A, hA⟩ : ∃ A : Finset (ZMod m), A = (VS a b c δ x).image fun p => ((τ p : ℕ) : ZMod m) :=
      ⟨_, rfl⟩
    have cA : A.card = (VS a b c δ x).card := by
      rw [hA]
      refine card_image_of_injOn fun p hp q hq h => inj p hp q hq ?_
      have h := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hτ p hp).1, ZMod.val_cast_of_lt (hτ q hq).1] at h
    have ex : ∀ z ∈ A, ∃ y : ℤ, lo ≤ y ∧ y < lo + x ∧ MixedWith a b c (z.val : ℤ) y := by
      intro z hz
      rw [hA] at hz
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
      rw [ZMod.val_cast_of_lt (hτ p hp).1]
      exact (hτ p hp).2
    choose! Y hY using ex
    rw [← cA]
    refine mixed_interval S em W0 hW A Y (fun z hz => (S.mixed_iff _ _).1 (hY z hz).2.2)
      (fun z hz z' hz' => ?_) fun g gm gW z => ?_
    · obtain ⟨h1, h2, -⟩ := hY z hz
      obtain ⟨h4, h5, -⟩ := hY z' hz'
      rw [abs_lt]; constructor <;> omega
    · obtain ⟨k, t, ht, hk⟩ := mid_rep z (Nat.pos_of_dvd_of_pos gm m0)
      refine ⟨k, fun y h => ?_⟩
      rw [hk] at h
      have t0 : t ≠ 0 := by
        rintro rfl
        exact not_mixed_zero S (by omega) y h
      have h6 : Mixed a b c t := ⟨y, (S.mixed_iff _ _).2 h⟩
      have h7 := hg g gm gW
      rw [Int.abs_eq_natAbs] at ht
      refine hv t.natAbs (Int.natAbs_pos.2 t0) (by omega) ?_
      rcases Int.natAbs_eq t with h | h
      · left; rwa [← h]
      · right; left; rwa [← h]
  rw [em] at hodd hm ⊢
  exact ⟨pure_weak hodd hm hU, mixed_weak hodd hm hV⟩

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-- **`D ∩ aDa = 1`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`,
`⟨b, c⟩ ∩ a⟨b, c⟩a = 1`, and `|bc| ≥ 4210850`. Then the Cayley graph has a Hamilton cycle. There is no
condition on relations, on parity or on the number of points. -/
theorem hamilton_cycle_of_free {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hF : ∀ x ∈ Subgroup.closure {b, c}, a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm : 4210850 ≤ orderOf (b * c)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  by_cases hC4 : NoChain 4 a b (Subgroup.closure {b, c})
  · exact NoChainLarge.hamilton_cycle_of_noShort a b c ha hb hc hab hac hbc hgen h3 hC4 (by omega)
  by_cases hN : NoChain 3 a b (Subgroup.closure {b, c})
  · exact ChainsQ.hamilton_cycle_of_four_chain a b c ha hb hc hab hac hbc hgen h3 hF hN hC4 (by omega)
  rcases Nat.even_or_odd (orderOf (b * c)) with hev | hodd
  · exact Explode.hamilton_cycle_of_free_even a b c ha hb hc hab hac hbc hgen h3 hF hev (by omega)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc, H, -, hcb, hD⟩ := Dense.setting I hgen braid hbip hF
  rcases ham_or_few_points a b c ha hb hc hab hac hbc hgen h3 hF hN hm (fun x x0 hx hv δ => by
    rw [hcb] at hodd hm hx ⊢
    exact weak_short H h3 hF hodd hm x0 hx hv δ) with h | h
  · exact h
  refine hamilton_cycle_of_sets a b c ha hb hc hab hac hbc hgen h3 hF hN hodd hm fun x _ _ hv δ => ?_
  rw [hcb] at hodd hm h ⊢
  exact few_short H h3 hF xa xb xc hD hodd hm (by convert h) hv δ

end MixedTop
