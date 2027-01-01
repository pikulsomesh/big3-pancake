import ThreeSmall.Tree
import ThreeLift.Final
import ReflShift.Main

/-! From trees of hexagons in the quotient `G/K₀` to a Hamilton cycle of `G`, for a reflection and any number of rotations
in `⟨aba, c⟩ ∩ a⟨aba, c⟩a` and any `|abac|/|K₀|` (`THIRD_ODD.md`, `THIRD_EVEN.md`). -/

namespace ThreeSmall

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ThreeRefl
open Dense (ColCommon Pure)
open ReflDense (Sol)
open ReflShift (Per Prog)
open Reflection (Fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

lemma aba_sq {G : Type u} [Group G] {a b : G} (a2 : a * a = 1) (b2 : b * b = 1) : a * b * a * (a * b * a) = 1 := by
  calc a * b * a * (a * b * a) = a * b * (a * a) * b * a := by simp only [mul_assoc]
    _ = 1 := by rw [a2, mul_one, mul_assoc a b b, b2, mul_one, a2]

/-- If `⟨aba, c⟩` has even index, it does not contain `b`. -/
lemma b_notMem {G : Type u} [Group G] {a b c : G} (braid : a * b * a = b * a * b) (b2 : b * b = 1)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (hv : Even (Nat.card (G ⧸ Subgroup.closure {a * b * a, c}))) :
    b ∉ Subgroup.closure {a * b * a, c} := by
  intro h
  have ht : a * b * a ∈ Subgroup.closure {a * b * a, c} := Subgroup.subset_closure (by simp)
  have h0 : a ∈ Subgroup.closure {a * b * a, c} := by
    have h1 := Subgroup.mul_mem _ (Subgroup.mul_mem _ h ht) h
    have e : b * (a * b * a) * b = a := by
      rw [braid, show b * (b * a * b) * b = b * b * a * (b * b) by simp only [mul_assoc], b2, one_mul, mul_one]
    rwa [e] at h1
  have h1 : Subgroup.closure {a * b * a, c} = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [h0, h, Subgroup.subset_closure (by simp)]
  have h2 : Nat.card (G ⧸ Subgroup.closure {a * b * a, c}) = 1 := by
    rw [h1]; exact Subgroup.index_top
  rw [h2] at hv
  exact absurd hv (by decide)

/-- The solutions seen from `b = tat`: the same numbers. -/
lemma sol_swap {G : Type u} [Group G] {a b c t r : G} (t2 : t * t = 1) (c2 : c * c = 1) (hta : t * a = b * t)
    (xx : a * r * (a * r) = 1) (e : ℤ) : Sol (c * t) (b * (t * r * t)) e ↔ Sol (c * t) (a * r) e := by
  have it : t⁻¹ = t := inv_eq_of_mul_eq_one_left t2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left c2
  have hx : b * (t * r * t) = t * (a * r) * t := by
    calc b * (t * r * t) = b * t * r * t := by simp only [mul_assoc]
      _ = _ := by rw [← hta]; simp only [mul_assoc]
  have hs : ∀ z : ℤ, t * (c * t) ^ z * t = (c * t) ^ (-z) := fun z => by
    have h1 : t * (c * t) * t⁻¹ = (c * t)⁻¹ := by rw [it, mul_inv_rev, it, ic, ← mul_assoc, mul_assoc _ t, t2, mul_one]
    have h2 := conj_zpow (i := z) (a := t) (b := c * t)
    rw [h1, inv_zpow, ← zpow_neg, it] at h2
    exact h2.symm
  -- conjugation by `t`
  have key : ∀ y : G, (∀ z : ℤ, t * y * t * (c * t) ^ z * (t * y * t) = t * (y * (c * t) ^ (-z) * y) * t) ∧
      (∀ z : ℤ, (c * t) ^ z * (t * y * t) * (c * t) ^ z = t * ((c * t) ^ (-z) * y * (c * t) ^ (-z)) * t) := fun y => by
    refine ⟨fun z => ?_, fun z => ?_⟩
    · rw [← hs z]; simp only [mul_assoc]
    · have h1 : (c * t) ^ z = t * (c * t) ^ (-z) * t := by rw [hs, neg_neg]
      calc (c * t) ^ z * (t * y * t) * (c * t) ^ z =
          t * (c * t) ^ (-z) * t * (t * y * t) * (t * (c * t) ^ (-z) * t) := by rw [← h1]
        _ = t * (c * t) ^ (-z) * (t * t) * y * (t * t) * (c * t) ^ (-z) * t := by simp only [mul_assoc]
        _ = _ := by rw [t2]; simp only [mul_assoc, one_mul]
  have h1 : Sol (c * t) (b * (t * r * t)) e ↔ Sol (c * t) (a * r) (-e) := by
    unfold Sol
    rw [hx, (key (a * r)).1, (key (a * r)).2]
    constructor
    · intro h; exact mul_left_cancel (mul_right_cancel h)
    · intro h; rw [h]
  rw [h1]
  exact ⟨fun h => by have := h.neg xx; rwa [neg_neg] at this, fun h => h.neg xx⟩

/-- `Prog` in a quotient. -/
lemma prog_map {G Q : Type u} [Group G] [Group Q] {a b c : G} {K₀ : Subgroup G} {π : G →* Q}
    (hK1 : ∀ x, π x = 1 ↔ x ∈ K₀) (d : ℕ) :
    Prog a b c K₀ d ↔ Commute ((π c * π b) ^ (d : ℤ)) (π a * (π c * π b) ^ (d : ℤ) * π a) ∧ Pure (π a) (π b) (π c) (d : ℤ) := by
  unfold Prog Dense.Pure
  rw [← hK1, ← hK1]
  refine and_congr ?_ ?_
  · simp only [map_mul, map_inv, map_pow, zpow_natCast]
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
    exact ⟨fun h => h.symm, fun h => h.eq.symm⟩
  · simp only [map_mul, map_pow, zpow_natCast]

/-- **From trees in the quotient to the group.** `D = ⟨aba, c⟩`, `K₀` is the group of all powers of `abac` in
`D ∩ aDa`, and `D ∩ aDa` also contains a reflection `r` of `D`, `r = (c·aba)ᵏ·aba` modulo `K₀` and `(r·aba)² ∉ K₀`. Let
`m = |abac|/|K₀|`. Suppose that every group with such an overlap `{1, r'}`, the same `m`, and a turn `n` that is `±k`
modulo `m` has a tree of hexagons and a bound `L` for the number of common neighbours that leaves `Room` for the start.
Then the Cayley graph has a Hamilton cycle. The bounds for `G` and the periods of `G` can be used in the quotient. -/
theorem cycle_of_trees {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (h2 : (r * (a * b * a)) ^ 2 ∉ K₀)
    {k : ℤ} (hk : r * ((c * (a * b * a)) ^ k * (a * b * a)) ∈ K₀)
    (hT : ∀ (Q : Type u) [Group Q] [Fintype Q] (a' b' c' : Q) (D' : Subgroup Q) (χ' : Q →* ℤˣ) (r' : Q) (n : ℕ),
      Pts a' b' c' D' → Invs a' b' c' → χ' a' = -1 → χ' b' = -1 → χ' c' = -1 → Fl a' b' c' D' χ' r' n →
      orderOf (c' * b') = orderOf (a * b * a * c) / Nat.card K₀ → 2 * n < orderOf (c' * b') →
      Nat.card D' = 2 * orderOf (c' * b') → Even (Nat.card (Q ⧸ D')) →
      ((orderOf (c' * b') : ℤ) ∣ n - k ∨ (orderOf (c' * b') : ℤ) ∣ n + k) →
      (∀ L, ColCommon a (Subgroup.closure {a * b * a, c}) L → ColCommon a' D' L) →
      (∀ d : ℕ, Per (c' * b') (a' * r') d ↔ Prog a (a * b * a) c K₀ d) →
      ∃ L, ColCommon a' D' L ∧ Room (orderOf (c' * b')) n L ∧ HasTree a' b' c' D' χ' n) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {a * b * a, c}))
  swap
  · exact hamilton_cycle_of_odd_index a b c ha hb hc hab hac hbc hgen h3 (Nat.not_even_iff_odd.1 hv)
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have xt : χ (a * b * a) = -1 := by rw [map_mul, map_mul, xa, xb]; decide
  have ata' : a * (a * b * a) * a = b := by
    rw [show a * (a * b * a) * a = a * a * b * (a * a) by simp only [mul_assoc], I.a2, one_mul, mul_one]
  have haD : a ∉ Subgroup.closure {a * b * a, c} := by
    intro h
    have h0 : b ∈ Subgroup.closure {a * b * a, c} := by
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ h
        (Subgroup.subset_closure (by simp) : a * b * a ∈ Subgroup.closure {a * b * a, c})) h
      rwa [ata'] at this
    have h1 : Subgroup.closure {a * b * a, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | rfl | rfl)
      exacts [h, h0, Subgroup.subset_closure (by simp)]
    have h2 : Nat.card (G ⧸ Subgroup.closure {a * b * a, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  obtain ⟨t, ht⟩ : ∃ t, t = a * b * a := ⟨_, rfl⟩
  rw [← ht] at xt hr hrot har hK h2 hk hT hv haD
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc1 : t * c ≠ 1 := fun h => by
    -- then `D` has two elements, and `b = ata` is one of them
    have t2 : t * t = 1 := by rw [ht, show a * b * a * (a * b * a) = a * b * (a * a) * (b * a) by simp only [mul_assoc],
      I.a2, mul_one, show a * b * (b * a) = a * (b * b) * a by simp only [mul_assoc], I.b2, mul_one, I.a2]
    have h2 : c = t := mul_left_cancel (h.trans t2.symm)
    have hr' : r = c := by
      obtain ⟨z, h5 | h5⟩ := (HardCase.mem_dihedral t2 I.c2).1 hr
      · exact absurd (h5 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z) hrot
      · rw [h5, h, one_zpow, one_mul]
    rw [hr', h2, ht, ata'] at har
    rw [ht] at t2
    obtain ⟨z, h5 | h5⟩ := (HardCase.mem_dihedral t2 t2).1 har <;> rw [t2, one_zpow] at h5
    · rw [h5, orderOf_one] at hb; exact absurd hb (by decide)
    · rw [one_mul] at h5
      -- `b = aba` gives `(ab)² = 1`, so `ab = 1`
      have h6 : a * b * (a * b) = 1 := by
        calc a * b * (a * b) = a * b * a * b := by simp only [mul_assoc]
          _ = 1 := by rw [← h5, I.b2]
      have h7 : (a * b) ^ 3 = a * b := by rw [pow_succ, pow_two, h6, one_mul]
      rw [h3] at h7
      exact hab (mul_right_cancel (h7.symm.trans I.b2.symm))
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  obtain ⟨It, Jt, It', Jt', ata, btb, hat, hta, H, H'⟩ := third ht I braid hgen haD t1 tc
  have t2 := It.b2
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  obtain ⟨Q, _, _, π, χ', n, hker, htcK, S, E, hord, hD, hcard⟩ := exists_quot H It xa xt xc hr hrot har hK h2
  rw [hord] at hT
  rw [← hcard] at hv
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K₀ := fun x => by rw [← MonoidHom.mem_ker, hker]
  rw [← hker] at htcK
  have hLq : ∀ L, ColCommon a (Subgroup.closure {t, c}) L → ColCommon (π a) ((Subgroup.closure {t, c}).map π) L :=
    fun L hL => ReflDense.col_quot S.surj (S.ker.trans (ReflEvenCore.zpowers_le H It xa xt xc)) hL
  have hP : ∀ d : ℕ, Per (π c * π t) (π a * π r) d ↔ Prog a t c K₀ d := fun d => by
    rw [prog_map hK1, ReflShift.per_iff S.H' (⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩ :
      EvenRefl.Fl (π a) (π t) (π c) ((Subgroup.closure {t, c}).map π) χ' (π r) n)]
  -- the turn is `k` modulo `m`
  have hnk : (orderOf (π c * π t) : ℤ) ∣ n - k := by
    have e1 : π r * ((π c * π t) ^ k * π t) = 1 := by
      have := (hK1 _).2 hk
      simpa only [map_mul, map_zpow] using this
    have e2 : (π c * π t) ^ k * π t * ((π c * π t) ^ k * π t) = 1 := by
      have h5 : π t * (π c * π t) ^ k * π t = ((π c * π t) ^ k)⁻¹ := by
        have h6 : π t * (π c * π t) * (π t)⁻¹ = (π c * π t)⁻¹ := by
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_left S.H'.b2, inv_eq_of_mul_eq_one_left S.H'.c2, ← mul_assoc, mul_assoc _ (π t),
            S.H'.b2, mul_one]
        have h7 : ∀ j : ℤ, π t * (π c * π t) ^ j * (π t)⁻¹ = ((π c * π t) ^ j)⁻¹ := fun j => by
          rw [← conj_zpow, h6, inv_zpow]
        have h8 := h7 k
        rwa [inv_eq_of_mul_eq_one_left S.H'.b2] at h8
      calc (π c * π t) ^ k * π t * ((π c * π t) ^ k * π t) = (π c * π t) ^ k * (π t * (π c * π t) ^ k * π t) := by
            simp only [mul_assoc]
        _ = 1 := by rw [h5, mul_inv_cancel]
    have e3 : π r = (π c * π t) ^ k * π t := mul_right_cancel (e1.trans e2.symm)
    have e4 : (π c * π t) ^ (n : ℤ) = (π c * π t) ^ k := by
      rw [zpow_natCast]; exact mul_right_cancel (E.eq.symm.trans e3)
    rw [orderOf_dvd_iff_zpow_eq_one, zpow_sub, e4, mul_inv_cancel]
  rcases Nat.lt_or_ge (2 * n) (orderOf (π c * π t)) with h | h
  · obtain ⟨L, hL, hR, hT'⟩ := hT Q (π a) (π t) (π c) _ χ' (π r) n S.H' S.I' S.xa' S.xb' S.xc' E rfl h hD hv (Or.inl hnk) hLq hP
    obtain ⟨p, hp⟩ := by
      have := cycle_up_of_tree S E hL hR hv hT' 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have S' : Down b t c (Subgroup.closure {t, c}) χ π ((Subgroup.closure {t, c}).map π) χ' :=
      down_of H' Jt xb xt xc S.surj S.ker htcK S.χπ
    have tD' : π t ∈ (Subgroup.closure {t, c}).map π := Subgroup.mem_map_of_mem π tD
    have hat' : π a * π t = π t * π b := by rw [← map_mul, hat, map_mul]
    have hta' : π t * π a = π b * π t := by rw [← map_mul, hta, map_mul]
    have E' := fl_swap S.H'.b2 S.H'.c2 tD' S.xb' hat' hta' E
    have h5 := E.n2
    have h6 := E.nm
    have hL' : ∀ L, ColCommon a (Subgroup.closure {t, c}) L → ColCommon (π b) ((Subgroup.closure {t, c}).map π) L :=
      fun L hL => col_swap tD' S.H'.b2 (by rw [hta', mul_assoc, S.H'.b2, mul_one]) (hLq L hL)
    have hP' : ∀ d : ℕ, Per (π c * π t) (π b * (π t * π r * π t)) d ↔ Prog a t c K₀ d := fun d => by
      rw [← hP]
      have := sol_swap S.H'.b2 S.H'.c2 hta' (E.xx S.H')
      unfold ReflShift.Per
      simp only [this]
    obtain ⟨L, hL, hR, hT'⟩ := hT Q (π b) (π t) (π c) _ χ' _ _ S'.H' S'.I' S'.xa' S'.xb' S'.xc' E' rfl (by omega) hD hv
      (Or.inr (by
        obtain ⟨j, hj⟩ := hnk
        refine ⟨1 - j, ?_⟩
        rw [Nat.cast_sub h6.le, mul_sub, mul_one, ← hj]; ring)) hL' hP'
    obtain ⟨p, hp⟩ := by
      have := cycle_up_of_tree S' E' hL hR hv hT' 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

end ThreeSmall
