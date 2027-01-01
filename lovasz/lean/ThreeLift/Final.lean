import ThreeLift.Main
import ReflDense.Main
import ReflTiny.Even
import ReflTiny.Final

/-! A reflection and an odd number of rotations in `⟨aba, c⟩ ∩ a⟨aba, c⟩a`: the theorems
(`THREE_ORDERS.md`, section 7). -/

namespace ThreeRefl

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflTiny (Nice)
open ReflEv (kinds)
open Reflection (Fl exists_fl mem_of_map)
open OddOverlap (Ker least)
open ReflEvenCore (ker_form mem_rot normal_K quot_facts)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G : Type u} [Group G] [Finite G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}

/-- `Down` for the image of `D`. -/
lemma down_of {Q : Type u} [Group Q] {π : G →* Q} {χ' : Q →* ℤˣ} (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1)
    (xb : χ b = -1) (xc : χ c = -1) (hπ : Function.Surjective π) (hK : π.ker ≤ Subgroup.zpowers (b * c))
    (hbc : b * c ∉ π.ker) (hχ : ∀ x, χ' (π x) = χ x) : Down a b c D χ π (D.map π) χ' := by
  obtain ⟨I', H', -, -⟩ := quot_facts H I xa xb xc hπ hK hbc
  exact ⟨H, I, xa, xb, xc, H', I', hχ, hK, hπ⟩

/-- **The quotient by the rotations of the overlap.** There the overlap is `{1, r}`. -/
theorem exists_quot (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) {r : G}
    (hr : r ∈ D) (hrot : r ∉ Subgroup.zpowers (b * c)) (har : a * r * a ∈ D) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ D) (h2 : (r * b) ^ 2 ∉ K₀) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (π : G →* Q) (χ' : Q →* ℤˣ) (n : ℕ), π.ker = K₀ ∧ b * c ∉ K₀ ∧
      Down a b c D χ π (D.map π) χ' ∧ Fl (π a) (π b) (π c) (D.map π) χ' (π r) n ∧
      orderOf (b * c) / Nat.card K₀ = orderOf (π c * π b) ∧ Nat.card (D.map π) = 2 * orderOf (π c * π b) ∧
      Nat.card (Q ⧸ D.map π) = Nat.card (G ⧸ D) := by
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  have hnorm : K₀.Normal := normal_K H I xa xb xc hK
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  obtain ⟨n, n0, hn, e⟩ := ker_form hrotK
  have hbcK : b * c ∉ K₀ := fun h4 => h2 (Subgroup.pow_mem _ (by
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (mem_rot H I xa xb xc hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mem_rot H I xa xb xc (mul_mem hr H.b_mem) h5)
    rw [← hj]; exact Subgroup.zpow_mem _ h4 j) 2)
  let π₀ : G →* G ⧸ K₀ := QuotientGroup.mk' _
  have hπ₀ : Function.Surjective π₀ := QuotientGroup.mk'_surjective _
  have hk₀ : π₀.ker = K₀ := QuotientGroup.ker_mk' _
  have hK1 : ∀ x : G, π₀ x = 1 ↔ x ∈ K₀ := fun x => by rw [← MonoidHom.mem_ker, hk₀]
  obtain ⟨I₀, H₀, hKD₀, χ₀, hχ₀⟩ := quot_facts H I xa xb xc hπ₀ (by rwa [hk₀]) (by rwa [hk₀])
  have hzq : ∀ y ∈ Subgroup.zpowers (π₀ b * π₀ c), ∃ x ∈ Subgroup.zpowers (b * c), π₀ x = y := by
    intro y hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ⟨(b * c) ^ j, Subgroup.zpow_mem_zpowers _ _, by simp⟩
  have hrq : π₀ r ∉ Subgroup.zpowers (π₀ b * π₀ c) := fun h => by
    obtain ⟨x, hx, h1⟩ := hzq _ h
    have h4 : x⁻¹ * r ∈ K₀ := by rw [← hK1, map_mul, map_inv, h1, inv_mul_cancel]
    have := mul_mem hx (hrotK h4)
    rw [mul_inv_cancel_left] at this
    exact hrot this
  have za : χ₀ (π₀ a) = -1 := by rw [hχ₀, xa]
  have zb : χ₀ (π₀ b) = -1 := by rw [hχ₀, xb]
  have zc : χ₀ (π₀ c) = -1 := by rw [hχ₀, xc]
  obtain ⟨n', E⟩ := exists_fl (r := π₀ r) H₀ I₀ za zb zc (Subgroup.mem_map_of_mem π₀ hr) hrq
    (by rw [← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem π₀ har) (fun y hy h => by
      obtain ⟨x, hx, rfl⟩ := hzq y hy
      rw [← map_mul, ← map_mul] at h
      exact (hK1 x).2 ((hK x).2 ⟨hx, mem_of_map hKD₀ h⟩))
    (fun h => h2 ((hK1 _).1 (by rw [map_pow, map_mul]; exact h)))
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hD : Nat.card (D.map π₀) = 2 * orderOf (π₀ c * π₀ b) := by
    rw [H₀.D_eq, card_dihedral I₀, ← orderOf_inv (π₀ b * π₀ c), mul_inv_rev,
      inv_eq_of_mul_eq_one_left H₀.b2, inv_eq_of_mul_eq_one_left H₀.c2]
  have hcbK : ∀ j, (c * b) ^ j = ((b * c) ^ j)⁻¹ := fun j => by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hord : orderOf (π₀ c * π₀ b) = n := by
    have h1 : ∀ j, (π₀ c * π₀ b) ^ j = 1 ↔ (b * c) ^ j ∈ Ker b c n := fun j => by
      rw [← map_mul, ← map_pow, hK1, hcbK, inv_mem_iff, e]
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((h1 _).2 (Subgroup.mem_zpowers _)))
      (least ⟨_, by rw [hn, mul_comm]⟩ _ ((h1 _).1 (pow_orderOf_eq_one _)))
  exact ⟨G ⧸ K₀, inferInstance, this, π₀, χ₀, n', hk₀, hbcK, ⟨H, I, xa, xb, xc, H₀, I₀, hχ₀, hk₀.le.trans hrotK, hπ₀⟩,
    E, by rw [hord, hn, Nat.mul_div_cancel_left _ hq], hD, Subgroup.index_map_eq _ hπ₀ hKD₀⟩

end

/-- For `|abac|/|K₀|` odd the square of `r·aba` is not in `K₀`. -/
lemma sq_notMem_of_odd {G : Type u} [Group G] [Finite G] {a b c t r : G} (t2 : t * t = 1) (c2 : c * c = 1)
    (ata : a * t * a = b) (hbD : b ∉ Subgroup.closure {t, c}) (hr : r ∈ Subgroup.closure {t, c})
    (hrot : r ∉ Subgroup.zpowers (t * c)) (har : a * r * a ∈ Subgroup.closure {t, c}) (a2 : a * a = 1)
    {K₀ : Subgroup G} (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (t * c) ∧ a * x * a ∈ Subgroup.closure {t, c})
    (ho : Odd (orderOf (t * c) / Nat.card K₀)) : (r * t) ^ 2 ∉ K₀ := fun h => by
  obtain ⟨z, h1 | h1⟩ := (HardCase.mem_dihedral t2 c2).1 hr
  · exact hrot (h1 ▸ Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) z)
  have h2 : r * t = (t * c) ^ (z - 1) := by
    rw [h1, zpow_sub_one, mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left c2, mul_assoc]
  have hrotK : K₀ ≤ Subgroup.zpowers (t * c) := fun x hx => ((hK x).1 hx).1
  obtain ⟨n, -, hn, e⟩ := ker_form hrotK
  rw [hn, Nat.mul_div_cancel_left _ Nat.card_pos] at ho
  have h3 : (r * t) ^ n ∈ K₀ := by
    rw [h2, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, e]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _
  have h4 : r * t ∈ K₀ := by
    obtain ⟨j, hj⟩ := ho
    rw [hj, pow_succ, pow_mul] at h3
    exact (K₀.mul_mem_cancel_left (Subgroup.pow_mem _ h j)).1 h3
  have h5 := ((hK _).1 h4).2
  refine hbD ?_
  have h6 : b = (a * r * a)⁻¹ * (a * (r * t) * a) := by
    have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left a2
    rw [← ata, mul_inv_rev, mul_inv_rev, ia, show a * (r⁻¹ * a) * (a * (r * t) * a) =
      a * r⁻¹ * (a * a) * r * t * a by simp only [mul_assoc], a2, mul_one, inv_mul_cancel_right]
  rw [h6]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ har) h5

/-- The theorems below together. -/
theorem overlap_core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hodd : Odd (Nat.card K₀)) (h41 : 41 ≤ orderOf (a * b * a * c) / Nat.card K₀)
    (hm : (r * (a * b * a)) ^ 2 ∉ K₀ ∧ (∃ L, ColCommon a (Subgroup.closure {a * b * a, c}) L ∧
        Nice (orderOf (a * b * a * c) / Nat.card K₀) L) ∨
      Odd (orderOf (a * b * a * c) / Nat.card K₀) ∧
        ((orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨ 51 ≤ orderOf (a * b * a * c) / Nat.card K₀) ∨
      (r * (a * b * a)) ^ 2 ∉ K₀ ∧
        (∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a * x * (a * x * a)⁻¹ * x⁻¹ ∈ K₀ → x ∈ K₀) ∧
        (kinds (orderOf (a * b * a * c) / Nat.card K₀) ≤ 1 ∨ 51 ≤ orderOf (a * b * a * c) / Nat.card K₀) ∧
        orderOf (a * b * a * c) / Nat.card K₀ ≠ 60 ∧ orderOf (a * b * a * c) / Nat.card K₀ ≠ 84) :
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
  rw [← ht] at xt hr hrot har hK h41 hm hv haD
  have tc1 : t * c ≠ 1 := fun h => by
    rw [h, orderOf_one] at h41
    have := Nat.div_le_self 1 (Nat.card K₀)
    omega
  have t1 : t ≠ 1 := fun h => by rw [h, map_one] at xt; exact absurd xt (by decide)
  have tc : t ≠ c := fun h => tc1 (by rw [h, I.c2])
  obtain ⟨It, Jt, It', Jt', ata, btb, hat, hta, H, H'⟩ := third ht I braid hgen haD t1 tc
  have t2 := It.b2
  have tD : t ∈ Subgroup.closure {t, c} := Subgroup.subset_closure (by simp)
  have h2 : (r * t) ^ 2 ∉ K₀ := by
    rcases hm with ⟨h, -⟩ | ⟨ho, -⟩ | ⟨h, -⟩
    · exact h
    swap
    · exact h
    · exact sq_notMem_of_odd t2 I.c2 ata H'.a_notMem hr hrot har I.a2 hK ho
  obtain ⟨Q, _, _, π, χ', n, hker, htcK, S, E, hord, hD, hcard⟩ := exists_quot H It xa xt xc hr hrot har hK h2
  rw [hord] at h41 hm
  rw [← hcard] at hv
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ K₀ := fun x => by rw [← MonoidHom.mem_ker, hker]
  rw [← hker] at hodd htcK
  -- common neighbours in the quotient
  obtain ⟨L, hL, hN⟩ : ∃ L, ColCommon (π a) ((Subgroup.closure {t, c}).map π) L ∧
      Nice (orderOf (π c * π t)) L := by
    rcases hm with ⟨-, L, hL, h4⟩ | ⟨ho, h4⟩ | ⟨-, hcom, h4, h60, h84⟩
    · exact ⟨L, ReflDense.col_quot S.surj (S.ker.trans (ReflEvenCore.zpowers_le H It xa xt xc)) hL, h4⟩
    · exact ⟨_, ReflLift.col_odd S.H' S.xa' S.xb' S.xc' E ho, (ReflTiny.odd_nums ho h41 h4).1⟩
    · refine ⟨_, ReflTiny.col_kinds S.H' S.xa' S.xb' S.xc' E (by omega) fun d h => ?_,
        ReflTiny.nice_kinds h41 h4 h60 h84⟩
      have hx : (c * t) ^ d ∈ Subgroup.zpowers (t * c) := by
        have e : c * t = (t * c)⁻¹ := by
          rw [mul_inv_rev, inv_eq_of_mul_eq_one_left t2, inv_eq_of_mul_eq_one_left I.c2]
        rw [e]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
      have h1 := hcom _ hx (by
        rw [← hK1]
        simp only [map_mul, map_inv, map_zpow]
        rw [h.eq]; group)
      rw [← map_mul, ← map_zpow]
      exact (hK1 _).2 h1
  rcases Nat.lt_or_ge (2 * n) (orderOf (π c * π t)) with h | h
  · obtain ⟨p, hp⟩ := by
      have := cycle_up S E hodd h hL hD hN hv 1
      rw [ata] at this; exact this
    exact ⟨1, p, by convert hp⟩
  · have S' : Down b t c (Subgroup.closure {t, c}) χ π ((Subgroup.closure {t, c}).map π) χ' :=
      down_of H' Jt xb xt xc S.surj S.ker htcK S.χπ
    have tD' : π t ∈ (Subgroup.closure {t, c}).map π := Subgroup.mem_map_of_mem π tD
    have hat' : π a * π t = π t * π b := by rw [← map_mul, hat, map_mul]
    have hta' : π t * π a = π b * π t := by rw [← map_mul, hta, map_mul]
    have E' := fl_swap S.H'.b2 S.H'.c2 tD' S.xb' hat' hta' E
    have := E.n2
    have := E.nm
    have hL' : ColCommon (π b) ((Subgroup.closure {t, c}).map π) L :=
      col_swap tD' S.H'.b2 (by rw [hta', mul_assoc, S.H'.b2, mul_one]) hL
    obtain ⟨p, hp⟩ := by
      have := cycle_up S' E' hodd (by omega) hL' hD hN hv 1
      rw [btb, Set.insert_comm] at this; exact this
    exact ⟨1, p, by convert hp⟩

/-- **A reflection and an odd number of rotations in the overlap of the third side.** A finite group is generated by
distinct involutions `a, b, c` with `(ab)³ = 1`. Let `D = ⟨aba, c⟩`, let `K₀` be the group of all powers of `abac` in
`D ∩ aDa`, of odd order, and let `D ∩ aDa` also contain a reflection `r` of `D` with `(r·aba)² ∉ K₀`. Two points
(cosets of `D`) on a common hexagon have at most `L` common neighbours, and the pair of `m = |abac|/|K₀|` and `L` is one of
those in `Nice`: `L ≤ 2` and `m ≥ 41`, or `L ≤ 4` and `m ≥ 51`, or `L ≤ 8` and `m ≥ 105`, or `m` is at least `85`,
`18L + 21` and `L² + 8L + 32`. Then the Cayley graph has a Hamilton cycle. The number `m` may be odd or even, and there is
no condition on `|K₀|`, `|ac|`, `|bc|` or on the overlaps of `⟨a, c⟩` and `⟨b, c⟩`. -/
theorem hamilton_cycle_of_third_overlap_few {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hodd : Odd (Nat.card K₀)) (h2 : (r * (a * b * a)) ^ 2 ∉ K₀) {L : ℕ}
    (hL : ColCommon a (Subgroup.closure {a * b * a, c}) L) (hN : Nice (orderOf (a * b * a * c) / Nat.card K₀) L) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  overlap_core ha hb hc hab hac hbc hgen h3 hr hrot har hK hodd
    (by rcases hN with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega) (Or.inl ⟨h2, L, hL, hN⟩)

/-- **The same with an explicit bound.** If `m = |abac|/|K₀|` is odd and at least `51`, or a prime power at least `41`, no
other condition is needed: the overlap `D ∩ aDa` contains a reflection and an odd number `|K₀|` of rotations, and the
Cayley graph has a Hamilton cycle. Both numbers are odd if `|abac|` is odd. -/
theorem hamilton_cycle_of_third_overlap_primes {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hodd : Odd (Nat.card K₀)) (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (hm : 41 ≤ orderOf (a * b * a * c) / Nat.card K₀)
    (h51 : (orderOf (a * b * a * c) / Nat.card K₀).primeFactors.card ≤ 1 ∨
      51 ≤ orderOf (a * b * a * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  overlap_core ha hb hc hab hac hbc hgen h3 hr hrot har hK hodd hm (Or.inr (Or.inl ⟨ho, h51⟩))

/-- **Every odd index from `47` on.** -/
theorem hamilton_cycle_of_third_overlap {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hodd : Odd (Nat.card K₀)) (ho : Odd (orderOf (a * b * a * c) / Nat.card K₀))
    (hm : 47 ≤ orderOf (a * b * a * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  hamilton_cycle_of_third_overlap_primes ha hb hc hab hac hbc hgen h3 hr hrot har hK hodd ho (by omega)
    (odd_from_47 ho hm)

/-- **No commuting powers, odd or even index.** `D = ⟨aba, c⟩`, the overlap `D ∩ aDa` contains a reflection `r` with
`(r·aba)² ∉ K₀` and an odd number `|K₀|` of rotations, and a power `x` of `abac` commutes modulo `K₀` with `axa` only if
`x ∈ K₀`. If `m = |abac|/|K₀|` is at least `51` and not `60` or `84`, or if `m ≥ 41` and `kinds m ≤ 1` (the number of odd
primes dividing `m`, plus one if `4 ∣ m`), then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_third_overlap_no_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {a * b * a, c}) (hrot : r ∉ Subgroup.zpowers (a * b * a * c))
    (har : a * r * a ∈ Subgroup.closure {a * b * a, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (a * b * a * c) ∧ a * x * a ∈ Subgroup.closure {a * b * a, c})
    (hodd : Odd (Nat.card K₀)) (h2 : (r * (a * b * a)) ^ 2 ∉ K₀)
    (hcom : ∀ x ∈ Subgroup.zpowers (a * b * a * c), a * x * a * x * (a * x * a)⁻¹ * x⁻¹ ∈ K₀ → x ∈ K₀)
    (hm : 41 ≤ orderOf (a * b * a * c) / Nat.card K₀)
    (h51 : kinds (orderOf (a * b * a * c) / Nat.card K₀) ≤ 1 ∨ 51 ≤ orderOf (a * b * a * c) / Nat.card K₀)
    (h60 : orderOf (a * b * a * c) / Nat.card K₀ ≠ 60) (h84 : orderOf (a * b * a * c) / Nat.card K₀ ≠ 84) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  overlap_core ha hb hc hab hac hbc hgen h3 hr hrot har hK hodd hm (Or.inr (Or.inr ⟨h2, hcom, h51, h60, h84⟩))

end ThreeRefl
