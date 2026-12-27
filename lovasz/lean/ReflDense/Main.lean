import ReflDense.Lift
import Reflection.Main

/-! Hamilton cycles if `D ∩ aDa` contains a reflection, without a condition on the common neighbours
of points that are not on a common hexagon, and for odd `|bc|` without any such condition. -/

namespace ReflDense

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker least sign_K)
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_choice2 one_cycle_lift
open Dense (ColCommon)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

section
variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {π : G →* Q}

/-- Common neighbours in `G/K₀`. -/
lemma col_quot [Finite G] (hπ : Function.Surjective π) (hK : π.ker ≤ D) {L : ℕ}
    (hL : ColCommon a D L) : ColCommon (π a) (D.map π) L := by
  have hiff : ∀ x y : G, ((x : G ⧸ D) = y ↔ (π x : Q ⧸ D.map π) = π y) := fun x y => by
    rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
    exact ⟨Subgroup.mem_map_of_mem π, mem_of_map hK⟩
  let φ : G ⧸ D → Q ⧸ D.map π :=
    Quotient.lift (fun x : G => (π x : Q ⧸ D.map π)) fun x y h =>
      (hiff x y).1 (QuotientGroup.eq.2 (QuotientGroup.leftRel_apply.1 h))
  have φm : ∀ x : G, φ (x : G ⧸ D) = (π x : Q ⧸ D.map π) := fun _ => rfl
  have hsurj : ∀ p, ∃ x : G, (π x : Q ⧸ D.map π) = p := fun p => by
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨x, rfl⟩ := hπ q
    exact ⟨x, rfl⟩
  have hnb : ∀ x y : G, Nb (π a) (D.map π) (π x : Q ⧸ D.map π) (π y : Q ⧸ D.map π) →
      Nb a D (x : G ⧸ D) (y : G ⧸ D) := by
    rintro x y ⟨q, h1, h2⟩
    obtain ⟨z, rfl⟩ := hπ q
    rw [← map_mul] at h2
    exact ⟨z, (hiff _ _).2 h1, (hiff _ _).2 h2⟩
  intro p q hpq
  obtain ⟨x, rfl⟩ := hsurj p
  obtain ⟨y, rfl⟩ := hsurj q
  refine le_trans ?_ (hL (x : G ⧸ D) (y : G ⧸ D) (hnb _ _ hpq))
  refine le_trans (Set.ncard_le_ncard (t := φ '' {r | Nb a D (x : G ⧸ D) r ∧ Nb a D (y : G ⧸ D) r})
    ?_ (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))
  rintro w ⟨h1, h2⟩
  obtain ⟨z, rfl⟩ := hsurj w
  exact ⟨(z : G ⧸ D), ⟨hnb _ _ h1, hnb _ _ h2⟩, φm z⟩

end

/-- The two theorems below together. -/
theorem core {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hodd : Odd (Nat.card K₀)) (h2 : (r * b) ^ 2 ∉ K₀)
    (hm : (10 ^ 64 ≤ orderOf (b * c) / Nat.card K₀ ∧ ((r * b) ^ 3 * (a * r)) ^ 3 ∉ K₀ ∧
        ∃ L, ColCommon a (Subgroup.closure {b, c}) L ∧
          10 ^ 35 * L ≤ orderOf (b * c) / Nat.card K₀) ∨
      Odd (orderOf (b * c)) ∧ 10 ^ 142 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  suffices hs : ∃ col, Valid a b c col ∧ ∀ x, (fac a b c col).Reachable 1 x by
    obtain ⟨col, h1, h2⟩ := hs
    exact I.hamiltonian h1 h2
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have hsub : Subgroup.zpowers (b * c) ≤ Subgroup.closure {b, c} := by
    rw [Subgroup.zpowers_le]; exact mul_mem H.b_mem H.c_mem
  have hrotK : K₀ ≤ Subgroup.zpowers (b * c) := fun x hx => ((hK x).1 hx).1
  -- even elements of `D` are powers of `bc`
  have hrotD : ∀ x ∈ Subgroup.closure {b, c}, χ x = 1 → x ∈ Subgroup.zpowers (b * c) := by
    intro x hx h
    obtain ⟨j, hj, h1 | h1⟩ := mem_coset (u := 1) (x := x) H
      (by rw [QuotientGroup.eq]; simpa using inv_mem hx)
    · rw [h1, one_mul, show c * b = (b * c)⁻¹ by rw [mul_inv_rev, ib, ic]]
      exact Subgroup.pow_mem _ (inv_mem (Subgroup.mem_zpowers _)) j
    · rw [h1, one_mul, map_mul, map_pow, map_mul, xb, xc] at h; simp at h
  -- `K₀ = ⟨(bc)ⁿ⟩`
  have m0 : 0 < orderOf (b * c) := orderOf_pos _
  have hdvd : Nat.card K₀ ∣ orderOf (b * c) := by
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hrotK
  obtain ⟨n, hn⟩ := hdvd
  have hq : 0 < Nat.card K₀ := Nat.card_pos
  have hn' : orderOf (b * c) / Nat.card K₀ = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have e : K₀ = Subgroup.zpowers ((b * c) ^ n) := by
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) ?_
    · obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrotK hx)
      have h4 : (b * c) ^ (j * Nat.card K₀) = 1 := by
        have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hx⟩ : K₀)))
        rw [pow_mul]
        exact this
      have h5 := orderOf_dvd_of_pow_eq_one h4
      rw [hn, mul_comm j] at h5
      obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left hq h5
      beta_reduce
      rw [ht, pow_mul]
      exact Subgroup.npow_mem_zpowers _ _
    · rw [Nat.card_zpowers, orderOf_pow_of_dvd n0.ne' ⟨_, by rw [hn, mul_comm]⟩, hn,
        Nat.mul_div_cancel _ n0]
  have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s := by
    rintro s (rfl | rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left I.a2, ib, ic]
  have hnorm : K₀.Normal := by
    have key : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ K₀, s * x * s⁻¹ ∈ K₀ := by
      have inv : ∀ s, (∀ k : ℕ, s * (b * c) ^ k * s = ((b * c) ^ k)⁻¹) → s⁻¹ = s →
          ∀ x ∈ K₀, s * x * s⁻¹ ∈ K₀ := by
        intro s h1 h2 x hx
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrotK hx)
        rw [h2]
        have := K₀.inv_mem hx
        rwa [← h1 k] at this
      intro s hs' x hx
      rcases hs' with rfl | rfl | rfl
      · rw [inv_eq_of_mul_eq_one_left I.a2]
        obtain ⟨h1, h2⟩ := (hK x).1 hx
        refine (hK _).2 ⟨hrotD _ h2 ?_, ?_⟩
        · obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 h1
          simp [xa, xb, xc]
        · rw [show s * (s * x * s) * s = (s * s) * x * (s * s) by group, I.a2, one_mul, mul_one]
          exact hsub h1
      · exact inv s (fun k => CoreWalk.conj_b (n := k) I) ib x hx
      · exact inv s (fun k => CoreWalk.conj_c (n := k) I) ic x hx
    refine ⟨fun x hx y => ?_⟩
    have hy : y ∈ Subgroup.closure {a, b, c} := by rw [hgen]; trivial
    induction hy using Subgroup.closure_induction_right generalizing x with
    | one => simpa using hx
    | mul_right y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
    | mul_inv_cancel y _ s hs' ih =>
      have := ih _ (key s hs' x hx)
      rw [hs s hs']
      rwa [show y * (s * x * s⁻¹) * y⁻¹ = y * s * x * (y * s)⁻¹ by group] at this
  rw [hn'] at hm
  subst e
  have O : OddNormal a b c n :=
    ⟨n0, ⟨_, by rw [hn, mul_comm]⟩, hnorm, by rwa [Nat.card_zpowers] at hodd⟩
  -- the quotient
  have hN := O.normal
  let π : G →* G ⧸ Ker b c n := QuotientGroup.mk' _
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective _
  have hker : π.ker = Ker b c n := QuotientGroup.ker_mk' _
  have hKD : π.ker ≤ Subgroup.closure {b, c} := by rw [hker]; exact hrotK.trans hsub
  have hK1 : ∀ x : G, π x = 1 ↔ x ∈ Ker b c n := fun x => by
    rw [← MonoidHom.mem_ker, hker]
  have hKχ : ∀ x ∈ Ker b c n, χ x = 1 := fun x hx => sign_K xb xc hx
  have hne : ∀ x y : G, y * y = 1 → π x = π y → x * y ∈ Ker b c n := fun x y hy h => by
    rw [← hK1, map_mul, h, ← map_mul, hy, map_one]
  have h1ne : ∀ s : G, χ s = -1 → π s ≠ 1 := fun s hs h => by
    have := hKχ s ((hK1 s).1 h)
    rw [hs] at this; exact absurd this (by decide)
  have aD : ∀ s ∈ Subgroup.closure {b, c}, s * s = 1 → π a ≠ π s := fun s hs h2 h => by
    have h4 := hKD (hker ▸ hne a s h2 h)
    have := mul_mem h4 hs
    rw [mul_assoc, h2, mul_one] at this
    exact haD this
  let χq : G ⧸ Ker b c n →* ℤˣ := QuotientGroup.lift _ χ hKχ
  have ya : χq (π a) = -1 := xa
  have yb : χq (π b) = -1 := xb
  have yc : χq (π c) = -1 := xc
  have hzq : ∀ y ∈ Subgroup.zpowers (π b * π c), ∃ x ∈ Subgroup.zpowers (b * c), π x = y := by
    intro y hy
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact ⟨(b * c) ^ j, Subgroup.zpow_mem_zpowers _ _, by simp⟩
  have hrq : π r ∉ Subgroup.zpowers (π b * π c) := fun h => by
    obtain ⟨x, hx, h1⟩ := hzq _ h
    have h4 : x⁻¹ * r ∈ Ker b c n := by rw [← hK1, map_mul, map_inv, h1, inv_mul_cancel]
    have := mul_mem hx (hrotK h4)
    rw [mul_inv_cancel_left] at this
    exact hrot this
  have Iq : Invs (π a) (π b) (π c) := by
    refine ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one],
      by rw [← map_mul, I.c2, map_one], h1ne a xa, h1ne b xb, h1ne c xc, aD b H.b_mem I.b2,
      aD c H.c_mem I.c2, fun h => ?_⟩
    -- if `b = c` modulo `K₀`, then `rb ∈ K₀`
    refine h2 (Subgroup.pow_mem _ ?_ 2)
    have h4 : b * c ∈ Ker b c n := hne b c I.c2 h
    have h5 : χ (r * b) = 1 := by
      rcases Int.units_eq_one_or (χ r) with h6 | h6
      · exact absurd (hrotD r hr h6) hrot
      · rw [map_mul, h6, xb]; decide
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (hrotD _ (mul_mem hr H.b_mem) h5)
    rw [← hj]; exact Subgroup.zpow_mem _ h4 j
  have Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) := by
    refine ⟨⟨Iq.a2, Iq.b2, ?_, Subgroup.mem_map_of_mem π H.b_mem⟩, Iq.c2, ?_, ?_, ?_⟩
    · simp only [← map_mul, braid]
    · rw [MonoidHom.map_closure, Set.image_pair]
    · rw [show ({π a, π b, π c} : Set _) = π '' {a, b, c} by
        rw [Set.image_insert_eq, Set.image_pair], ← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ hπ]
    · exact fun h => haD (mem_of_map hKD h)
  have hord : orderOf (π b * π c) = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (least O.dvd _ ?_)
    · rw [← map_mul, ← map_pow, hK1]; exact Subgroup.mem_zpowers _
    · rw [← hK1, map_pow, map_mul]; exact pow_orderOf_eq_one _
  have hidx : Nat.card ((G ⧸ Ker b c n) ⧸ (Subgroup.closure {b, c}).map π) =
      Nat.card (G ⧸ Subgroup.closure {b, c}) := Subgroup.index_map_eq _ hπ hKD
  have : Fintype (G ⧸ Ker b c n) := Fintype.ofFinite _
  have hDcard : Nat.card ((Subgroup.closure {b, c}).map π) = 2 * orderOf (π b * π c) := by
    rw [Hq.D_eq]; exact card_dihedral Iq
  have hcb : orderOf (π b * π c) = orderOf (π c * π b) := by
    rw [← orderOf_inv (π b * π c), mul_inv_rev, inv_eq_of_mul_eq_one_left Hq.b2,
      inv_eq_of_mul_eq_one_left Hq.c2]
  obtain ⟨n', E⟩ := exists_fl (r := π r) Hq Iq ya yb yc (Subgroup.mem_map_of_mem π hr) hrq
    (by rw [← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem π har) (fun y hy h => by
      obtain ⟨x, hx, rfl⟩ := hzq y hy
      rw [← map_mul, ← map_mul] at h
      exact (hK1 x).2 ((hK x).2 ⟨hx, mem_of_map hKD h⟩))
    (fun h => h2 ((hK1 _).1 (by rw [map_pow, map_mul]; exact h)))
  obtain ⟨g, i, neg, R⟩ := exists_ring Hq ya yb yc E
  rw [hcb] at hDcard hord
  rcases hm with ⟨hm0, h5, L, hL, hm⟩ | ⟨ho, hm⟩
  · refine one_cycle_lift O H I xb xc hπ hker Hq Iq ya yb yc E R (by rw [hidx]; exact hv) hDcard
      (col_quot hπ hKD hL) (by rw [hord]; exact hm0) (by rw [hord]; exact hm) fun h => h5 ?_
    have h6 := ((h.neg (E.xx Hq)).cube (E.xx Hq))
    have h7 : (π c * π b) ^ (- -(3 * n' : ℤ)) = (π r * π b) ^ 3 := by
      rw [neg_neg, E.eq, mul_assoc, Hq.b2, mul_one, ← pow_mul, ← zpow_natCast]
      congr 1; push_cast; ring
    rw [h7] at h6
    exact (hK1 _).1 (by simpa only [map_pow, map_mul] using h6)
  · have hoq : Odd (orderOf (π c * π b)) := by
      rw [hord]; exact Odd.of_dvd_nat ho ⟨_, by rw [hn, mul_comm]⟩
    obtain ⟨L, hL, hL4⟩ := col_odd Hq ya yb yc E hoq
    refine one_cycle_lift O H I xb xc hπ hker Hq Iq ya yb yc E R (by rw [hidx]; exact hv) hDcard
      hL (by rw [hord]; exact le_trans (by norm_num) hm) ?_ (sol_three Hq ya yb yc E hoq)
    rw [hord] at hL4 ⊢
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Nat.zero_le _) ?_
    calc (10 ^ 35 * L) ^ 4 = 10 ^ 140 * L ^ 4 := by ring
      _ ≤ 10 ^ 140 * (16 * n ^ 3) := Nat.mul_le_mul_left _ hL4
      _ ≤ 10 ^ 142 * n ^ 3 := by omega
      _ ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hm
      _ = n ^ 4 := by ring

/-- **Few common neighbours of the points of a hexagon.** As Theorem C of `ODD_OVERLAP.md`, but only
for two points on a common hexagon the number of common neighbours is bounded, by `L`. A finite group
is generated by distinct involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`. The group `D ∩ aDa`
contains an element `r` that is not a power of `bc`; its subgroup `K₀` of powers of `bc` has odd
order; `(rb)² ∉ K₀` and `((rb)³ar)³ ∉ K₀` (both hold if `|bc|` is odd). If `|bc| / |K₀|` is at least
`10³⁵ L` and `10⁶⁴`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_reflection_few {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hodd : Odd (Nat.card K₀)) (h2 : (r * b) ^ 2 ∉ K₀) (h5 : ((r * b) ^ 3 * (a * r)) ^ 3 ∉ K₀)
    {L : ℕ} (hL : ColCommon a (Subgroup.closure {b, c}) L)
    (hm : 10 ^ 35 * L ≤ orderOf (b * c) / Nat.card K₀)
    (hm0 : 10 ^ 64 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  core ha hb hc hab hac hbc hgen h3 hr hrot har hK hodd h2 (Or.inl ⟨hm0, h5, L, hL, hm⟩)

/-- **Odd `|bc|`.** A finite group is generated by distinct involutions `a, b, c` with `(ab)³ = 1`;
`D = ⟨b, c⟩`, and `|bc|` is odd. The group `D ∩ aDa` contains an element `r` that is not a power of
`bc`, and `K₀` is its subgroup of powers of `bc`. If `|bc| / |K₀| ≥ 10¹⁴²`, then the Cayley graph has
a Hamilton cycle. There is no condition on common neighbours. -/
theorem hamilton_cycle_of_reflection_odd {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (ho : Odd (orderOf (b * c)))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hm : 10 ^ 142 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  have haD : a ∉ Subgroup.closure {b, c} := by
    intro h
    have h1 : Subgroup.closure {b, c} = ⊤ := by
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      rintro x (rfl | hx)
      · exact h
      · exact Subgroup.subset_closure hx
    have h2 : Nat.card (G ⧸ Subgroup.closure {b, c}) = 1 := by
      rw [h1]; exact Subgroup.index_top
    rw [h2] at hv
    exact absurd hv (by decide)
  refine core ha hb hc hab hac hbc hgen h3 hr hrot har hK ?_ (fun h => ?_) (Or.inr ⟨ho, hm⟩)
  · refine Odd.of_dvd_nat ho ?_
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le fun x hx => ((hK x).1 hx).1
  · exact sq_notMem I (PathTheorem.braid_of_pow I h3) hgen ho hr hrot har haD ((hK _).1 h).2

end ReflDense
