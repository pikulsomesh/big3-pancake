import EvenRefl.Cycle

/-! Even `|bc|` and a reflection `r` in `D ∩ aDa`: the Cayley graph has a Hamilton cycle if `|bc|/|K₀|`
is large compared with the number of common neighbours of two points. -/

namespace EvenRefl

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (Ker least sign_K)
open Reflection (mem_of_map common_quot)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- The common part. Modulo `K₀` the element `r` is `(cb)ⁿb`; the condition is on this `n`. -/
theorem hamilton_cycle_aux {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (he : Even (orderOf (b * c)))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J)
    (hJm : 10 ^ 6 * J ≤ orderOf (b * c) / Nat.card K₀)
    (hsz : 0 < J → ∀ n, 0 < n → n < orderOf (b * c) / Nat.card K₀ →
      (∀ k < orderOf (b * c) / Nat.card K₀, r = (c * b) ^ k * b → k = n) →
      10 ^ 9 * J ≤ min n (orderOf (b * c) / Nat.card K₀ - n) ∨
      (r * c ∉ K₀ ∧ r * (b * c * b) ∉ K₀ ∧
        9 * min n (orderOf (b * c) / Nat.card K₀ - n) ^ 2 * J ≤ orderOf (b * c) / Nat.card K₀ ∧
        32000 * min n (orderOf (b * c) / Nat.card K₀ - n) ≤ orderOf (b * c) / Nat.card K₀)) :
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
  rw [hn'] at hJm hsz
  subst e
  have O : RotN a b c n := ⟨n0, ⟨_, by rw [hn, mul_comm]⟩, hnorm⟩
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
  have hJ1 : 1 ≤ J := by
    have q1 : ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) ≠ (a : G) := by
      have := H.ne1 1; rwa [one_mul] at this
    refine le_trans ?_ (hJ _ _ q1)
    rw [Nat.one_le_iff_ne_zero, Ne, Set.ncard_eq_zero (Set.toFinite _), ← Ne, ← Set.nonempty_iff_ne_empty]
    refine ⟨((b * a : G) : G ⧸ _), ⟨b, (QuotientGroup.eq.2 (by simpa using H.b_mem)), rfl⟩, ⟨a * b, H.pb _, ?_⟩⟩
    rw [braid, QuotientGroup.mk_mul_of_mem _ H.b_mem]
  have hord : orderOf (π b * π c) = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (least O.dvd _ ?_)
    · rw [← map_mul, ← map_pow, hK1]; exact Subgroup.mem_zpowers _
    · rw [← hK1, map_pow, map_mul]; exact pow_orderOf_eq_one _
  have Iq : Invs (π a) (π b) (π c) := by
    refine ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one],
      by rw [← map_mul, I.c2, map_one], h1ne a xa, h1ne b xb, h1ne c xc, aD b H.b_mem I.b2,
      aD c H.c_mem I.c2, fun h => ?_⟩
    rw [h, ← map_mul, I.c2, map_one, orderOf_one] at hord
    omega
  have Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) := by
    refine ⟨⟨Iq.a2, Iq.b2, ?_, Subgroup.mem_map_of_mem π H.b_mem⟩, Iq.c2, ?_, ?_, ?_⟩
    · simp only [← map_mul, braid]
    · rw [MonoidHom.map_closure, Set.image_pair]
    · rw [show ({π a, π b, π c} : Set _) = π '' {a, b, c} by
        rw [Set.image_insert_eq, Set.image_pair], ← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ hπ]
    · exact fun h => haD (mem_of_map hKD h)
  have hidx : Nat.card ((G ⧸ Ker b c n) ⧸ (Subgroup.closure {b, c}).map π) =
      Nat.card (G ⧸ Subgroup.closure {b, c}) := Subgroup.index_map_eq _ hπ hKD
  have : Fintype (G ⧸ Ker b c n) := Fintype.ofFinite _
  have hDcard : Nat.card ((Subgroup.closure {b, c}).map π) = 2 * orderOf (π b * π c) := by
    rw [Hq.D_eq]; exact card_dihedral Iq
  have hcb : orderOf (π b * π c) = orderOf (π c * π b) := by
    rw [← orderOf_inv (π b * π c), mul_inv_rev, inv_eq_of_mul_eq_one_left Hq.b2,
      inv_eq_of_mul_eq_one_left Hq.c2]
  have hrb : π r ≠ π b := fun h => haD (by
    have h4 := (hK _).1 (hne r b I.b2 h)
    have h5 : a * b * a ∈ Subgroup.closure ({b, c} : Set G) := by
      have := mul_mem (inv_mem har) h4.2
      rwa [show (a * r * a)⁻¹ * (a * (r * b) * a) = a⁻¹ * b * a by group,
        inv_eq_of_mul_eq_one_left I.a2] at this
    rw [braid] at h5
    have h6 := mul_mem (mul_mem H.b_mem h5) H.b_mem
    rwa [show b * (b * a * b) * b = b * b * a * (b * b) by group, I.b2, one_mul, mul_one] at h6)
  obtain ⟨n', E⟩ := exists_fl (r := π r) Hq Iq ya yb yc (Subgroup.mem_map_of_mem π hr) hrq
    (by rw [← map_mul, ← map_mul]; exact Subgroup.mem_map_of_mem π har) hrb (fun y hy h => by
      obtain ⟨x, hx, rfl⟩ := hzq y hy
      rw [← map_mul, ← map_mul] at h
      exact (hK1 x).2 ((hK x).2 ⟨hx, mem_of_map hKD h⟩))
  rw [hcb] at hDcard hord
  have hJq := common_quot hπ hKD hJ
  have hlt := E.nm
  rw [hord] at hlt
  have hun : ∀ k < n, r = (c * b) ^ k * b → k = n' := fun k hk h => by
    have h4 := E.eq
    rw [h, map_mul, map_pow, map_mul] at h4
    exact pow_injOn_Iio_orderOf (show k < orderOf (π c * π b) by rwa [hord])
      (show n' < orderOf (π c * π b) by rwa [hord]) (mul_right_cancel h4)
  have hev : Even (orderOf (c * b)) := by
    rwa [← orderOf_inv (c * b), mul_inv_rev, ib, ic]
  have hch : ∃ f, Chosen (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) (π r) n' (min n' (n - n')) f := by
    rcases hsz hJ1 n' E.n0 hlt hun with h | ⟨k1, k2, h5, h6⟩
    · exact choice_near Hq ya yb yc E hJq (by rw [hord]) h
    · have h4 : 2 ≤ min n' (n - n') := by
        have h0 := E.n0
        have e1 : n' ≠ 1 := fun h => k1 (hne r c I.c2 (by
          rw [E.eq, h, pow_one, mul_assoc, Iq.b2, mul_one]))
        have e2 : n' + 1 ≠ n := fun h => k2 (hne r (b * c * b) (by
          rw [show b * c * b * (b * c * b) = b * (c * (b * b) * c) * b by simp only [mul_assoc], I.b2,
            mul_one, I.c2, mul_one, I.b2]) (by
          have h7 : (π c * π b) ^ n' * (π c * π b) = 1 := by
            rw [← pow_succ, h]; exact orderOf_dvd_iff_pow_eq_one.1 (by rw [hord])
          have h8 : (π c * π b) ^ n' = π b * π c := by
            rw [eq_inv_of_mul_eq_one_left h7, mul_inv_rev, inv_eq_of_mul_eq_one_left Iq.b2,
              inv_eq_of_mul_eq_one_left Iq.c2]
          rw [E.eq, h8, map_mul, map_mul]))
        omega
      exact choice_far Hq ya yb yc E hJq (by rw [hord]) h4 (by rwa [hord]) (by rwa [hord])
  obtain ⟨f, hf⟩ := hch
  exact one_cycle_refl O H I xa xb xc hπ hker hKD Hq Iq ya yb yc E hv hev hDcard hJq
    (by rwa [hord]) (by rw [hord]; omega) (by rw [hord]) hf

/-- **`|bc|` even, a reflection in the overlap.** A finite group is generated by distinct involutions
`a, b, c` with `(ab)³ = 1`; `|bc|` is even; `D = ⟨b, c⟩`. The group `D ∩ aDa` contains an element `r`
that is not a power of `bc`, and `K₀` is its subgroup of powers of `bc`, of any order. Modulo `K₀` the
element `r` is not `c` and not `bcb`. Two different points have at most `J` common neighbours
(`Common`). If `10¹⁹ J³ ≤ |bc| / |K₀|`, then the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_of_even_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (he : Even (orderOf (b * c)))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J)
    (hr1 : r * c ∉ K₀) (hr2 : r * (b * c * b) ∉ K₀)
    (hm : 10 ^ 19 * J ^ 3 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  set M := orderOf (b * c) / Nat.card K₀
  have h6 : 10 ^ 6 * J ≤ M := by
    rcases Nat.eq_zero_or_pos J with rfl | h
    · simp
    · have : J * 1 ≤ J * J ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h)
      have e : J * J ^ 2 = J ^ 3 := by ring
      omega
  refine hamilton_cycle_aux ha hb hc hab hac hbc hgen h3 he hr hrot har hK hJ h6 fun _ n _ _ _ => ?_
  rw [or_iff_not_imp_left]
  intro h
  push Not at h
  refine ⟨hr1, hr2, ?_, ?_⟩
  · refine le_trans ?_ hm
    calc 9 * min n (M - n) ^ 2 * J ≤ 9 * (10 ^ 9 * J) ^ 2 * J := by gcongr
      _ = 9 * 10 ^ 18 * J ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)
  · have h0 : 0 < J := Nat.pos_of_ne_zero fun h0 => by rw [h0] at h; simp at h
    have : J * 1 ≤ J * J ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h0)
    have e : J * J ^ 2 = J ^ 3 := by ring
    omega

/-- The same without the cube, if `r = (cb)ⁿb` with `n` far from `0` and from `|bc| / |K₀|`. -/
theorem hamilton_cycle_of_far_reflection {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (he : Even (orderOf (b * c)))
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    {J : ℕ} (hJ : Common a (Subgroup.closure {b, c}) J)
    {n : ℕ} (hn : r = (c * b) ^ n * b) (hn1 : 10 ^ 9 * J ≤ n)
    (hn2 : n + 10 ^ 9 * J ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine hamilton_cycle_aux ha hb hc hab hac hbc hgen h3 he hr hrot har hK hJ (by omega) fun hJ1 k _ _ h => Or.inl ?_
  have := h n (by omega) hn
  omega

end EvenRefl

#print axioms EvenRefl.hamilton_cycle_of_even_reflection
#print axioms EvenRefl.hamilton_cycle_of_far_reflection
