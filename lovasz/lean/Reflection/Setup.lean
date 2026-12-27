import Reflection.Main

/-! The quotient `G/K`, `K = D ∩ aDa` of odd order inside `⟨bc⟩`. -/

namespace OddShort

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open OddOverlap (OddNormal Ker least sign_K)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- What is known about the quotient map `π : G → Q = G/K`. -/
structure Quo {G Q : Type u} [Group G] [Group Q] (a b c : G) (K : Subgroup G) (χ : G →* ℤˣ)
    (π : G →* Q) (χq : Q →* ℤˣ) (n : ℕ) : Prop where
  odd : OddNormal a b c n
  surj : Function.Surjective π
  ker : π.ker = Ker b c n
  kerK : π.ker = K
  pts : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π)
  invs : Invs (π a) (π b) (π c)
  sa : χq (π a) = -1
  sb : χq (π b) = -1
  sc : χq (π c) = -1
  triv : ∀ x ∈ (Subgroup.closure {b, c}).map π, π a * x * π a ∈ (Subgroup.closure {b, c}).map π →
    x = 1
  ord : orderOf (π b * π c) = n
  ord' : orderOf (π c * π b) = n
  idx : Nat.card (Q ⧸ (Subgroup.closure {b, c}).map π) = Nat.card (G ⧸ Subgroup.closure {b, c})

/-- Two points on a common edge have a common neighbour. -/
lemma one_le_common {G : Type u} [Group G] [Finite G] {a b c : G} {D : Subgroup G}
    (H : Pts a b c D) {J : ℕ} (hJ : Common a D J) : 1 ≤ J := by
  have hne : ((1 : G) : G ⧸ D) ≠ (a : G) := by
    rw [Ne, QuotientGroup.eq]; simpa using H.a_notMem
  refine le_trans ?_ (hJ _ _ hne)
  rw [Nat.succ_le_iff, Set.ncard_pos (Set.toFinite _)]
  refine ⟨((b * a : G) : G ⧸ D), ⟨b, ?_, rfl⟩, a * b, H.pb a, ?_⟩
  · rw [QuotientGroup.eq]; simpa using H.b_mem
  · rw [H.braid]; exact H.pb _

theorem exists_quo {G : Type u} [Group G] [Fintype G] {a b c : G} (I : Invs a b c)
    (H : Pts a b c (Subgroup.closure {b, c})) {χ : G →* ℤˣ}
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) {K : Subgroup G}
    (hK : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {b, c} ∧ a * x * a ∈ Subgroup.closure {b, c})
    (hrotK : K ≤ Subgroup.zpowers (b * c)) (hodd : Odd (Nat.card K))
    (hbig : 1 < orderOf (b * c) / Nat.card K) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (π : G →* Q) (χq : Q →* ℤˣ),
      Quo a b c K χ π χq (orderOf (b * c) / Nat.card K) := by
  have hgen := H.gen
  have haD := H.a_notMem
  have braid := H.braid
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have hsub : Subgroup.zpowers (b * c) ≤ Subgroup.closure {b, c} := by
    rw [Subgroup.zpowers_le]; exact mul_mem H.b_mem H.c_mem
  have m0 : 0 < orderOf (b * c) := orderOf_pos _
  have hdvd : Nat.card K ∣ orderOf (b * c) := by
    rw [← Nat.card_zpowers]; exact Subgroup.card_dvd_of_le hrotK
  obtain ⟨n, hn⟩ := hdvd
  have hq : 0 < Nat.card K := Nat.card_pos
  have hn' : orderOf (b * c) / Nat.card K = n := by rw [hn, Nat.mul_div_cancel_left _ hq]
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hn; omega
  have e : K = Subgroup.zpowers ((b * c) ^ n) := by
    refine Subgroup.eq_of_le_of_card_ge (fun x hx => ?_) ?_
    · obtain ⟨j, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrotK hx)
      have h4 : (b * c) ^ (j * Nat.card K) = 1 := by
        have := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, hx⟩ : K)))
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
  have hnorm : K.Normal := by
    have key : ∀ s ∈ ({a, b, c} : Set G), ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
      have inv : ∀ s, (∀ k : ℕ, s * (b * c) ^ k * s = ((b * c) ^ k)⁻¹) → s⁻¹ = s →
          ∀ x ∈ K, s * x * s⁻¹ ∈ K := by
        intro s h1 h2 x hx
        obtain ⟨k, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hrotK hx)
        rw [h2]
        have := K.inv_mem hx
        rwa [← h1 k] at this
      intro s hs' x hx
      rcases hs' with rfl | rfl | rfl
      · rw [inv_eq_of_mul_eq_one_left I.a2]
        obtain ⟨h1, h2⟩ := (hK x).1 hx
        refine (hK _).2 ⟨h2, ?_⟩
        rwa [show s * (s * x * s) * s = (s * s) * x * (s * s) by group, I.a2, one_mul, mul_one]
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
  rw [hn'] at hbig ⊢
  subst e
  have O : OddNormal a b c n :=
    ⟨n0, ⟨_, by rw [hn, mul_comm]⟩, hnorm, by rwa [Nat.card_zpowers] at hodd⟩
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
  have Iq : Invs (π a) (π b) (π c) := by
    refine ⟨by rw [← map_mul, I.a2, map_one], by rw [← map_mul, I.b2, map_one],
      by rw [← map_mul, I.c2, map_one], h1ne a xa, h1ne b xb, h1ne c xc, aD b H.b_mem I.b2,
      aD c H.c_mem I.c2, fun h => ?_⟩
    have h4 := least O.dvd 1 (by rw [pow_one]; exact hne b c I.c2 h)
    have := Nat.le_of_dvd one_pos h4
    omega
  have Hq : Pts (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) := by
    refine ⟨⟨Iq.a2, Iq.b2, ?_, Subgroup.mem_map_of_mem π H.b_mem⟩, Iq.c2, ?_, ?_, ?_⟩
    · simp only [← map_mul, braid]
    · rw [MonoidHom.map_closure, Set.image_pair]
    · rw [show ({π a, π b, π c} : Set _) = π '' {a, b, c} by
        rw [Set.image_insert_eq, Set.image_pair], ← MonoidHom.map_closure, hgen,
        Subgroup.map_top_of_surjective _ hπ]
    · exact fun h => haD (Reflection.mem_of_map hKD h)
  have hord : orderOf (π b * π c) = n := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (least O.dvd _ ?_)
    · rw [← map_mul, ← map_pow, hK1]; exact Subgroup.mem_zpowers _
    · rw [← hK1, map_pow, map_mul]; exact pow_orderOf_eq_one _
  have hcb : orderOf (π b * π c) = orderOf (π c * π b) := by
    rw [← orderOf_inv (π b * π c), mul_inv_rev, inv_eq_of_mul_eq_one_left Hq.b2,
      inv_eq_of_mul_eq_one_left Hq.c2]
  refine ⟨G ⧸ Ker b c n, inferInstance, Fintype.ofFinite _, π, χq, O, hπ, hker, hker, Hq, Iq, ya, yb,
    yc, ?_, hord, hcb ▸ hord, Subgroup.index_map_eq _ hπ hKD⟩
  rintro _ ⟨x, hx, rfl⟩ h
  rw [← map_mul, ← map_mul] at h
  exact (hK1 x).2 ((hK x).2 ⟨hx, Reflection.mem_of_map hKD h⟩)

end OddShort
