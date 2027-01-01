import ReflTiny.Final
import ReflCore.Main

/-! The reflection case for any index `|bc|/|K₀|`, even or odd, if no power of `bc` outside `K₀` commutes modulo `K₀`
with its conjugate by `a`. -/

namespace ReflTiny

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Dense (ColCommon)
open ReflDense (Sol solZ)
open ReflEv (kinds)
open Reflection (Fl)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

/-- Without commuting powers there are at most `2 ^ kinds m` common neighbours. -/
lemma col_kinds {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
    (H : Pts a b c D) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (h3 : 3 ≤ orderOf (c * b))
    (hcom : ∀ d : ℤ, Commute (a * (c * b) ^ d * a) ((c * b) ^ d) → (c * b) ^ d = 1) :
    ColCommon a D (2 ^ kinds (orderOf (c * b))) := by
  have : NeZero (orderOf (c * b)) := ⟨(orderOf_pos _).ne'⟩
  refine ReflLift.col_mono (ReflDense.col_sol H xa xb xc E) ?_
  set S := solZ (c * b) (a * r) (orderOf (c * b)) with hS
  have xx := E.xx H
  rcases S.eq_empty_or_nonempty with h0 | ⟨z, hz0⟩
  · rw [h0]; simp
  have hn : Sol (c * b) (a * r) (z.val : ℤ) := (Finset.mem_filter.1 hz0).2
  have := ReflCore.card_le xx (fun h => H.a_notMem (by
      rw [mul_eq_one_iff_eq_inv, inv_eq_of_mul_eq_one_left E.sq] at h; rw [h]; exact E.mem)) rfl (by omega) hn
    (fun d c1 => by
      have e1 : (a * r * (c * b) * (a * r)) ^ d = a * r * (c * b) ^ d * (a * r) :=
        (ReflDense.conj_pow xx _).symm
      have e2 := E.conj_a H d
      rw [e1, e2] at c1
      have e3 := hcom (-d) (by have := c1.inv_right; rwa [← zpow_neg] at this)
      rwa [zpow_neg, inv_eq_one] at e3) (S.image ZMod.val) fun e he => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 he
    exact ⟨ZMod.val_lt z, (Finset.mem_filter.1 hz).2⟩
  rwa [Finset.card_image_of_injective _ (ZMod.val_injective _)] at this

/-- The numbers below `105` with three kinds of primes. -/
lemma kinds_small : ∀ m < 165, 1 ≤ m → (kinds m ≤ 1 ∨ kinds m = 2 ∧ 2 ≤ kinds m ∨ m = 60 ∨ m = 84 ∨ kinds m ≤ 3 ∧ 105 ≤ m) := by
  unfold ReflEv.kinds
  decide +kernel

/-- The numbers for any index. -/
lemma nice_kinds {m : ℕ} (hm : 41 ≤ m) (h : kinds m ≤ 1 ∨ 51 ≤ m) (h60 : m ≠ 60) (h84 : m ≠ 84) :
    Nice m (2 ^ kinds m) := by
  by_cases h1 : 165 ≤ m
  · obtain ⟨k1, k2⟩ := ReflCore.kinds_big h1 rfl
    exact Or.inr (Or.inr (Or.inr ⟨by omega, k1, k2⟩))
  rcases kinds_small m (by omega) (by omega) with h2 | ⟨h2, -⟩ | h2 | h2 | ⟨h2, h3⟩
  · exact Or.inl ⟨(Nat.pow_le_pow_right two_pos h2).trans (by norm_num), hm⟩
  · rw [h2] at h ⊢
    exact Or.inr (Or.inl ⟨by norm_num, by omega⟩)
  · exact absurd h2 h60
  · exact absurd h2 h84
  · exact Or.inr (Or.inr (Or.inl ⟨(Nat.pow_le_pow_right two_pos h2).trans (by norm_num), h3⟩))

/-- **No commuting powers, any index, every `K₀`.** `D ∩ aDa` contains a reflection `r`, where `D = ⟨b, c⟩`, `K₀` is its
subgroup of rotations, and `(rb)² ∉ K₀`. A power `x` of `bc` commutes modulo `K₀` with `axa` only if `x ∈ K₀`. Put
`m' = |bc|/|K₀|`, even or odd, and let `q = kinds m'` be the number of odd primes dividing `m'`, plus one if `4 ∣ m'`.
If `m' ≥ 51` and `m' ≠ 60, 84`, or if `m' ≥ 41` and `q ≤ 1`, then there is a Hamilton cycle; if 3 divides `|K₀|`, it is
also assumed that `28·2^q + 4 ≤ m'`. -/
theorem hamilton_cycle_of_no_commuting {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c}) {K₀ : Subgroup G}
    (hK : ∀ x, x ∈ K₀ ↔ x ∈ Subgroup.zpowers (b * c) ∧ a * x * a ∈ Subgroup.closure {b, c})
    (h2 : (r * b) ^ 2 ∉ K₀)
    (hcom : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a * x * (a * x * a)⁻¹ * x⁻¹ ∈ K₀ → x ∈ K₀)
    (hm : 41 ≤ orderOf (b * c) / Nat.card K₀)
    (h51 : kinds (orderOf (b * c) / Nat.card K₀) ≤ 1 ∨ 51 ≤ orderOf (b * c) / Nat.card K₀)
    (h60 : orderOf (b * c) / Nat.card K₀ ≠ 60) (h84 : orderOf (b * c) / Nat.card K₀ ≠ 84)
    (h28 : 3 ∣ Nat.card K₀ → 28 * 2 ^ kinds (orderOf (b * c) / Nat.card K₀) + 4 ≤ orderOf (b * c) / Nat.card K₀) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact PathTheorem.cycle_of_mem I hgen haD
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  obtain ⟨hn, χ₀, n', hπ₀, hKD, H₀, I₀, za, zb, zc, E, hord⟩ := ReflLift.setup H I xa xb xc hr hrot har hK h2
  have : Fintype (G ⧸ K₀) := Fintype.ofFinite _
  have hcb : c * b = (b * c)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have hL := col_kinds H₀ za zb zc E (by rw [hord]; omega) fun d h => by
    have hx : (c * b) ^ d ∈ Subgroup.zpowers (b * c) := by
      rw [hcb]; exact Subgroup.zpow_mem _ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)) _
    have h1 := hcom _ hx (by
      rw [← QuotientGroup.ker_mk' K₀, MonoidHom.mem_ker]
      simp only [map_mul, map_inv, map_zpow] at h ⊢
      rw [h.eq]; group)
    rw [← map_mul, ← map_zpow]
    rwa [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
  rw [hord] at hL
  refine hamilton_cycle_of_points ha hb hc hab hac hbc hgen h3 hr hrot har hK h2
    ((ReflLift.col_map hπ₀ hKD).1 hL) (nice_kinds hm h51 h60 h84) fun h h6 => ?_
  obtain ⟨φ, -⟩ := EvenRefl.exists_points (D := Subgroup.closure {b, c}) hπ₀ hKD
  have h7 := ReflLift.many_points H₀ I₀ za zb zc E hL (by rw [hord]; exact h28 h)
  rw [hord, ← Nat.card_congr φ] at h7
  omega

/-- **No commuting powers, `K₀ = 1`.** `D ∩ aDa = {1, r}` for a reflection `r` of `D = ⟨b, c⟩` with `(rb)² ≠ 1`, and a power
`x` of `bc` commutes with `axa` only if `x = 1`. If `|bc| ≥ 51` is not `60` or `84`, or if `|bc| ≥ 41` and
`kinds |bc| ≤ 1`, then there is a Hamilton cycle. -/
theorem hamilton_cycle_of_no_commuting_one {G : Type u} [Group G] [Fintype G] [DecidableEq G] {a b c : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (hfree : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (h2 : (r * b) ^ 2 ≠ 1)
    (hcom : ∀ x ∈ Subgroup.zpowers (b * c), Commute (a * x * a) x → x = 1)
    (hm : 41 ≤ orderOf (b * c)) (h51 : kinds (orderOf (b * c)) ≤ 1 ∨ 51 ≤ orderOf (b * c))
    (h60 : orderOf (b * c) ≠ 60) (h84 : orderOf (b * c) ≠ 84) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hc1 : Nat.card (⊥ : Subgroup G) = 1 := Subgroup.card_bot
  have e : orderOf (b * c) / Nat.card (⊥ : Subgroup G) = orderOf (b * c) := by rw [hc1, Nat.div_one]
  refine hamilton_cycle_of_no_commuting (K₀ := ⊥) ha hb hc hab hac hbc hgen h3 hr hrot har (fun x => ?_)
    (by rwa [Subgroup.mem_bot]) (fun x hx h => ?_) (by rwa [e]) (by rwa [e]) (by rwa [e]) (by rwa [e]) fun h => ?_
  · rw [Subgroup.mem_bot]
    refine ⟨fun h => ?_, fun h => hfree x h.1 h.2⟩
    subst h
    refine ⟨Subgroup.one_mem _, ?_⟩
    rw [mul_one, ← pow_two, ← ha, pow_orderOf_eq_one]; exact Subgroup.one_mem _
  · rw [Subgroup.mem_bot] at h ⊢
    refine hcom x hx ?_
    have h1 := mul_inv_eq_one.1 h
    exact mul_inv_eq_iff_eq_mul.1 h1
  · rw [hc1] at h; omega

end ReflTiny
