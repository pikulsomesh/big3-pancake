import StraightOverlap.Quot

/-! Hamilton cycles if the overlap of two points consists of a 2-power number of rotations
(`STRAIGHT_OVERLAP.md`, Theorem 1). -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

/-- `D ∩ aDa` is the group of the rotations `(abac)^(mj)`. -/
def Rot (a b c : G) (m : ℕ) : Prop :=
  ∀ x, (x ∈ Subgroup.closure {a * b * a, c} ∧ a * x * a ∈ Subgroup.closure {a * b * a, c}) ↔
    x ∈ Subgroup.zpowers ((a * b * a * c) ^ m)

section
variable (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b) {m : ℕ} (R : Rot a b c m)
include I R

lemma Rot.mem : (a * b * a * c) ^ m ∈ Subgroup.closure {a * b * a, c} ∧
    a * (a * b * a * c) ^ m * a ∈ Subgroup.closure {a * b * a, c} :=
  (R _).2 (Subgroup.mem_zpowers _)

include h3 in
lemma Rot.inverted : Inverted a b c ((a * b * a * c) ^ m) := by
  have hle : Subgroup.zpowers ((a * b * a * c) ^ m) ≤ Subgroup.zpowers (a * b * a * c) := by
    rw [Subgroup.zpowers_le]; exact Subgroup.npow_mem_zpowers _ _
  refine inverted_of_rot I h3 (Subgroup.npow_mem_zpowers _ _) (hle ((R _).1 ⟨(R.mem I).2, ?_⟩))
  have e : a * (a * (a * b * a * c) ^ m * a) * a = a * a * (a * b * a * c) ^ m * (a * a) := by
    simp only [mul_assoc]
  rw [e, I.a2, one_mul, mul_one]; exact (R.mem I).1

lemma Rot.a_not_mem [Finite G] : a ∉ Subgroup.closure {a * b * a, c} := by
  intro h
  have hc : c ∈ Subgroup.closure {a * b * a, c} := Subgroup.subset_closure (by simp)
  have h1 := (R c).1 ⟨hc, Subgroup.mul_mem _ (Subgroup.mul_mem _ h hc) h⟩
  refine c_not_rot I ?_
  have hle : Subgroup.zpowers ((a * b * a * c) ^ m) ≤ Subgroup.zpowers (a * b * a * c) := by
    rw [Subgroup.zpowers_le]; exact Subgroup.npow_mem_zpowers _ _
  exact hle h1

lemma Rot.c_not_mem [Finite G] : c ∉ Subgroup.zpowers ((a * b * a * c) ^ m) := by
  intro h1
  have hle : Subgroup.zpowers ((a * b * a * c) ^ m) ≤ Subgroup.zpowers (a * b * a * c) := by
    rw [Subgroup.zpowers_le]; exact Subgroup.npow_mem_zpowers _ _
  exact c_not_rot I (hle h1)

omit R in
include h3 in
/-- Steps along a point are multiplications by `abac`. -/
lemma ρ_iter (j : ℕ) (x : G) : (hexes3 I h3).ρ^[j] x = x * (a * b * a * c) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Hexes.ρ, hexes3_o, pow_succ]
    change x * (a * b * a * c) ^ j * (a * b * a) * c = _
    simp only [mul_assoc]

end

/-- The order of a power of an element modulo the group of the power. -/
lemma order_quot [Finite G] {s : G} {m k : ℕ} (hm : orderOf s = m * k)
    [(Subgroup.zpowers (s ^ m)).Normal] :
    orderOf (s : G ⧸ Subgroup.zpowers (s ^ m)) = m := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [← QuotientGroup.mk_pow]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)
  · have h1 := pow_orderOf_eq_one (s : G ⧸ Subgroup.zpowers (s ^ m))
    rw [← QuotientGroup.mk_pow] at h1
    generalize orderOf (s : G ⧸ Subgroup.zpowers (s ^ m)) = j at h1 ⊢
    obtain ⟨l, hl⟩ := (QuotientGroup.eq_one_iff _).1 h1
    have hl : (s ^ m) ^ l = s ^ j := hl
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, hm] at hl
    have h2 : (m : ℤ) ∣ (m * k : ℕ) := ⟨k, by push_cast; ring⟩
    have h3 := (hl.of_dvd h2).symm
    have h4 : ((m : ℤ) * l) ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.2 ⟨l, rfl⟩
    exact Int.natCast_dvd_natCast.1 (Int.modEq_zero_iff_dvd.1 (h3.trans h4))

/-- If `D ∩ aDa` consists of `k` rotations, it is the group of the powers of `(abac)^m`, where
`|abac| = m k`. -/
lemma Rot.of_card [Finite G] {m k : ℕ} (hm : orderOf (a * b * a * c) = m * k)
    (hrot : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x ∈ Subgroup.zpowers (a * b * a * c))
    (hK : Nat.card {x : G // x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c}} = k) (I : TheoremD.Invs a b c) : Rot a b c m := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  set s := a * b * a * c with hs
  let K : Subgroup G := Subgroup.closure {a * b * a, c} ⊓
    (Subgroup.closure {a * b * a, c}).comap (MulAut.conj a).toMonoidHom
  have hmem : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c} := fun x => by
    change x ∈ Subgroup.closure {a * b * a, c} ∧ a * x * a⁻¹ ∈ Subgroup.closure {a * b * a, c} ↔ _
    rw [ia]
  have hcard : Nat.card K = k := by
    rw [← hK]; exact Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hpos : 0 < m * k := hm ▸ orderOf_pos s
  have hk : 0 < k := Nat.pos_of_mul_pos_left hpos
  have hle : K ≤ Subgroup.zpowers (s ^ m) := by
    intro x hx
    obtain ⟨h1, h2⟩ := (hmem x).1 hx
    obtain ⟨j, hj⟩ := hrot x h1 h2
    have hj : s ^ j = x := hj
    have h3 : x ^ k = 1 := by
      have := pow_card_eq_one' (x := (⟨x, hx⟩ : K))
      rw [hcard] at this
      exact congrArg Subtype.val this
    rw [← hj, ← zpow_natCast, ← zpow_mul] at h3
    have h4 : ((m * k : ℕ) : ℤ) ∣ j * k := by
      rw [← hm]; exact orderOf_dvd_iff_zpow_eq_one.2 h3
    push_cast at h4
    obtain ⟨l, hl⟩ := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hk.ne') h4
    exact ⟨l, by change (s ^ m) ^ l = x; rw [← hj, hl, zpow_mul, zpow_natCast]⟩
  have hord : Nat.card (Subgroup.zpowers (s ^ m)) = k := by
    have hm0 : 0 < m := Nat.pos_of_mul_pos_right hpos
    rw [Nat.card_zpowers, orderOf_pow' s hm0.ne', hm, Nat.gcd_eq_right ⟨k, rfl⟩,
      Nat.mul_div_cancel_left _ hm0]
  have heq : K = Subgroup.zpowers (s ^ m) :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hord, hcard])
  intro x
  rw [← hmem, heq]

/-- Theorem 1 with the overlap given by its generator. -/
theorem hamilton_cycle_rot_two [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {m i : ℕ} (hm : orderOf (a * b * a * c) = m * 2 ^ i) (R : Rot a b c m)
    (hn : 27 ≤ m ∨ 6 ≤ m ∧ Even m) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  have haD := R.a_not_mem I
  have hX : ∀ y ∈ ({a, b, c} : Set G), ∀ x, (mulCayley ({a, b, c} : Set G)).Adj x (x * y) :=
    fun y hy x => adj3 I x y hy
  -- an odd number of points
  by_cases hv : Odd (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}))
  · obtain ⟨p, hp⟩ := (circles3 I braid rfl hgen haD).cycle (symm3 I braid _ _) hv
      (mulCayley ({a, b, c} : Set G)) (hX c (by simp)) (hX a (by simp)) (hX b (by simp)) 1
    exact ⟨1, p, by convert hp⟩
  -- a graph that is not bipartite
  by_cases hbip : (mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, hχ⟩ := exists_chi hbip
  -- the quotient by the overlap
  set s := a * b * a * c with hs
  have hinv := R.inverted I braid
  have hnorm : (Subgroup.zpowers (s ^ m)).Normal := hinv.normal hgen
  set N := Subgroup.zpowers (s ^ m) with hN
  have hND : N ≤ Subgroup.closure {a * b * a, c} := by
    rw [hN, Subgroup.zpowers_le]; exact (R.mem I).1
  have I' := invs_quot (N := N) rfl haD hND (R.c_not_mem I) I braid
  have braid' := braid_quot (N := N) braid
  have hord : orderOf ((a : G ⧸ N) * b * a * c) = m := order_quot hm
  have hmap := D_quot (a := a) (b := b) (c := c) (N := N)
  have hfree : ∀ x ∈ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)},
      (a : G ⧸ N) * x * a ∈ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)} → x = 1 := by
    intro x hx hx'
    rw [hmap] at hx hx'
    obtain ⟨d, hd, rfl⟩ := hx
    obtain ⟨e, he, hed⟩ := hx'
    have h4 : ((e : G) : G ⧸ N) = ((a * d * a : G) : G ⧸ N) := hed
    have h5 := hND (QuotientGroup.eq.1 h4)
    have h6 := Subgroup.mul_mem _ he h5
    rw [mul_inv_cancel_left] at h6
    exact (QuotientGroup.eq_one_iff d).2 ((R d).1 ⟨hd, h6⟩)
  have H := ps3 I' braid' rfl (gen_quot hgen) hfree
  have S := symm3 I' braid' (Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)})
    (orderOf ((a : G ⧸ N) * b * a * c))
  have hv' : Even (Fintype.card ((G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)})) := by
    have h4 : Fintype.card ((G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)}) =
        Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hmap]
      exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N)
        (by rw [QuotientGroup.ker_mk']; exact hND)
    rw [h4]; exact Nat.not_odd_iff_even.1 hv
  -- the sides of the quotient
  have hχs : ∀ (j : ℕ) x, χ (x * s ^ j) = χ x := by
    have z1 : ∀ a : ZMod 2, a + 1 + 1 + 1 + 1 = a := by decide
    intro j
    induction j with
    | zero => intro x; simp
    | succ j ih =>
      intro x
      have e : x * s ^ (j + 1) = x * s ^ j * a * b * a * c := by
        rw [pow_succ, hs]; simp only [mul_assoc]
      rw [e, hχ _ _ (hX c (by simp) _), hχ _ _ (hX a (by simp) _), hχ _ _ (hX b (by simp) _),
        hχ _ _ (hX a (by simp) _), ih, z1]
  obtain ⟨χ', hχ'⟩ : ∃ χ' : G ⧸ N → ZMod 2, ∀ x : G, χ' x = χ x := by
    refine ⟨fun q => χ (Function.surjInv QuotientGroup.mk_surjective q), fun x => ?_⟩
    have h4 : ((Function.surjInv (QuotientGroup.mk_surjective (s := N)) (x : G ⧸ N) : G) : G ⧸ N) = x :=
      Function.surjInv_eq _ _
    have h5 := QuotientGroup.eq.1 h4.symm
    obtain ⟨l, hl⟩ := (isOfFinOrder_of_finite (s ^ m)).mem_powers_iff_mem_zpowers.2 h5
    have hl : (s ^ m) ^ l = _ := hl
    have h6 := hχs (m * l) x
    rw [pow_mul, hl, mul_inv_cancel_left] at h6
    exact h6
  have hside : ∀ y ∈ ({a, b, c} : Set G), ∀ q : G ⧸ N, χ' (q * y) = χ' q + 1 := by
    intro y hy q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_mul, hχ', hχ', hχ _ _ (hX y hy x)]
  -- one circle in the quotient
  let P₀ : (G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)} := ((1 : G ⧸ N) : _)
  have W := H.good (cr := fun _ => True) S.crα S.crβ P₀
  obtain ⟨st, h4, h5, h6⟩ : ∃ st, W.sys.Inv st ∧ W.sys.OC (fun x => ((x : G ⧸ N) : _ ⧸ _) = P₀) st ∧
      ∀ x, (hexes3 I' braid').Free (fun x => ((x : G ⧸ N) : _ ⧸ _) = P₀) x → st x ≠ 2 := by
    by_cases he : Even m
    · exact H.oc_even S (by rw [hord]; omega) (by rw [hord]; exact he) hv' P₀
    · exact H.oc_signed S (by rw [hord]; exact hn.resolve_right fun h => he h.2)
        (by rw [hord]; exact Nat.not_even_iff_odd.1 he) hv' (χ := χ') (hside c (by simp))
        (hside a (by simp)) (hside b (by simp)) P₀
  -- the lift
  have C := cover3 I braid I'
  have hρ : ∀ x : G, (hexes3 I braid).ρ^[orderOf ((a : G ⧸ N) * b * a * c)] x = s ^ m * x ∨
      s ^ m * (hexes3 I braid).ρ^[orderOf ((a : G ⧸ N) * b * a * c)] x = x := by
    intro x
    rw [hord, ρ_iter I braid]
    have e : x * s ^ m = x * s ^ m * x⁻¹ * x := by group
    have h7 : x * s ^ m * x⁻¹ = s ^ m ∨ x * s ^ m * x⁻¹ = (s ^ m)⁻¹ := hinv.conj hgen x
    change x * s ^ m = _ ∨ _ * (x * s ^ m) = _
    rcases h7 with h | h
    · left; rw [e, h]
    · right; rw [e, h, mul_inv_cancel_left]
  have hζ : ∀ x : G, (fun x => s ^ m * x)^[2 ^ i] x = x := by
    have h7 : ∀ (j : ℕ) (x : G), (fun x => s ^ m * x)^[j] x = (s ^ m) ^ j * x := fun j x => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    intro x
    rw [h7, ← pow_mul, ← hm, pow_orderOf_eq_one, one_mul]
  have h7 := C.lift_two H.toCircles (hside c (by simp)) (hside a (by simp)) (hside b (by simp)) hv' W
    h4 h6 hρ hζ h5
  obtain ⟨p, hp⟩ := Hexes.Good.ham (C.good W) (C.inv W h4) (fun x hx => h6 _ (C.free.1 hx)) h7
    (mulCayley ({a, b, c} : Set G)) (hX c (by simp)) (hX a (by simp)) (hX b (by simp)) 1
  exact ⟨1, p, by convert hp⟩

/-- **Theorem 1** of `STRAIGHT_OVERLAP.md`. A finite group is generated by involutions `a, b, c` with
`(ab)³ = 1`. Let `D = ⟨aba, c⟩`, and let `D ∩ aDa` consist of `2ⁱ` rotations, that is of powers of
`abac`. If `m = |abac| / 2ⁱ` is at least 27, or even and at least 6, then the Cayley graph has a
Hamilton cycle. There is no condition on the orders of `ac` and `bc`. -/
theorem hamilton_cycle_overlap_two [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hrot : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x ∈ Subgroup.zpowers (a * b * a * c))
    {m i : ℕ} (hm : orderOf (a * b * a * c) = m * 2 ^ i)
    (hK : Nat.card {x : G // x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c}} = 2 ^ i)
    (hn : 27 ≤ m ∨ 6 ≤ m ∧ Even m) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  hamilton_cycle_rot_two a b c ha hb hc hab hac hbc hgen h3 hm
    (Rot.of_card hm hrot hK (PathTheorem.invs_of_order ha hb hc hab hac hbc)) hn

end Straight
