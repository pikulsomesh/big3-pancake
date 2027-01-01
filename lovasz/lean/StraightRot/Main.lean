import StraightRot.Lift
import StraightRot.Two
import StraightOdd.Main
import StraightThree.Group

/-! Hamilton cycles if the overlap of two points consists of rotations (`STRAIGHT_OVERLAP.md`, Theorem 2). -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

/-- The point `D` in the quotient by `D`. -/
lemma pt_one {D : Subgroup G} (x : G) : ((x : G ⧸ D) = ((1 : G) : G ⧸ D)) ↔ x ∈ D := by
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul]

/-- **One circle without overlap.** The theorems for even `n ≥ 6`, for `n = 2, 4`, for odd `n ≥ 5`, and for
`n = 3` without rings of three hexagons, where `n = |abac|`. -/
theorem circle_free [Fintype G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤)
    (hfree : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} → x = 1)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hn : 4 ≤ orderOf (a * b * a * c) ∨ orderOf (a * b * a * c) = 2 ∨ orderOf (a * b * a * c) = 3 ∧
      ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c))
    (hv : Even (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}))) :
    ∃ W : (hexes3 I h3).Good (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _))
      fun _ => True, ∃ st, W.sys.Inv st ∧
      W.sys.OC (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _)) st ∧
      ∀ x, (hexes3 I h3).Free
        (fun x : G => (x : G ⧸ Subgroup.closure {a * b * a, c}) = ((1 : G) : _)) x → st x ≠ 2 := by
  by_cases h3' : orderOf (a * b * a * c) = 3 ∧ ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c)
  · exact circle_three I h3 hgen hfree xa xb xc h3'.1 h3'.2 hv
  have H := ps3 I h3 rfl hgen hfree
  have S := symm3 I h3 (Subgroup.closure {a * b * a, c}) (orderOf (a * b * a * c))
  refine ⟨H.good (cr := fun _ => True) S.crα S.crβ _, ?_⟩
  by_cases h24 : orderOf (a * b * a * c) = 2 ∨ orderOf (a * b * a * c) = 4
  · exact StraightFour.exists_circle I h3 rfl hgen hfree xa xb xc h24
      (by rw [Nat.card_eq_fintype_card]; exact hv)
  have h5 : 4 ≤ orderOf (a * b * a * c) := hn.resolve_right fun h => h.elim (fun h => h24 (Or.inl h)) h3'
  by_cases he : Even (orderOf (a * b * a * c))
  · refine H.oc_even S ?_ he hv _
    obtain ⟨k, hk⟩ := he
    omega
  · have ho := Nat.not_even_iff_odd.1 he
    have h5' : 5 ≤ orderOf (a * b * a * c) := by omega
    obtain ⟨χ', hχ'⟩ := side_of χ
    exact StraightOdd.oc_signed H S h5' ho
      (fun V T _ _ τ w u sys hs N => StraightOdd.normal_two h5' ho V T τ w u sys hs N) hv (χ := χ')
      (hχ' c xc) (hχ' a xa) (hχ' b xb) _

section Quotient
variable {m : ℕ} (I : TheoremD.Invs a b c) (R : Rot a b c m) {N : Subgroup G} [N.Normal]
include R

/-- The overlap in a quotient by a part of the overlap. -/
lemma Rot.quot (hN : N ≤ Subgroup.zpowers ((a * b * a * c) ^ m)) : Rot (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) m := by
  have hle : Subgroup.zpowers ((a * b * a * c) ^ m) ≤ Subgroup.closure {a * b * a, c} := fun x hx =>
    ((R x).2 hx).1
  have e : ((a : G ⧸ N) * b * a * c) ^ m = (((a * b * a * c) ^ m : G) : G ⧸ N) := rfl
  intro x
  rw [D_quot, e]
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, ⟨d', hd', h⟩⟩
    have h4 : ((d' : G) : G ⧸ N) = ((a * d * a : G) : G ⧸ N) := h
    have h5 := hle (hN (QuotientGroup.eq.1 h4))
    have h6 := Subgroup.mul_mem _ hd' h5
    rw [mul_inv_cancel_left] at h6
    obtain ⟨l, hl⟩ := (R d).1 ⟨hd, h6⟩
    exact ⟨l, by rw [← hl]; rfl⟩
  · rintro ⟨l, rfl⟩
    obtain ⟨h1, h2⟩ := (R (((a * b * a * c) ^ m) ^ l)).2 ⟨l, rfl⟩
    exact ⟨⟨_, h1, rfl⟩, ⟨_, h2, rfl⟩⟩

end Quotient

/-- The number of points does not change in a quotient by a part of `D`. -/
lemma card_points [Fintype G] {N : Subgroup G} [N.Normal] (hND : N ≤ Subgroup.closure {a * b * a, c}) :
    Fintype.card ((G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)}) =
      Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}) := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, D_quot]
  exact Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective N)
    (by rw [QuotientGroup.ker_mk']; exact hND)

/-- The powers of `abac` are on the side of 1. -/
lemma side_pow {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (j : ℕ) :
    Subgroup.zpowers ((a * b * a * c) ^ j) ≤ χ.ker := by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, map_mul, map_mul, map_mul, xa, xb, xc]
  simp

/-- **One circle over an overlap of odd order.** If `m = 3`, there must be no rings. -/
theorem circle_odd [Fintype G] (I : TheoremD.Invs a b c) (h3 : a * b * a = b * a * b)
    (hgen : Subgroup.closure {a, b, c} = ⊤) {m q : ℕ} (R : Rot a b c m)
    (hord : orderOf (a * b * a * c) = m * q) (hq : Odd q)
    {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (h4 : 4 ≤ m ∨ m = 2 ∨ m = 3 ∧ ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c))
    (hv : Even (Fintype.card (G ⧸ Subgroup.closure {a * b * a, c}))) {P : G → Prop}
    (hP : ∀ x, P x ↔ x ∈ Subgroup.closure {a * b * a, c}) (W : (hexes3 I h3).Good P fun _ => True) :
    ∃ st, W.sys.Inv st ∧ W.sys.OC P st ∧ ∀ x, (hexes3 I h3).Free P x → st x ≠ 2 := by
  have haD := R.a_not_mem I
  have hinv := R.inverted I h3
  have hnorm : (Subgroup.zpowers ((a * b * a * c) ^ m)).Normal := hinv.normal hgen
  have g := geo_of I h3 R hord hgen xa xb xc
  have hR := R.quot (N := Subgroup.zpowers ((a * b * a * c) ^ m)) le_rfl
  have hker := side_pow xa xb xc m
  have hcN := R.c_not_mem I
  have hzq : ((a * b * a * c) ^ m) ^ q = 1 := by rw [← pow_mul, ← hord, pow_orderOf_eq_one]
  have hordq := order_quot hord
  have hzm : ((a * b * a * c) ^ m) ∈ Subgroup.zpowers ((a * b * a * c) ^ m) := Subgroup.mem_zpowers _
  set z := (a * b * a * c) ^ m with hz
  have hND : Subgroup.zpowers z ≤ Subgroup.closure {a * b * a, c} := by
    rw [Subgroup.zpowers_le]; exact (R.mem I).1
  have I' := invs_quot (N := Subgroup.zpowers z) rfl haD hND hcN I h3
  have C := cover3 I h3 I'
  have hfree : ∀ x ∈ Subgroup.closure {(a : G ⧸ Subgroup.zpowers z) * b * a, (c : G ⧸ Subgroup.zpowers z)},
      (a : G ⧸ Subgroup.zpowers z) * x * a ∈
        Subgroup.closure {(a : G ⧸ Subgroup.zpowers z) * b * a, (c : G ⧸ Subgroup.zpowers z)} → x = 1 := by
    intro x hx hx'
    obtain ⟨l, hl⟩ := (hR x).1 ⟨hx, hx'⟩
    have e : ((a : G ⧸ Subgroup.zpowers z) * b * a * c) ^ m = 1 :=
      (QuotientGroup.eq_one_iff (N := Subgroup.zpowers z) z).2 hzm
    have hl : (((a : G ⧸ Subgroup.zpowers z) * b * a * c) ^ m) ^ l = x := hl
    rw [← hl, e, one_zpow]
  let χ' : G ⧸ Subgroup.zpowers z →* ℤˣ := QuotientGroup.lift _ χ fun x hx => hker hx
  have hord' : orderOf ((a : G ⧸ Subgroup.zpowers z) * b * a * c) = m := hordq
  obtain ⟨W', st, h1, h2, -⟩ := circle_free I' (braid_quot h3) (gen_quot hgen) hfree (χ := χ')
    xa xb xc (by
      rw [hord']
      exact h4.imp_right (Or.imp_right fun h => ⟨h.1, fun h5 => h.2 (rse_quot hND (by rw [D_quot] at h5; exact h5))⟩))
    (by rw [card_points hND]; exact hv)
  -- the same set of vertices
  have hPP : P = fun x : G => (((x : G ⧸ Subgroup.zpowers z) : (G ⧸ Subgroup.zpowers z) ⧸
      Subgroup.closure {(a : G ⧸ Subgroup.zpowers z) * b * a, (c : G ⧸ Subgroup.zpowers z)}) =
      ((1 : G ⧸ Subgroup.zpowers z) : _)) := by
    funext x
    rw [hP, pt_one, D_quot]
    refine propext ⟨fun h => ⟨x, h, rfl⟩, ?_⟩
    rintro ⟨d, hd, h⟩
    have h5 := Subgroup.mul_mem _ hd (hND (QuotientGroup.eq.1 h))
    rwa [mul_inv_cancel_left] at h5
  subst hPP
  have hpick : RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c) ∨
      ∃ w, Pick (Subgroup.closure {a * b * a, c}) a b (a * b * a * c) m w := by
    by_cases hRS : RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c)
    · exact Or.inl hRS
    · refine Or.inr ?_
      rcases h4 with h4 | rfl | ⟨rfl, -⟩
      · exact g.exists_pick h4 hRS
      · refine (g.pick_two hRS hgen).resolve_right fun h5 => ?_
        exact Nat.not_odd_iff_even.2 hv (odd_of_fix g.t2 g.tD h5)
      · refine (g.pick_three hRS hgen).resolve_right fun h5 => ?_
        exact Nat.not_odd_iff_even.2 hv (odd_of_fix g.t2 g.tD h5)
  exact g.lift_odd W hP hpick hq hzq
    ⟨fun x => st x, C.inv W' h1, fun x => congrArg st (C.πζ x),
      fun f f1 f2 f3 x y hx hy => C.descend W' h2 f1 f2 f3 hx hy⟩

/-- Theorem 2 with the overlap given by its generator. If `|abac| = 3 |K|`, this is the case without rings of
three hexagons. -/
theorem hamilton_cycle_rot [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {m k : ℕ} (hm : orderOf (a * b * a * c) = m * k) (R : Rot a b c m)
    (h4 : m = 3 → ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c)) :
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
  have hv := Nat.not_odd_iff_even.1 hv
  -- a graph that is not bipartite
  by_cases hbip : (mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  obtain ⟨χ, xa, xb, xc⟩ := HardCase.exists_parity I hgen hbip
  -- three points, if `m = 1`
  have h4 : 4 ≤ m ∨ m = 2 ∨ m = 3 ∧ ¬ RSe (Subgroup.closure {a * b * a, c}) a b (a * b * a * c) := by
    have hm0 : 0 < m := Nat.pos_of_mul_pos_right (hm ▸ orderOf_pos (a * b * a * c))
    by_cases h5 : m = 3
    · exact Or.inr (Or.inr ⟨h5, h4 h5⟩)
    by_contra h6
    obtain rfl : m = 1 := by omega
    have g := geo_of I braid R hm hgen xa xb xc
    exact Nat.not_odd_iff_even.2 hv (odd_of_fix g.t2 g.tD fun x hx => g.fix_one' hgen hx)
  -- the quotient by the part of 2-power order
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (orderOf_pos (a * b * a * c)).ne' (by rw [hm, mul_zero])
  obtain ⟨i, q, hq, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have hm' : orderOf (a * b * a * c) = m * q * 2 ^ i := by rw [hm]; ring
  set N := Subgroup.zpowers ((a * b * a * c) ^ (m * q)) with hN
  have hNK : N ≤ Subgroup.zpowers ((a * b * a * c) ^ m) := by
    rw [hN, Subgroup.zpowers_le, pow_mul]; exact Subgroup.npow_mem_zpowers _ _
  have hinv := R.inverted I braid
  have hinvN : Inverted a b c ((a * b * a * c) ^ (m * q)) := by
    intro y hy
    rw [pow_mul, ← conj_pow, hinv y hy, inv_pow]
  have hnorm : N.Normal := hinvN.normal hgen
  have hND : N ≤ Subgroup.closure {a * b * a, c} := fun x hx => ((R x).2 (hNK hx)).1
  have I' := invs_quot (N := N) rfl haD hND (fun h => R.c_not_mem I (hNK h)) I braid
  have hord : orderOf ((a : G ⧸ N) * b * a * c) = m * q := order_quot hm'
  let χ' : G ⧸ N →* ℤˣ := QuotientGroup.lift _ χ fun x hx => side_pow xa xb xc (m * q) hx
  have hv' : Even (Fintype.card ((G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)})) := by
    rw [card_points hND]; exact hv
  have R' := R.quot hNK
  have H := circles3 I' (braid_quot braid) rfl (gen_quot hgen) (R'.a_not_mem I')
  have W : (hexes3 I' (braid_quot braid)).Good
      (fun x : G ⧸ N => (x : (G ⧸ N) ⧸ Subgroup.closure {(a : G ⧸ N) * b * a, (c : G ⧸ N)}) =
        ((1 : G ⧸ N) : _)) fun _ => True :=
    ⟨fun x h => (H.pτ x).trans h, fun x h => (H.po x).trans h,
      fun x h h' => H.pα x (h'.trans h.symm), fun x h h' => H.pβ x (h'.trans h.symm),
      fun _ _ => trivial, fun _ _ => trivial⟩
  obtain ⟨st, h5, h6, h7⟩ := circle_odd I' (braid_quot braid) (gen_quot hgen) R' hord hq (χ := χ') xa xb xc
    (h4.imp_right (Or.imp_right fun h => ⟨h.1, fun h5 => h.2 (rse_quot hND (by rw [D_quot] at h5; exact h5))⟩))
    hv' (fun x => pt_one x) W
  -- the lift
  have C := cover3 I braid I'
  have hρ : ∀ x : G, (hexes3 I braid).ρ^[m * q] x = (a * b * a * c) ^ (m * q) * x ∨
      (a * b * a * c) ^ (m * q) * (hexes3 I braid).ρ^[m * q] x = x := by
    intro x
    rw [ρ_iter I braid]
    generalize (a * b * a * c) ^ (m * q) = w at hinvN
    have e : x * w = x * w * x⁻¹ * x := by group
    rcases hinvN.conj hgen x with h | h
    · left; rw [e, h]
    · right; rw [e, h, mul_inv_cancel_left]
  have hζ : ∀ x : G, (fun x => (a * b * a * c) ^ (m * q) * x)^[2 ^ i] x = x := by
    have h7 : ∀ (w : G) (j : ℕ) (x : G), (fun x => w * x)^[j] x = w ^ j * x := fun w j x => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    intro x
    rw [h7, ← pow_mul, ← hm', pow_orderOf_eq_one, one_mul]
  obtain ⟨χ₂, hχ₂⟩ := side_of χ'
  rw [hord] at H
  have h8 := C.lift_two H (hχ₂ c xc) (hχ₂ a xa) (hχ₂ b xb) hv' W h5 h7 hρ hζ h6
  obtain ⟨p, hp⟩ := Hexes.Good.ham (C.good W) (C.inv W h5) (fun x hx => h7 _ (C.free.1 hx)) h8
    (mulCayley ({a, b, c} : Set G)) (hX c (by simp)) (hX a (by simp)) (hX b (by simp)) 1
  exact ⟨1, p, by convert hp⟩

/-- The order of an overlap of rotations divides the order of `abac`. -/
lemma card_dvd [Finite G] (I : TheoremD.Invs a b c)
    (hrot : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x ∈ Subgroup.zpowers (a * b * a * c)) :
    ∃ m, orderOf (a * b * a * c) = m * Nat.card {x : G // x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c}} := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left I.a2
  let K : Subgroup G := Subgroup.closure {a * b * a, c} ⊓
    (Subgroup.closure {a * b * a, c}).comap (MulAut.conj a).toMonoidHom
  have hmem : ∀ x, x ∈ K ↔ x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c} := fun x => by
    change x ∈ Subgroup.closure {a * b * a, c} ∧ a * x * a⁻¹ ∈ Subgroup.closure {a * b * a, c} ↔ _
    rw [ia]
  have hcard : Nat.card K = Nat.card {x : G // x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c}} := Nat.card_congr (Equiv.subtypeEquivRight hmem)
  have hle : K ≤ Subgroup.zpowers (a * b * a * c) := fun x hx => hrot x ((hmem x).1 hx).1 ((hmem x).1 hx).2
  rw [← hcard, ← Nat.card_zpowers]
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le hle
  exact ⟨m, by rw [hm, mul_comm]⟩

/-- **Theorem 2** of `STRAIGHT_OVERLAP.md`. A finite group is generated by distinct involutions `a, b, c` with
`(ab)³ = 1`. Let `D = ⟨aba, c⟩`, and let `K = D ∩ aDa` consist of rotations, that is of powers of `abac`. If
`|abac| ≠ 3 |K|`, then the Cayley graph has a Hamilton cycle. There is no condition on `|K|` or on the
orders of `ac` and `bc`. -/
theorem hamilton_cycle_overlap [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hrot : ∀ x ∈ Subgroup.closure {a * b * a, c}, a * x * a ∈ Subgroup.closure {a * b * a, c} →
      x ∈ Subgroup.zpowers (a * b * a * c))
    (h4 : orderOf (a * b * a * c) ≠ 3 * Nat.card {x : G // x ∈ Subgroup.closure {a * b * a, c} ∧
      a * x * a ∈ Subgroup.closure {a * b * a, c}}) :
    ∃ g, ∃ w : (mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  obtain ⟨m, hm⟩ := card_dvd I hrot
  exact hamilton_cycle_rot a b c ha hb hc hab hac hbc hgen h3 hm (Rot.of_card hm hrot rfl I)
    (by rintro rfl; exact absurd hm h4)

end Straight
