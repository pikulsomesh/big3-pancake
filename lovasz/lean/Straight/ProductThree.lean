import Straight.Flags
import Straight.Haar
import Straight.Alt
import Straight.Path
import NormalCayley.General

/-! Two generators `a`, `b` of any orders with `(ab)^3 = 1` (`STRAIGHT.md`, Theorem 10). Every edge is
on one hexagon `g, ga, gab, gaba, gabab, gababa`, and every vertex on two. With one copy of a vertex
for each of its hexagons, the graph is the graph on `G × {0, 1}` of Theorem 6, for `u = (ab)⁻¹` and
`r = (aba)⁻¹`. The points are the cosets of `⟨aba⟩`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b : G}

/-- The vertex of a copy. -/
def fl (a b : G) (x : G × Bool) : G := bif x.2 then x.1 * (a * b * a) else x.1

lemma fl_surj : Function.Surjective (fl a b) := fun x => ⟨(x, false), rfl⟩

/-- The two copies of a vertex are joined by a link. -/
lemma fl_eq (x y : G × Bool) : fl a b x = fl a b y ↔ y = x ∨ y = hstep (a * b * a)⁻¹ x := by
  obtain ⟨x, _ | _⟩ := x <;> obtain ⟨y, _ | _⟩ := y <;>
    simp only [fl, hstep, Bool.cond_true, Bool.cond_false, Prod.mk.injEq, Bool.not_true, Bool.not_false,
      and_true, and_false, or_false, false_or, inv_inv, reduceCtorEq, mul_left_inj]
  · exact eq_comm
  · rw [eq_mul_inv_iff_mul_eq, eq_comm]
  · exact eq_comm
  · exact eq_comm

lemma abc (h : (a * b) ^ 3 = 1) : a * b * (a * b * a) = b⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← h]
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

lemma rbr (h : (a * b) ^ 3 = 1) : a * b * a * b * (a * b * a) = a := by
  calc a * b * a * b * (a * b * a) = (a * b) ^ 3 * a := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = a := by rw [h, one_mul]

/-- The neighbours on the hexagon of a copy. -/
lemma fl_hstep (h : (a * b) ^ 3 = 1) (x : G × Bool) :
    fl a b (hstep (a * b)⁻¹⁻¹ x) = fl a b x * (bif x.2 then b else b⁻¹) ∧
    fl a b (hstep (a * b)⁻¹ x) = fl a b x * (bif x.2 then a⁻¹ else a) := by
  have h1 := abc h
  obtain ⟨x, _ | _⟩ := x <;> simp only [fl, hstep, Bool.cond_true, Bool.cond_false, Bool.not_true, Bool.not_false]
  · exact ⟨by rw [inv_inv, mul_assoc, h1], by group⟩
  · refine ⟨?_, by group⟩
    rw [← inv_inj, inv_inv] at h1
    rw [inv_inv]
    nth_rw 3 [← h1]
    group

section
variable (h : (a * b) ^ 3 = 1)
include h

/-- The data of the hexagons, if the four neighbours of a vertex are different. -/
lemma start3 (h1 : a * b ≠ 1) (h2 : b ≠ 1) (h3 : a ≠ 1) :
    (a * b)⁻¹ ^ 3 = 1 ∧ (a * b)⁻¹⁻¹ ≠ (a * b)⁻¹ ∧ (a * b * a)⁻¹ ≠ (a * b)⁻¹⁻¹ ∧
      (a * b * a)⁻¹ ≠ (a * b)⁻¹ := by
  refine ⟨by rw [inv_pow, h, inv_one], fun h4 => h1 ?_, fun h4 => h2 ?_, fun h4 => h3 ?_⟩
  · rw [inv_inv, eq_inv_iff_mul_eq_one] at h4
    calc a * b = (a * b) ^ 3 * ((a * b) * (a * b))⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]; group
      _ = 1 := by rw [h, h4, inv_one, mul_one]
  · rw [inv_inv, inv_eq_iff_mul_eq_one] at h4
    have h5 := abc h
    have h6 : a * b * a * (a * b) = (a * b * a) * (a * b * (a * b * a)) * (a * b * a)⁻¹ := by group
    rw [h6, h5] at h4
    have h7 : b⁻¹ = 1 := by
      calc b⁻¹ = (a * b * a)⁻¹ * (a * b * a * b⁻¹ * (a * b * a)⁻¹) * (a * b * a) := by group
        _ = 1 := by rw [h4]; group
    rwa [inv_eq_one] at h7
  · rw [inv_inj] at h4
    exact mul_eq_left.1 h4

/-- The edges of the graph, and the four neighbours. -/
lemma nb3 (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1) (hab : a ≠ b) (h1 : a * b ≠ 1) :
    (∀ x : G × Bool, (mulCayley ({a, b} : Set G)).Adj (fl a b x) (fl a b (hstep (a * b)⁻¹⁻¹ x))) ∧
    (∀ x : G × Bool, (mulCayley ({a, b} : Set G)).Adj (fl a b x) (fl a b (hstep (a * b)⁻¹ x))) ∧
    (∀ x : G × Bool, fl a b (hstep (a * b)⁻¹⁻¹ x) ≠ fl a b (hstep (a * b)⁻¹ x)) ∧
    ∀ x y : G × Bool, fl a b x = fl a b y → x.2 = !y.2 →
      fl a b (hstep (a * b)⁻¹⁻¹ x) ≠ fl a b (hstep (a * b)⁻¹⁻¹ y) ∧
      fl a b (hstep (a * b)⁻¹⁻¹ x) ≠ fl a b (hstep (a * b)⁻¹ y) ∧
      fl a b (hstep (a * b)⁻¹ x) ≠ fl a b (hstep (a * b)⁻¹⁻¹ y) ∧
      fl a b (hstep (a * b)⁻¹ x) ≠ fl a b (hstep (a * b)⁻¹ y) := by
  have ha1 : a ≠ 1 := by rintro rfl; simp at ha
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have hA : (1 : G) ∉ ({a, b} : Set G) := by
    rintro (h2 | h2)
    exacts [ha1 h2.symm, hb1 h2.symm]
  have m1 : ∀ {g : G}, g ∈ ({a, b} : Set G) → ∀ x, (mulCayley ({a, b} : Set G)).Adj x (x * g⁻¹) :=
    fun {g} hg x => by
      have := (adj_mul hA hg (x * g⁻¹)).symm
      rwa [inv_mul_cancel_right] at this
  have s1 : ∀ {g : G}, g ^ 2 ≠ 1 → g ≠ g⁻¹ := fun {g} hg h2 => hg (by
    rw [pow_two]; exact eq_inv_iff_mul_eq_one.1 h2)
  have hab' : b ≠ a⁻¹ := fun h2 => h1 (by rw [h2, mul_inv_cancel])
  have hab'' : a ≠ b⁻¹ := fun h2 => h1 (by rw [h2, inv_mul_cancel])
  have hab3 : a⁻¹ ≠ b⁻¹ := fun h2 => hab (inv_injective h2)
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x y hxy hs => ?_⟩
  · rw [(fl_hstep h x).1]
    obtain ⟨x, _ | _⟩ := x
    exacts [m1 (Or.inr rfl) _, adj_mul hA (Or.inr rfl) _]
  · rw [(fl_hstep h x).2]
    obtain ⟨x, _ | _⟩ := x
    exacts [adj_mul hA (Or.inl rfl) _, m1 (Or.inl rfl) _]
  · rw [(fl_hstep h x).1, (fl_hstep h x).2]
    obtain ⟨x, _ | _⟩ := x
    exacts [fun h2 => hab'' (mul_left_cancel h2).symm, fun h2 => hab' (mul_left_cancel h2)]
  · rw [(fl_hstep h x).1, (fl_hstep h x).2, (fl_hstep h y).1, (fl_hstep h y).2, hxy]
    obtain ⟨x, s⟩ := x
    obtain ⟨y, t⟩ := y
    obtain rfl : s = !t := hs
    cases t
    · exact ⟨fun h2 => s1 hb (mul_left_cancel h2), fun h2 => hab (mul_left_cancel h2).symm,
        fun h2 => hab3 (mul_left_cancel h2), fun h2 => s1 ha (mul_left_cancel h2).symm⟩
    · exact ⟨fun h2 => s1 hb (mul_left_cancel h2).symm, fun h2 => hab3 (mul_left_cancel h2).symm,
        fun h2 => hab (mul_left_cancel h2), fun h2 => s1 ha (mul_left_cancel h2)⟩

end

lemma gen3 (hgen : Subgroup.closure {a, b} = ⊤) :
    Subgroup.closure {(a * b)⁻¹, (a * b * a)⁻¹} = ⊤ := by
  have h1 : (a * b)⁻¹ ∈ Subgroup.closure {(a * b)⁻¹, (a * b * a)⁻¹} :=
    Subgroup.subset_closure (Or.inl rfl)
  have h2 : (a * b * a)⁻¹ ∈ Subgroup.closure {(a * b)⁻¹, (a * b * a)⁻¹} :=
    Subgroup.subset_closure (Or.inr rfl)
  refine top_le_iff.1 (hgen ▸ (Subgroup.closure_le _).2 ?_)
  rintro x (rfl | rfl)
  · have := Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ h2)
    rwa [show (x * b)⁻¹ * (x * b * x)⁻¹⁻¹ = x by group] at this
  · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ h2 (Subgroup.inv_mem _ h1)) (Subgroup.inv_mem _ h1)
    rwa [show (a * x * a)⁻¹ * (a * x)⁻¹⁻¹ * (a * x)⁻¹⁻¹ = x by group] at this

/-! ### The conditions on `R = ⟨aba⟩` -/

/-- Elements of the same order in a cyclic group generate the same subgroup. -/
lemma zpowers_eq [Finite G] {g y z : G} (hy : y ∈ Subgroup.zpowers g) (hz : z ∈ Subgroup.zpowers g)
    (h : orderOf y = orderOf z) : Subgroup.zpowers y = Subgroup.zpowers z := by
  have h1 : Subgroup.zpowers (⟨y, hy⟩ : Subgroup.zpowers g) = Subgroup.zpowers ⟨z, hz⟩ :=
    IsCyclic.subgroup_eq_iff_card_eq.2 (by
      rw [Nat.card_zpowers, Nat.card_zpowers, Subgroup.orderOf_mk, Subgroup.orderOf_mk, h])
  have h2 := congrArg (Subgroup.map (Subgroup.zpowers g).subtype) h1
  rwa [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at h2

/-- If `R` contains no normal subgroup but `1`, then `R` meets `aRa⁻¹` only in `1`. -/
lemma k1_of_normal [Finite G] (hgen : Subgroup.closure {a, b} = ⊤)
    (hN : ∀ N : Subgroup G, N.Normal → N ≤ Subgroup.zpowers (a * b * a) → N = ⊥) :
    ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1 := by
  intro d hd hd'
  have hc : ∀ x, MulAut.conj a⁻¹ x = a⁻¹ * x * a := fun x => by rw [MulAut.conj_apply, inv_inv]
  have h1 : Subgroup.zpowers (a⁻¹ * d * a) = Subgroup.zpowers d :=
    zpowers_eq hd' hd (by rw [← hc]; exact MulEquiv.orderOf_eq _ _)
  have ha : a⁻¹ ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change Subgroup.zpowers (MulAut.conj a⁻¹ d) = _
    rw [hc, h1]
  have hr : a * b * a ∈ Subgroup.normalizer (Subgroup.zpowers d : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    change Subgroup.zpowers (MulAut.conj (a * b * a) d) = _
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hd
    rw [MulAut.conj_apply, (Commute.self_zpow (a * b * a) i).eq, mul_inv_cancel_right]
  have hn : (Subgroup.zpowers d).Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff, ← hgen, Subgroup.closure_le]
    have ha' := Subgroup.inv_mem _ ha
    rw [inv_inv] at ha'
    rintro x (rfl | rfl)
    · exact ha'
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hr) ha
      rwa [show a⁻¹ * (a * x * a) * a⁻¹ = x by group] at this
  have h3 := hN _ hn ((Subgroup.zpowers_le).2 hd)
  exact Subgroup.zpowers_eq_bot.1 h3

/-- If the coset `aR` contains no involution, two points are not on two common hexagons in the second
way either. -/
lemma k2_of_coset
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (hI : ∀ d ∈ Subgroup.zpowers (a * b * a), (a * d) ^ 2 ≠ 1) :
    ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a) := by
  intro d hd hd'
  refine hI d hd ?_
  have h1 := k1 _ (Subgroup.mul_mem _ hd' hd) (by
    rw [show a⁻¹ * (a * d * a * d) * a = d * (a * d * a) by group]
    exact Subgroup.mul_mem _ hd hd')
  rw [pow_two, ← h1]
  simp only [mul_assoc]

/-- The two conditions say the same as the condition on the points. -/
lemma conditions_iff [Finite G] (hgen : Subgroup.closure {a, b} = ⊤) :
    ((∀ N : Subgroup G, N.Normal → N ≤ Subgroup.zpowers (a * b * a) → N = ⊥) ∧
      ∀ d ∈ Subgroup.zpowers (a * b * a), (a * d) ^ 2 ≠ 1) ↔
    (∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1) ∧
      ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a) := by
  refine ⟨fun h => ⟨k1_of_normal hgen h.1, k2_of_coset (k1_of_normal hgen h.1) h.2⟩, fun h => ⟨?_, ?_⟩⟩
  · intro N hN hle
    refine (Subgroup.eq_bot_iff_forall N).2 fun d hd => h.1 d (hle hd) (hle ?_)
    have := hN.conj_mem d hd a⁻¹
    rwa [inv_inv] at this
  · intro d hd h2
    refine h.2 d hd ?_
    have h3 : a * d * a = d⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← h2, pow_two]
      simp only [mul_assoc]
    rw [h3]
    exact Subgroup.inv_mem _ hd

/-- Theorem 10 (b), if `a` is not in `R = ⟨aba⟩` and `b ≠ a`. -/
lemma cycle_odd_aux [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1) (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1)
    (hab : a ≠ b) (hR : a ∉ Subgroup.zpowers (a * b * a))
    (hn : Odd (Subgroup.zpowers (a * b * a)).index) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have h1 : a * b ≠ 1 := fun h1 => hR (by
    rw [h1, one_mul]; exact Subgroup.mem_zpowers a)
  obtain ⟨e1, e2, e3, e4⟩ := start3 h h1 (fun h2 => hb (by rw [h2, one_pow]))
    (fun h2 => ha (by rw [h2, one_pow]))
  obtain ⟨n1, n2, n3, n4⟩ := nb3 h ha hb hab h1
  have hr : (a * b)⁻¹ ∉ Subgroup.zpowers (a * b * a)⁻¹ := fun h2 => hR (by
    rw [Subgroup.zpowers_inv] at h2
    have := Subgroup.mul_mem _ h2 (Subgroup.mem_zpowers (a * b * a))
    rwa [inv_mul_cancel_left] at this)
  obtain ⟨p, hp⟩ := (circlesH e1 e2 e3 e4 (gen3 hgen) hr).cycle_flags
    (symmH e1 e2 e3 e4 _ _) (by rw [← Nat.card_eq_fintype_card, Subgroup.zpowers_inv]; exact hn)
    fl_eq fl_surj _ n1 n2 n3 (fun x => n4 x _ ((fl_eq _ _).2 (Or.inr rfl)) (Bool.not_not _).symm) v
  exact ⟨p, by convert hp⟩

/-- Theorem 10 (a) with the condition on the points as it is used. Let `R = ⟨aba⟩`. Suppose that
`a⁻¹da` is in `R` only for `d = 1`, and that `ada` is never in `R`, for `d` in `R`. -/
lemma cycle_aux [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (k1 : ∀ d ∈ Subgroup.zpowers (a * b * a), a⁻¹ * d * a ∈ Subgroup.zpowers (a * b * a) → d = 1)
    (k2 : ∀ d ∈ Subgroup.zpowers (a * b * a), a * d * a ∉ Subgroup.zpowers (a * b * a))
    (h6 : 6 ≤ orderOf (a * b * a)) (he : Even (orderOf (a * b * a))) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have hm := Subgroup.mem_zpowers (a * b * a)
  have h1 : a * b ≠ 1 := fun h1 => k2 (a * b * a)⁻¹ (Subgroup.inv_mem _ hm) (by
    rw [h1, one_mul, mul_inv_cancel, one_mul]; rwa [h1, one_mul] at hm)
  -- neither `a` nor `b` is an involution, and they are different
  have hrb := rbr h
  have ha : a ^ 2 ≠ 1 := fun h2 => k2 1 (Subgroup.one_mem _) (by
    rw [mul_one, ← pow_two, h2]; exact Subgroup.one_mem _)
  have hb : b ^ 2 ≠ 1 := fun h2 => by
    refine k2 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) (Subgroup.inv_mem _ hm)) ?_
    generalize a * b * a = r at hrb hm ⊢
    have h3 : a * (r⁻¹ * r⁻¹) * a = r * (b * b) * r := by rw [← hrb]; group
    rw [h3, ← pow_two b, h2, mul_one]
    exact Subgroup.mul_mem _ hm hm
  have hab : a ≠ b := fun h2 => by
    rw [← h2] at hrb
    have h5 : a⁻¹ * (a * a * a)⁻¹ * a = a * a * a := by
      nth_rw 5 [← hrb]
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have h4 := k1 _ (Subgroup.inv_mem _ hm) (by rw [← h2] at hm ⊢; rwa [h5])
    rw [inv_eq_one] at h4
    rw [h4, orderOf_one] at h6
    omega
  obtain ⟨e1, e2, e3, e4⟩ := start3 h h1 (fun h2 => hb (by rw [h2, one_pow]))
    (fun h2 => ha (by rw [h2, one_pow]))
  obtain ⟨n1, n2, n3, n4⟩ := nb3 h ha hb hab h1
  have H := psH e1 e2 e3 e4 (gen3 hgen) (fun d hd hd' => by
      rw [Subgroup.zpowers_inv] at hd hd'
      refine k1 d hd ?_
      have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) hd') hm
      rwa [show (a * b * a)⁻¹ * ((a * b)⁻¹⁻¹ * d * (a * b)⁻¹) * (a * b * a) = a⁻¹ * d * a by group]
        at this)
    (fun d hd hd' => by
      rw [Subgroup.zpowers_inv] at hd hd'
      refine k2 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hm) hd) ?_
      have := Subgroup.mul_mem _ hd' hm
      rwa [show (a * b)⁻¹ * d * (a * b)⁻¹ * (a * b * a) = a * ((a * b * a)⁻¹ * d) * a by group]
        at this)
  rw [orderOf_inv] at H
  obtain ⟨col, hcol⟩ := exists_col (a * b * a)⁻¹ (by rwa [orderOf_inv])
  have hcol' : ∀ x, col (x * (a * b * a)⁻¹⁻¹) = col x + 1 := fun x => by
    have h2 := hcol (x * (a * b * a)⁻¹⁻¹)
    rw [inv_mul_cancel_right] at h2
    rw [h2, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨p, hp⟩ := H.cycle_flags (symmH e1 e2 e3 e4 _ _) h6 he (c := fun x => col x.1)
    (fun x => by
      obtain ⟨x, _ | _⟩ := x
      exacts [hcol x, hcol' x])
    (fun x => by rw [hexesH_o]) fl_eq fl_surj _ n1 n2 n3
    (fun x => n4 x _ ((fl_eq _ _).2 (Or.inr rfl)) (Bool.not_not _).symm) v
  exact ⟨p, by convert hp⟩

/-- Theorem 10 (c), if `b` is neither `a` nor `a⁻¹`. -/
lemma path_aux [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1) (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1)
    (hab : a ≠ b) (h1 : a * b ≠ 1) :
    ∃ v w, ∃ p : (mulCayley ({a, b} : Set G)).Walk v w, p.IsHamiltonian := by
  obtain ⟨n1, n2, n3, n4⟩ := nb3 h ha hb hab h1
  have hu : orderOf (a * b)⁻¹ = 3 := orderOf_eq_prime (by rw [inv_pow, h, inv_one])
    fun h2 => h1 (inv_eq_one.1 h2)
  have hG := goodH hu (gen3 hgen)
  obtain ⟨c, hc⟩ := Girth6.core_factor (UpH hu (a * b * a)⁻¹) (UpH_conn hu (gen3 hgen)) hG
    fun _ _ => Iff.rfl
  let m : G × Bool → G × Bool := fun y => lab hu (Girth6.mate c ((lab hu).symm y))
  have mm : ∀ y, m (m y) = y := fun y => by
    simp only [m, Equiv.symm_apply_apply, Girth6.mate_mate, Equiv.apply_symm_apply]
  have mo : ∀ y, m y = hstep (a * b)⁻¹ y ∨ m y = hstep (a * b)⁻¹⁻¹ y := fun y => by
    have := (nb_lab hu _ _).1 (Girth6.nb_mate c ((lab hu).symm y))
    rwa [Equiv.apply_symm_apply] at this
  let p₁ : G → G := fun v => fl a b (m (v, false))
  let p₂ : G → G := fun v => fl a b (m (hstep (a * b * a)⁻¹ (v, false)))
  have hl : ∀ v, fl a b (hstep (a * b * a)⁻¹ (v, false)) = v := fun v =>
    ((fl_eq (v, false) _).2 (Or.inr rfl)).symm
  have off : ∀ y, fl a b (m y) = p₁ (fl a b y) ∨ fl a b (m y) = p₂ (fl a b y) := fun y => by
    have h2 : fl a b (fl a b y, false) = fl a b y := rfl
    rcases (fl_eq _ _).1 h2 with h3 | h3
    · left; change _ = fl a b (m _); rw [← h3]
    · right; change _ = fl a b (m _); rw [← h3]
  have adj : ∀ y, (mulCayley ({a, b} : Set G)).Adj (fl a b y) (fl a b (m y)) := fun y => by
    rcases mo y with h2 | h2 <;> rw [h2]
    exacts [n2 y, n1 y]
  have hu1 : ∀ v, (mulCayley ({a, b} : Set G)).Adj v (p₁ v) := fun v => adj (v, false)
  have hu2 : ∀ v, (mulCayley ({a, b} : Set G)).Adj v (p₂ v) := fun v => by
    have := adj (hstep (a * b * a)⁻¹ (v, false))
    rwa [hl] at this
  have hs1 : ∀ v, v = p₁ (p₁ v) ∨ v = p₂ (p₁ v) := fun v => by
    have := off (m (v, false))
    rwa [mm] at this
  have hs2 : ∀ v, v = p₁ (p₂ v) ∨ v = p₂ (p₂ v) := fun v => by
    have := off (m (hstep (a * b * a)⁻¹ (v, false)))
    rwa [mm, hl] at this
  refine path_of_partners _ (TwoGen.cay_conn hgen) p₁ p₂ hu1 hu2 (fun v => ?_) hs1 hs2
    (fun x y z => ?_)
  · obtain ⟨k1, k2, k3, k4⟩ := n4 (v, false) (hstep (a * b * a)⁻¹ (v, false)) (hl v).symm rfl
    change fl a b (m _) ≠ fl a b (m _)
    rcases mo (v, false) with h2 | h2 <;> rcases mo (hstep (a * b * a)⁻¹ (v, false)) with h3 | h3 <;>
      rw [h2, h3]
    exacts [k4, k3, k2, k1]
  · -- the components of the copies give the components
    have key : ∀ x y, (Girth6.fac hG.inv hG.ne c).Reachable x y →
        (partners p₁ p₂ (fun x => (hu1 x).ne') (fun x => (hu2 x).ne') hs1 hs2).Reachable
          (fl a b (lab hu x)) (fl a b (lab hu y)) := by
      rintro x y ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons x y z hxy _ ih =>
        refine Reachable.trans ?_ ih
        rcases hxy with rfl | rfl
        · rw [lab_lkH, ← (fl_eq _ _).2 (Or.inr rfl)]
        · have h2 := off (lab hu x)
          simp only [m, Equiv.symm_apply_apply] at h2
          exact Adj.reachable h2
    have h2 := hc ((lab hu).symm (x, false)) ((lab hu).symm (y, false)) ((lab hu).symm (z, false))
    have h3 := h2.imp (key _ _) (Or.imp (key _ _) (key _ _))
    simp only [Equiv.apply_symm_apply] at h3
    exact h3

/-! ### The theorem -/

/-- Cayley graphs of abelian groups have Hamilton cycles. -/
lemma cycle_of_cyclic [Fintype G] [DecidableEq G] {a b g : G}
    (hgen : Subgroup.closure {a, b} = ⊤) (ha : a ^ 2 ≠ 1) (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  have hc : ∀ x y : G, x * y = y * x := fun x y => by
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg y)
    exact (Commute.refl g).zpow_zpow i j
  have h3 : 3 ≤ Fintype.card G := by
    have h1 : orderOf a ≤ Fintype.card G := orderOf_le_card_univ
    have h2 : orderOf a ≠ 0 := (orderOf_pos a).ne'
    have h4 : orderOf a ≠ 1 := fun h => ha (by rw [orderOf_eq_one_iff.1 h, one_pow])
    have h5 : orderOf a ≠ 2 := fun h => ha (by rw [← h]; exact pow_orderOf_eq_one a)
    omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine SimpleGraph.IsHamiltonian.exists_isHamiltonianCycle
    (NormalCayley.isHamiltonian_of_conj h3 _ hgen fun x s hs => ?_) v
  rwa [hc x s, mul_inv_cancel_right]

/-- If `a` is in `⟨aba⟩`, or `b = a`, or `b = a⁻¹`, the group is cyclic. -/
lemma cyclic_cases (hgen : Subgroup.closure {a, b} = ⊤)
    (h : a ∈ Subgroup.zpowers (a * b * a) ∨ a = b ∨ a * b = 1) :
    ∃ g : G, ∀ x : G, x ∈ Subgroup.zpowers g := by
  have key : ∀ g : G, a ∈ Subgroup.zpowers g → b ∈ Subgroup.zpowers g → ∀ x : G, x ∈ Subgroup.zpowers g :=
    fun g h1 h2 x => by
      have h3 : Subgroup.closure {a, b} ≤ Subgroup.zpowers g := (Subgroup.closure_le _).2 (by
        rintro y (rfl | rfl)
        exacts [h1, h2])
      rw [hgen] at h3
      exact h3 (Subgroup.mem_top x)
  rcases h with h | h | h
  · refine ⟨a * b * a, key _ h ?_⟩
    have := Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h)
      (Subgroup.mem_zpowers (a * b * a))) (Subgroup.inv_mem _ h)
    rwa [show a⁻¹ * (a * b * a) * a⁻¹ = b by group] at this
  · exact ⟨a, key _ (Subgroup.mem_zpowers a) (h ▸ Subgroup.mem_zpowers a)⟩
  · refine ⟨a, key _ (Subgroup.mem_zpowers a) ?_⟩
    rw [← inv_eq_of_mul_eq_one_right h]
    exact Subgroup.inv_mem _ (Subgroup.mem_zpowers a)

/-- **Theorem 10 (a)** of `STRAIGHT.md`. A finite group is generated by `a` and `b` of any orders, with
`(ab)^3 = 1`. Let `R = ⟨aba⟩`. Suppose that `R` contains no normal subgroup of `G` but `1`, and that
the coset `aR` contains no involution. If the order of `aba` is even and at least 6, the Cayley graph
has a Hamilton cycle. -/
theorem hamilton_cycle_product_three [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1)
    (hN : ∀ N : Subgroup G, N.Normal → N ≤ Subgroup.zpowers (a * b * a) → N = ⊥)
    (hI : ∀ d ∈ Subgroup.zpowers (a * b * a), (a * d) ^ 2 ≠ 1)
    (h6 : 6 ≤ orderOf (a * b * a)) (he : Even (orderOf (a * b * a))) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle :=
  cycle_aux a b hgen h (k1_of_normal hgen hN) (k2_of_coset (k1_of_normal hgen hN) hI) h6 he v

/-- **Theorem 10 (b)** of `STRAIGHT.md`. A finite group is generated by `a` and `b` of any orders, with
`(ab)^3 = 1`, and neither `a` nor `b` is an involution. If `⟨aba⟩` has odd index, the Cayley graph has
a Hamilton cycle. -/
theorem hamilton_cycle_product_three_odd [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1) (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1)
    (hn : Odd (Subgroup.zpowers (a * b * a)).index) (v : G) :
    ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  by_cases hc : a ∈ Subgroup.zpowers (a * b * a) ∨ a = b ∨ a * b = 1
  · obtain ⟨g, hg⟩ := cyclic_cases hgen hc
    exact cycle_of_cyclic hgen ha hg v
  · push Not at hc
    exact cycle_odd_aux a b hgen h ha hb hc.2.1 hc.1 hn v

/-- **Theorem 10 (c)** of `STRAIGHT.md`. A finite group is generated by `a` and `b` of any orders, with
`(ab)^3 = 1`, and neither `a` nor `b` is an involution. The Cayley graph always has a Hamilton path. -/
theorem hamilton_path_product_three [Fintype G] [DecidableEq G] (a b : G)
    (hgen : Subgroup.closure {a, b} = ⊤) (h : (a * b) ^ 3 = 1) (ha : a ^ 2 ≠ 1) (hb : b ^ 2 ≠ 1) :
    ∃ v w, ∃ p : (mulCayley ({a, b} : Set G)).Walk v w, p.IsHamiltonian := by
  by_cases hc : a = b ∨ a * b = 1
  · obtain ⟨g, hg⟩ := cyclic_cases hgen (Or.inr hc)
    obtain ⟨p, hp⟩ := cycle_of_cyclic hgen ha hg 1
    refine ⟨_, _, p.tail, fun z => ?_⟩
    obtain ⟨p1, p2⟩ := Girth6.tail_support hp.isCycle
    exact List.count_eq_one_of_mem p1 ((p2 z).2 (hp.mem_support z))
  · push Not at hc
    exact path_aux a b hgen h ha hb hc.1 hc.2

end Straight
