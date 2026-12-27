import Pgl2.FamilyDist

/-! The dense family for fields with `q ≡ 3 mod 4`, `s` of order `(q - 1)/2`: the hypotheses of `Fam`, and the
Hamilton cycle for `q ≥ 67`. -/

namespace Pgl2

universe u v

open TheoremD (Invs)
open HardCase PathTheorem LargeOdd
open scoped MatrixGroups
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {F : Type v} [Field F] {G : Type u} [Group G]

section
variable [Fintype F]

/-- In a field with at least `7` elements every element is a difference of two nonzero squares. -/
lemma dif_of_card (h2 : (2 : F) ≠ 0) (hq : 7 ≤ Fintype.card F) : Dif F := by
  classical
  intro d hd
  have key : ∀ e : F, ∃ r0 : F, ∀ r, r * r = e → r = r0 ∨ r = -r0 := by
    intro e
    by_cases h : ∃ r0 : F, r0 * r0 = e
    · obtain ⟨r0, h0⟩ := h
      exact ⟨r0, fun r hr => mul_self_eq_mul_self_iff.1 (hr.trans h0.symm)⟩
    · exact ⟨0, fun r hr => absurd ⟨r, hr⟩ h⟩
  obtain ⟨r0, h0⟩ := key d
  obtain ⟨r1, h1⟩ := key (-d)
  obtain ⟨r, -, hr⟩ : ∃ r ∈ (Finset.univ : Finset F), r ∉ ({0, r0, -r0, r1, -r1} : Finset F) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    have : ({0, r0, -r0, r1, -r1} : Finset F).card ≤ 5 := Finset.card_le_five
    rw [Finset.card_univ]; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  obtain ⟨n0, n1, n2, n3, n4⟩ := hr
  have e1 : r * r - d ≠ 0 := fun h => (h0 r (sub_eq_zero.1 h)).elim n1 n2
  have e2 : r * r + d ≠ 0 := fun h => (h1 r (eq_neg_of_add_eq_zero_left h)).elim n3 n4
  refine ⟨(r * r + d) / (2 * r), (r * r - d) / (2 * r), div_ne_zero e2 (mul_ne_zero h2 n0),
    div_ne_zero e1 (mul_ne_zero h2 n0), ?_⟩
  field_simp; ring

/-- The dense family of Theorem C. -/
lemma fam_of_order (hq : Fintype.card F % 4 = 3) (h7 : 7 ≤ Fintype.card F) {f : G →* PGL(2, F)}
    (hf : Function.Injective f) {a b c : G} {s : F} (hs : orderOf s = (Fintype.card F - 1) / 2)
    (ma : Mt f a 1 0 1 (-1)) (mb : Mt f b 0 1 1 0) (mc : Mt f c 0 s 1 0)
    (hgen : Subgroup.closure {a, b, c} = ⊤) : Fam f a b c s := by
  have h2 : (2 : F) ≠ 0 := by
    refine Ring.two_ne_zero fun h => ?_
    have := FiniteField.even_card_iff_char_two.1 h
    omega
  have hch : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.1 h
    omega
  have hns : ¬ IsSquare (-1 : F) := by rw [FiniteField.isSquare_neg_one_iff]; omega
  have s0 : s ≠ 0 := by
    rintro rfl
    have h3 : (0 : F) ^ ((Fintype.card F - 1) / 2) = 1 := hs ▸ pow_orderOf_eq_one _
    rw [zero_pow (by omega)] at h3
    exact zero_ne_one h3
  have hsq : IsSquare s := by
    rw [FiniteField.isSquare_iff hch s0, show Fintype.card F / 2 = (Fintype.card F - 1) / 2 by omega, ← hs]
    exact pow_orderOf_eq_one _
  refine ⟨hf, h2, ma, mb, mc, s0, ?_, hgen, ?_, hsq, fun w h => hns ⟨w, h.symm⟩, ?_⟩
  · rintro rfl
    rw [orderOf_one] at hs; omega
  · intro x hx
    have : NeZero ((Fintype.card F - 1) / 2) := ⟨by omega⟩
    have h3 : IsPrimitiveRoot s ((Fintype.card F - 1) / 2) := hs ▸ IsPrimitiveRoot.orderOf s
    obtain ⟨i, -, hi⟩ := h3.eq_pow_of_pow_eq_one (ξ := x * x) (by
      rw [← pow_two, ← pow_mul, show 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 by omega]
      exact FiniteField.pow_card_sub_one_eq_one x hx)
    exact ⟨i, hi⟩
  · intro x hx
    have key : IsSquare x ∨ IsSquare (-x) := by
      by_contra h
      rw [not_or, FiniteField.isSquare_iff hch hx, FiniteField.isSquare_iff hch (neg_ne_zero.2 hx)] at h
      have h3 := (FiniteField.pow_dichotomy hch hx).resolve_left h.1
      refine h.2 ?_
      rw [neg_pow, h3, Odd.neg_one_pow (by rw [Nat.odd_iff]; omega)]; ring
    rcases key with ⟨w, h⟩ | ⟨w, h⟩
    · exact ⟨w, by rintro rfl; exact hx (by simpa using h), Or.inl h⟩
    · exact ⟨w, by rintro rfl; exact hx (by simpa using h), Or.inr (by rw [← h, neg_neg])⟩
end

namespace Fam
variable {f : G →* PGL(2, F)} {a b c : G} {s : F} (K : Fam f a b c s)
include K

/-- The Hamilton cycle, if the sum of the distances is small. -/
lemma hamilton_of_dist [Fintype G] [DecidableEq G] (hm : 12 ≤ orderOf s)
    (hd : 8 * ∑ p, (pointGraph a (Subgroup.closure ({b, c} : Set G))).dist
        ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) p ≤
      orderOf s * Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := K.invs
  have o2 : ∀ x : G, x * x = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime (by rw [pow_two, h]) h'
  refine hamilton_cycle_of_distance K.two f K.inj a b c (o2 _ I.a2 I.a1) (o2 _ I.b2 I.b1) (o2 _ I.c2 I.c1)
    I.ab I.ac I.bc K.gen K.ab3 K.free (by rwa [K.order]) fun _ => ?_
  rw [K.order]
  exact hd

/-- `m ≥ 32` is enough. -/
lemma hamilton_big [Fintype G] [DecidableEq G] (hd : Dif F) (hm : 32 ≤ orderOf s) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  refine K.hamilton_of_dist (by omega) ?_
  have key : ∀ p, (pointGraph a (Subgroup.closure ({b, c} : Set G))).dist
      ((1 : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) p ≤ 4 := by
    intro p
    obtain ⟨P, Q, h1, h2⟩ := K.exists_on p
    obtain ⟨z, h3, h4⟩ := K.near_four hd h1
    rwa [K.on_uniq h2 h3]
  calc _ ≤ 8 * ∑ p : G ⧸ Subgroup.closure ({b, c} : Set G), 4 :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun p _ => key p)
    _ = 32 * Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm

end Fam
end Pgl2
