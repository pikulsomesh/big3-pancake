import FaceCycles.Join
import FaceCycles.TwoFan

/-! Theorem E of `lovasz/FACE_CYCLES.md`: if the system with `m` special points is perfect for some `m ≤ g` with the
parity of the number `g` of cycles, there is a Hamilton cycle. Also section 2: `m` special points need more than `m`
points off the face. -/

namespace FaceCycles

universe u

open Finset HardCase PathTheorem NormalLift FaceOverlap
open HardCase.Pts (Kept)
open TheoremD (Invs Valid fac)
open Face (KK Rep0 nZ)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- **`M_m` is perfect.** `Z` is a set of points. `M_m` has the points outside `Z` and `m` special points, the
type `ι`. A triple with at most one point in `Z` is a triple of `M_m`, where the point in `Z` may be replaced by any
special point; `sp Z i` replaces it by `i`. The triples `v s`, with the special points `ix s`, join everything, and
there are `(|U| + m - 1)/2` of them. -/
def Perfect [Fintype G] (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (m : ℕ) : Prop :=
  ∃ (ι σ : Type u) (_ : Fintype ι) (_ : Fintype σ) (v : σ → G) (ix : σ → ι), Fintype.card ι = m ∧
    (∀ s, Kept a b D Z (v s)) ∧
    (∀ Q : Setoid ({p // p ∉ Z} ⊕ ι),
      (∀ s, ∀ x ∈ tri a b D (v s), ∀ y ∈ tri a b D (v s), Q (sp Z (ix s) x) (sp Z (ix s) y)) → ∀ x y, Q x y) ∧
    2 * Fintype.card σ + 1 = Zᶜ.card + m

section
variable [Fintype G] {Z : Finset (G ⧸ D)}

/-- The triples of a forest that joins everything to `Z` have at most one point in `Z`. -/
lemma kept_of_joins {T : Finset G} (hZ : Z.Nonempty) (hT : JoinsAll a b (Z : Set (G ⧸ D)) T)
    (hc : 2 * T.card + Z.card = Nat.card (G ⧸ D)) {g : G} (hg : g ∈ T) : Kept a b D Z g := by
  obtain ⟨f, h1, h2⟩ := hT.free hZ hc (fun _ => 1) (fun _ => 2)
  obtain ⟨h3, h4⟩ := h2 g hg
  refine card_le_one.2 fun p hp q hq => ?_
  simp only [mem_filter] at hp hq
  obtain ⟨hp, hpZ⟩ := hp
  obtain ⟨hq, hqZ⟩ := hq
  have h5 := h1 p hpZ q hqZ
  simp only [tri, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first | rfl | (exfalso; linarith)

/-- A forest that joins everything to `Z` makes `M₁` perfect. -/
lemma perfect_one {T : Finset G} (hZ : Z.Nonempty) (hT : JoinsAll a b (Z : Set (G ⧸ D)) T)
    (hc : 2 * T.card + Z.card = Nat.card (G ⧸ D)) : Perfect a b D Z 1 := by
  refine ⟨PUnit, T, inferInstance, inferInstance, fun s => s.1, fun _ => PUnit.unit, by simp,
    fun s => kept_of_joins hZ hT hc s.2, fun Q hQ => ?_, ?_⟩
  · have key := hT (Setoid.comap (sp Z PUnit.unit) Q) ⟨fun x hx y hy => ?_, fun g hg => ⟨?_, ?_⟩⟩
    · obtain ⟨z, hz⟩ := hZ
      have ex : ∀ x : {p // p ∉ Z} ⊕ PUnit.{u+1}, ∃ p, sp Z PUnit.unit p = x := by
        rintro (⟨p, hp⟩ | ⟨⟩)
        exacts [⟨p, sp_out hp⟩, ⟨z, sp_in hz⟩]
      intro x y
      obtain ⟨p, rfl⟩ := ex x
      obtain ⟨q, rfl⟩ := ex y
      exact key p q
    · change Q _ _
      rw [sp_in (mem_coe.1 hx), sp_in (mem_coe.1 hy)]
    · exact hQ ⟨g, hg⟩ _ (by simp [tri]) _ (by simp [tri])
    · exact hQ ⟨g, hg⟩ _ (by simp [tri]) _ (by simp [tri])
  · have := card_add_card_compl Z
    rw [← Nat.card_eq_fintype_card] at this
    rw [Fintype.card_coe]; omega

/-- The forests of `Two.lean` make `M₂` perfect. -/
lemma perfect_two {S : Finset ({g // nZ (tri a b D) Z g ≤ 1} × Bool)}
    (hS : ∀ x y, joinS (tr2 (tri a b D) Z) (S : Set _) x y)
    (hc : 2 * S.card + Z.card = Nat.card (G ⧸ D) + 1) : Perfect a b D Z 2 := by
  refine ⟨ULift Bool, S, inferInstance, inferInstance, fun s => s.1.1.1, fun s => ⟨s.1.2⟩, by simp,
    fun s => by have := s.1.1.2; unfold Kept; unfold nZ at this; convert this, fun Q hQ x y => ?_, ?_⟩
  · have h := hS x y
    induction h with
    | rel x y h =>
      obtain ⟨t, ht, hx, hy⟩ := h
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      exact hQ ⟨t, ht⟩ p hp q hq
    | refl x => exact Q.refl x
    | symm x y _ ih => exact Q.symm ih
    | trans x y z _ _ h1 h2 => exact Q.trans h1 h2
  · have := card_add_card_compl Z
    rw [← Nat.card_eq_fintype_card] at this
    rw [Fintype.card_coe]; omega

/-- **Section 2.** If `M_m` is perfect and some point is not in `Z`, then `m ≤ |U| - 1`, where `U` is the set of the
points outside `Z`. So the strict form of the guess in `lovasz/FACE_OVERLAP.md` fails for a face that leaves
`g ≥ |U|` cycles. -/
theorem Perfect.lt (H : Pts a b c D) {m : ℕ} (hP : Perfect a b D Z m) (hU : ∃ p, p ∉ Z) : m + 1 ≤ Zᶜ.card := by
  obtain ⟨ι, σ, _, _, v, ix, hm, hk, hS, hc⟩ := hP
  have hV : Fintype.card ({p // p ∉ Z} ⊕ ι) = Zᶜ.card + m := by
    rw [Fintype.card_sum, card_compl, Fintype.card_subtype_compl, Fintype.card_coe, hm]
  let X : σ → {p // p ∉ Z} ⊕ ι := fun s => sp Z (ix s) (v s : G)
  let Y : σ → {p // p ∉ Z} ⊕ ι := fun s => sp Z (ix s) (v s * a : G)
  let W : σ → {p // p ∉ Z} ⊕ ι := fun s => sp Z (ix s) (v s * b * a : G)
  have hT : IsTree X Y W (univ : Finset σ) := by
    refine ⟨by rw [card_univ, hV]; exact hc, fun Q hQ => hS Q fun s x hx y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hQ s (mem_univ _)
    simp only [tri, mem_insert, mem_singleton] at hx hy
    have hx' : Q (X s) (sp Z (ix s) x) := by rcases hx with rfl | rfl | rfl; exacts [Q.refl _, h1, h2]
    have hy' : Q (X s) (sp Z (ix s) y) := by rcases hy with rfl | rfl | rfl; exacts [Q.refl _, h1, h2]
    exact Q.trans (Q.symm hx') hy'
  -- two points outside `Z` of each triple
  have two : ∀ s, ∃ p q : {p // p ∉ Z}, (Sum.inl p = X s ∨ Sum.inl p = Y s ∨ Sum.inl p = W s) ∧
      (Sum.inl q = X s ∨ Sum.inl q = Y s ∨ Sum.inl q = W s) ∧ p ≠ q := fun s => by
    have n1 := H.ne1 (v s)
    have n2 := H.ne2 (v s)
    have n3 := H.ne3 (v s)
    have hkk := card_le_one.1 (hk s)
    simp only [mem_filter, tri, mem_insert, mem_singleton] at hkk
    by_cases h1 : ((v s : G) : G ⧸ D) ∈ Z
    · have h2 : ((v s * a : G) : G ⧸ D) ∉ Z := fun h => n1 (hkk _ ⟨by simp, h1⟩ _ ⟨by simp, h⟩)
      have h3 : ((v s * b * a : G) : G ⧸ D) ∉ Z := fun h => n2 (hkk _ ⟨by simp, h1⟩ _ ⟨by simp, h⟩)
      exact ⟨⟨_, h2⟩, ⟨_, h3⟩, Or.inr (Or.inl (sp_out h2).symm), Or.inr (Or.inr (sp_out h3).symm),
        fun h => n3 (congrArg Subtype.val h)⟩
    · by_cases h2 : ((v s * a : G) : G ⧸ D) ∈ Z
      · have h3 : ((v s * b * a : G) : G ⧸ D) ∉ Z := fun h => n3 (hkk _ ⟨by simp, h2⟩ _ ⟨by simp, h⟩)
        exact ⟨⟨_, h1⟩, ⟨_, h3⟩, Or.inl (sp_out h1).symm, Or.inr (Or.inr (sp_out h3).symm),
          fun h => n2 (congrArg Subtype.val h)⟩
      · exact ⟨⟨_, h1⟩, ⟨_, h2⟩, Or.inl (sp_out h1).symm, Or.inr (Or.inl (sp_out h2).symm),
          fun h => n1 (congrArg Subtype.val h)⟩
  choose p q hp hq hpq using two
  let M : ({p // p ∉ Z} → ℚ) →ₗ[ℚ] (σ → ℚ) :=
    { toFun := fun f s => f (q s) - f (p s)
      map_add' := fun f g => by ext s; simp; ring
      map_smul' := fun r f => by ext s; simp; ring }
  have hsurj : Function.Surjective M := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℚ σ).span_eq, Submodule.span_le]
    rintro _ ⟨e, rfl⟩
    obtain ⟨f, ⟨h0, h1, h2⟩, h3⟩ := tree_sep hT (mem_univ e)
    have hne : f (Sum.inl (q e)) - f (Sum.inl (p e)) ≠ 0 := by
      intro h
      have hn : (Sum.inl (p e) : {p // p ∉ Z} ⊕ ι) ≠ Sum.inl (q e) := fun h => hpq e (Sum.inl_injective h)
      rcases hp e with h4 | h4 | h4 <;> rcases hq e with h5 | h5 | h5 <;>
        first
        | exact hn (h4.trans h5.symm)
        | (rw [h4, h5] at h; norm_num [h0, h1, h2] at h)
    refine ⟨(f (Sum.inl (q e)) - f (Sum.inl (p e)))⁻¹ • fun x => f (Sum.inl x), ?_⟩
    ext s
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Pi.basisFun_apply, ← mul_sub]
    by_cases hs : s = e
    · subst hs; rw [inv_mul_cancel₀ hne, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hs]
      obtain ⟨h4, h5⟩ := h3 s (mem_univ _) hs
      have : f (Sum.inl (q s)) = f (Sum.inl (p s)) := by
        rcases hp s with h6 | h6 | h6 <;> rcases hq s with h7 | h7 | h7 <;> rw [h6, h7] <;> simp only [h4, h5]
      rw [this, sub_self, mul_zero]
  have h1 := M.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card] at h1
  have h2 : 1 ≤ Module.finrank ℚ (LinearMap.ker M) := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Submodule.finrank_eq_zero]
    intro h
    have h3 : (fun _ => 1 : {p // p ∉ Z} → ℚ) ∈ LinearMap.ker M := by
      rw [LinearMap.mem_ker]; ext s; simp [M]
    rw [h, Submodule.mem_bot] at h3
    obtain ⟨x, hx⟩ := hU
    exact one_ne_zero (congrFun h3 ⟨x, hx⟩)
  have h4 : Fintype.card {p // p ∉ Z} = Zᶜ.card := by
    rw [card_compl, Fintype.card_subtype_compl, Fintype.card_coe]
  omega

end

/-- **Theorem E** of `lovasz/FACE_CYCLES.md`. A finite group `G` is generated by distinct involutions `a, b, c` with
`(ab)³ = 1`. `K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements and `(bc)^(|bc|/k) = (ac)^u`, so the face `Z`, the points of
`⟨a, c⟩`, leaves `g = gcd(|ac|, u - 1)` cycles. If `M_m` is perfect for some `m ≤ g` with `m ≡ g` modulo 2, the Cayley
graph of `G` has a Hamilton cycle. In the proof that `M_m` is perfect one may use that the number of points is even, that
`Z` has `|ac|/k` points, and that `g ≡ |Z| + 1` modulo 2 if `|ac|` is even. -/
theorem hamilton_cycle_of_perfect [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (u : ℤ) (k : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u)
    (h : ∀ Z, IsFace a c (Subgroup.closure ({b, c} : Set G)) Z → Pts a b c (Subgroup.closure {b, c}) →
      (∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c) →
      (∃ χ : G →* ℤˣ, χ a = -1 ∧ χ b = -1 ∧ χ c = -1) →
      Even (Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))) → Z.card * k = orderOf (a * c) →
      (Even (orderOf (a * c)) → Even (Int.gcd (orderOf (a * c)) (u - 1) + (Z.card + 1))) →
      (∃ p, p ∉ Z) ∧ ∃ m, 0 < m ∧ m ≤ Int.gcd (orderOf (a * c)) (u - 1) ∧
        Even (Int.gcd (orderOf (a * c)) (u - 1) + m) ∧ Perfect a b (Subgroup.closure ({b, c} : Set G)) Z m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c
  swap
  · push Not at hrefl
    obtain ⟨i, j, h⟩ := hrefl
    exact cycle_of_reflection ha hb hc hab hac hbc hgen h3 h
  subst hk
  have R : Rep0 a b c u := ⟨I, hu, hrefl⟩
  refine ShortRel.reduce a b c ha hb hc hab hac hbc hgen h3 fun χ L => ?_
  by_cases haD : a ∈ Subgroup.closure {b, c}
  · exact cycle_of_mem I hgen haD
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  let Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G)) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = p
  have hZ : IsFace a c (Subgroup.closure {b, c}) Z := fun p => by simp [Z]
  have hZc := R.card_pts hZ
  obtain ⟨hU, m, hm0, hmg, hpar, ι, σ, _, _, v, ix, hm, hkp, hS, hc⟩ := h Z hZ H hrefl
    ⟨χ, L.toPar.xa, L.toPar.xb, L.toPar.xc⟩ L.even hZc fun hl => by
      have := R.parity hl
      rwa [Nat.div_eq_of_eq_mul_left Rep0.kpos hZc.symm] at this
  have : Nonempty ι := Fintype.card_pos_iff.1 (hm ▸ hm0)
  obtain ⟨col, h1, h2⟩ := join_all R H hZ hU (hm ▸ hmg) (hm ▸ hpar) v ix hkp univ
    (fun Q hQ => hS Q fun s => hQ s (mem_univ _)) (by rw [card_univ, hm]; exact hc)
  exact I.hamiltonian h1 fun g => h2 1 g

end FaceCycles
#print axioms FaceCycles.hamilton_cycle_of_perfect
#print axioms FaceCycles.Perfect.lt
