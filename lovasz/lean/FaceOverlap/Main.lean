import FaceOverlap.Lift

/-! One face when `⟨b, c⟩` and `a⟨b, c⟩a` overlap: Theorems 1 and 1' of `lovasz/FACE_OVERLAP.md`. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

section
variable {G : Type u} [Group G] {a b c : G}

/-- A subgroup that `a, b, c` normalise is normal. -/
lemma normal_of (hgen : Subgroup.closure {a, b, c} = ⊤) (I : Invs a b c) {K : Subgroup G}
    (h : ∀ s ∈ ({a, b, c} : Set G), ∀ k ∈ K, s * k * s ∈ K) : K.Normal := by
  have hs : ∀ s ∈ ({a, b, c} : Set G), s⁻¹ = s := by
    rintro s (rfl | rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2,
      inv_eq_of_mul_eq_one_left I.c2]
  refine ⟨fun k hk g => ?_⟩
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := hgen ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction_left generalizing k with
  | one => simpa using hk
  | mul_left x hx y _ ih =>
    have := h x hx _ (ih k hk)
    have e : x * y * k * (x * y)⁻¹ = x * (y * k * y⁻¹) * x⁻¹ := by group
    rwa [e, hs x hx]
  | inv_mul_cancel x hx y _ ih =>
    have := h x hx _ (ih k hk)
    have e : x⁻¹ * y * k * (x⁻¹ * y)⁻¹ = x⁻¹ * (y * k * y⁻¹) * x := by group
    rwa [e, hs x hx]

/-- `x(xy)ⁿx = (xy)⁻ⁿ = y(xy)ⁿy` for involutions `x, y`. -/
lemma conj_rot {x y : G} (hx : x * x = 1) (hy : y * y = 1) {k : G}
    (hk : k ∈ Subgroup.zpowers (x * y)) : x * k * x = k⁻¹ ∧ y * k * y = k⁻¹ := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  obtain ⟨n, rfl⟩ := hk
  have h1 : x * (x * y) * x⁻¹ = (x * y)⁻¹ := by rw [mul_inv_rev, ix, iy, ← mul_assoc, hx, one_mul]
  have h2 : y * (x * y) * y⁻¹ = (x * y)⁻¹ := by
    rw [mul_inv_rev, ix, iy, mul_assoc, mul_assoc, hy, mul_one]
  constructor
  · have := conj_zpow (i := n) (a := x) (b := x * y)
    rw [h1, inv_zpow, ix] at this; exact this.symm
  · have := conj_zpow (i := n) (a := y) (b := x * y)
    rw [h2, inv_zpow, iy] at this; exact this.symm

/-- `K = ⟨ac⟩ ∩ ⟨bc⟩` is a normal subgroup. -/
lemma normal_K (hgen : Subgroup.closure {a, b, c} = ⊤) (I : Invs a b c) :
    (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c)).Normal := by
  refine normal_of hgen I ?_
  rintro s (rfl | rfl | rfl) k hk
  · rw [(conj_rot I.a2 I.c2 hk.1).1]; exact Subgroup.inv_mem _ hk
  · rw [(conj_rot I.b2 I.c2 hk.2).1]; exact Subgroup.inv_mem _ hk
  · rw [(conj_rot I.a2 I.c2 hk.1).2]; exact Subgroup.inv_mem _ hk

/-- If `(ac)ⁱ = (bc)ʲc`, there is a relation of odd length. -/
lemma cycle_of_reflection [Fintype G] [DecidableEq G]
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) {i j : ℤ}
    (h : (a * c) ^ i = (b * c) ^ j * c) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (a * c) ^ (-i) = (a * c) ^ m := by
    have := (isOfFinOrder_of_finite (a * c)).mem_powers_iff_mem_zpowers.2 ⟨-i, rfl⟩
    exact ⟨this.choose, this.choose_spec.symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (b * c) ^ j = (b * c) ^ n := by
    have := (isOfFinOrder_of_finite (b * c)).mem_powers_iff_mem_zpowers.2 ⟨j, rfl⟩
    exact ⟨this.choose, this.choose_spec.symm⟩
  refine hamilton_cycle_of_odd_relation a b c ha hb hc hab hac hbc hgen h3
    ((List.replicate m [a, c]).flatten ++ ((List.replicate n [b, c]).flatten ++ [c])) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate] at hx
    rcases hx with ⟨l, ⟨-, rfl⟩, hx⟩ | ⟨l, ⟨-, rfl⟩, hx⟩ | hx <;> simp at hx <;> tauto
  · have e : ∀ (x : G) (m : ℕ), (List.replicate m [x, c]).flatten.prod = (x * c) ^ m := by
      intro x m; rw [List.prod_flatten]; simp
    rw [List.prod_append, List.prod_append, e, e, ← hm, ← hn, List.prod_singleton, ← h, ← zpow_add,
      neg_add_cancel, zpow_zero]
  · have e : ∀ (x : G) (m : ℕ), (List.replicate m [x, c]).flatten.length = m * 2 := by
      intro x m; simp [List.length_flatten]
    rw [List.length_append, List.length_append, e, e, List.length_singleton]
    exact ⟨m + n, by ring⟩

/-- The face of `G/N`, where `N ≤ ⟨ac⟩` is normal and contains `K`: `K` fixes all points, the face has as
many points in `G/N` as the order of `ac` there, and the points above it are the points of the face of `G`. -/
lemma quot_face [Fintype G] (I : Invs a b c) (hgen : Subgroup.closure {a, b, c} = ⊤)
    (HX : Hex a b (Subgroup.closure {b, c})) (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c))
    (hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ N)
    (hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c) (D : Subgroup G) (hD : D = Subgroup.closure ({b, c} : Set G))
    (haD : (a : G ⧸ N) ∉ im N D) :
    Fixes N D ∧ Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N D) ∧ ∃ Z : Finset ((G ⧸ N) ⧸ im N D),
      (∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), (((e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) = p) ∧
      Z.card = orderOf ((a * c : G) : G ⧸ N) ∧
      ∀ p : G ⧸ D, below N p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p := by
  have hDi : im N D = Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} := by
    rw [hD, im, MonoidHom.map_closure, Set.image_pair]; rfl
  subst hD
  set D := Subgroup.closure ({b, c} : Set G) with hD
  have hEr : ∀ x ∈ Subgroup.zpowers (a * c), x ∈ D → x ∈ N := by
    rintro x ⟨i, rfl⟩ hx
    obtain ⟨j, h | h⟩ := (mem_dihedral I.b2 I.c2).1 hx
    · exact hKN ⟨⟨i, rfl⟩, ⟨j, h.symm⟩⟩
    · exact absurd h (hrefl i j)
  have hK : Fixes N D := by
    intro x hxN hxD g
    obtain ⟨i, hi⟩ := hN hxN
    have hi : (a * c) ^ i = x := hi
    obtain ⟨j, h | h⟩ := (mem_dihedral I.b2 I.c2).1 hxD
    · have h1 := (normal_K hgen I).conj_mem x ⟨hN hxN, ⟨j, h.symm⟩⟩ g⁻¹
      rw [inv_inv] at h1
      obtain ⟨n, hn⟩ := h1.2
      exact (mem_dihedral I.b2 I.c2).2 ⟨n, Or.inl hn.symm⟩
    · exact absurd (hi.trans h) (hrefl i j)
  have sq : ∀ x : G, x * x = 1 → (x : G ⧸ N) * (x : G ⧸ N) = 1 := fun x hx => by
    rw [← QuotientGroup.mk_mul, hx]; rfl
  have hbD' : (b : G ⧸ N) ∈ im N D := ⟨b, Subgroup.subset_closure (by simp), rfl⟩
  have hcD' : (c : G ⧸ N) ∈ im N D := ⟨c, Subgroup.subset_closure (by simp), rfl⟩
  -- the setting in `G/N`
  have HQ : Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (im N D) := by
    refine ⟨⟨sq a I.a2, sq b I.b2, ?_, hbD'⟩, sq c I.c2, hDi, ?_, haD⟩
    · simp only [← QuotientGroup.mk_mul]; rw [HX.braid]
    · have : Subgroup.map (QuotientGroup.mk' N) (Subgroup.closure {a, b, c}) =
          Subgroup.closure {(a : G ⧸ N), (b : G ⧸ N), (c : G ⧸ N)} := by
        rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair]; rfl
      rw [← this, hgen]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  let Z : Finset ((G ⧸ N) ⧸ im N D) := Finset.univ.filter fun p =>
    ∃ e ∈ Subgroup.closure ({a, c} : Set G), (((e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) = p
  have hZm : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
    (((e : G) : G ⧸ N) : (G ⧸ N) ⧸ im N D) = p := fun p => by simp [Z]
  have hZ0 : Z.Nonempty := ⟨_, (hZm _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
  -- the face has `l` points in `G/N`
  have hface : ∀ x ∈ Subgroup.zpowers (a * c), ((x : G) : G ⧸ N) ∈ im N D → x ∈ N := by
    rintro x hx ⟨y, hy, e⟩
    have e : y⁻¹ * x ∈ N := QuotientGroup.eq.1 e
    have h1 : y ∈ Subgroup.zpowers (a * c) := by
      have := Subgroup.mul_mem _ hx (Subgroup.inv_mem _ (hN e))
      simpa using this
    have := N.mul_mem (hEr y h1 hy) e
    simpa using this
  have hZc : Z.card = orderOf ((a * c : G) : G ⧸ N) := by
    rw [← Nat.card_zpowers, Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine card_bij (fun (r : Subgroup.zpowers ((a * c : G) : G ⧸ N)) _ =>
      ((r.1 : G ⧸ N) : (G ⧸ N) ⧸ im N D)) ?_ ?_ ?_
    · rintro ⟨_, i, rfl⟩ -
      refine (hZm _).2 ⟨(a * c) ^ i, (mem_dihedral I.a2 I.c2).2 ⟨i, Or.inl rfl⟩, ?_⟩
      rw [QuotientGroup.mk_zpow]
    · rintro ⟨_, i, rfl⟩ - ⟨_, j, rfl⟩ - e
      have h1 := QuotientGroup.eq.1 e
      have h2 : (((a * c) ^ (-i + j) : G) : G ⧸ N) ∈ im N D := by
        rw [QuotientGroup.mk_zpow, zpow_add, zpow_neg]; exact h1
      have h3 := (QuotientGroup.eq_one_iff _).2 (hface _ ⟨_, rfl⟩ h2)
      have h3 : (((a * c) ^ (-i + j) : G) : G ⧸ N) = 1 := h3
      rw [QuotientGroup.mk_zpow, zpow_add, zpow_neg] at h3
      exact Subtype.ext (inv_mul_eq_one.1 h3)
    · intro p hp
      obtain ⟨e, he, rfl⟩ := (hZm p).1 hp
      obtain ⟨i, rfl | rfl⟩ := (mem_dihedral I.a2 I.c2).1 he
      · exact ⟨⟨_, i, rfl⟩, mem_univ _, by
          change ((((a * c : G) : G ⧸ N) ^ i : G ⧸ N) : (G ⧸ N) ⧸ im N D) = _
          rw [← QuotientGroup.mk_zpow N]⟩
      · refine ⟨⟨_, i, rfl⟩, mem_univ _, ?_⟩
        change ((((a * c : G) : G ⧸ N) ^ i : G ⧸ N) : (G ⧸ N) ⧸ im N D) = _
        rw [← QuotientGroup.mk_zpow N]
        exact (QuotientGroup.mk_mul_of_mem (((a * c) ^ i : G) : G ⧸ N) hcD').symm
  have hZG : ∀ p : G ⧸ D, below N p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G),
      ((e : G) : G ⧸ D) = p := by
    intro p
    rw [hZm]
    constructor
    · rintro ⟨e, he, h⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
      obtain ⟨n, hn, e'⟩ := below_eq N ((below_mk N e).trans h)
      refine ⟨n * e, Subgroup.mul_mem _ ?_ he, e'.symm⟩
      obtain ⟨i, hi⟩ := hN hn
      exact (mem_dihedral I.a2 I.c2).2 ⟨i, Or.inl hi.symm⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, (below_mk N e).symm⟩
  exact ⟨hK, HQ, Z, hZm, hZc, hZG⟩

end

/-- Let `N ≤ ⟨ac⟩` be a normal subgroup that contains `K = ⟨ac⟩ ∩ ⟨bc⟩`. A forest of triples in `G/N` that
joins all points to the face, merged to one point, gives a Hamilton cycle of `G`, if the face leaves one
cycle on its points in `G`. -/
theorem hamilton_cycle_of_forest {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c))
    (hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ N) (u : ℤ) (k l : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hcop : IsCoprime (k : ℤ) (u - 1))
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (haD : (a : G ⧸ N) ∉ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})
    (hF : ∀ Z : Finset ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}),
      (∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({(a : G ⧸ N), (c : G ⧸ N)} : Set (G ⧸ N)),
        ((e : G ⧸ N) : (G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) = p) → Z.card = l →
      Pts (a : G ⧸ N) (b : G ⧸ N) (c : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) →
      ∃ S : Finset (G ⧸ N), JoinsAll (a : G ⧸ N) (b : G ⧸ N)
          (Z : Set ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})) S ∧
        2 * S.card + Z.card = Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  by_cases hrefl : ∀ i j : ℤ, (a * c) ^ i ≠ (b * c) ^ j * c
  swap
  · push Not at hrefl
    obtain ⟨i, j, h⟩ := hrefl
    exact cycle_of_reflection ha hb hc hab hac hbc hgen h3 h
  subst hk
  have R : Face.Rep a b c u := ⟨⟨I, hu, hrefl⟩, hcop⟩
  have HX : Hex a b (Subgroup.closure {b, c}) :=
    ⟨I.a2, I.b2, braid_of_pow I h3, Subgroup.subset_closure (by simp)⟩
  set D := Subgroup.closure ({b, c} : Set G) with hD
  have hDi : im N D = Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} := by
    rw [hD, im, MonoidHom.map_closure, Set.image_pair]; rfl
  rw [← hDi] at haD hF
  obtain ⟨hK, HQ, Z, hZm, hZc, hZG⟩ := quot_face I hgen HX N hN hKN hrefl D hD haD
  have hZ0 : Z.Nonempty := ⟨_, (hZm _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩
  obtain ⟨S, hS, hSc⟩ : ∃ S : Finset (G ⧸ N),
      JoinsAll (a : G ⧸ N) (b : G ⧸ N) (Z : Set ((G ⧸ N) ⧸ im N D)) S ∧
        2 * S.card + Z.card = Nat.card ((G ⧸ N) ⧸ im N D) := by
    refine hF Z (fun p => ?_) (hZc.trans hl) HQ
    have e : Subgroup.closure ({(a : G ⧸ N), (c : G ⧸ N)} : Set (G ⧸ N)) =
        (Subgroup.closure ({a, c} : Set G)).map (QuotientGroup.mk' N) := by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl
    rw [hZm, e]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  obtain ⟨T, hT, hTc⟩ := lift (a := a) (b := b) N hK hZ0 hS hSc
  exact HX.hamiltonian I rfl
    ⟨((1 : G) : G ⧸ D), mem_filter.2 ⟨mem_univ _, (hZG _).2 ⟨1, Subgroup.one_mem _, rfl⟩⟩⟩
    (R.good fun p => by
      rw [Finset.mem_coe, mem_filter]; exact (and_iff_right (mem_univ _)).trans (hZG p)) hT hTc

/-- **Theorems 1 and 1'** of `lovasz/FACE_OVERLAP.md`, for any normal subgroup `N ≤ ⟨ac⟩` that contains
`K = ⟨ac⟩ ∩ ⟨bc⟩`. -/
theorem hamilton_cycle_of_normal {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c))
    (hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ N) (u : ℤ) (k l d : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hcop : IsCoprime (k : ℤ) (u - 1))
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : {p : (G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} |
      ∃ x ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}, p = (x * (a : G ⧸ N) : G ⧸ N)}.ncard = d)
    (hv : Even (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) + l))
    (hl2 : 2 ≤ l) (hld : 2 * l ≤ d)
    (h : 40 ≤ d ∨ 4 ≤ l ∧ (12 ≤ d ∨ Even l)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hdeg : (nbrs (a : G ⧸ N) (Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)})).ncard = d := hd
  refine hamilton_cycle_of_forest a b c ha hb hc hab hac hbc hgen h3 N hN hKN u k l hk hu hcop hl
    (notMem_of_degree (by omega)) fun Z hZ hZc HQ => ?_
  rcases h with h | ⟨h4, h | h⟩
  · exact FaceAny.forest_all HQ (by omega) (hZc ▸ hv) (by omega) (Or.inr (by omega)) (by omega)
  · exact FaceAny.forest_all HQ (by omega) (hZc ▸ hv) (by omega) (Or.inl (by omega)) (by omega)
  · exact FaceAll.forest HQ ((Nat.even_add.1 hv).2 h) (hZc ▸ h) (by omega) (by omega)

/-- **Theorems 1 and 1'** of `lovasz/FACE_OVERLAP.md`. A finite group `G` is generated by distinct
involutions `a, b, c` with `(ab)³ = 1`. `K = ⟨ac⟩ ∩ ⟨bc⟩` has `k` elements, `(bc)^(|bc|/k) = (ac)^u` and
`gcd(k, u - 1) = 1`. Let `N` be the largest normal subgroup of `G` in `⟨ac⟩`. In `G/N` let `l` be the
order of `ac`, let the points be the cosets of `⟨b, c⟩`, and let `d` be the number of neighbours of a
point. Let the number of points and `l` have the same parity and `2 ≤ l ≤ d/2`. If `d ≥ 40`, or if
`l ≥ 4` and `d ≥ 12`, or if `l ≥ 4` is even, the Cayley graph of `G` has a Hamilton cycle. -/
theorem hamilton_cycle_of_quotient {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (u : ℤ) (k l d : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hcop : IsCoprime (k : ℤ) (u - 1))
    (N : Subgroup G) [N.Normal] (hN : N = (Subgroup.zpowers (a * c)).normalCore)
    (hl : orderOf ((a * c : G) : G ⧸ N) = l)
    (hd : {p : (G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)} |
      ∃ x ∈ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}, p = (x * (a : G ⧸ N) : G ⧸ N)}.ncard = d)
    (hv : Even (Nat.card ((G ⧸ N) ⧸ Subgroup.closure {(b : G ⧸ N), (c : G ⧸ N)}) + l))
    (hl2 : 2 ≤ l) (hld : 2 * l ≤ d)
    (h : 40 ≤ d ∨ 4 ≤ l ∧ (12 ≤ d ∨ Even l)) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have hKn := normal_K hgen (invs_of_order ha hb hc hab hac hbc)
  exact hamilton_cycle_of_normal a b c ha hb hc hab hac hbc hgen h3 N
    (hN ▸ Subgroup.normalCore_le _) (hN ▸ Subgroup.normal_le_normalCore.2 inf_le_left) u k l d
    hk hu hcop hl hd hv hl2 hld h

end FaceOverlap

#print axioms FaceOverlap.hamilton_cycle_of_quotient
