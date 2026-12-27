import FaceOverlap.Facts
import HardCase.EdgeTransitive

/-! Fact 1.5 of `lovasz/FACE_OVERLAP.md`: the number of neighbours of a point, and Corollary 2. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem
open TheoremD (Invs)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

lemma mem_sup' {A B : Subgroup G} [B.Normal] {x : G} : x ∈ A ⊔ B ↔ ∃ y ∈ A, ∃ z ∈ B, y * z = x := by
  rw [← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul]; rfl

/-- The stabiliser of the point `aD` in `D`, in `G/N`. -/
lemma nbrs_stab [Finite G] {D : Subgroup G} (N : Subgroup G) [N.Normal] (M : Subgroup G)
    (hM : ∀ x, x ∈ M ↔ x ∈ D ∧ ((a⁻¹ * x * a : G) : G ⧸ N) ∈ im N D) :
    (nbrs (a : G ⧸ N) (im N D)).ncard * Nat.card M = Nat.card D := by
  let f : D →* G ⧸ N := (QuotientGroup.mk' N).comp D.subtype
  let _ : MulAction D ((G ⧸ N) ⧸ im N D) := MulAction.compHom _ f
  let o : (G ⧸ N) ⧸ im N D := ((a : G ⧸ N) : (G ⧸ N) ⧸ im N D)
  have h1 : nbrs (a : G ⧸ N) (im N D) = MulAction.orbit D o := by
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have h2 : Nat.card (MulAction.stabilizer D o) = Nat.card M := by
    have h : ∀ x : D, x ∈ MulAction.stabilizer D o ↔ x.1 ∈ M := by
      intro x
      rw [MulAction.mem_stabilizer_iff, hM, eq_comm]
      change ((a : G ⧸ N) : (G ⧸ N) ⧸ im N D) = ((x.1 : G ⧸ N) * (a : G ⧸ N) : G ⧸ N) ↔ _
      rw [QuotientGroup.eq, and_iff_right x.2, ← mul_assoc]; rfl
    exact Nat.card_congr ⟨fun x => ⟨x.1.1, (h x.1).1 x.2⟩, fun x => ⟨⟨x.1, ((hM x).1 x.2).1⟩, (h _).2 x.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [h1, ← h2, ← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer D o)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

namespace Tri
variable (T : Tri a b c) {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1) (hc : χ c = -1)
include T ha hb hc

/-- the elements of `NN'` too are centralised by even elements and inverted by odd ones -/
lemma conj_sup {x : G} (hx : x ∈ core a b c ⊔ core b a c) (g : G) : g * x * g⁻¹ = x ^ (χ g : ℤ) := by
  obtain ⟨n, hn, m, hm, rfl⟩ := mem_sup'.1 hx
  have h1 := T.conj_core ha hb hc hn
  have h2 := T.symm.conj_core hb ha hc hm
  have h3 : Commute n m := by
    have := h2 n
    rw [rot_even hb hc (Subgroup.normalCore_le _ hn)] at this
    have h : n * m * n⁻¹ = m := by simpa using this
    exact mul_inv_eq_iff_eq_mul.1 h
  rw [show g * (n * m) * g⁻¹ = (g * n * g⁻¹) * (g * m * g⁻¹) by group, h1, h2, h3.mul_zpow]

/-- `y ∈ ⟨bc⟩` with `aya ∈ ⟨bc⟩N'`: the rotations that fix the point `aD` of `G/N'` -/
def _root_.FaceOverlap.rots (a b c : G) : Subgroup G := Subgroup.zpowers (b * c) ⊓
  (Subgroup.zpowers (b * c) ⊔ core b a c).comap (MulAut.conj a).toMonoidHom

omit ha hb hc in
lemma mem_rots {x : G} : x ∈ rots a b c ↔ x ∈ Subgroup.zpowers (b * c) ∧
    a * x * a ∈ Subgroup.zpowers (b * c) ⊔ core b a c := by
  change x ∈ Subgroup.zpowers (b * c) ∧ a * x * a⁻¹ ∈ Subgroup.zpowers (b * c) ⊔ core b a c ↔ _
  rw [T.ia]

omit ha hb hc in
/-- `[a, y]`-like element of `NN'` -/
lemma defect_mem {x : G} (hx : x ∈ rots a b c) : a * x * a * x ∈ core a b c ⊔ core b a c := by
  obtain ⟨h1, h2⟩ := T.mem_rots.1 hx
  set M := core a b c ⊔ core b a c with hM
  have TQ := T.quot M
  have e : ∀ y ∈ Subgroup.zpowers (b * c), ((y : G) : G ⧸ M) ∈ Subgroup.zpowers ((b : G ⧸ M) * (c : G ⧸ M)) := by
    rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
  have h3 : (x : G ⧸ M) ∈ core (a : G ⧸ M) (b : G ⧸ M) (c : G ⧸ M) := by
    refine TQ.mem_core.2 ⟨e x h1, ?_⟩
    obtain ⟨y, hy, m, hm, h⟩ := mem_sup'.1 h2
    have h4 : (a : G ⧸ M) * (x : G ⧸ M) * (a : G ⧸ M) = (y : G) := by
      change ((a * x * a : G) : G ⧸ M) = _
      rw [← h, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff m).2 (Subgroup.mem_sup_right hm), mul_one]
    rw [h4]; exact e y hy
  have h4 := (TQ.inv_core h3).1
  rw [← QuotientGroup.eq_one_iff]
  change (a : G ⧸ M) * (x : G ⧸ M) * (a : G ⧸ M) * (x : G ⧸ M) = 1
  rw [h4, inv_mul_cancel]

/-- The rotations that fix `aD` in `G/N'` are `N` or three times as many. -/
lemma card_rots [Finite G] : Nat.card (rots a b c) = Nat.card (core a b c) ∨
    Nat.card (rots a b c) = 3 * Nat.card (core a b c) := by
  have hrot : ∀ x ∈ rots a b c, χ x = 1 := fun x hx => rot_even hb hc (T.mem_rots.1 hx).1
  have comm : ∀ x ∈ core a b c ⊔ core b a c, ∀ g, χ g = 1 → g * x = x * g := fun x hx g hg => by
    have := T.conj_sup ha hb hc hx g
    rw [hg] at this
    exact mul_inv_eq_iff_eq_mul.1 (by simpa using this)
  let f : rots a b c →* G :=
    { toFun := fun x => a * x.1 * a * x.1
      map_one' := by simp [T.a2]
      map_mul' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        have h1 := comm _ (T.defect_mem hy) x (hrot x hx)
        have h2 : x * y = y * x := by
          obtain ⟨i, hi⟩ := (T.mem_rots.1 hx).1
          obtain ⟨j, hj⟩ := (T.mem_rots.1 hy).1
          rw [← hi, ← hj]; exact ((Commute.refl _).zpow_zpow i j).eq
        change a * (x * y) * a * (x * y) = a * x * a * x * (a * y * a * y)
        calc a * (x * y) * a * (x * y) = a * x * (a * a) * y * a * (x * y) := by rw [T.a2]; group
          _ = a * x * a * ((a * y * a * y) * x) := by rw [h2]; group
          _ = _ := by rw [← h1]; group }
  have hf : ∀ x, f x = a * x.1 * a * x.1 := fun _ => rfl
  -- the cube of the defect is 1
  have hcube : ∀ x, f x ^ 3 = 1 := by
    rintro ⟨x, hx⟩
    have hz := T.defect_mem hx
    rw [hf]
    change (a * x * a * x) ^ 3 = 1
    set z := a * x * a * x with hzd
    have h1 : b * x * b = x⁻¹ := (conj_rot T.b2 T.c2 (T.mem_rots.1 hx).1).1
    have h2 : a * x * a = z * x⁻¹ := by rw [hzd]; group
    have h3 : b * z * b⁻¹ = z⁻¹ := by rw [T.conj_sup ha hb hc hz b, hb]; simp
    have hu : χ (b * a) = 1 := by rw [map_mul, ha, hb]; decide
    have h4 : (b * a) * x * (b * a)⁻¹ = z⁻¹ * x := by
      rw [mul_inv_rev, T.ia, T.ib]
      calc b * a * x * (a * b) = b * (a * x * a) * b := by group
        _ = (b * z * b⁻¹) * (b * x * b)⁻¹ := by 
          rw [h2]; simp only [mul_inv_rev, T.ib]
          rw [show b * z * b * (b * (x⁻¹ * b)) = b * z * (b * b) * x⁻¹ * b by group, T.b2]; group
        _ = _ := by rw [h3, h1, inv_inv]
    have h5 : ∀ w, (b * a) * (z⁻¹ * w) * (b * a)⁻¹ = z⁻¹ * ((b * a) * w * (b * a)⁻¹) := fun w => by
      have := comm z⁻¹ (Subgroup.inv_mem _ hz) (b * a) hu
      rw [← mul_assoc (b * a) z⁻¹ w, this]; group
    have h6 : (b * a) ^ 3 = 1 := by
      calc (b * a) ^ 3 = b * a * b * (a * b * a) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = b * (a * a) * b := by
          rw [← T.braid, show a * b * a * (a * b * a) = a * (b * (a * a) * b) * a by group, T.a2, mul_one, T.b2,
            mul_one, T.a2]
        _ = 1 := by rw [T.a2, mul_one, T.b2]
    have h7 : (b * a) ^ 3 * x * ((b * a) ^ 3)⁻¹ = z⁻¹ * (z⁻¹ * (z⁻¹ * x)) := by
      calc _ = (b * a) * ((b * a) * ((b * a) * x * (b * a)⁻¹) * (b * a)⁻¹) * (b * a)⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_inv_rev]
        _ = _ := by rw [h4, h5, h4, h5, h5, h4]
    rw [h6, one_mul, inv_one, mul_one] at h7
    have h8 : (z⁻¹) ^ 3 = 1 := by
      have : z⁻¹ * (z⁻¹ * (z⁻¹ * x)) = (z⁻¹) ^ 3 * x := by group
      rw [this] at h7
      exact mul_eq_right.1 h7.symm
    rwa [inv_pow, inv_eq_one] at h8
  have hker : Nat.card f.ker = Nat.card (core a b c) := by
    have h : ∀ x : rots a b c, x ∈ f.ker ↔ x.1 ∈ core a b c := fun x => by
      rw [MonoidHom.mem_ker, hf, T.mem_core]
      have hx := (T.mem_rots.1 x.2).1
      constructor
      · intro h; exact ⟨hx, (eq_inv_of_mul_eq_one_left h) ▸ Subgroup.inv_mem _ hx⟩
      · intro h; rw [(T.inv_core (T.mem_core.2 h)).1, inv_mul_cancel]
    exact Nat.card_congr ⟨fun x => ⟨x.1.1, (h x.1).1 x.2⟩, fun x => ⟨⟨x.1, T.mem_rots.2
      ⟨(T.mem_core.1 x.2).1, Subgroup.mem_sup_left (T.mem_core.1 x.2).2⟩⟩, (h _).2 x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hran : Nat.card f.range ∣ 3 := by
    have : IsCyclic (rots a b c) :=
      isCyclic_of_injective (Subgroup.inclusion (inf_le_left : rots a b c ≤ Subgroup.zpowers (b * c)))
        (Subgroup.inclusion_injective _)
    have : IsCyclic f.range := isCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := f.range)
    rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
    refine orderOf_dvd_of_pow_eq_one ?_
    obtain ⟨_, x, rfl⟩ := g
    exact Subtype.ext (hcube x)
  rw [← Subgroup.card_ker_mul_card_range f, hker]
  rcases (Nat.dvd_prime Nat.prime_three).1 hran with h | h <;> rw [h]
  · left; ring
  · right; ring

/-- **1.5**: if `m = |bc|`, a point of `G/N'` has `2 (m/|N|)/η` neighbours with `η ∈ {1, 2, 3, 6}`. -/
theorem degree [Finite G] (hb1 : b ≠ 1) (hc1 : c ≠ 1) : ∃ η ∈ ({1, 2, 3, 6} : Finset ℕ),
    η * (nbrs (a : G ⧸ core b a c) (im (core b a c) (Subgroup.closure {b, c}))).ncard * Nat.card (core a b c) =
      2 * orderOf (b * c) := by
  set D := Subgroup.closure ({b, c} : Set G) with hD
  let M : Subgroup G := D ⊓ (D ⊔ core b a c).comap (MulAut.conj a).toMonoidHom
  have hMm : ∀ x, x ∈ M ↔ x ∈ D ∧ a * x * a ∈ D ⊔ core b a c := fun x => by
    change x ∈ D ∧ a * x * a⁻¹ ∈ D ⊔ core b a c ↔ _; rw [T.ia]
  have h1 := nbrs_stab (a := a) (D := D) (core b a c) M fun x => by
    rw [hMm, T.ia]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h
      obtain ⟨y, hy, m, hm, h⟩ := mem_sup'.1 h
      refine ⟨y, hy, ?_⟩
      change ((y : G) : G ⧸ core b a c) = _
      rw [← h, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff m).2 hm, mul_one]
    · rintro ⟨y, hy, h⟩
      have h : y⁻¹ * (a * x * a) ∈ core b a c := QuotientGroup.eq.1 h
      exact mem_sup'.2 ⟨y, hy, _, h, mul_inv_cancel_left _ _⟩
  have h2 : M ⊓ χ.ker = rots a b c := by
    ext x
    rw [Subgroup.mem_inf, hMm, MonoidHom.mem_ker, T.mem_rots]
    have hle : Subgroup.zpowers (b * c) ≤ D := by
      rintro x ⟨j, hj⟩; exact (mem_dihedral T.b2 T.c2).2 ⟨j, Or.inl hj.symm⟩
    constructor
    · rintro ⟨⟨k1, k2⟩, k3⟩
      refine ⟨T.mem_rot hb hc k1 k3, ?_⟩
      obtain ⟨y, hy, m, hm, h⟩ := mem_sup'.1 k2
      refine mem_sup'.2 ⟨y, T.mem_rot hb hc hy ?_, m, hm, h⟩
      have h3 := congrArg χ h
      rw [map_mul, rot_even ha hc (Subgroup.normalCore_le _ hm), mul_one] at h3
      rw [h3]; simp [ha, k3]
    · rintro ⟨k1, k2⟩
      exact ⟨⟨hle k1, (sup_le_sup_right hle _) k2⟩, rot_even hb hc k1⟩
  have h3 := card_even (χ := χ) M
  rw [h2] at h3
  have h4 := T.card_rots ha hb hc
  rw [hD, card_two_involutions T.b2 T.c2 hb1 hc1, ← hD] at h1
  rw [← h1]
  rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rw [h3, h4]
  exacts [⟨1, by simp, by ring⟩, ⟨3, by simp, by ring⟩, ⟨2, by simp, by ring⟩, ⟨6, by simp, by ring⟩]

end Tri

/-- **Corollary 2** of `lovasz/FACE_OVERLAP.md`. Let `m` be `|bc|/|N|`, where `N` is the largest normal
subgroup in `⟨bc⟩`, and let `l` be the order of `ac` in `G/N'`, where `N'` is the largest one in `⟨ac⟩`. Let
`η = 1` in fact 1.5, that is, points of `G/N'` have `2m` neighbours, let `l ≤ m` and `m ≥ 20`, and let the face
leave one cycle. If `l` has the parity of the number of points of `G/N'`, there is a Hamilton cycle. -/
theorem corollary2 {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1) (u : ℤ) (k l m : ℕ)
    (hk : Nat.card (Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) : Subgroup G) = k)
    (hu : (b * c) ^ (orderOf (b * c) / k) = (a * c) ^ u) (hcop : IsCoprime (k : ℤ) (u - 1))
    (hl : orderOf ((a * c : G) : G ⧸ core b a c) = l) (hm : m * Nat.card (core a b c) = orderOf (b * c))
    (hη : (nbrs (a : G ⧸ core b a c) (im (core b a c) (Subgroup.closure {b, c}))).ncard *
      Nat.card (core a b c) = 2 * orderOf (b * c))
    (hv : Even (Nat.card ((G ⧸ core b a c) ⧸ im (core b a c) (Subgroup.closure {b, c})) + l))
    (hlm : l ≤ m) (h20 : 20 ≤ m) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have him : im (core b a c) (Subgroup.closure ({b, c} : Set G)) =
      Subgroup.closure {(b : G ⧸ core b a c), (c : G ⧸ core b a c)} := by
    rw [im, MonoidHom.map_closure, Set.image_pair]; rfl
  rw [him] at hη hv
  have hd : (nbrs (a : G ⧸ core b a c) (Subgroup.closure {(b : G ⧸ core b a c), (c : G ⧸ core b a c)})).ncard =
      2 * m := by
    refine Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := core a b c)) ?_
    rw [hη, ← hm]; ring
  have hl2 : 2 ≤ l := by
    by_contra h
    have hpos : 0 < l := hl ▸ orderOf_pos _
    have h1 := orderOf_eq_one_iff.1 (hl.trans (by omega : l = 1))
    have h2 := notMem_of_degree (a := (a : G ⧸ core b a c)) (by rw [hd]; omega)
    refine h2 ?_
    have h4 : (a : G ⧸ core b a c) = (c : G ⧸ core b a c)⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [h4]
    exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  exact hamilton_cycle_of_normal a b c ha hb hc hab hac hbc hgen h3 (core b a c) (Subgroup.normalCore_le _)
    ((Tri.inf_core ⟨(invs_of_order ha hb hc hab hac hbc).a2, (invs_of_order ha hb hc hab hac hbc).b2,
      (invs_of_order ha hb hc hab hac hbc).c2, braid_of_pow (invs_of_order ha hb hc hab hac hbc) h3, hgen⟩).ge.trans
      inf_le_right) u k l (2 * m) hk hu hcop hl hd hv hl2 (by omega) (Or.inl (by omega))

end FaceOverlap

#print axioms FaceOverlap.Tri.degree
#print axioms FaceOverlap.corollary2
