import FaceOverlap.Reflect
import FaceOverlap.Four
import FaceOverlap.Fibre

/-! Counts behind facts 1.2, 1.7 and 5.3 of `lovasz/FACE_OVERLAP.md`. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem NormalLift
open TheoremD (Invs)
open Face (KK Rep0)
open Face.Rep0 (cyc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

/-- **1.2**, the points: with `ν' = |N'/K|` there are `ν'` times as many points in `G` as in `G/N'`. -/
theorem card_points [Finite G] (N D : Subgroup G) [N.Normal] :
    Nat.card (G ⧸ D) * Nat.card (N ⊓ D : Subgroup G) = Nat.card N * Nat.card ((G ⧸ N) ⧸ im N D) := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup D
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (im N D)
  have h4 := card_im N (D := D)
  have h5 : 0 < Nat.card (im N D) := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right h5 ?_
  calc _ = Nat.card (G ⧸ D) * (Nat.card (N ⊓ D : Subgroup G) * Nat.card (im N D)) := by ring
    _ = Nat.card (G ⧸ N) * Nat.card N := by rw [h4, ← h1, h2]
    _ = _ := by rw [h3]; ring

/-- **1.2**, the face: it has `ν'` times as many points in `G` as in `G/N'`. Here `l' = |ac|/|K|` is the
number of points in `G`, and the order of `ac` in `G/N'` is the number of points there. -/
theorem card_face [Finite G] (N : Subgroup G) [N.Normal] (hN : N ≤ Subgroup.zpowers (a * c)) :
    orderOf (a * c) / Nat.card (KK a b c) * Nat.card (KK a b c) =
      Nat.card N * orderOf ((a * c : G) : G ⧸ N) := by
  have h1 := card_im N (D := Subgroup.zpowers (a * c))
  have h2 : im N (Subgroup.zpowers (a * c)) = Subgroup.zpowers ((a * c : G) : G ⧸ N) := MonoidHom.map_zpowers _ _
  rw [inf_eq_left.2 hN, h2, Nat.card_zpowers, Nat.card_zpowers] at h1
  rw [Nat.div_mul_cancel (Rep0.card_dvd (a := a) (b := b) (c := c)).1, h1]

/-- **1.2**: `N'` meets `D` in `K`, so `ν' = |N'| / |N' ∩ D|`, and the points of the face of `G` are all
the points above the face of `G/N'`. -/
theorem preimage [Fintype G] (T : Tri a b c) (I : Invs a b c) {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1)
    (hc : χ c = -1) (haD : (a : G ⧸ core b a c) ∉ im (core b a c) (Subgroup.closure {b, c})) :
    core b a c ⊓ Subgroup.closure ({b, c} : Set G) = KK a b c ∧
      ∀ p : G ⧸ Subgroup.closure ({b, c} : Set G),
        (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = p) ↔
        ∃ e ∈ Subgroup.closure ({a, c} : Set G), (((e : G) : G ⧸ core b a c) : (G ⧸ core b a c) ⧸
          im (core b a c) (Subgroup.closure ({b, c} : Set G))) = below (core b a c) p := by
  have hKN : Subgroup.zpowers (a * c) ⊓ Subgroup.zpowers (b * c) ≤ core b a c := T.inf_core.ge.trans inf_le_right
  constructor
  · apply le_antisymm
    · rintro x ⟨h1, h2⟩
      have h3 := Subgroup.normalCore_le _ h1
      exact ⟨h3, T.mem_rot hb hc h2 (Tri.rot_even ha hc h3)⟩
    · rintro x ⟨h1, h2⟩
      refine ⟨hKN ⟨h1, h2⟩, ?_⟩
      obtain ⟨j, hj⟩ := h2
      exact (mem_dihedral T.b2 T.c2).2 ⟨j, Or.inl hj.symm⟩
  · obtain ⟨-, -, Y, hY, -, hG⟩ := quot_face I T.gen ⟨T.a2, T.b2, T.braid, Subgroup.subset_closure (by simp)⟩
      (core b a c) (Subgroup.normalCore_le _) hKN (Tri.no_reflection ha hb hc) _ rfl haD
    exact fun p => (hG p).symm.trans (hY _)

section cycles
variable {u : ℤ} [Fintype G] {Z : Finset (G ⧸ Subgroup.closure ({b, c} : Set G))}
  (R : Rep0 a b c u) (hZ : IsFace a c (Subgroup.closure {b, c}) Z)
  (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) [Fintype (Pt a b c (gadget a c))]
include R hZ hgen

omit hgen in
/-- Multiplication by some element of `K` takes one given cycle on the face to another. -/
lemma exists_shift {i k : Pt a b c (gadget a c)} (hi : i ∈ new Z (cyc a b c)) (hk : k ∈ new Z (cyc a b c)) :
    ∃ x ∈ KK a b c, ∀ h, cyc a b c h = i → cyc a b c (x * h) = k := by
  obtain ⟨p, rfl⟩ := (mem_new_cyc R hZ _).1 hi
  obtain ⟨q, rfl⟩ := (mem_new_cyc R hZ _).1 hk
  have hx : (a * c) ^ (u * (q - p)) ∈ KK a b c := by
    refine ⟨⟨_, rfl⟩, ((orderOf (b * c) / Nat.card (KK a b c) : ℕ) : ℤ) * (q - p), ?_⟩
    change (b * c) ^ _ = _
    rw [zpow_mul, zpow_natCast, R.hu, ← zpow_mul]
  refine ⟨_, hx, fun h e => ?_⟩
  rw [shift_cyc R hx e, ← R.cyc_turn q (q - p), ← zpow_add]
  congr 2; ring

/-- **1.7**: each cycle that the face leaves visits every point of the face. -/
theorem cycle_visits {i : Pt a b c (gadget a c)} (hi : i ∈ new Z (cyc a b c))
    {p : G ⧸ Subgroup.closure ({b, c} : Set G)} (hp : p ∈ Z) : ∃ g : G, (g : G ⧸ _) = p ∧ cyc a b c g = i := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨x, hx, h⟩ := exists_shift R hZ ((merge_cyc R hZ).mem_new.2 hp) hi
  exact ⟨x * g, shift_pt R hgen hx g, h g rfl⟩

/-- **1.7**: the hexagons at a point `p` of the face with the other two points `x, y` are shared equally between
the `g = gcd(|ac|, u - 1)` cycles. A flag `g` with these points stands for a hexagon and its `b`-edge at `p`, and
`cyc g` is the cycle through that edge. -/
theorem cycle_share {i : Pt a b c (gadget a c)} (hi : i ∈ new Z (cyc a b c))
    {p : G ⧸ Subgroup.closure ({b, c} : Set G)} (hp : p ∈ Z) (x y : G ⧸ Subgroup.closure ({b, c} : Set G)) :
    Int.gcd (orderOf (a * c)) (u - 1) * (univ.filter fun g : G => ((g : G ⧸ _) = p ∧
      ((g * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = x ∧
      ((g * b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = y) ∧ cyc a b c g = i).card =
    (univ.filter fun g : G => (g : G ⧸ _) = p ∧
      ((g * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = x ∧
      ((g * b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = y).card := by
  set F := univ.filter fun g : G => (g : G ⧸ _) = p ∧
      ((g * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = x ∧
      ((g * b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = y with hF
  have hle : ∀ j ∈ new Z (cyc a b c), ∀ k ∈ new Z (cyc a b c),
      (F.filter fun g => cyc a b c g = j).card ≤ (F.filter fun g => cyc a b c g = k).card := by
    intro j hj k hk
    obtain ⟨z, hz, h⟩ := exists_shift R hZ hj hk
    refine card_le_card_of_injOn (z * ·) (fun g hg => ?_) fun _ _ _ _ e => mul_left_cancel e
    obtain ⟨h1, h2⟩ := mem_filter.1 hg
    obtain ⟨-, e1, e2, e3⟩ := mem_filter.1 h1
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_⟩, h g h2⟩
    · rw [shift_pt R hgen hz]; exact e1
    · rw [mul_assoc, shift_pt R hgen hz]; exact e2
    · rw [mul_assoc z g b, mul_assoc z, shift_pt R hgen hz]; exact e3
  have h1 : F.card = ∑ j ∈ new Z (cyc a b c), (F.filter fun g => cyc a b c g = j).card :=
    card_eq_sum_card_fiberwise fun g hg => (merge_cyc R hZ).mem_new.2 ((mem_filter.1 hg).2.1 ▸ hp)
  rw [h1, sum_congr rfl fun j hj => le_antisymm (hle j hj i hi) (hle i hi j hj), sum_const, smul_eq_mul,
    R.card_cycles (mem_new_cyc R hZ), hF, filter_filter]

end cycles

/-! ### The link of a point -/

/-- If `⟨a, c⟩ = x⟨b, c⟩x⁻¹` and `xaD = D`, the points of the face are exactly the neighbours of `xD`. -/
lemma link {D : Subgroup G} {x : G} (hx : x * a ∈ D)
    (h : ∀ e, e ∈ Subgroup.closure ({a, c} : Set G) ↔ x⁻¹ * e * x ∈ D) (p : G ⧸ D) :
    (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) ↔ FaceAny.Arc a D (x : G ⧸ D) p := by
  have key : ∀ d : G, ((x * d * a : G) : G ⧸ D) = (x * d * x⁻¹ : G) := fun d =>
    (QuotientGroup.eq.2 (by rwa [show (x * d * x⁻¹)⁻¹ * (x * d * a) = x * a by group])).symm
  constructor
  · rintro ⟨e, he, rfl⟩
    refine ⟨x * (x⁻¹ * e * x), QuotientGroup.mk_mul_of_mem x ((h e).1 he), ?_⟩
    rw [key]; congr 1; group
  · rintro ⟨g, hg, rfl⟩
    have h1 : x⁻¹ * g ∈ D := QuotientGroup.eq.1 hg.symm
    refine ⟨x * (x⁻¹ * g) * x⁻¹, (h _).2 (by rwa [show x⁻¹ * (x * (x⁻¹ * g) * x⁻¹) * x = x⁻¹ * g by group]), ?_⟩
    rw [← key, mul_inv_cancel_left]

/-- conjugates of a group with two generators -/
lemma conj_closure (x a c : G) {b' c' : G} (h1 : x⁻¹ * a * x = b') (h2 : x⁻¹ * c * x = c') (e : G) :
    e ∈ Subgroup.closure ({a, c} : Set G) ↔ x⁻¹ * e * x ∈ Subgroup.closure ({b', c'} : Set G) := by
  have h : (Subgroup.closure ({a, c} : Set G)).map (MulAut.conj x⁻¹).toMonoidHom = Subgroup.closure {b', c'} := by
    rw [MonoidHom.map_closure, Set.image_pair]
    congr 2
    · change x⁻¹ * a * x⁻¹⁻¹ = b'; rwa [inv_inv]
    · exact congrArg (fun y => ({y} : Set G)) (show x⁻¹ * c * x⁻¹⁻¹ = c' by rwa [inv_inv])
  rw [← h]
  constructor
  · intro he; exact ⟨e, he, by change x⁻¹ * e * x⁻¹⁻¹ = _; rw [inv_inv]⟩
  · rintro ⟨e', he', h⟩
    have h : x⁻¹ * e' * x⁻¹⁻¹ = x⁻¹ * e * x := h
    rw [inv_inv] at h
    have := mul_left_cancel (mul_right_cancel h)
    exact this ▸ he'

namespace Tri
variable (T : Tri a b c)
include T

lemma ab_conj : a * b * a * b * a = b := by
  rw [T.braid, mul_assoc (b * a), T.b2, mul_one, mul_assoc, T.a2, mul_one]

/-- **5.3**, first class: if `(abac)² = 1`, the points of the face are the neighbours of `baD`. -/
theorem link_first (h : (a * b * a * c) ^ 2 = 1) (p : G ⧸ Subgroup.closure ({b, c} : Set G)) :
    (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = p) ↔
      FaceAny.Arc a (Subgroup.closure ({b, c} : Set G)) ((b * a : G) : G ⧸ _) p := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  refine link (by rwa [mul_assoc, T.a2, mul_one]) (fun e => ?_) p
  have h1 : Subgroup.closure ({b, b * c * b} : Set G) = Subgroup.closure {b, c} := by
    have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
    apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro x (rfl | rfl)
      exacts [hb, Subgroup.mul_mem _ (Subgroup.mul_mem _ hb hc) hb]
    · have hb' : b ∈ Subgroup.closure ({b, b * c * b} : Set G) := Subgroup.subset_closure (by simp)
      have hr : b * c * b ∈ Subgroup.closure ({b, b * c * b} : Set G) := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl)
      · exact hb'
      · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hb' hr) hb'
        rwa [show b * (b * x * b) * b = b * b * x * (b * b) by group, T.b2, one_mul, mul_one] at this
  rw [← h1]
  refine conj_closure (b * a) a c ?_ ?_ e
  · rw [mul_inv_rev, T.ia, T.ib]; simpa only [mul_assoc] using T.ab_conj
  · rw [mul_inv_rev, T.ia, T.ib, ← T.turn_sq.1 h]; simp only [mul_assoc]

/-- **5.3**, second class: if `r = (bc)ʲ c` commutes with `a` and `(bc)^(3j) = (bc)²`, then `a, b, r` generate `G`
and the points of the face are the neighbours of `rbaD`. -/
theorem link_second {j : ℤ} {r : G} (hr : r = (b * c) ^ j * c) (har : a * r * a = r)
    (h : (b * c) ^ (3 * j - 2) = 1) : Subgroup.closure ({a, b, r} : Set G) = ⊤ ∧
      ∀ p : G ⧸ Subgroup.closure ({b, c} : Set G),
        (∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = p) ↔
        FaceAny.Arc a (Subgroup.closure ({b, c} : Set G)) ((r * b * a : G) : G ⧸ _) p := by
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hrD : r ∈ Subgroup.closure ({b, c} : Set G) := hr ▸ T.refl_mem j
  obtain ⟨r2, -, -, hbr, -⟩ := T.coxeter hr har
  have hcube : (b * r) ^ (3 : ℤ) = b * c := by
    rw [hbr, ← zpow_mul, show (1 - j) * 3 = 1 + -(3 * j - 2) by ring, zpow_add, zpow_neg, h, inv_one, mul_one,
      zpow_one]
  have hgenD : c ∈ Subgroup.closure ({b, r} : Set G) := by
    have hb' : b ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
    have hr' : r ∈ Subgroup.closure ({b, r} : Set G) := Subgroup.subset_closure (by simp)
    have h1 := Subgroup.mul_mem _ hb' (Subgroup.zpow_mem _ (Subgroup.mul_mem _ hb' hr') 3)
    rwa [hcube, ← mul_assoc, T.b2, one_mul] at h1
  have h1 : Subgroup.closure ({b, r} : Set G) = Subgroup.closure {b, c} := by
    apply le_antisymm <;> rw [Subgroup.closure_le]
    · rintro x (rfl | rfl)
      exacts [hb, hrD]
    · rintro x (rfl | rfl)
      exacts [Subgroup.subset_closure (by simp), hgenD]
  constructor
  · rw [eq_top_iff, ← T.gen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro y hy; simp only [Set.mem_insert_iff] at hy ⊢; tauto) hgenD
  · have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left r2
    have h2 : b * (r * c * r) * b = r := by
      have h3 := T.refl_mul j 0
      rw [zpow_zero, one_mul, ← hr, sub_zero] at h3
      rw [h3, hr, ← mul_assoc ((b * c) ^ j), ← zpow_add, T.refl_b,
        show 2 - (j + j) = j + -(3 * j - 2) by ring, zpow_add, zpow_neg, h, inv_one, mul_one]
    refine link (by rw [mul_assoc, T.a2, mul_one]; exact Subgroup.mul_mem _ hrD hb) fun e => ?_
    rw [← h1]
    refine conj_closure (r * b * a) a c ?_ ?_ e
    · rw [mul_inv_rev, mul_inv_rev, T.ia, T.ib, ir]
      have h4 : r * a * r = a := by
        have := congrArg (fun x => a * x) har
        simp only [← mul_assoc, T.a2, one_mul] at this
        rw [mul_assoc, ← this, ← mul_assoc, r2, one_mul]
      calc a * (b * r) * a * (r * b * a) = a * b * (r * a * r) * b * a := by group
        _ = b := by rw [h4]; exact T.ab_conj
    · rw [mul_inv_rev, mul_inv_rev, T.ia, T.ib, ir]
      calc a * (b * r) * c * (r * b * a) = a * (b * (r * c * r) * b) * a := by group
        _ = r := by rw [h2, har]

end Tri

end FaceOverlap

#print axioms FaceOverlap.preimage
#print axioms FaceOverlap.cycle_share
#print axioms FaceOverlap.Tri.link_second
