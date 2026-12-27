import FaceOverlap.Degree
import FaceOverlap.Flags
import ShortRel.Final

/-! Facts 5.1 to 5.3 of `lovasz/FACE_OVERLAP.md`: a reflection `r = (bc)ʲ c` that commutes with `a`. -/

namespace FaceOverlap

universe u

open Finset HardCase PathTheorem
open HardCase.Pts (Kept)
open FaceAny (Arc)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G}

namespace Tri
variable (T : Tri a b c)
include T

/-- the reflections of `⟨b, c⟩` -/
lemma refl_mul (i j : ℤ) : (b * c) ^ i * c * ((b * c) ^ j * c) = (b * c) ^ (i - j) := by
  have h := (conj_rot T.b2 T.c2 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (b * c)) j)).2
  rw [show (b * c) ^ i * c * ((b * c) ^ j * c) = (b * c) ^ i * (c * (b * c) ^ j * c) by group, h, ← zpow_neg,
    ← zpow_add, sub_eq_add_neg]

lemma refl_b (i : ℤ) : b * ((b * c) ^ i * c) * b = (b * c) ^ (2 - i) * c := by
  have h := (conj_rot T.b2 T.c2 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (b * c)) i)).1
  calc b * ((b * c) ^ i * c) * b = b * (b * c) ^ i * b * (b * c * b * (c * c)) := by
        rw [show b * (b * c) ^ i * b * (b * c * b * (c * c)) = b * (b * c) ^ i * (b * b) * c * b * (c * c) by group,
          T.b2, T.c2]; group
    _ = (b * c) ^ (2 - i) * c := by
        rw [h, ← zpow_neg, show b * c * b * (c * c) = (b * c) ^ (2 : ℤ) * c by
          rw [zpow_two]; simp only [mul_assoc], ← mul_assoc, ← zpow_add]
        congr 2; ring

lemma refl_mem (i : ℤ) : (b * c) ^ i * c ∈ Subgroup.closure ({b, c} : Set G) :=
  (mem_dihedral T.b2 T.c2).2 ⟨i, Or.inr rfl⟩

/-- **5.1**: if `r = (bc)ʲ c` commutes with `a`, then `r² = (ar)² = 1` and `br = (bc)^(1 - j)`; with
`(ab)³ = 1` these are the relations of the Coxeter group `[3, s]`. If `j - 1` is prime to `|bc|`, then `a, b, r`
generate `G`. -/
theorem coxeter {j : ℤ} {r : G} (hr : r = (b * c) ^ j * c) (har : a * r * a = r) :
    r * r = 1 ∧ (a * b) ^ 3 = 1 ∧ (a * r) ^ 2 = 1 ∧ b * r = (b * c) ^ (1 - j) ∧
      (IsCoprime (j - 1) (orderOf (b * c)) → Subgroup.closure ({a, b, r} : Set G) = ⊤) := by
  have h1 : r * r = 1 := by rw [hr, T.refl_mul, sub_self, zpow_zero]
  have h2 : b * r = (b * c) ^ (1 - j) := by
    have := T.refl_mul 1 j
    rw [zpow_one, mul_assoc b c c, T.c2, mul_one, ← hr] at this; exact this
  refine ⟨h1, ?_, ?_, h2, fun hj => ?_⟩
  · calc (a * b) ^ 3 = a * b * a * (b * a * b) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = a * (b * (a * a) * b) * a := by rw [← T.braid]; group
      _ = 1 := by rw [T.a2, mul_one, T.b2, mul_one, T.a2]
  · calc (a * r) ^ 2 = a * r * a * r := by rw [pow_two]; simp only [mul_assoc]
      _ = 1 := by rw [har, h1]
  · have hA : a ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
    have hB : b ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
    have hR : r ∈ Subgroup.closure ({a, b, r} : Set G) := Subgroup.subset_closure (by simp)
    obtain ⟨s, t, hst⟩ := hj
    have h3 : b * c = ((b * r) ^ (-s)) := by
      rw [h2, ← zpow_mul, show (1 - j) * -s = 1 - t * (orderOf (b * c) : ℤ) by linarith, zpow_sub, mul_comm t,
        zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one, mul_one, zpow_one]
    have h4 : b * c ∈ Subgroup.closure ({a, b, r} : Set G) := h3 ▸ Subgroup.zpow_mem _ (Subgroup.mul_mem _ hB hR) _
    have hC : c ∈ Subgroup.closure ({a, b, r} : Set G) := by
      have := Subgroup.mul_mem _ hB h4
      rwa [← mul_assoc, T.b2, one_mul] at this
    rw [eq_top_iff, ← T.gen, Subgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    exacts [hA, hB, hC]

/-- `(abac)² = 1` says that `a` commutes with `bcb`. -/
lemma turn_sq : (a * b * a * c) ^ 2 = 1 ↔ a * (b * c * b) * a = b * c * b := by
  have h1 : b * ((a * b * a * c) ^ 2) * b⁻¹ = a * (b * c * b) * a * (b * c * b) := by
    calc _ = b * (a * b * a) * c * (a * b * a) * c * b⁻¹ := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = b * b * a * b * c * b * a * b * c * b := by rw [T.braid, T.ib]; simp only [mul_assoc]
      _ = _ := by rw [T.b2]; simp only [mul_assoc, one_mul]
  have h2 : b * c * b * (b * c * b) = 1 := by
    rw [show b * c * b * (b * c * b) = b * (c * (b * b) * c) * b by group, T.b2, mul_one, T.c2, mul_one, T.b2]
  constructor
  · intro h
    rw [h, mul_one, mul_inv_cancel] at h1
    exact mul_right_cancel (h1.symm.trans h2.symm)
  · intro h
    rw [h, h2] at h1
    have := congrArg (fun x => b⁻¹ * x * b) h1
    simpa [mul_assoc] using this

variable {χ : G →* ℤˣ} (ha : χ a = -1) (hb : χ b = -1) (hc : χ c = -1) (hN : core a b c = ⊥) {j : ℤ} {r : G}
  (hr : r = (b * c) ^ j * c) (har : a * r * a = r)
include ha hb hc hN hr har

/-- If `N = 1` and `r` commutes with `a`, no other reflection of `⟨b, c⟩` is conjugated by `a` into `⟨b, c⟩`. -/
lemma refl_iff (i : ℤ) : a * ((b * c) ^ i * c) * a ∈ Subgroup.closure ({b, c} : Set G) ↔ (b * c) ^ (i - j) = 1 := by
  have odd : ∀ i : ℤ, χ ((b * c) ^ i * c) = -1 := fun i => by
    rw [map_mul, rot_even hb hc ⟨i, rfl⟩, hc, one_mul]
  have hrl : r ∈ lap a b c := T.mem_lap.2 ⟨hr ▸ T.refl_mem j, by rw [har, hr]; exact T.refl_mem j⟩
  constructor
  · intro h
    have h1 := (T.lap_reflection ha hb hc hN hrl (hr ▸ odd j)).2 _ (T.mem_lap.2 ⟨T.refl_mem i, h⟩)
    have h2 : (b * c) ^ i * c = r := h1.resolve_left fun e => by
      have := odd i
      rw [e, map_one] at this; exact absurd this (by decide)
    rw [← T.refl_mul, h2, ← hr]
    exact (T.coxeter hr har).1
  · intro h
    have h1 : (b * c) ^ i * c = r := by
      rw [show i = i - j + j by ring, zpow_add, h, one_mul, hr]
    rw [h1, har, hr]; exact T.refl_mem j

omit T ha hb hc hN hr har in
lemma fix_iff (x : G) (g : G) : x • (g : G ⧸ Subgroup.closure ({b, c} : Set G)) = g ↔
    g⁻¹ * x * g ∈ Subgroup.closure ({b, c} : Set G) := by
  rw [eq_comm, mul_assoc]; exact QuotientGroup.eq

/-- **5.3**, first class: `c` fixes the common neighbour `baD` of `D` and `aD` exactly if `(abac)² = 1`, that is,
`(bc)² = (bc)ʲ`. -/
theorem fix_first : (c • ((b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = (b * a : G) ↔
      (a * b * a * c) ^ 2 = 1) ∧ ((a * b * a * c) ^ 2 = 1 ↔ (b * c) ^ (2 - j) = 1) := by
  have e : b * c * b = (b * c) ^ (2 : ℤ) * c := by
    rw [show (b * c) ^ (2 : ℤ) * c = b * c * b * (c * c) by rw [zpow_two]; simp only [mul_assoc], T.c2, mul_one]
  have h1 : c • ((b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = (b * a : G) ↔ (b * c) ^ (2 - j) = 1 := by
    rw [fix_iff, ← T.refl_iff ha hb hc hN hr har, ← e, mul_inv_rev, T.ia, T.ib]
    simp only [mul_assoc]
  have h2 : (a * b * a * c) ^ 2 = 1 ↔ (b * c) ^ (2 - j) = 1 := by
    rw [T.turn_sq]
    constructor
    · intro h
      rw [← T.refl_iff ha hb hc hN hr har, ← e, h, e]; exact T.refl_mem 2
    · intro h
      have : b * c * b = r := by
        rw [e, show (2 : ℤ) = 2 - j + j by ring, zpow_add, h, one_mul, hr]
      rw [this, har]
  exact ⟨h1.trans h2.symm, h2⟩

/-- **5.3**, second class: `c` fixes the common neighbour `rbaD` of `D` and `aD` exactly if `(bc)^(3j) = (bc)²`. -/
theorem fix_second : c • ((r * b * a : G) : G ⧸ Subgroup.closure ({b, c} : Set G)) = (r * b * a : G) ↔
    (b * c) ^ (3 * j - 2) = 1 := by
  have h1 : r * c * r = (b * c) ^ (2 * j) * c := by
    have h2 := T.refl_mul j 0
    rw [zpow_zero, one_mul, ← hr, sub_zero] at h2
    rw [h2, hr, ← mul_assoc, ← zpow_add, two_mul]
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left (T.coxeter hr har).1
  rw [fix_iff, show (r * b * a)⁻¹ * c * (r * b * a) = a⁻¹ * (b⁻¹ * (r⁻¹ * c * r) * b) * a by group, T.ia, T.ib, ir,
    h1, T.refl_b, T.refl_iff ha hb hc hN hr har, show 2 - 2 * j - j = -(3 * j - 2) by ring, zpow_neg, inv_eq_one]

end Tri

/-- The first class of 5.3 is settled: if `(abac)² = 1` in `G/NN'`, there is a Hamilton cycle. -/
theorem hamilton_cycle_of_first_class {G : Type u} [Group G] [Fintype G] [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (h : ((a * b * a * c : G) : G ⧸ (core a b c ⊔ core b a c)) ^ 2 = 1) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have I := invs_of_order ha hb hc hab hac hbc
  have T : Tri a b c := ⟨I.a2, I.b2, I.c2, braid_of_pow I h3, hgen⟩
  refine ShortRel.reduce a b c ha hb hc hab hac hbc hgen h3 fun χ L => ShortRel.inverting_aux L ?_
  have hm : (a * b * a * c) ^ 2 ∈ core a b c ⊔ core b a c := (QuotientGroup.eq_one_iff _).1 h
  have h1 := T.conj_sup L.toPar.xa L.toPar.xb L.toPar.xc hm (a * b)
  rw [map_mul, L.toPar.xa, L.toPar.xb] at h1
  unfold turn
  exact (mul_inv_eq_iff_eq_mul.1 (by simpa using h1)).symm

/-- **5.2**: if the face `⟨a, c⟩` fixes a neighbour `w` of the point `D`, all its points are neighbours of `w`. If it
has as many points as `w` has neighbours, every triple at `w` has three points in `Z ∪ {w}`, so none is available. -/
theorem fixed_neighbour [Fintype G] {D : Subgroup G} (H : Pts a b c D) {Z : Finset (G ⧸ D)}
    (hZ : ∀ p, p ∈ Z ↔ ∃ e ∈ Subgroup.closure ({a, c} : Set G), ((e : G) : G ⧸ D) = p) {w : G ⧸ D}
    (hw : Arc a D w ((1 : G) : G ⧸ D)) (hfix : ∀ e ∈ Subgroup.closure ({a, c} : Set G), e • w = w) :
    (∀ p ∈ Z, Arc a D w p) ∧ (Z.card = (nbrs a D).ncard → ∀ g, w ∈ tri a b D g → ¬ Kept a b D Z g) := by
  have h1 : ∀ p ∈ Z, Arc a D w p := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := (hZ p).1 hp
    have := FaceAny.arc_smul e hw
    rw [hfix e he] at this
    change Arc a D w ((e * 1 : G) : G ⧸ D) at this
    rwa [mul_one] at this
  refine ⟨h1, fun hc g hg hk => ?_⟩
  have h2 : Z = univ.filter fun p => Arc a D w p := by
    refine eq_of_subset_of_card_le (fun p hp => mem_filter.2 ⟨mem_univ _, h1 p hp⟩) ?_
    rw [FaceAny.arc_out, hc]
  have aa := H.aa g
  have n1 : Arc a D (g : G ⧸ D) (g * a : G) := ⟨g, rfl, rfl⟩
  have n2 : Arc a D (g : G ⧸ D) (g * b * a : G) := ⟨g * b, H.pb g, rfl⟩
  have n3 : Arc a D ((g * a : G) : G ⧸ D) (g * b * a : G) := ⟨g * a * b, H.pb _, H.paba g⟩
  have sw : ∀ {p q : G ⧸ D}, Arc a D p q → Arc a D q p := by
    rintro _ _ ⟨x, rfl, rfl⟩; exact ⟨x * a, rfl, by rw [H.aa]⟩
  have m : ∀ p, Arc a D w p → p ∈ Z := fun p h => by rw [h2]; exact mem_filter.2 ⟨mem_univ _, h⟩
  obtain ⟨k1, k2, k3⟩ := (kept_iff H).1 hk
  simp only [tri, mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact k3 ⟨m _ n1, m _ n2⟩
  · exact k2 ⟨m _ (sw n1), m _ n3⟩
  · exact k1 ⟨m _ (sw n2), m _ (sw n3)⟩

end FaceOverlap

#print axioms FaceOverlap.Tri.fix_first
#print axioms FaceOverlap.Tri.fix_second
#print axioms FaceOverlap.hamilton_cycle_of_first_class
#print axioms FaceOverlap.fixed_neighbour
