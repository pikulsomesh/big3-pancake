import VertexLink.Main
import VertexLink.Cross
import VertexLink.TwinGraph

/-! Theorem D of `lovasz/VERTEX_LINK.md`: each point has exactly one twin, a point with the same neighbours. -/

namespace VertexLink

open Finset HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

/-- Two points with the same neighbours. -/
def Twin (a : G) (D : Subgroup G) (x y : G ⧸ D) : Prop := ∀ p, FaceAny.Arc a D x p ↔ FaceAny.Arc a D y p

namespace Twin
variable {a : G} {D : Subgroup G} {x y z : G ⧸ D}

lemma symm (h : Twin a D x y) : Twin a D y x := fun p => (h p).symm
lemma trans (h : Twin a D x y) (h' : Twin a D y z) : Twin a D x z := fun p => (h p).trans (h' p)

lemma smul (g : G) (h : Twin a D x y) : Twin a D (g • x) (g • y) := by
  have key : ∀ x p : G ⧸ D, FaceAny.Arc a D (g • x) p ↔ FaceAny.Arc a D x (g⁻¹ • p) := fun x p =>
    ⟨fun h => by have := FaceAny.arc_smul g⁻¹ h; rwa [inv_smul_smul] at this,
      fun h => by have := FaceAny.arc_smul g h; rwa [smul_inv_smul] at this⟩
  exact fun p => by rw [key, key]; exact h _

end Twin

/-- The elements that send `D` to itself or to a twin. -/
def pairGroup (a : G) (D : Subgroup G) : Subgroup G where
  carrier := {g | Twin a D ((1 : G) : G ⧸ D) (g : G ⧸ D)}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {g h} hg hh => by
    have h1 := Twin.smul g hh
    have e : g • ((1 : G) : G ⧸ D) = (g : G ⧸ D) := by change ((g * 1 : G) : G ⧸ D) = _; rw [mul_one]
    rw [e] at h1
    exact Twin.trans hg h1
  inv_mem' := fun {g} hg => by
    have h1 := Twin.smul g⁻¹ hg
    have e : g⁻¹ • ((1 : G) : G ⧸ D) = ((g⁻¹ : G) : G ⧸ D) := by change ((g⁻¹ * 1 : G) : G ⧸ D) = _; rw [mul_one]
    have e' : g⁻¹ • ((g : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by change ((g⁻¹ * g : G) : G ⧸ D) = _; rw [inv_mul_cancel]
    rw [e, e'] at h1
    exact Twin.symm h1

lemma mem_pairGroup {a : G} {D : Subgroup G} {g : G} : g ∈ pairGroup a D ↔ Twin a D ((1 : G) : G ⧸ D) (g : G ⧸ D) := Iff.rfl

lemma le_pairGroup (a : G) (D : Subgroup G) : D ≤ pairGroup a D := fun d hd => by
  have : (d : G ⧸ D) = ((1 : G) : G ⧸ D) := (QuotientGroup.eq.2 (by simpa using hd)).symm
  rw [mem_pairGroup, this]; exact fun _ => Iff.rfl

/-- The map from points to pairs. -/
def toPair (a : G) (D : Subgroup G) : G ⧸ D → G ⧸ pairGroup a D := Subgroup.quotientMapOfLE (le_pairGroup a D)

lemma toPair_eq {a : G} {D : Subgroup G} {x y : G ⧸ D} : toPair a D x = toPair a D y ↔ Twin a D x y := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change ((x : G) : G ⧸ pairGroup a D) = (y : G) ↔ _
  rw [QuotientGroup.eq, mem_pairGroup]
  constructor
  · intro h
    have := Twin.smul x h
    change Twin a D ((x * 1 : G) : G ⧸ D) ((x * (x⁻¹ * y) : G) : G ⧸ D) at this
    rwa [mul_one, mul_inv_cancel_left] at this
  · intro h
    have := Twin.smul x⁻¹ h
    change Twin a D ((x⁻¹ * x : G) : G ⧸ D) ((x⁻¹ * y : G) : G ⧸ D) at this
    rwa [inv_mul_cancel] at this

namespace Cls
variable {a b c s : G} {D : Subgroup G} {m j n : ℕ} (C : Cls a b c s D m j) (hm : m = 2 * n) (hn : 8 ≤ n)
  (hT : ∃ u : G ⧸ D, u ≠ ((1 : G) : G ⧸ D) ∧ ∀ y, Twin a D ((1 : G) : G ⧸ D) y ↔ y = ((1 : G) : G ⧸ D) ∨ y = u)
include C hm

lemma half_sq : (b * c) ^ n * (b * c) ^ n = 1 := by rw [← pow_add, ← two_mul, ← hm, C.ρm]

lemma half_bs : (b * s) ^ n = (b * c) ^ n := by
  have hj := C.j2; have hj3 := C.j3
  rw [C.bs_pow, inv_eq_iff_mul_eq_one, ← pow_add]
  obtain ⟨i, hi⟩ : ∃ i, j = 2 * i := ⟨j / 2, by omega⟩
  rw [show (j - 1) * n + n = j * n by rw [← Nat.succ_mul]; congr 1; omega, hi,
    show 2 * i * n = m * i by rw [hm]; ring, pow_mul, C.ρm, one_pow]

lemma half_c : (b * c) ^ n * c = c * (b * c) ^ n := by
  have h1 : c * (b * c) ^ n = ((b * c) ^ n)⁻¹ * c := by
    have : c * (b * c) ^ n * c⁻¹ = (c * (b * c) * c⁻¹) ^ n := _root_.conj_pow.symm
    rw [C.ic] at this
    have h2 : c * (b * c) * c = (b * c)⁻¹ := by
      rw [mul_inv_rev, C.ib, C.ic, mul_assoc, mul_assoc, C.I.c2, mul_one]
    rw [h2, inv_pow] at this
    rw [← this, mul_assoc, C.I.c2, mul_one]
  rw [h1, inv_eq_of_mul_eq_one_left (C.half_sq hm)]

include hn hT

/-- The twin of `D` is `a(bc)ⁿaD`. -/
lemma twin_one (y : G ⧸ D) : Twin a D ((1 : G) : G ⧸ D) y ↔
    y = ((1 : G) : G ⧸ D) ∨ y = ((a * (b * c) ^ n * a : G) : G ⧸ D) := by
  obtain ⟨u, hu, h⟩ := hT
  suffices u = ((a * (b * c) ^ n * a : G) : G ⧸ D) by rw [h, this]
  have T1 := (h u).2 (Or.inr rfl)
  have hR := C.rot a
  -- `u` is a neighbour of `aD`
  have h1 : FaceAny.Arc a D ((a : G) : G ⧸ D) u := by
    refine FaceAny.arc_symm C.pts ((T1 _).1 ⟨1, rfl, by rw [one_mul]⟩)
  obtain ⟨g, hg, hgu⟩ := h1
  obtain ⟨k, hk, hku⟩ : ∃ k < m, u = ((a * (b * s) ^ k * a : G) : G ⧸ D) := by
    have hgD : a⁻¹ * g ∈ D := QuotientGroup.eq.1 hg.symm
    obtain ⟨i, hi, h2⟩ := C.nb_D hgD
    -- the neighbours of `D` in the order of `bs`
    have hsur : ∀ i < m, ∃ k < m, (((b * c) ^ i * a : G) : G ⧸ D) = ((1 * (b * s) ^ k * a : G) : G ⧸ D) := by
      have h3 : ((range m).image fun k => ((1 * (b * s) ^ k * a : G) : G ⧸ D)) =
          (range m).image fun i => (((b * c) ^ i * a : G) : G ⧸ D) := by
        refine eq_of_subset_of_card_le (fun p hp => ?_) ?_
        · obtain ⟨k, -, rfl⟩ := mem_image.1 hp
          obtain ⟨i, hi, h4⟩ := C.nb_D (C.bsD k)
          rw [one_mul, h4]; exact mem_image_of_mem _ (mem_range.2 hi)
        · refine card_image_le.trans (le_of_eq ?_)
          rw [card_image_of_injOn fun k hk k' hk' h =>
            (C.rot 1).inj k (by simpa using hk) k' (by simpa using hk') h]
      intro i hi
      have : (((b * c) ^ i * a : G) : G ⧸ D) ∈ (range m).image fun i => (((b * c) ^ i * a : G) : G ⧸ D) :=
        mem_image_of_mem _ (mem_range.2 hi)
      rw [← h3] at this
      obtain ⟨k, hk, h4⟩ := mem_image.1 this
      exact ⟨k, mem_range.1 hk, h4.symm⟩
    obtain ⟨k, hk, h3⟩ := hsur i hi
    refine ⟨k, hk, ?_⟩
    have h4 := h2.trans h3
    have h5 := congrArg (fun p : G ⧸ D => a • p) h4
    change ((a * (a⁻¹ * g * a) : G) : G ⧸ D) = ((a * (1 * (b * s) ^ k * a) : G) : G ⧸ D) at h5
    rw [← hgu, show g * a = a * (a⁻¹ * g * a) by group, h5, one_mul, mul_assoc]
  have h0 : ((a * (b * s) ^ 0 * a : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by rw [pow_zero, mul_one, C.I.a2]
  have h2 := (h _).1 (T1.trans (by
    have := Twin.smul (a * (b * s) ^ k * a) T1
    have e : (a * (b * s) ^ k * a) • ((1 : G) : G ⧸ D) = u := by
      change ((a * (b * s) ^ k * a * 1 : G) : G ⧸ D) = _; rw [mul_one, hku]
    rwa [e] at this))
  have h3 : (a * (b * s) ^ k * a) • u = ((a * (b * s) ^ (k + k) * a : G) : G ⧸ D) := by
    rw [hku]
    change ((a * (b * s) ^ k * a * (a * (b * s) ^ k * a) : G) : G ⧸ D) = _
    congr 1
    calc a * (b * s) ^ k * a * (a * (b * s) ^ k * a) = a * (b * s) ^ k * (a * (a * ((b * s) ^ k * a))) := by
          simp only [mul_assoc]
      _ = _ := by rw [C.aa, pow_add]; simp only [mul_assoc]
  rcases h2 with h2 | h2
  · rw [h3, ← h0] at h2
    have hk0 : k ≠ 0 := by rintro rfl; exact hu (hku.trans h0)
    rcases lt_or_ge (k + k) m with h4 | h4
    · have := hR.inj _ h4 0 (by omega) h2; omega
    · have h5 := hR.per (k + k - m)
      simp only [Nat.sub_add_cancel h4] at h5
      have := hR.inj _ (by omega : k + k - m < m) 0 (by omega) (h5.symm.trans h2)
      rw [hku, show k = n by omega, C.half_bs hm]
  · exfalso
    have h4 := congrArg (fun p => (a * (b * s) ^ k * a)⁻¹ • p) (h2.trans hku)
    simp only [inv_smul_smul] at h4
    apply hu; rw [h4]
    change (((a * (b * s) ^ k * a)⁻¹ * (a * (b * s) ^ k * a) : G) : G ⧸ D) = _
    rw [inv_mul_cancel]

lemma twin_ne : ((a * (b * c) ^ n * a : G) : G ⧸ D) ≠ ((1 : G) : G ⧸ D) := by
  obtain ⟨u, hu, h⟩ := id hT
  rcases (C.twin_one hm hn hT u).1 ((h u).2 (Or.inr rfl)) with h' | h'
  · exact absurd h' hu
  · rwa [← h']

/-- The twin of `xD` is `xa(bc)ⁿaD`. -/
lemma twin_iff (x : G) (y : G ⧸ D) : Twin a D (x : G ⧸ D) y ↔
    y = (x : G ⧸ D) ∨ y = ((x * (a * (b * c) ^ n * a) : G) : G ⧸ D) := by
  have e1 : x • ((1 : G) : G ⧸ D) = (x : G ⧸ D) := by change ((x * 1 : G) : G ⧸ D) = _; rw [mul_one]
  have h : Twin a D (x : G ⧸ D) y ↔ Twin a D ((1 : G) : G ⧸ D) (x⁻¹ • y) :=
    ⟨fun h => by have := Twin.smul x⁻¹ h; rwa [← e1, inv_smul_smul] at this,
      fun h => by have := Twin.smul x h; rwa [e1, smul_inv_smul] at this⟩
  rw [h, C.twin_one hm hn hT, inv_smul_eq_iff, inv_smul_eq_iff, e1]; rfl

lemma twin_ne' (x : G) : ((x * (a * (b * c) ^ n * a) : G) : G ⧸ D) ≠ (x : G ⧸ D) := fun h => by
  refine C.twin_ne hm hn hT ?_
  have := congrArg (fun p => x⁻¹ • p) h
  change ((x⁻¹ * (x * (a * (b * c) ^ n * a)) : G) : G ⧸ D) = ((x⁻¹ * x : G) : G ⧸ D) at this
  rwa [inv_mul_cancel_left, inv_mul_cancel] at this

/-- `ρᵏ⁺ⁿaD` is the twin of `ρᵏaD`. -/
lemma twin_ρ (k : ℕ) : Twin a D (((b * c) ^ k * a : G) : G ⧸ D) (((b * c) ^ (k + n) * a : G) : G ⧸ D) := by
  rw [C.twin_iff hm hn hT]
  right
  congr 1
  calc (b * c) ^ (k + n) * a = (b * c) ^ k * (a * (a * ((b * c) ^ n * a))) := by rw [C.aa, pow_add, mul_assoc]
    _ = _ := by simp only [mul_assoc]

variable [Fintype G]

lemma pairs : Pairs G (FaceAny.Arc a D) (FaceAny.Arc a (pairGroup a D)) (toPair a D) n where
  eqv g x := by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x; rfl
  adj x y := by
    constructor
    · rintro ⟨g, rfl, rfl⟩; exact ⟨g, rfl, rfl⟩
    · rintro ⟨g, h1, h2⟩
      have h3 : Twin a D (g : G ⧸ D) x := toPair_eq.1 h1
      have h4 : Twin a D ((g * a : G) : G ⧸ D) y := toPair_eq.1 h2
      have h5 : FaceAny.Arc a D x ((g * a : G) : G ⧸ D) := (h3 _).1 ⟨g, rfl, rfl⟩
      exact FaceAny.arc_symm C.pts ((h4 _).1 (FaceAny.arc_symm C.pts h5))
  two x' := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x'
    have : (univ.filter fun y => toPair a D y = ((x : G) : G ⧸ pairGroup a D)) =
        {(x : G ⧸ D), ((x * (a * (b * c) ^ n * a) : G) : G ⧸ D)} := by
      ext y
      have h : toPair a D y = ((x : G) : G ⧸ pairGroup a D) ↔ Twin a D (x : G ⧸ D) y :=
        ⟨fun h => (toPair_eq.1 (h : toPair a D y = toPair a D (x : G ⧸ D))).symm, fun h => toPair_eq.2 h.symm⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rw [h, C.twin_iff hm hn hT]
    change (univ.filter fun y => toPair a D y = ((x : G) : G ⧸ pairGroup a D)).card = 2
    rw [this, card_pair (C.twin_ne' hm hn hT x).symm]
  rot z := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨_, hm ▸ C.rot x, fun k => toPair_eq.2 (Twin.symm ?_)⟩
    rw [C.twin_iff hm hn hT]
    right
    congr 1
    rw [pow_add, C.half_bs hm]
    calc x * ((b * s) ^ k * (b * c) ^ n) * a = x * (b * s) ^ k * (a * (a * ((b * c) ^ n * a))) := by
          rw [C.aa]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]

omit [Fintype G] in
/-- The place of the second hexagon: `(bc)ⁿca = (ca)ⁱ(bc)ⁿ` for some `i` other than `0, 1, m-1`. -/
lemma second (χ : G →* ℤˣ) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hw : ∀ p, FaceAny.Arc a D ((c * s * b * a : G) : G ⧸ D) p → ∃ i : ℕ, p = ((c * a) ^ i : G)) :
    ∃ i, 2 ≤ i ∧ i + 2 ≤ m ∧ (b * c) ^ n * (c * a) = (c * a) ^ i * (b * c) ^ n := by
  have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
  set z := (b * c) ^ n with hz
  set w : G ⧸ D := ((c * s * b * a : G) : G ⧸ D) with hwd
  have wq : w = ((b * c) ^ (j - 1) * a : G) := C.w_eq
  have caw : ∀ k : ℕ, (c * a) ^ k • w = w := fun k => by
    change (((c * a) ^ k * (c * s * b * a) : G) : G ⧸ D) = _
    rw [C.conj_pow]; exact QuotientGroup.mk_mul_of_mem _ (C.bsD k)
  have zw : z • w = (((b * c) ^ (j - 1 + n) * a : G) : G ⧸ D) := by
    rw [wq]
    change ((z * ((b * c) ^ (j - 1) * a) : G) : G ⧸ D) = _
    rw [hz, ← mul_assoc, ← pow_add, add_comm]
  have Tw : Twin a D w (z • w) := by rw [zw, wq]; exact C.twin_ρ hm hn hT _
  have czz : z * c = c * z := C.half_c hm
  -- `zcaD` is on the face
  obtain ⟨i₀, hi₀⟩ : ∃ i : ℕ, ((z * (c * a) : G) : G ⧸ D) = ((c * a) ^ i : G) := by
    refine hw _ ((Tw _).2 ?_)
    have h1 : FaceAny.Arc a D w ((c * a : G) : G ⧸ D) := by
      have h2 := C.face_point 1
      rw [pow_one] at h2
      rw [h2]; exact (C.rot (c * s * b * a)).at' 1
    have := FaceAny.arc_smul z h1
    exact this
  have hlt := Nat.mod_lt i₀ (by omega : m > 0)
  have himod : (c * a) ^ i₀ = (c * a) ^ (i₀ % m) := by
    conv_lhs => rw [← Nat.mod_add_div i₀ m, pow_add, pow_mul, C.ca_m, one_pow, mul_one]
  rw [himod] at hi₀
  generalize i₀ % m = i at hi₀ hlt
  -- the rest is a rotation
  set d := ((c * a) ^ i)⁻¹ * (z * (c * a)) with hd
  have hdD : d ∈ D := QuotientGroup.eq.1 hi₀.symm
  have xd : χ d = 1 := by
    simp [hd, hz, xa, xb, xc]
  have dw : d • w = z • w := by
    rw [hd, mul_smul, mul_smul]
    have h1 := caw 1
    rw [pow_one] at h1
    rw [h1, inv_smul_eq_iff]
    -- `(ca)ⁱ` fixes `w`, hence its twin
    have h2 : Twin a D (((b * c) ^ (j - 1) * a : G) : G ⧸ D) ((c * a) ^ i • z • w) := by
      have := Twin.smul ((c * a) ^ i) Tw
      rw [caw] at this
      rw [← wq]; exact this
    rw [C.twin_iff hm hn hT] at h2
    rcases h2 with h2 | h2
    · exfalso
      rw [← wq] at h2
      have h3 : z • w = w := by
        have := congrArg (fun p => ((c * a) ^ i)⁻¹ • p) h2
        simp only [inv_smul_smul] at this
        rw [this, inv_smul_eq_iff, caw]
      rw [zw, wq] at h3
      have h4 := (C.twin_iff hm hn hT ((b * c) ^ (j - 1) * a) _).1 (C.twin_ρ hm hn hT (j - 1))
      have h5 : (((b * c) ^ (j - 1 + n) * a : G) : G ⧸ D) = (((b * c) ^ (j - 1) * a * (a * (b * c) ^ n * a) : G) : G ⧸ D) := by
        congr 1
        calc (b * c) ^ (j - 1 + n) * a = (b * c) ^ (j - 1) * (a * (a * ((b * c) ^ n * a))) := by
              rw [C.aa, pow_add, mul_assoc]
          _ = _ := by simp only [mul_assoc]
      exact C.twin_ne' hm hn hT _ (h5.symm.trans h3)
    · rw [h2, zw]
      congr 1
      calc (b * c) ^ (j - 1 + n) * a = (b * c) ^ (j - 1) * (a * (a * ((b * c) ^ n * a))) := by
            rw [C.aa, pow_add, mul_assoc]
        _ = _ := by simp only [mul_assoc]
  have hdz : d = z := by
    obtain ⟨k, hk, h | h⟩ := C.mem_D hdD
    · have h1 : (((b * c) ^ (k + (j - 1)) * a : G) : G ⧸ D) = (((b * c) ^ (j - 1 + n) * a : G) : G ⧸ D) := by
        rw [← zw, ← dw, h, wq]
        change _ = (((b * c) ^ k * ((b * c) ^ (j - 1) * a) : G) : G ⧸ D)
        rw [← mul_assoc, ← pow_add]
      rw [C.pt_mod, C.pt_mod (j - 1 + n)] at h1
      have h2 := C.pt_inj (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
      have h3 : k ≡ n [MOD m] := by
        rw [add_comm (j - 1)] at h2
        exact Nat.ModEq.add_right_cancel' (j - 1) h2
      rw [h, hz]
      rw [Nat.ModEq, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)] at h3
      rw [h3]
    · rw [h, map_mul, map_pow, map_mul, xb, xc] at xd
      exact absurd xd (by norm_num)
  have key : z * (c * a) = (c * a) ^ i * z := by
    have := mul_inv_cancel_left ((c * a) ^ i) (z * (c * a))
    rw [← hd, hdz] at this; exact this.symm
  have cap : ((z * (c * a) : G) : G ⧸ D) = ((c * a * (a * (b * c) ^ n * a) : G) : G ⧸ D) := by
    congr 1
    calc z * (c * a) = c * (z * a) := by rw [← mul_assoc, czz, mul_assoc]
      _ = c * (a * (a * ((b * c) ^ n * a))) := by rw [C.aa]
      _ = _ := by simp only [mul_assoc]
  refine ⟨i, ?_, ?_, key⟩
  · by_contra h
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · rw [pow_zero] at hi₀
      have h1 : z * (c * a) ∈ D := by have := QuotientGroup.eq.1 hi₀.symm; simpa using this
      refine C.aD ?_
      have h2 := D.mul_mem (D.inv_mem (D.mul_mem (C.ρD n) C.cD)) h1
      rwa [← hz, ← mul_assoc z, inv_mul_cancel_left] at h2
    · rw [pow_one, cap] at hi₀
      exact C.twin_ne' hm hn hT _ hi₀
  · by_contra h
    obtain rfl : i = m - 1 := by omega
    have h1 : (c * a) ^ (m - 1) * (c * a) = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), C.ca_m]
    have h2 : (c * a) ^ (m - 1) = a * c := by rw [eq_inv_of_mul_eq_one_left h1, mul_inv_rev, C.ia, C.ic]
    rw [h2, QuotientGroup.mk_mul_of_mem _ C.cD] at hi₀
    have h3 : ((z * c * a : G) : G ⧸ D) = ((1 * a : G) : G ⧸ D) := by rw [mul_assoc, hi₀, one_mul]
    have hcρ : c = (b * c) ^ (m - 1) * b := C.c_eq
    rcases C.eq_pt D.one_mem (D.mul_mem (C.ρD n) C.cD) h3.symm with h4 | h4
    · refine C.ρ_ne 0 (n + (m - 1)) ?_
      rw [pow_zero, pow_add, mul_assoc, ← hcρ]; exact h4.symm
    · rw [one_mul, C.hs] at h4
      have h5 := C.ρ_inj (by omega) (by omega) (mul_right_cancel h4)
      omega

end Cls
end VertexLink
