import VertexLink.Points
import VertexLink.Small
import VertexLink.Lift
import FaceSmall.Main

/-! Theorems 0, A and B of `lovasz/VERTEX_LINK.md`. -/

namespace VertexLink

open Finset HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G]

/-- The 2-factor of `Link` as a `Toggle`. -/
lemma Rim.toggle {a b c : G} {D : Subgroup G} {m j l : ℕ} (L : Rim a b c D m j l) {X : G → Prop}
    (ha : ∀ g, X g → X (g * a)) (hX : ∀ g, X g → ¬ Rim.Face a c g) {col : G → G}
    (hcol : ∀ g, col g = if Rim.Face a c g then c else if X g then b else a) : Toggle a b c l col where
  hexs g h := by
    have I := L.I
    rw [hcol] at h ⊢
    split_ifs at h with h1 h2
    · exact absurd h.symm I.bc
    · rw [ite_eq_right (hX _ (ha g h2)), ite_eq_left (ha g h2)]
    · exact absurd h I.ab
  face g := by
    have I := L.I
    rw [hcol]
    constructor
    · intro h
      split_ifs at h with h1 h2
      · exact h1
      · exact absurd h I.bc
      · exact absurd h I.ac
    · intro h; exact ite_eq_left h
  pow := L.pow
  l0 := by have := L.l3; omega
  inj i hi k hk h := by
    have := (L.face_inj (i := i) (i' := k) D.one_mem D.one_mem (by rw [h])).1
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] at this

/-- A plan gives a Hamilton cycle. -/
lemma Plan.hamilton [Fintype G] [DecidableEq G] {a b c : G} {D : Subgroup G} {l : ℕ} {Z : Finset (G ⧸ D)} {F : Finset G}
    {col : G → G} (P : Plan a b c D l Z F col) (H : Hex a b D) (I : Invs a b c) (hD : D = Subgroup.closure {b, c}) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle :=
  H.hamiltonian I hD P.ne P.good P.joins P.card

namespace Cls
variable {a b c s : G} {D : Subgroup G} {m j : ℕ} (C : Cls a b c s D m j)
include C

/-- The point whose neighbours are on the face. -/
lemma w_eq : ((c * s * b * a : G) : G ⧸ D) = ((b * c) ^ (j - 1) * a : G) := by
  rw [← C.pt_s, C.csbs, C.sb]

variable [Fintype G]

/-- The face visits exactly the neighbours of `csbaD`. -/
lemma nb_w {J J₁ : ℕ} (H : Surf G (FaceAny.Arc a D) m J J₁) (p : G ⧸ D) :
    FaceAny.Arc a D ((c * s * b * a : G) : G ⧸ D) p ↔ ∃ i : ℕ, p = ((c * a) ^ i : G) := by
  constructor
  · intro h
    have := mem_nb.2 h
    rw [← H.rot_mem (C.rot _)] at this
    obtain ⟨k, -, rfl⟩ := mem_image.1 this
    exact ⟨k, (C.face_point k).symm⟩
  · rintro ⟨i, rfl⟩
    rw [C.face_point]; exact (C.rot _).at' i

/-- `D` and `csbaD` have common neighbours at the places `0` and `2(j - 1)`; a good place for the two other
hexagons exists if there are few further ones. -/
lemma choose {J J₁ : ℕ} (H : Surf G (FaceAny.Arc a D) m J J₁) (hJ : 3 * J₁ + 2 ≤ m) :
    ∃ p, 0 < p ∧ p + 1 < j ∧ p + j < m ∧ ∀ k, k = p ∨ k = p + (j - 1) ∨ k = p + (m - (j - 1)) →
      (((b * c) ^ k * a : G) : G ⧸ D) ≠ (c * s * b * a : G) ∧
        ¬ FaceAny.Arc a D ((c * s * b * a : G) : G ⧸ D) ((b * c) ^ k * a : G) := by
  have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
  set E := FaceAny.Arc a D with hE
  set w : G ⧸ D := ((c * s * b * a : G) : G ⧸ D) with hw
  let q : ℕ → G ⧸ D := fun k => (((b * c) ^ k * a : G) : G ⧸ D)
  let B : Finset ℕ := (range m).filter fun k => E w (q k)
  have qw : w = q (j - 1) := C.w_eq
  have Dq : ∀ k, E ((1 : G) : G ⧸ D) (q k) := fun k =>
    ⟨(b * c) ^ k, by have := QuotientGroup.mk_mul_of_mem (1 : G) (C.ρD k); rwa [one_mul] at this, rfl⟩
  have hB : B.card ≤ J₁ := by
    rw [← H.cod₁ _ _ (Dq (j - 1)), ← qw]
    refine card_le_card_of_injOn q (fun k hk => ?_) fun k hk k' hk' h => ?_
    · exact mem_inter.2 ⟨mem_nb.2 (Dq k), mem_nb.2 (mem_filter.1 hk).2⟩
    · exact C.pt_inj (by simpa using (mem_filter.1 hk).1) (by simpa using (mem_filter.1 hk').1) h
  -- neighbours on the link of `D`
  have next : ∀ k, E (q (k + (j - 1))) (q k) := fun k => by
    refine ⟨(b * c) ^ (k + (j - 1)) * a * b, QuotientGroup.mk_mul_of_mem _ C.bD, ?_⟩
    have h1 : (b * c) ^ (k + (j - 1)) * a * b * a = (b * c) ^ (k + (j - 1)) * b * a * b := by
      have := C.braid
      simp only [mul_assoc] at this ⊢; rw [this]
    rw [h1, QuotientGroup.mk_mul_of_mem _ C.bD, C.pt_b, add_assoc, Nat.add_sub_cancel' (by omega), pow_add,
      C.ρm, mul_one]
  -- the two known common neighbours
  obtain ⟨e, he, he0, heθ⟩ : ∃ e, e ∈ B ∧ (e ≠ 0) ∧ (3 * j = m + 2 ∧ e = 2 * (j - 1) ∨ 3 * j = 2 * m + 2 ∧ e + m = 2 * (j - 1)) := by
    have h1 : E w (q (j - 1 + (j - 1))) := by rw [qw]; exact H.symm _ _ (next _)
    rcases hj3 with h | h
    · refine ⟨2 * (j - 1), mem_filter.2 ⟨mem_range.2 (by omega), by rwa [two_mul]⟩, by omega, Or.inl ⟨h, rfl⟩⟩
    · refine ⟨2 * (j - 1) - m, mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, by omega, Or.inr ⟨h, by omega⟩⟩
      have h2 : q (2 * (j - 1) - m) = q (j - 1 + (j - 1)) := by
        simp only [q]
        rw [show j - 1 + (j - 1) = 2 * (j - 1) - m + m by omega, pow_add, C.ρm, mul_one]
      rwa [h2]
  have h0 : 0 ∈ B := mem_filter.2 ⟨mem_range.2 (by omega), by
    have := next 0; rwa [zero_add, ← qw] at this⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨R, hR⟩ : ∃ R, 3 * j = m + 2 ∧ R + 2 = j ∨ 3 * j = 2 * m + 2 ∧ R + j + 1 = m := by
    rcases hj3 with h | h
    · exact ⟨j - 2, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨m - j - 1, Or.inr ⟨h, by omega⟩⟩
  have key : ∀ p ∈ Icc 1 R, ∃ k ∈ B, k = p ∨ k = p + (j - 1) ∨ k = p + (m - (j - 1)) := by
    intro p hp
    rw [mem_Icc] at hp
    obtain ⟨k, hk, h⟩ := hcon p (by omega) (by omega) (by omega)
    have hkm : k < m := by omega
    refine ⟨k, mem_filter.2 ⟨mem_range.2 hkm, h fun h' => ?_⟩, hk⟩
    have := C.pt_inj hkm (by omega) (h'.trans qw)
    omega
  choose! φ hφ hφ' using key
  have h1 : (Icc 1 R).card ≤ ((B.erase 0).erase e).card := by
    refine card_le_card_of_injOn φ (fun p hp => ?_) fun p hp p' hp' h => ?_
    · have h1 := hφ p hp; have h2 := hφ' p hp
      rw [coe_Icc, Set.mem_Icc] at hp
      refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, h1⟩⟩ <;> omega
    · have h1 := hφ' p hp; have h2 := hφ' p' hp'
      rw [coe_Icc, Set.mem_Icc] at hp hp'
      omega
  rw [card_erase_of_mem (mem_erase.2 ⟨he0, he⟩), card_erase_of_mem h0, Nat.card_Icc] at h1
  omega

/-- At least `6m` flags have their triple in a set that contains `w` and its neighbours. -/
lemma inner_ge {x : G} {K : Finset (G ⧸ D)} (hw : (x : G ⧸ D) ∈ K)
    (hN : ∀ p, FaceAny.Arc a D (x : G ⧸ D) p → p ∈ K) : 3 * Nat.card D ≤ (inner a b D K).card := by
  let A : Finset G := univ.filter fun g => (g : G ⧸ D) = (x : G ⧸ D)
  have hA : A.card = Nat.card D := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    symm
    refine card_bij (fun d _ => x * d.1) (fun d _ => ?_) (fun d _ d' _ h => ?_) fun g hg => ?_
    · exact mem_filter.2 ⟨mem_univ _, QuotientGroup.mk_mul_of_mem _ d.2⟩
    · exact Subtype.ext (mul_left_cancel h)
    · exact ⟨⟨x⁻¹ * g, QuotientGroup.eq.1 (mem_filter.1 hg).2.symm⟩, mem_univ _, mul_inv_cancel_left _ _⟩
  have inj : ∀ y : G, (A.image (· * y)).card = Nat.card D := fun y => by
    rw [card_image_of_injective _ (mul_left_injective y), hA]
  have ha : ∀ g : G, (g : G ⧸ D) = (x : G ⧸ D) → ((g * a : G) : G ⧸ D) ∈ K ∧ ((g * b * a : G) : G ⧸ D) ∈ K :=
    fun g hg => ⟨hN _ ⟨g, hg, rfl⟩, hN _ ⟨g * b, by rw [QuotientGroup.mk_mul_of_mem _ C.bD, hg], rfl⟩⟩
  have aba : ∀ g : G, g * a * b * a = g * b * a * b := C.hex.aba
  have aa : ∀ g : G, g * a * a = g := C.hex.aa
  have bb : ∀ g : G, g * b * b = g := C.hex.bb
  have pb : ∀ g : G, ((g * b : G) : G ⧸ D) = g := C.hex.pb
  have ne : ∀ g : G, (g : G ⧸ D) ≠ (g * a : G) := C.pts.ne1
  have d1 : Disjoint A (A.image (· * a)) := disjoint_left.2 fun g hg hg' => by
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hg'
    exact ne h ((mem_filter.1 hh).2.trans (mem_filter.1 hg).2.symm)
  have d2 : Disjoint (A ∪ A.image (· * a)) (A.image (· * (a * b))) := disjoint_left.2 fun g hg hg' => by
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hg'
    have h1 := (mem_filter.1 hh).2
    rcases mem_union.1 hg with h2 | h2
    · have h3 := (mem_filter.1 h2).2
      rw [← mul_assoc, pb] at h3
      exact ne h (h1.trans h3.symm)
    · obtain ⟨h', hh', h3⟩ := mem_image.1 h2
      have h4 := (mem_filter.1 hh').2
      have h5 : h' = h * b * a * b := by
        have := congrArg (· * a) h3
        simp only [aa, ← mul_assoc] at this
        rw [this, aba]
      rw [h5, pb] at h4
      refine ne (h * b) ?_
      rw [pb, h1, h4]
  have h1 : A ∪ A.image (· * a) ∪ A.image (· * (a * b)) ⊆ inner a b D K := by
    intro g hg
    rw [mem_inner]
    simp only [mem_union, mem_image] at hg
    rcases hg with (hg | ⟨h, hh, rfl⟩) | ⟨h, hh, rfl⟩
    · have h1 := (mem_filter.1 hg).2
      exact ⟨by rw [h1]; exact hw, ha g h1⟩
    · have h1 := (mem_filter.1 hh).2
      exact ⟨(ha h h1).1, by rw [aa, h1]; exact hw, by rw [aba, pb]; exact (ha h h1).2⟩
    · have h1 := (mem_filter.1 hh).2
      rw [← mul_assoc]
      exact ⟨by rw [pb]; exact (ha h h1).1, by rw [aba, pb]; exact (ha h h1).2, by rw [bb, aa, h1]; exact hw⟩
  refine le_trans (le_of_eq ?_) (card_le_card h1)
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, inj, inj, hA]; ring

omit [Fintype G] in
/-- The setting of the forest theorem. -/
lemma setting : Setting a b s D := {
  a2 := C.I.a2, b2 := C.I.b2, r2 := C.s2, braid := C.braid, comm := C.sa', a_notMem := C.aD
  D_eq := by
    refine le_antisymm ?_ ((Subgroup.closure_le _).2 ?_)
    · rw [C.hD, Subgroup.closure_le]
      have hb : b ∈ Subgroup.closure ({b, s} : Set G) := Subgroup.subset_closure (by simp)
      have hs : s ∈ Subgroup.closure ({b, s} : Set G) := Subgroup.subset_closure (by simp)
      rintro x (rfl | rfl)
      · exact hb
      · rw [C.c_word]; exact mul_mem hs (mul_mem hb (mul_mem hs (mul_mem hb hs)))
    · rintro x (rfl | rfl)
      · exact C.bD
      · exact C.sD
  gen := by
    rw [eq_top_iff, ← C.gen, Subgroup.closure_le]
    have ha : a ∈ Subgroup.closure ({a, b, s} : Set G) := Subgroup.subset_closure (by simp)
    have hb : b ∈ Subgroup.closure ({a, b, s} : Set G) := Subgroup.subset_closure (by simp)
    have hs : s ∈ Subgroup.closure ({a, b, s} : Set G) := Subgroup.subset_closure (by simp)
    rintro x (rfl | rfl | rfl)
    · exact ha
    · exact hb
    · rw [C.c_word]; exact mul_mem hs (mul_mem hb (mul_mem hs (mul_mem hb hs))) }

/-- **Lemma 2 and Theorem 0.** The forest exists when there are not too many parts outside every `K ⊇ Z`. -/
theorem plan_of_parts {J J₁ : ℕ} (H : Surf G (FaceAny.Arc a D) m J J₁) (hm8 : 8 ≤ m)
    (hJ₁ : 3 * J₁ + 2 ≤ m) (hJ : J + 2 < m)
    (few : ∀ (w z₀ : G ⧸ D) (g : ℕ → G ⧸ D) (K : Finset (G ⧸ D)) (P : Finset (Finset (G ⧸ D))),
      Pocket (FaceAny.Arc a D) m w z₀ g → w ∈ K → nb (FaceAny.Arc a D) w ⊆ K → (∀ k < 3, g k ∈ K) →
      Parts (FaceAny.Arc a D) K P → 2 * P.card + 3 ≤ K.card → P.card + (m + 4) ≤ K.card + 1)
    (hm : Even m) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ Z F col, Plan a b c D m Z F col := by
  have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
  obtain ⟨p, hp0, hpj, hpm, hoff⟩ := C.choose H hJ₁
  set q := p + (j - 1) with hq
  have o4 := hoff p (Or.inl rfl)
  have o3 := hoff q (Or.inr (Or.inl rfl))
  have o5 := hoff _ (Or.inr (Or.inr rfl))
  rw [← C.pt_b] at o5
  -- a point that is not a neighbour of `w` is not on the face
  have off : ∀ x : G, ¬ FaceAny.Arc a D ((c * s * b * a : G) : G ⧸ D) (x : G ⧸ D) →
      ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D := fun x hx i h =>
    hx ((C.nb_w H _).2 ⟨i, (QuotientGroup.eq.2 h).symm⟩)
  have ne : ∀ x y : G, (x : G ⧸ D) ≠ y → x⁻¹ * y ∉ D := fun x y h h' => h (QuotientGroup.eq.2 h')
  -- the element `y`
  obtain ⟨y, hy, hyw⟩ : ∃ y, (y = 1 ∧ p + j < m ∧ m < 2 * j ∨ y = a * c ∧ p + 1 < j ∧ 2 * j ≤ m) ∧
      ((y * (c * s) * b * a : G) : G ⧸ D) = (c * s * b * a : G) := by
    rcases hj3 with h | h
    · refine ⟨a * c, Or.inr ⟨rfl, hpj, by omega⟩, ?_⟩
      have e1 : a * c * (c * s) * b * a = s * b * a * b := by
        calc a * c * (c * s) * b * a = a * (c * (c * (s * (b * a)))) := by simp only [mul_assoc]
          _ = s * (a * (b * a)) := by rw [C.cc, C.sa]
          _ = s * (a * (b * (a * 1))) := by rw [mul_one]
          _ = s * (b * (a * (b * 1))) := by rw [C.aba]
          _ = _ := by simp only [mul_assoc, mul_one]
      rw [e1, QuotientGroup.mk_mul_of_mem _ C.bD, C.w_eq, C.sb]
    · exact ⟨1, Or.inl ⟨rfl, hpm, by omega⟩, by rw [one_mul]⟩
  have L : Link a b c y D m j m p q :=
    { C.toBase with
      p0 := hp0
      hq := by omega
      qm := by omega
      l3 := by omega
      pow := C.ca_m
      dist := fun i h1 h2 h => by
        have h3 : (((c * a) ^ i : G) : G ⧸ D) = ((c * a) ^ 0 : G) := by
          rw [pow_zero]; exact (QuotientGroup.eq.2 (by simpa using h)).symm
        rw [C.face_point, C.face_point] at h3
        have := (C.rot (c * s * b * a)).inj i h2 0 (by omega) h3
        omega
      y_eq := hy
      w_off := by
        rw [← C.hs]
        refine off _ ?_
        rw [hyw]; exact H.arc.irr _
      x3_off := off _ o3.2
      x4_off := off _ o4.2
      x5_off := off _ o5.2
      w3 := by rw [← C.hs]; exact ne _ _ (by rw [hyw]; exact o3.1.symm)
      w4 := by rw [← C.hs]; exact ne _ _ (by rw [hyw]; exact o4.1.symm)
      w5 := by rw [← C.hs]; exact ne _ _ (by rw [hyw]; exact o5.1.symm)
      x34 := ne _ _ fun h => by have := C.pt_inj (by omega) (by omega) h; omega
      x35 := ne _ _ fun h => by rw [C.pt_b] at h; have := C.pt_inj (by omega) (by omega) h; omega
      x45 := ne _ _ fun h => by rw [C.pt_b] at h; have := C.pt_inj (by omega) (by omega) h; omega }
  -- the set `Z`
  set E := FaceAny.Arc a D with hE
  set w : G ⧸ D := ((c * s * b * a : G) : G ⧸ D) with hw
  let Z : Finset (G ⧸ D) := univ.filter fun x => Link.OnZ a b c y D j p q x
  have hZ : ∀ x, x ∈ Z ↔ Link.OnZ a b c y D j p q x := fun x => by simp [Z]
  have wZ : w ∈ Z := (hZ _).2 (Or.inr (Or.inl (by rw [← C.hs, hyw])))
  have nZ : ∀ x, E w x → x ∈ Z := fun x hx => (hZ _).2 (Or.inl ((C.nb_w H _).1 hx))
  let f : ℕ → G ⧸ D := fun k => (((b * c) ^ q * (b * s) ^ k * a : G) : G ⧸ D)
  have oneD : (((b * c) ^ q : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by
    have := QuotientGroup.mk_mul_of_mem (1 : G) (C.ρD q); rwa [one_mul] at this
  have hrot : Rot E m ((1 : G) : G ⧸ D) f := by rw [← oneD]; exact C.rot _
  have qp : (b * c) ^ q * (b * s) = (b * c) ^ p := by
    rw [C.bs_inv, hq, pow_add, mul_inv_cancel_right]
  have f0 : f 0 = ((b * c) ^ q * a : G) := by simp only [f, pow_zero, mul_one]
  have f1 : f 1 = ((b * c) ^ p * a : G) := by simp only [f, pow_one, qp]
  have f2 : f 2 = ((b * c) ^ p * b * a : G) := by
    simp only [f]
    rw [pow_two, ← mul_assoc, qp, ← mul_assoc, C.pt_s]
  have wz : E w ((1 : G) : G ⧸ D) := (C.nb_w H _).2 ⟨0, by rw [pow_zero]⟩
  have Q : Pocket E m w ((1 : G) : G ⧸ D) f := ⟨wz, hrot, fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [f0]; exact o3
    · rw [f1]; exact o4
    · rw [f2]; exact o5⟩
  have fZ : ∀ k < 3, f k ∈ Z := fun k hk => by
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rw [hZ]
    rcases this with rfl | rfl | rfl
    · rw [f0]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [f1]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · rw [f2]; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  have NZ : nb E w ⊆ Z := fun x hx => nZ x (mem_nb.1 hx)
  -- its size
  have hrest : Surf.rest E w Z = (range 3).image f := by
    ext x
    rw [Surf.mem_rest, mem_image]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases (hZ x).1 h1 with h | h | h | h | h
      · exact absurd ((C.nb_w H x).2 h) h3
      · rw [← C.hs, hyw] at h; exact absurd h h2
      · exact ⟨0, by simp, by rw [f0, h]⟩
      · exact ⟨1, by simp, by rw [f1, h]⟩
      · exact ⟨2, by simp, by rw [f2, h]⟩
    · rintro ⟨k, hk, rfl⟩
      have hk := mem_range.1 hk
      exact ⟨fZ k hk, Q.off k hk⟩
  have hcard : Z.card = m + 4 := by
    rw [H.card_rest wZ NZ, hrest, card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact hrot.inj i (by omega) j (by omega) h
  -- the forest
  have S : Setting a b s D := C.setting
  have hD2 : Nat.card D = 2 * m := by rw [C.hD, PathTheorem.card_dihedral C.I, C.ord]
  have T : Tight a b D Z := by
    refine ⟨⟨w, wZ⟩, fun x hx => ?_, fun K P hZK h1 h2 h3 h4 h5 => ?_⟩
    · have : ∃ z ∈ Z, E x z := by
        by_cases h : E w x
        · exact ⟨w, wZ, H.symm _ _ h⟩
        by_cases h' : x = w
        · exact ⟨_, nZ _ wz, h' ▸ wz⟩
        · have : x ∈ Surf.rest E w Z := Surf.mem_rest.2 ⟨hx, h', h⟩
          rw [hrest] at this
          obtain ⟨k, -, rfl⟩ := mem_image.1 this
          exact ⟨_, nZ _ wz, H.symm _ _ (hrot.at' k)⟩
      obtain ⟨z, hz, g, h1, rfl⟩ := this
      exact ⟨g, h1, hz⟩
    · have hP : Parts E K P := ⟨h1, h2, h3, fun C hC x hx y hxy => by
        obtain ⟨g, rfl, rfl⟩ := hxy
        exact h4 C hC g hx⟩
      have h6 := C.inner_ge (hZK wZ) fun x hx => hZK (nZ x hx)
      rw [hcard]
      refine few _ _ _ _ _ Q (hZK wZ) (NZ.trans hZK) (fun k hk => hZK (fZ k hk)) hP ?_
      rw [hD2] at h5 h6
      have h7 : 2 * m * (2 * P.card + 3) ≤ 2 * m * K.card := by nlinarith
      exact Nat.le_of_mul_le_mul_left h7 (by omega)
  obtain ⟨F, hF1, hF2⟩ := ShortRel.diamond_forest S Z (Or.inr T) (by
    rw [hcard, ← Nat.card_eq_fintype_card]
    have h1 : Even (m + 4) := hm.add (by decide)
    rw [add_right_comm]; exact (hv.add h1).add_one)
  -- there are more points: `f 0` would have too many neighbours in common with `w`
  have hsmall : Z.card < Nat.card (G ⧸ D) := by
    rw [Nat.card_eq_fintype_card]
    refine lt_of_le_of_ne (card_le_univ _) fun h => ?_
    have hall : ∀ x, x ∈ Z := fun x => by rw [(card_eq_iff_eq_univ Z).1 h]; exact mem_univ _
    have h1 : nb E (f 0) ⊆ insert (f 1) (insert (f 2) (nb E w ∩ nb E (f 0))) := by
      intro x hx
      have hx' := mem_nb.1 hx
      rcases (hZ x).1 (hall x) with h | h | h | h | h
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.2 ⟨mem_nb.2 ((C.nb_w H x).2 h), hx⟩))
      · rw [← C.hs, hyw] at h
        rw [h] at hx'
        exact absurd (H.symm _ _ hx') (Q.off 0 (by omega)).2
      · rw [h, ← f0] at hx'; exact absurd hx' (H.arc.irr _)
      · rw [h, ← f1]; exact mem_insert_self _ _
      · rw [h, ← f2]; exact mem_insert_of_mem (mem_insert_self _ _)
    have h2 := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_insert_le _ _)))
    have h3 := H.cod w (f 0) (Q.off 0 (by omega)).1.symm (Q.off 0 (by omega)).2
    rw [H.deg] at h2
    omega
  exact ⟨Z, F, _, L.good fun x => by rw [Finset.mem_coe]; exact hZ x, ⟨w, wZ⟩, hF1, hF2, hsmall,
    by rw [hcard]; exact hm.add (by decide), L.toRim.toggle (fun _ => L.hexs_a) (fun _ => L.disj) fun _ => rfl, C.aD⟩

/-- The degrees and numbers of common neighbours in `Few`. -/
theorem plan_of_few {J J₁ : ℕ} (H : Surf G (FaceAny.Arc a D) m J J₁) (hF : Few m J J₁)
    (hm : Even m) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ Z F col, Plan a b c D m Z F col := by
  have hm8 : 8 ≤ m := by rcases hF with h | h <;> omega
  exact C.plan_of_parts H hm8 (by rcases hF with h | h <;> omega) (by rcases hF with h | h <;> omega)
    (fun _ _ _ _ _ Q hw hN hg hP h => H.parts_le hF hm8 Q hw hN hg hP h) hm hv

omit [Fintype G] in
/-- `s` fixes `D` and `aD` and exchanges their common neighbours `baD` and `sbaD`. -/
lemma swap (hm8 : 8 ≤ m) : Swap G (FaceAny.Arc a D) := by
  intro x y h
  have h1 : FaceAny.Arc a D ((1 : G) : G ⧸ D) (a : G) := ⟨1, rfl, by rw [one_mul]⟩
  have s1 : s • ((1 : G) : G ⧸ D) = ((1 : G) : G ⧸ D) := by
    change ((s * 1 : G) : G ⧸ D) = _
    rw [mul_one]; have := QuotientGroup.mk_mul_of_mem (1 : G) C.sD; rwa [one_mul] at this
  have s2 : s • ((a : G) : G ⧸ D) = (a : G) := by
    change ((s * a : G) : G ⧸ D) = _
    rw [C.sa']; exact QuotientGroup.mk_mul_of_mem _ C.sD
  have p1 : FaceAny.Arc a D ((1 : G) : G ⧸ D) ((b * a : G) : G ⧸ D) :=
    ⟨b, by have := QuotientGroup.mk_mul_of_mem (1 : G) C.bD; rwa [one_mul] at this, rfl⟩
  have p2 : FaceAny.Arc a D ((a : G) : G ⧸ D) ((b * a : G) : G ⧸ D) := by
    refine ⟨a * b, QuotientGroup.mk_mul_of_mem _ C.bD, ?_⟩
    have e : a * b * a = b * a * b := C.braid
    rw [e]; exact QuotientGroup.mk_mul_of_mem _ C.bD
  have ne : ((b * a : G) : G ⧸ D) ≠ s • ((b * a : G) : G ⧸ D) := by
    change ((b * a : G) : G ⧸ D) ≠ ((s * (b * a) : G) : G ⧸ D)
    rw [← mul_assoc]
    intro h
    have hj := C.j2; have hjm := C.jm; have hj3 := C.j3
    rcases C.eq_pt C.bD (D.mul_mem C.sD C.bD) h with h | h
    · have : s = 1 := mul_eq_right.1 h
      have h' := C.bs_ne 0
      rw [pow_zero, this] at h'; exact h' rfl
    · have h4 : (b * s) ^ 4 = 1 := by
        have h5 : b * s * (b * s) = 1 := by
          rw [← mul_assoc, mul_assoc b s b, h, ← mul_assoc, C.I.b2, one_mul, C.s2]
        rw [show 4 = 2 * 2 by norm_num, pow_mul, pow_two (b * s), h5, one_pow]
      have := Nat.le_of_dvd (by norm_num) (C.bs_order h4)
      omega
  obtain ⟨g, rfl, rfl⟩ : ∃ g : G, g • ((1 : G) : G ⧸ D) = x ∧ g • ((a : G) : G ⧸ D) = y := by
    obtain ⟨g, rfl, rfl⟩ := h
    exact ⟨g, by change ((g * 1 : G) : G ⧸ D) = _; rw [mul_one], rfl⟩
  have mv : ∀ {x y : G ⧸ D}, FaceAny.Arc a D x y → ∀ g : G, FaceAny.Arc a D (g • x) (g • y) := fun h g => FaceAny.arc_smul g h
  have q1 := mv p1 s; have q2 := mv p2 s
  rw [s1] at q1; rw [s2] at q2
  refine ⟨g • ((b * a : G) : G ⧸ D), g • s • ((b * a : G) : G ⧸ D), g * s * g⁻¹, fun h => ne (MulAction.injective g h),
    ⟨mv p1 g, mv p2 g⟩, ⟨mv q1 g, mv q2 g⟩, ?_, ?_, ?_⟩
  · rw [mul_smul, inv_smul_smul, mul_smul, s1]
  · rw [mul_smul, inv_smul_smul, mul_smul, s2]
  · rw [mul_smul, inv_smul_smul, mul_smul]

/-- Degrees 8 and 10, two common neighbours at most. -/
theorem plan_small (H : Surf G (FaceAny.Arc a D) m 2 2) (hm : m = 8 ∨ m = 10)
    (hv : Even (Nat.card (G ⧸ D))) :
    ∃ Z F col, Plan a b c D m Z F col :=
  C.plan_of_parts H (by omega) (by omega) (by omega)
    (fun _ _ _ _ _ Q hw hN hg hP h => H.parts_small (C.swap (by omega)) hm Q hw hN hg hP h)
    (by rcases hm with rfl | rfl <;> decide) hv

end Cls
end VertexLink

#print axioms VertexLink.Cls.plan_of_few
#print axioms VertexLink.Cls.plan_small
