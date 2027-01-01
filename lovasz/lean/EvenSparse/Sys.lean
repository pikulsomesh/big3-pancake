import EvenSparse.Vert
import EvenSparse.DoubleTree

/-! The vertices at nice points and the lifts of the hexagons are a doubled system in the sense of `Dbl`. -/

namespace EvenSparse

open HardCase PathTheorem CoreLoop OddOverlap OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open EvenRefl (RotN)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {m : ℕ} {col : G → G}

/-- A point on a band. -/
def BandPt (a b c : G) (D : Subgroup G) (m : ℕ) (col : G → G) (p : G ⧸ D) : Prop :=
  ∃ x, Bnd a b c m col x ∧ (p = (x * a : G) ∨ p = (x * b * a : G))

/-- The other point of the band. -/
noncomputable def oth (a b c : G) (D : Subgroup G) (m : ℕ) (col : G → G) (p : G ⧸ D) : G ⧸ D :=
  if h : BandPt a b c D m col p then
    if p = (h.choose * a : G) then (h.choose * b * a : G) else (h.choose * a : G) else p

namespace Ctx
variable (T : Ctx a b c D χ m col)
include T

/-- The set of vertices. -/
abbrev setd : Setoid G := orb (a := a) (col := col) T.O2.normal T.inv2

lemma rel_iff {x y : G} : (Quotient.mk T.setd x = Quotient.mk T.setd y) ↔
    ∃ κ ∈ Ker b c (2 * m), (fac a b c col).Reachable (κ * x) y := Quotient.eq (r := T.setd)

lemma arc_pt {x z : G} {ε : ℤ} (h : Arc a b c m x ε z) :
    ((z : G) : G ⧸ D) = (x * a : G) ∨ ((z : G) : G ⧸ D) = (x * b * a : G) ∨ ((z : G) : G ⧸ D) = x := by
  have e : ∀ (u : G) (t : ℤ), ((u * (c * b) ^ t : G) : G ⧸ D) = u := fun u t => mk_s T.H u t
  rcases h with ⟨t, -, rfl | rfl⟩ | ⟨t, -, rfl | rfl⟩ | ⟨j, -, rfl | rfl⟩ <;>
    simp only [T.H.pb, e, true_or, or_true]

lemma arc_ex (x : G) {ε : ℤ} (he : ε = 0 ∨ ε = 1) :
    (∃ z, Arc a b c m x ε z ∧ ((z : G) : G ⧸ D) = (x * a : G)) ∧
    ∃ z, Arc a b c m x ε z ∧ ((z : G) : G ⧸ D) = (x * b * a : G) :=
  ⟨⟨x * a * b * (c * b) ^ (m * ε : ℤ), Or.inl ⟨_, by rw [(div_mul T.O.pos _).1]; omega, Or.inl rfl⟩, by
      rw [mk_s T.H, T.H.pb]⟩,
    x * b * a * (c * b) ^ (m * (1 - ε) : ℤ), Or.inr (Or.inl ⟨_, by rw [(div_mul T.O.pos _).1]; omega, Or.inl rfl⟩),
      mk_s T.H _ _⟩

lemma band_col [Finite G] {x z : G} (B : Bnd a b c m col x)
    (h : ((z : G) : G ⧸ D) = (x * a : G) ∨ ((z : G) : G ⧸ D) = (x * b * a : G)) : col z ≠ c := by
  obtain ⟨t, ht⟩ := T.band_form h
  have h1 := T.I.ac
  have h2 := T.I.bc
  by_cases hm : (m : ℤ) ∣ t
  · obtain ⟨k, rfl⟩ := hm
    rcases ht with rfl | rfl | rfl | rfl
    exacts [by rw [(B.p0 k).1]; exact h2, by rw [(B.p0 k).2]; exact h2, by rw [(B.q0 k).1]; exact h2, by rw [(B.q0 k).2]; exact h2]
  · rcases ht with rfl | rfl | rfl | rfl
    exacts [by rw [(B.p1 t hm).1]; exact h1, by rw [(B.p1 t hm).2]; exact h1, by rw [(B.q1 t hm).1]; exact h1, by rw [(B.q1 t hm).2]; exact h1]

omit T in
lemma circ_col {z z' : G} (h : Circle a D col z) (e : (z : G ⧸ D) = z') : col z' = a := by
  have := h _ (QuotientGroup.eq.1 e)
  rwa [mul_inv_cancel_left] at this

/-- A point is not on a band and without changed hexagons. -/
lemma band_nc {z : G} (h : BandPt a b c D m col (z : G ⧸ D)) : ¬ Circle a D col z := fun hc => by
  obtain ⟨x, B, h1 | h1⟩ := h
  · have := circ_col hc (z' := x * a * b * (c * b) ^ (m * 0 : ℤ)) (by rw [mk_s T.H, T.H.pb]; exact h1)
    rw [(B.p0 0).1] at this
    exact T.I.ab this.symm
  · have := circ_col hc (z' := x * b * a * (c * b) ^ (m * 0 : ℤ)) (by rw [mk_s T.H]; exact h1)
    rw [(B.q0 0).1] at this
    exact T.I.ab this.symm

lemma not_nice_x [Finite G] {x z : G} (B : Bnd a b c m col x) (h : (z : G ⧸ D) = x) :
    ¬ Nice a b c D m col z := by
  have hx : col x = c := by have := (B.d 0).1; rwa [mul_zero, zpow_zero, mul_one] at this
  rintro (h1 | ⟨y, B', h1⟩)
  · exact T.I.ac ((circ_col h1 h).symm.trans hx)
  · rw [h] at h1; exact T.band_col B' h1 hx

omit T in
lemma nice_iff {z : G} : Nice a b c D m col z ↔ Circle a D col z ∨ BandPt a b c D m col (z : G ⧸ D) := Iff.rfl

lemma nice_pt {z z' : G} (h : Nice a b c D m col z) (e : (z : G ⧸ D) = z') : Nice a b c D m col z' := by
  rcases h with h | h
  · refine Or.inl fun d hd => ?_
    exact circ_col h (by rw [QuotientGroup.mk_mul_of_mem _ hd]; exact e)
  · exact Or.inr (by rw [← e]; exact h)

lemma oth_ne {p : G ⧸ D} (h : BandPt a b c D m col p) : oth a b c D m col p ≠ p := by
  unfold oth
  rw [dite_eq_left h]
  have h1 := h.choose_spec.2
  split_ifs with h2
  · exact fun h3 => T.H.ne3 h.choose (h2.symm.trans h3.symm)
  · exact fun h3 => h2 h3.symm

lemma oth_eq {p : G ⧸ D} : oth a b c D m col p ≠ p ↔ BandPt a b c D m col p :=
  ⟨fun h => by_contra fun h1 => h (dite_eq_right h1), T.oth_ne⟩

/-- **The points of a vertex.** -/
lemma pts_eq [Finite G] {z : G} (hz : Nice a b c D m col z) (p : G ⧸ D) :
    (∃ z', ((z' : G) : G ⧸ D) = p ∧ Nice a b c D m col z' ∧ Quotient.mk T.setd z' = Quotient.mk T.setd z) ↔
      p = z ∨ p = oth a b c D m col z := by
  by_cases hb : BandPt a b c D m col (z : G ⧸ D)
  · have ho : oth a b c D m col (z : G ⧸ D) = if (z : G ⧸ D) = (hb.choose * a : G) then
        ((hb.choose * b * a : G) : G ⧸ D) else ((hb.choose * a : G) : G ⧸ D) := dite_eq_left hb
    rw [ho]
    obtain ⟨B, h1⟩ := hb.choose_spec
    set x := hb.choose
    obtain ⟨ε, he, h2⟩ := T.band_arc h1
    constructor
    · rintro ⟨z', rfl, h3, h4⟩
      obtain ⟨κ, hκ, h5⟩ := T.rel_iff.1 h4.symm
      have h6 := T.arc_pt (Arc.closed T.rel B (T.sh2 he h2 hκ) h5)
      rcases h6 with h6 | h6 | h6
      · split_ifs with h7
        · exact Or.inl (h6.trans h7.symm)
        · exact Or.inr h6
      · split_ifs with h7
        · exact Or.inr h6
        · exact Or.inl (h6.trans (h1.resolve_left h7).symm)
      · exact absurd h3 (T.not_nice_x B h6)
    · have key : ∀ p : G ⧸ D, (p = (x * a : G) ∨ p = (x * b * a : G)) → ∃ z', ((z' : G) : G ⧸ D) = p ∧
          Nice a b c D m col z' ∧ Quotient.mk T.setd z' = Quotient.mk T.setd z := by
        intro p hp
        obtain ⟨⟨y, y1, y2⟩, y', y1', y2'⟩ := T.arc_ex x he
        rcases hp with rfl | rfl
        · exact ⟨y, y2, Or.inr ⟨x, B, Or.inl y2⟩, T.rel_iff.2 ((T.arc_iff B he he y1 h2).2 rfl)⟩
        · exact ⟨y', y2', Or.inr ⟨x, B, Or.inr y2'⟩, T.rel_iff.2 ((T.arc_iff B he he y1' h2).2 rfl)⟩
      intro hp
      refine key p ?_
      split_ifs at hp with h7
      · rcases hp with rfl | rfl
        exacts [h1, Or.inr rfl]
      · rcases hp with rfl | rfl
        exacts [h1, Or.inl rfl]
  · have ho : oth a b c D m col (z : G ⧸ D) = z := dite_eq_right hb
    have hc := hz.resolve_right hb
    rw [ho, or_self]
    constructor
    · rintro ⟨z', rfl, -, h4⟩
      obtain ⟨κ, hκ, h5⟩ := T.rel_iff.1 h4.symm
      exact (hc.stay T.I T.H.b_mem T.H.c_mem T.h0 ((T.nice_K hz hκ).trans h5)).symm
    · rintro rfl
      exact ⟨z, rfl, hz, rfl⟩

/-- The element that generates `K` with its square. -/
lemma zeta_mem : (c * b) ^ (m : ℤ) ∈ Ker b c m := T.ker_iff.2 ⟨1, by rw [mul_one]⟩

lemma zeta_ne : (c * b) ^ (m : ℤ) ≠ 1 := fun h => by
  obtain ⟨l, hl⟩ := pow_eq2 T.dvd2 (u := 1) (s := m) (t := 0) (by rw [h, zpow_zero])
  have m1 : (0 : ℤ) < m := by exact_mod_cast T.O.pos
  have h5 : (m : ℤ) * 1 = m * (2 * l) := by linarith
  have := mul_left_cancel₀ m1.ne' h5
  omega

lemma two_ne' : (c * b) ^ (m : ℤ) ∉ Ker b c (2 * m) := fun h => by
  obtain ⟨i, hi⟩ := T.ker_iff.1 h
  obtain ⟨l, hl⟩ := pow_eq2 T.dvd2 (u := 1) (s := m) (t := ((2 * m : ℕ) : ℤ) * i) (by rw [← hi])
  have m1 : (0 : ℤ) < m := by exact_mod_cast T.O.pos
  push_cast at hl
  have h5 : (m : ℤ) * 1 = m * (2 * l + 2 * i) := by linarith
  have := mul_left_cancel₀ m1.ne' h5
  omega

lemma zeta_pt (z : G) : (((c * b) ^ (m : ℤ) * z : G) : G ⧸ D) = z := T.pt_ker T.O T.zeta_mem z

/-- Two elements of a nice point are on one vertex, or one and the translate of the other are. -/
lemma two_v [Finite G] {u z : G} (hz : Nice a b c D m col z) (h : (u : G ⧸ D) = z) :
    Quotient.mk T.setd u = Quotient.mk T.setd z ∨
      Quotient.mk T.setd ((c * b) ^ (m : ℤ) * u) = Quotient.mk T.setd z := by
  rcases hz with hz | ⟨x, B, h1⟩
  · exact Or.inl (T.rel_iff.2 ⟨1, one_mem _, by rw [one_mul]; exact (hz.reach T.I T.h0 T.H.D_eq h.symm).symm⟩)
  · obtain ⟨ε, he, h2⟩ := T.band_arc h1
    obtain ⟨ε', he', h3⟩ := T.band_arc (x := x) (z := u) (by rw [h]; exact h1)
    by_cases h4 : ε' = ε
    · exact Or.inl (T.rel_iff.2 ((T.arc_iff B he' he h3 h2).2 h4))
    · exact Or.inr (T.rel_iff.2 ((T.arc_iff B (by omega) he (T.sh1 he' h3) h2).2 (by omega)))

/-- On a band the translate is on the other vertex. -/
lemma two_ne [Finite G] {u : G} (h : BandPt a b c D m col (u : G ⧸ D)) :
    Quotient.mk T.setd ((c * b) ^ (m : ℤ) * u) ≠ Quotient.mk T.setd u := fun h' => by
  obtain ⟨x, B, h1⟩ := h
  obtain ⟨ε, he, h2⟩ := T.band_arc h1
  have := (T.arc_iff B (by omega) he (T.sh1 he h2) h2).1 (T.rel_iff.1 h')
  omega

/-- Translation is a permutation of the vertices. -/
lemma zeta_iff {x y : G} : Quotient.mk T.setd ((c * b) ^ (m : ℤ) * x) = Quotient.mk T.setd ((c * b) ^ (m : ℤ) * y) ↔
    Quotient.mk T.setd x = Quotient.mk T.setd y := by
  have key : ∀ ζ ∈ Ker b c m, ∀ x y, Quotient.mk T.setd x = Quotient.mk T.setd y →
      Quotient.mk T.setd (ζ * x) = Quotient.mk T.setd (ζ * y) := by
    intro ζ hζ x y h
    obtain ⟨κ, hκ, h1⟩ := T.rel_iff.1 h
    refine T.rel_iff.2 ⟨ζ * κ * ζ⁻¹, T.O2.normal.conj_mem _ hκ _, ?_⟩
    have := reach_mul (T.inv ζ hζ) h1
    rwa [show ζ * κ * ζ⁻¹ * (ζ * x) = ζ * (κ * x) by group]
  refine ⟨fun h => ?_, key _ T.zeta_mem _ _⟩
  have := key _ (inv_mem T.zeta_mem) _ _ h
  rwa [inv_mul_cancel_left, inv_mul_cancel_left] at this

end Ctx

end EvenSparse
