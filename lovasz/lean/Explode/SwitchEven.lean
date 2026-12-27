import Explode.Switch

/-! The cycles of the exploded 2-factor when `D ∩ aDa` has even order: two on each pair of neighbours
of `D`, exchanged by the left multiplication by `ζ`. -/

namespace Explode

universe u

open Finset HardCase TheoremD
open HardCase.Pts (cod cr cod_smul smul_mk)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {n : ℕ}
  (R : Rots a b c D n) (he : Even (orderOf ((c * b) ^ n)))

/-- the squares in `D ∩ aDa` -/
def InN (b c : G) (n : ℕ) (x : G) : Prop := x ∈ Subgroup.zpowers ((c * b) ^ n * (c * b) ^ n)

/-- one half of the segments of `D` -/
def EE (b c : G) (n : ℕ) (h : G) : Prop :=
  ∃ k, InN b c n k ∧ ∃ i < n, h = k * (c * b) ^ i ∨ h = k * (c * b) ^ i * c

include H R

lemma InN.inK {k : G} (hk : InN b c n k) : InK a D k := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
  have hz := InK.mul H.a2 (zeta_inK H R) (zeta_inK H R)
  refine ⟨D.zpow_mem hz.1 _, ?_⟩
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have : a * ((c * b) ^ n * (c * b) ^ n) ^ j * a⁻¹ = (a * ((c * b) ^ n * (c * b) ^ n) * a⁻¹) ^ j :=
    conj_zpow.symm
  rw [ia] at this
  rw [this]; exact D.zpow_mem hz.2 _

lemma sq_inN [Finite G] {k : G} (hk : InK a D k) : InN b c n (k * k) := by
  obtain ⟨t, rfl⟩ := K_pow H R hk
  refine Subgroup.mem_zpowers_iff.2 ⟨t, ?_⟩
  rw [zpow_natCast, (Commute.refl _).mul_pow]

lemma InN.conj [Finite G] {k : G} (hk : InN b c n k) : InN b c n (a * k * a) := by
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have h1 : a * ((c * b) ^ n * (c * b) ^ n) ^ j * a⁻¹ = (a * ((c * b) ^ n * (c * b) ^ n) * a⁻¹) ^ j :=
    conj_zpow.symm
  have h2 : a * ((c * b) ^ n * (c * b) ^ n) * a⁻¹ = (a * (c * b) ^ n * a) * (a * (c * b) ^ n * a) := by
    rw [ia]; simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul]
  rw [h2, ia] at h1
  rw [h1]
  exact Subgroup.zpow_mem _ (sq_inN H R (InK.conj H.a2 (zeta_inK H R))) _

lemma conj_iff [Finite G] {k : G} : InN b c n (a * k * a) ↔ InN b c n k := by
  refine ⟨fun h => ?_, InN.conj H R⟩
  have := InN.conj H R h
  rwa [show a * (a * k * a) * a = k by
    simp only [mul_assoc, H.a2, ← mul_assoc a a, one_mul, mul_one]] at this

omit H R in
lemma InN.inv {k : G} (hk : InN b c n k) : InN b c n k⁻¹ := Subgroup.inv_mem _ hk

omit H R in
lemma inv_iff {k : G} : InN b c n k⁻¹ ↔ InN b c n k := Subgroup.inv_mem_iff _

omit H R in
include he in
lemma zeta_notN : ¬ InN b c n ((c * b) ^ n) := by
  intro h
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 h
  set ζ := (c * b) ^ n
  have h1 : ζ ^ (2 * j - 1) = 1 := by
    rw [zpow_sub, zpow_mul, zpow_one, show ζ ^ (2 : ℤ) = ζ * ζ from zpow_two ζ, hj, mul_inv_cancel]
  have h2 := orderOf_dvd_iff_zpow_eq_one.2 h1
  obtain ⟨r, hr⟩ := he
  obtain ⟨s, hs⟩ := h2
  rw [hr] at hs
  push_cast at hs
  have : 2 * j - 1 = 2 * (r * s) := by rw [hs]; ring
  omega

/-- `D ∩ aDa` is the squares and `ζ` times the squares. -/
lemma N_or [Finite G] {k : G} (hk : InK a D k) : InN b c n k ∨ InN b c n (k * ((c * b) ^ n)⁻¹) := by
  obtain ⟨t, rfl⟩ := K_pow H R hk
  set ζ := (c * b) ^ n with hζ
  rcases Nat.even_or_odd t with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · left
    rw [pow_add, ← (Commute.refl ζ).mul_pow]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  · right
    rw [pow_succ, mul_inv_cancel_right, pow_mul, pow_two]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

include he in
lemma mul_zeta_notN {k : G} (hk : InN b c n k) : ¬ InN b c n (k * (c * b) ^ n) := fun h =>
  zeta_notN he ((Subgroup.mul_mem_cancel_left _ hk).1 h)

lemma EE.memD {h : G} (hh : EE b c n h) : h ∈ D := by
  obtain ⟨k, hk, i, -, rfl | rfl⟩ := hh
  · exact D.mul_mem (InN.inK H R hk).1 (D.pow_mem (D.mul_mem H.c_mem H.b_mem) _)
  · exact D.mul_mem (D.mul_mem (InN.inK H R hk).1 (D.pow_mem (D.mul_mem H.c_mem H.b_mem) _)) H.c_mem

omit R in
lemma EE.mul_c {h : G} (hh : EE b c n h) : EE b c n (h * c) := by
  obtain ⟨k, hk, i, hi, rfl | rfl⟩ := hh
  · exact ⟨k, hk, i, hi, Or.inr rfl⟩
  · exact ⟨k, hk, i, hi, Or.inl (by rw [mul_assoc, H.c2, mul_one])⟩

omit R in
include R in
lemma EE.mul_b {h : G} (hh : EE b c n h) (h1 : ¬ InK a D h) (h2 : ¬ InK a D (h * b)) :
    EE b c n (h * b) := by
  obtain ⟨k, hk, i, hi, rfl | rfl⟩ := hh
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact absurd (by simpa using InN.inK H R hk) h1
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h0
      refine ⟨k, hk, 0 + j, by omega, Or.inr ?_⟩
      rw [pow_succ]; simp only [mul_assoc, H.b2, mul_one]
  · have e : k * (c * b) ^ i * c * b = k * (c * b) ^ (i + 1) := by
      rw [pow_succ]; simp only [mul_assoc]
    rcases Nat.lt_or_ge (i + 1) n with h3 | h3
    · exact ⟨k, hk, i + 1, h3, Or.inl e⟩
    · obtain rfl : i + 1 = n := by omega
      rw [e] at h2
      exact absurd (InK.mul H.a2 (InN.inK H R hk) (zeta_inK H R)) h2

include xb xc

omit H in
lemma chi_K {k : G} (hk : InK a D k) : χ k = 1 := by
  obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (R.rot k hk.1 hk.2)
  simp [xb, xc]

lemma EE_K {k : G} (hk : InK a D k) : EE b c n k ↔ InN b c n k := by
  constructor
  · rintro ⟨k', hk', i, hi, h | h⟩
    · have h1 := InK.mul H.a2 (InK.inv H.a2 (InN.inK H R hk')) hk
      rw [h, inv_mul_cancel_left] at h1
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [h]; simpa using hk'
      · exact absurd h1.2 (R.least i h0 hi)
    · have h1 := chi_K xb xc R hk
      rw [h, map_mul, map_mul, chi_K xb xc R (InN.inK H R hk'), map_pow, map_mul, xb, xc] at h1
      simp at h1
  · intro h
    exact ⟨k, h, 0, R.pos, Or.inl (by simp)⟩

include he in
lemma EE_Kb [Finite G] {k : G} (hk : InK a D k) : EE b c n (k * b) ↔ ¬ InN b c n k := by
  constructor
  · rintro ⟨k', hk', i, hi, h | h⟩ h2
    · have h1 : χ (k * b) = -1 := by rw [map_mul, chi_K xb xc R hk, xb, one_mul]
      rw [h, map_mul, chi_K xb xc R (InN.inK H R hk'), map_pow, map_mul, xb, xc] at h1
      simp at h1
    · have e : k = k' * (c * b) ^ (i + 1) := by
        have : k * b * b = k' * (c * b) ^ i * c * b := by rw [h]
        rw [mul_assoc, H.b2, mul_one] at this
        rw [this, pow_succ]; simp only [mul_assoc]
      have h3 := InK.mul H.a2 (InK.inv H.a2 (InN.inK H R hk')) hk
      rw [e, inv_mul_cancel_left] at h3
      rcases Nat.lt_or_ge (i + 1) n with h4 | h4
      · exact R.least _ (by omega) h4 h3.2
      · obtain rfl : i + 1 = n := by omega
        rw [e] at h2
        exact mul_zeta_notN H R he hk' h2
  · intro h
    have h1 := (N_or H R hk).resolve_left h
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt R.pos
    refine ⟨_, h1, j, by omega, Or.inr ?_⟩
    have e : (c * b) ^ n = (c * b) ^ j * c * b := by
      rw [hj, zero_add, pow_succ]; simp only [mul_assoc]
    have e2 : k = k * ((c * b) ^ n)⁻¹ * ((c * b) ^ j * c * b) := by rw [← e, inv_mul_cancel_right]
    calc k * b = k * ((c * b) ^ n)⁻¹ * ((c * b) ^ j * c * b) * b := by rw [← e2]
      _ = _ := by simp only [mul_assoc, H.b2, mul_one]

omit H R xb xc in
/-- One of the two cycles on the pair `xaD, xbaD`. -/
def CC (a b c : G) (n : ℕ) (x g : G) : Prop :=
  (∃ h, EE b c n h ∧ g = x * a * h) ∨ (∃ h, EE b c n h ∧ g = x * b * a * h) ∨
    ∃ k, InN b c n k ∧ (g = x * k ∨ g = x * k * b)

omit xb xc in
lemma CC.symm {x g : G} (h : CC a b c n x g) : CC a b c n (x * b) g := by
  rcases h with ⟨h, h1, rfl⟩ | h | ⟨k, h1, h2⟩
  · exact Or.inr (Or.inl ⟨h, h1, by rw [H.bb]⟩)
  · exact Or.inl h
  · have h3 := b_inv H R (InN.inK H R h1)
    refine Or.inr (Or.inr ⟨k⁻¹, h1.inv, ?_⟩)
    rw [← h3]
    rcases h2 with rfl | rfl
    · right; simp only [mul_assoc, H.b2, ← mul_assoc b b, one_mul, mul_one]
    · left; simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul]

omit xb xc R in
/-- the hexagon relation used by `cross₂` -/
lemma hexrel {x k : G} (h : b * (a * k * a) * b = (a * k * a)⁻¹) :
    x * a * (k * b) * a = x * b * a * (k⁻¹ * b) := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have e3 : (a * k * a) * b = b * (a * k⁻¹ * a) := by
    have : b * (b * (a * k * a) * b) = b * (a * k * a)⁻¹ := by rw [h]
    rw [← mul_assoc, ← mul_assoc, H.b2, one_mul] at this
    rw [this, mul_inv_rev, mul_inv_rev, ia]; simp only [mul_assoc]
  have e4 : x * a * (k * b) * a = x * ((a * k * a) * b) * (b * a * b * a) := by
    have : a * b * (b * a * b * a) = b * a := by
      simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul, ← mul_assoc a a, H.a2]
    calc _ = x * a * k * (b * a) := by simp only [mul_assoc]
      _ = x * a * k * (a * b * (b * a * b * a)) := by rw [this]
      _ = _ := by simp only [mul_assoc]
  have e5 : b * a * b * a = a * b := by
    rw [← H.braid, mul_assoc, H.a2, mul_one]
  rw [e4, e3, e5]
  simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul]

include he in
/-- `CC` is closed under the edges at the first point. -/
lemma CC_step [Finite G] {x h g : G} (hx : x ∈ D) (hh : EE b c n h)
    (hadj : (fac a b c (ex a b c D)).Adj (x * a * h) g) : CC a b c n x g := by
  obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff hadj
  have hD := EE.memD H R hh
  have hx1 := xa_notMem H hx hD
  rw [ex, ite_eq_right hx1] at h1
  rcases hs with rfl | rfl | rfl
  · split_ifs at h1 with h3
    · rcases (toggled H R hx hD).1 h3 with h4 | h4
      · refine Or.inr (Or.inr ⟨s * h * s, InN.conj H R ((EE_K H xb xc R h4).1 hh), Or.inl ?_⟩)
        simp only [mul_assoc]
      · have e : h = h * b * b := (H.bb h).symm
        have h5 : ¬ InN b c n (h * b) := (EE_Kb H xb xc R he h4).1 (by rwa [← e])
        refine Or.inr (Or.inl ⟨(h * b)⁻¹ * b, (EE_Kb H xb xc R he (InK.inv H.a2 h4)).2
          fun h => h5 (inv_iff.1 h), ?_⟩)
        rw [← hexrel H (b_inv H R (InK.conj H.a2 h4)), ← e]
    · exact absurd rfl h1
  · split_ifs at h1 with h3
    · exact absurd rfl h1
    · rw [toggled H R hx hD, not_or] at h3
      exact Or.inl ⟨h * s, EE.mul_b H R hh h3.1 h3.2, by rw [mul_assoc (x * a)]⟩
  · exact Or.inl ⟨h * s, EE.mul_c H hh, by rw [mul_assoc (x * a)]⟩

include he in
lemma CC_adj [Finite G] {x g g' : G} (hx : x ∈ D) (hg : CC a b c n x g)
    (hadj : (fac a b c (ex a b c D)).Adj g g') : CC a b c n x g' := by
  have hxb := D.mul_mem hx H.b_mem
  rcases hg with ⟨h, h1, rfl⟩ | ⟨h, h1, rfl⟩ | ⟨k, h1, h2⟩
  · exact CC_step H xb xc R he hx h1 hadj
  · have := CC.symm H R (CC_step H xb xc R he hxb h1 hadj)
    rwa [H.bb] at this
  · obtain ⟨s, hs, rfl, h3, -⟩ := Invs.adj_iff hadj
    have hk := InN.inK H R h1
    have hgD : g ∈ D := by
      rcases h2 with rfl | rfl
      exacts [D.mul_mem hx hk.1, D.mul_mem (D.mul_mem hx hk.1) H.b_mem]
    rw [ex, ite_eq_left hgD] at h3
    rcases hs with rfl | rfl | rfl
    · have h4 := h1.conj H R
      have key : ∀ k, InN b c n k → ∃ h, EE b c n h ∧ x * k * s = x * s * h := fun k hk =>
        ⟨s * k * s, (EE_K H xb xc R (InN.inK H R (hk.conj H R))).2 (hk.conj H R), by
          simp only [mul_assoc, ← mul_assoc s s, H.a2, one_mul]⟩
      rcases h2 with rfl | rfl
      · exact Or.inl (key k h1)
      · right; left
        have h5 := h1.inv.conj H R
        refine ⟨_, (EE_K H xb xc R (InN.inK H R h5)).2 h5, ?_⟩
        rw [← b_inv H R hk]
        simp only [mul_assoc, ← mul_assoc s s, H.a2, one_mul, ← mul_assoc b b, H.b2]
    · rcases h2 with rfl | rfl
      · exact Or.inr (Or.inr ⟨k, h1, Or.inr rfl⟩)
      · exact Or.inr (Or.inr ⟨k, h1, Or.inl (H.bb _)⟩)
    · exact absurd rfl h3

include he in
/-- The two cycles are different. -/
lemma two_cycles [Finite G] {x k : G} (hx : x ∈ D) (hk : InK a D k) (h : Re a b c D (x * a) (x * a * k)) :
    InN b c n k := by
  have h0 : CC a b c n x (x * a) := Or.inl ⟨1, ⟨1, Subgroup.one_mem _, 0, R.pos, Or.inl (by simp)⟩,
    by rw [mul_one]⟩
  have key : ∀ g g', (fac a b c (ex a b c D)).Walk g g' → CC a b c n x g → CC a b c n x g' := by
    intro g g' p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun h1 => ih (CC_adj H xb xc R he hx h1 h)
  obtain ⟨p⟩ := h
  rcases key _ _ p h0 with ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨k', h1, h2⟩
  · rw [mul_left_cancel h2]at hk ⊢
    exact (EE_K H xb xc R hk).1 h1
  · exfalso
    have h3 : Pr a b D (x * a : G) (x * b * a : G) := ⟨x, hx, rfl, rfl⟩
    refine (h3.ne H).1 ?_
    rw [← QuotientGroup.mk_mul_of_mem (x * a) hk.1, h2, QuotientGroup.mk_mul_of_mem _ (EE.memD H R h1)]
  · exfalso
    refine xa_notMem H hx hk.1 ?_
    have h3 := D.mul_mem hx (InN.inK H R h1).1
    rcases h2 with h2 | h2 <;> rw [h2]
    exacts [h3, D.mul_mem h3 H.b_mem]

omit xb xc in
/-- `D ∩ aDa` is normal. -/
lemma K_normal {k : G} (hk : InK a D k) (g : G) : InK a D (g⁻¹ * k * g) := by
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.gen]; exact Subgroup.mem_top _
  have hs : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left H.a2, inv_eq_of_mul_eq_one_left H.b2,
      inv_eq_of_mul_eq_one_left H.c2]
  have st : ∀ y ∈ ({a, b, c} : Set G), ∀ k, InK a D k → InK a D (y⁻¹ * k * y) := by
    intro y hy k hk
    rw [hs y hy]
    rcases hy with rfl | rfl | rfl
    · exact InK.conj H.a2 hk
    · rw [b_inv H R hk]; exact InK.inv H.a2 hk
    · obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (R.rot k hk.1 hk.2)
      have e : y * k * y = k⁻¹ := by
        have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left H.c2
        have h1 : y * (y * b) ^ l * y⁻¹ = (y * (y * b) * y⁻¹) ^ l := conj_zpow.symm
        rw [iy] at h1
        rw [← hl, h1, ← inv_zpow, mul_inv_rev, iy, inv_eq_of_mul_eq_one_left H.b2, ← mul_assoc, H.c2,
          one_mul]
      rw [e]; exact InK.inv H.a2 hk
  have key : ∀ g ∈ Subgroup.closure ({a, b, c} : Set G), ∀ k, InK a D k → InK a D (g⁻¹ * k * g) := by
    intro g hg
    induction hg using Subgroup.closure_induction_right with
    | one => intro k hk; simpa using hk
    | mul_right g hg y hy ih =>
      intro k hk
      have := st y hy _ (ih k hk)
      rwa [show (g * y)⁻¹ * k * (g * y) = y⁻¹ * (g⁻¹ * k * g) * y by group]
    | mul_inv_cancel g hg y hy ih =>
      intro k hk
      have := st y hy _ (ih k hk)
      rw [hs y hy]
      rwa [show (g * y)⁻¹ * k * (g * y) = y⁻¹ * (g⁻¹ * k * g) * y by group]
  exact key g hg k hk

omit xb xc in
/-- `D ∩ aDa` fixes all points. -/
lemma K_smul {k : G} (hk : InK a D k) (p : G ⧸ D) : k • p = p := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  rw [smul_mk]
  refine (QuotientGroup.eq.2 ?_).symm
  have := (K_normal H R hk g).1
  rwa [← mul_assoc]

omit xb xc in
lemma K_tri {k : G} (hk : InK a D k) (g : G) : tri a b D (k * g) = tri a b D g := by
  have h : ∀ y : G, ((k * y : G) : G ⧸ D) = y := fun y => K_smul H R hk y
  simp only [tri, mul_assoc, h]

omit xb xc in
lemma K_rep {k : G} (hk : InK a D k) (g : G) : rep a D (k * g) = rep a D g := by
  have h : ∀ y : G, ((k * y : G) : G ⧸ D) = y := fun y => K_smul H R hk y
  unfold rep
  simp only [D.mul_mem_cancel_left hk.1, mul_assoc, h]

omit xb xc in
include I in
/-- Left multiplication by `D ∩ aDa` respects the cycles. -/
lemma K_reach {k : G} (hk : InK a D k) {g g' : G} (h : Re a b c D g g') : Re a b c D (k * g) (k * g') := by
  have hex : ∀ g, ex a b c D (k * g) = ex a b c D g := fun g => by
    unfold ex; rw [K_tri H R hk]; simp only [D.mul_mem_cancel_left hk.1]
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons u v w h _ ih =>
    obtain ⟨s, hs, rfl, h1, -⟩ := Invs.adj_iff h
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [← mul_assoc]
    exact (I.adj (ex_valid H) hs _ (by rw [hex]; exact h1)).reachable

omit xb xc in
/-- `D` acts on the powers of `ζ` by `±1`. -/
lemma conj_D {k x : G} (hk : InK a D k) (hx : x ∈ D) : x⁻¹ * k * x = k ∨ x⁻¹ * k * x = k⁻¹ := by
  have hcc : ∀ k, InK a D k → c * k * c = k⁻¹ := fun k hk => by
    have h1 : k * (c * b) = (c * b) * k := by
      obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (R.rot k hk.1 hk.2)
      exact ((Commute.refl (c * b)).zpow_left l).eq
    have h2 := b_inv H R hk
    calc c * k * c = c * k * (c * b) * b := by simp only [mul_assoc, H.b2, mul_one]
      _ = c * (k * (c * b)) * b := by simp only [mul_assoc]
      _ = c * ((c * b) * k) * b := by rw [h1]
      _ = b * k * b := by simp only [← mul_assoc, H.c2, one_mul]
      _ = _ := h2
  have hs : ∀ y ∈ ({b, c} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left H.b2, inv_eq_of_mul_eq_one_left H.c2]
  have st : ∀ y ∈ ({b, c} : Set G), ∀ k, InK a D k → y⁻¹ * k * y = k⁻¹ := by
    intro y hy k hk
    rw [hs y hy]
    rcases hy with rfl | rfl
    exacts [b_inv H R hk, hcc k hk]
  have st2 : ∀ g y, y ∈ ({b, c} : Set G) → (g⁻¹ * k * g = k ∨ g⁻¹ * k * g = k⁻¹) →
      ((g * y)⁻¹ * k * (g * y) = k ∨ (g * y)⁻¹ * k * (g * y) = k⁻¹) := by
    intro g y hy ih
    rw [show (g * y)⁻¹ * k * (g * y) = y⁻¹ * (g⁻¹ * k * g) * y by group]
    rcases ih with ih | ih
    · rw [ih, st y hy k hk]; exact Or.inr rfl
    · rw [ih, st y hy _ (InK.inv H.a2 hk), inv_inv]; exact Or.inl rfl
  rw [H.D_eq] at hx
  induction hx using Subgroup.closure_induction_right with
  | one => left; simp
  | mul_right g hg y hy ih => exact st2 g y hy ih
  | mul_inv_cancel g hg y hy ih => rw [hs y hy]; exact st2 g y hy ih

include I in
/-- A square in `D ∩ aDa` does not change the cycle. -/
lemma N_reach [Finite G] {x k k' : G} (hx : x ∈ D) (hk : InK a D k) (hk' : InN b c n k') :
    Re a b c D (x * a * k) (x * a * (k * k')) := by
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers.2 hk' : k' ∈ Submonoid.powers _)
  beta_reduce at hi
  rw [← hi]; exact (even_pow H I xb xc R hx hk i).2

include I in
/-- Every element over the pair is on one of the two cycles. -/
lemma pair_reach [Fintype G] {x g : G} (hx : x ∈ D) (hg : rep a D g = (x * a : G) ∨ rep a D g = (x * b * a : G)) :
    Re a b c D (x * a) g ∨ Re a b c D (x * a * (c * b) ^ n) g := by
  have hz := zeta_inK H R
  -- by the class modulo squares
  have h0 : ∀ k, InK a D k → Re a b c D (x * a) (x * a * k) ∨ Re a b c D (x * a * (c * b) ^ n) (x * a * k) := by
    intro k hk
    rcases N_or H R hk with h | h
    · left
      have := N_reach H I xb xc R hx (one_inK H) h
      rwa [mul_one, one_mul] at this
    · right
      have := N_reach H I xb xc R hx hz h
      rwa [← commK R (InN.inK H R h) hz, inv_mul_cancel_right] at this
  have h1 : ∀ z ∈ D, ∀ g : G, rep a D g = (z * a : G) → ∃ k, InK a D k ∧ Re a b c D g (z * a * k) := by
    intro z hz g hg
    have h1 : ∀ g : G, (g : G ⧸ D) = ((z * a : G) : G ⧸ D) → ∃ k, InK a D k ∧ Re a b c D g (z * a * k) := by
      intro g hg
      have h2 := nbr_end H I xb xc R hz (QuotientGroup.eq.1 hg.symm)
      rwa [mul_inv_cancel_left] at h2
    unfold rep at hg
    split_ifs at hg with h
    · obtain ⟨k, hk, h2⟩ := h1 _ hg
      exact ⟨k, hk, (step_a H I ((one_mem_tri H).2 (Or.inl h))).trans h2⟩
    · exact h1 g hg
  rcases hg with hg | hg
  · obtain ⟨k, hk, h2⟩ := h1 x hx g hg
    exact (h0 k hk).imp (fun h => h.trans h2.symm) fun h => h.trans h2.symm
  · obtain ⟨k, hk, h2⟩ := h1 _ (D.mul_mem hx H.b_mem) g hg
    have h3 := cross₁ H I R hx (InK.inv H.a2 hk)
    rw [inv_inv] at h3
    exact (h0 _ (InK.inv H.a2 hk)).imp (fun h => (h.trans h3).trans h2.symm)
      fun h => (h.trans h3).trans h2.symm

include I he in
/-- `ζ` exchanges the two cycles. -/
lemma swap [Fintype G] {x g : G} (hx : x ∈ D) (hg : rep a D g = (x * a : G) ∨ rep a D g = (x * b * a : G)) :
    ¬ Re a b c D g ((c * b) ^ n * g) := by
  set ζ := (c * b) ^ n with hζ
  have hz : InK a D ζ := zeta_inK H R
  have hzN : ¬ InN b c n ζ := zeta_notN he
  -- `ζ x a = x a κ`
  obtain ⟨κ, hκ, hκN, hm⟩ : ∃ κ, InK a D κ ∧ ¬ InN b c n κ ∧ ζ * (x * a) = x * a * κ := by
    have h1 := K_normal H R hz x
    refine ⟨_, InK.conj H.a2 h1, ?_, by
      simp only [mul_assoc, ← mul_assoc a a, H.a2, one_mul, mul_inv_cancel_left]⟩
    rw [conj_iff H R]
    rcases conj_D H R hz hx with h | h <;> rw [h]
    · exact hzN
    · rwa [inv_iff]
  have h1 := (N_or H R hκ).resolve_left hκN
  intro h
  rcases pair_reach H I xb xc R hx hg with h2 | h2
  · -- `g ~ xa`
    have h3 := (h2.trans h).trans (K_reach H I R hz h2).symm
    rw [hm] at h3
    exact hκN (two_cycles H xb xc R he hx hκ h3)
  · have h3 := (h2.trans h).trans (K_reach H I R hz h2).symm
    have e : ζ * (x * a * ζ) = x * a * (κ * ζ) := by rw [← mul_assoc, hm, mul_assoc]
    have h5 : InN b c n (κ * ζ) := by
      have h6 := Subgroup.mul_mem _ h1 (sq_inN H R hz)
      rwa [← mul_assoc, inv_mul_cancel_right] at h6
    rw [e] at h3
    have h7 := N_reach H I xb xc R hx (one_inK H) h5
    rw [mul_one, one_mul] at h7
    exact hzN (two_cycles H xb xc R he hx hz (h7.trans h3.symm))

include I he in
/-- Over a neighbour of `D` there are two cycles, those of `g` and `ζg`. -/
lemma cycles_pair [Fintype G] {g g' : G} (hp : ∃ q, Pr a b D (rep a D g) q) (h : vv H g = vv H g') :
    ¬ Re a b c D g ((c * b) ^ n * g) ∧ (Re a b c D g g' ∨ Re a b c D ((c * b) ^ n * g) g') := by
  have hK := bnorm H R
  obtain ⟨q, x, hx, h1, rfl⟩ := hp
  have h2 := swap H I xb xc R he hx (Or.inl h1)
  refine ⟨h2, ?_⟩
  rw [vv_eq H hK] at h
  have h3 : rep a D g' = (x * a : G) ∨ rep a D g' = (x * b * a : G) := by
    rw [← h1]; exact h.imp_right fun h => h.unique H hK ⟨x, hx, h1, rfl⟩
  have h4 := pair_reach H I xb xc R hx (Or.inl h1)
  have h5 := pair_reach H I xb xc R hx (g := (c * b) ^ n * g) (Or.inl (by rw [K_rep H R (zeta_inK H R), h1]))
  have h6 := pair_reach H I xb xc R hx h3
  have tr : ∀ {u v w : G}, Re a b c D u v → Re a b c D u w → Re a b c D v w :=
    fun h h' => h.symm.trans h'
  rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;>
    first
    | exact absurd (tr h4 h5) h2
    | exact Or.inl (tr h4 h6)
    | exact Or.inr (tr h5 h6)

end

end Explode
