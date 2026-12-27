import HardCase.CorollaryL
import HardCase.ShortWords
import HardCase.LoopParity

/-! The Proposition and the Corollary of section 4 of `lovasz/LOOP.md`: a loop `(abac)ᵏ` that is
placed as well as possible, with `|bc|` odd, leaves one component outside, or two even ones. -/

namespace HardCase

universe u

open TheoremD hiding Good Good.const Good.connected
open Classical

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ} {D : Subgroup G} {Z : Finset (G ⧸ D)}

/-- The loop. `T = ⟨t⟩`, `t = abac`; the points `xᵢ, yᵢ` are `τD, τaD` for `τ ∈ T`, all different, and two of
them share an `⟨a, b⟩`-coset only along the loop. -/
structure LoopX (a b c : G) (χ : G →* ℤˣ) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop where
  P : Par a b c χ
  D_eq : D = Subgroup.closure {b, c}
  x1 : ∀ τ ∈ Subgroup.zpowers (turn a b c), τ ∈ D → τ = 1
  x2 : ∀ τ ∈ Subgroup.zpowers (turn a b c), a * τ * a ∈ D → τ = 1
  x3 : ∀ τ ∈ Subgroup.zpowers (turn a b c), τ * a ∉ D
  mz : ∀ g : G, (g : G ⧸ D) ∈ Z ↔ ∃ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∈ D ∨
    a * (τ⁻¹ * g) ∈ D
  ring : ∀ g, (∃ p ∈ tri a b D g, ∃ q ∈ tri a b D g, p ≠ q ∧ p ∈ Z ∧ q ∈ Z) →
    ∃ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∈ Subgroup.closure {a, b}

/-- What the proof of the Proposition uses about the loop. The last condition only for the points `xᵢ`. -/
structure FlatX (a b c : G) (χ : G →* ℤˣ) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop extends LoopX a b c χ D Z where
  f1 : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∀ x ∈ Subgroup.closure {a, c},
    ((τ * x : G) : G ⧸ D) ∈ Z →
      x = 1 ∨ x = c ∨ x = a ∨ x = a * c ∨ x = c * a ∨ x = c * a * c
  f2 : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∀ x ∈ Subgroup.closure {a, c},
    ((τ * b * x : G) : G ⧸ D) ∈ Z → x = 1 ∨ x = c ∨ x = a ∨ x = a * c
  f3x : ∀ g, (∃ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∈ D) →
    (∀ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∉ Subgroup.closure {a, c}) →
    (∀ τ ∈ Subgroup.zpowers (turn a b c), (τ * b)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    ∀ x ∈ Subgroup.closure {a, c}, (g : G ⧸ D) ∈ Z → ((g * x : G) : G ⧸ D) ∈ Z → x = 1 ∨ x = c

/-- The same with the last condition also for the points `yᵢ`. -/
structure Flat (a b c : G) (χ : G →* ℤˣ) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop extends FlatX a b c χ D Z where
  f3 : ∀ g, (∀ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∉ Subgroup.closure {a, c}) →
    (∀ τ ∈ Subgroup.zpowers (turn a b c), (τ * b)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    ∀ x ∈ Subgroup.closure {a, c}, (g : G ⧸ D) ∈ Z → ((g * x : G) : G ⧸ D) ∈ Z → x = 1 ∨ x = c

/-- Two points outside `Z` in one component. -/
def Rel (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (p q : G ⧸ D) : Prop :=
  ∃ (hp : p ∉ Z) (hq : q ∉ Z), (outGraph a b D Z).Reachable ⟨p, hp⟩ ⟨q, hq⟩

namespace Rel
variable {p q r : G ⧸ D}
lemma refl (h : p ∉ Z) : Rel a b D Z p p := ⟨h, h, .refl _⟩
lemma symm (h : Rel a b D Z p q) : Rel a b D Z q p := ⟨h.2.1, h.1, h.2.2.symm⟩
lemma trans (h : Rel a b D Z p q) (h' : Rel a b D Z q r) : Rel a b D Z p r :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
lemma of_tri {g : G} (hp : p ∉ Z) (hq : q ∉ Z) (h1 : p ∈ tri a b D g) (h2 : q ∈ tri a b D g) :
    Rel a b D Z p q := by
  refine ⟨hp, hq, ?_⟩
  by_cases h : p = q
  · subst h; exact .refl _
  · exact SimpleGraph.Adj.reachable ⟨fun h' => h (congrArg Subtype.val h'), g, h1, h2⟩
end Rel

namespace LoopX
variable (H : LoopX a b c χ D Z)
include H

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- the elements of the ring hexagons -/
def Ring (a b c g : G) : Prop :=
  ∃ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∈ Subgroup.closure {a, b}

lemma bD : b ∈ D := H.D_eq ▸ Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := H.D_eq ▸ Subgroup.subset_closure (by simp)
omit H in
lemma tT : turn a b c ∈ T0 := Subgroup.mem_zpowers _

lemma ring_mul {g x : G} (hx : x = a ∨ x = b) : Ring a b c (g * x) ↔ Ring a b c g := by
  have h : x ∈ Subgroup.closure ({a, b} : Set G) :=
    Subgroup.subset_closure (by rcases hx with rfl | rfl <;> simp)
  unfold Ring
  simp only [← mul_assoc]
  exact exists_congr fun τ => and_congr_right fun _ => Subgroup.mul_mem_cancel_right _ h

lemma t_c : turn a b c * c = a * b * a := by simp [turn, mul_assoc, H.P.I.c2]
lemma t_cb : turn a b c * (c * b) = b * a := by
  rw [← mul_assoc, H.t_c, H.P.braid, mul_assoc, H.P.I.b2, mul_one]
lemma t_ca : turn a b c * (c * a) = a * b := by
  rw [← mul_assoc, H.t_c, mul_assoc, H.P.I.a2, mul_one]

/-- the six elements of `⟨a, b⟩` -/
lemma six {x : G} (h : x ∈ Subgroup.closure ({a, b} : Set G)) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨ x = a * b * a := by
  have ha : ∀ x, (x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨ x = a * b * a) →
      (x * a = 1 ∨ x * a = a ∨ x * a = b ∨ x * a = a * b ∨ x * a = b * a ∨ x * a = a * b * a) := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp [H.P.I.a2]
    · simp
    · simp
    · simp [mul_assoc, H.P.I.a2]
    · simp [mul_assoc, H.P.I.a2]
  have hb : ∀ x, (x = 1 ∨ x = a ∨ x = b ∨ x = a * b ∨ x = b * a ∨ x = a * b * a) →
      (x * b = 1 ∨ x * b = a ∨ x * b = b ∨ x * b = a * b ∨ x * b = b * a ∨ x * b = a * b * a) := by
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
    · simp
    · simp
    · simp [H.P.I.b2]
    · simp [mul_assoc, H.P.I.b2]
    · right; right; right; right; right; exact H.P.braid.symm
    · right; right; right; right; left; rw [H.P.braid, mul_assoc, H.P.I.b2, mul_one]
  induction h using Subgroup.closure_induction_right with
  | one => simp
  | mul_right x _ y hy h => rcases hy with rfl | rfl; exacts [ha x h, hb x h]
  | mul_inv_cancel x _ y hy h =>
    rcases hy with rfl | rfl
    · rw [H.P.ia]; exact ha x h
    · rw [H.P.ib]; exact hb x h

/-- The ring elements at `xᵢ`. -/
lemma ring_x {τ δ : G} (hτ : τ ∈ T0) (hδ : δ ∈ D) (h : Ring a b c (τ * δ)) :
    δ = 1 ∨ δ = b ∨ δ = c ∨ δ = c * b := by
  obtain ⟨σ, hσ, h⟩ := h
  have hb := H.bD
  have hc := H.cD
  have hs : τ⁻¹ * σ ∈ T0 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ) hσ
  obtain ⟨w, hw⟩ : ∃ w, w = σ⁻¹ * (τ * δ) := ⟨_, rfl⟩
  have e : δ = τ⁻¹ * σ * w := by rw [hw]; group
  rw [← hw] at h
  clear hw
  generalize τ⁻¹ * σ = s at *
  rcases H.six h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mul_one] at e; subst e; exact Or.inl (H.x1 _ hs hδ)
  · subst e; exact absurd hδ (H.x3 _ hs)
  · subst e
    rw [H.x1 s hs ((D.mul_mem_cancel_right hb).1 hδ)]; simp
  · subst e
    rw [← mul_assoc] at hδ
    exact absurd ((D.mul_mem_cancel_right hb).1 hδ) (H.x3 _ hs)
  · rw [← H.t_cb, ← mul_assoc] at e; subst e
    rw [H.x1 (s * turn a b c) (Subgroup.mul_mem _ hs tT)
      ((D.mul_mem_cancel_right (D.mul_mem hc hb)).1 hδ)]; simp
  · rw [← H.t_c, ← mul_assoc] at e; subst e
    rw [H.x1 (s * turn a b c) (Subgroup.mul_mem _ hs tT)
      ((D.mul_mem_cancel_right hc).1 hδ)]; simp

/-- The ring elements at `yᵢ`. -/
lemma ring_y {τ δ : G} (hτ : τ ∈ T0) (hδ : δ ∈ D) (h : Ring a b c (τ * a * δ)) :
    δ = 1 ∨ δ = b := by
  obtain ⟨σ, hσ, h⟩ := h
  have hb := H.bD
  have hc := H.cD
  have hs : τ⁻¹ * σ ∈ T0 := Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ) hσ
  obtain ⟨w, hw⟩ : ∃ w, w = σ⁻¹ * (τ * a * δ) := ⟨_, rfl⟩
  have e : δ = a * (τ⁻¹ * σ) * w := by
    rw [hw]
    calc δ = a * a * δ := by rw [H.P.I.a2, one_mul]
      _ = _ := by group
  rw [← hw] at h
  clear hw
  generalize τ⁻¹ * σ = s at *
  have hn : ∀ s ∈ T0, a * s ∉ D := fun s hs h => H.x3 _ (Subgroup.inv_mem _ hs) (by
    have := D.inv_mem h
    rwa [mul_inv_rev, H.P.ia] at this)
  rcases H.six h with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [mul_one] at e; subst e; exact absurd hδ (hn _ hs)
  · subst e; rw [H.x2 _ hs hδ]; simp [H.P.I.a2]
  · subst e; exact absurd ((D.mul_mem_cancel_right hb).1 hδ) (hn _ hs)
  · subst e
    rw [← mul_assoc] at hδ
    rw [H.x2 _ hs ((D.mul_mem_cancel_right hb).1 hδ)]
    simp [H.P.aa]
  · rw [← H.t_cb, ← mul_assoc, mul_assoc a] at e; subst e
    exact absurd ((D.mul_mem_cancel_right (D.mul_mem hc hb)).1 hδ)
      (hn _ (Subgroup.mul_mem _ hs tT))
  · rw [← H.t_c, ← mul_assoc, mul_assoc a] at e; subst e
    exact absurd ((D.mul_mem_cancel_right hc).1 hδ) (hn _ (Subgroup.mul_mem _ hs tT))

lemma onZ_x {τ : G} (hτ : τ ∈ T0) : (τ : G ⧸ D) ∈ Z := (H.mz _).2 ⟨τ, hτ, Or.inl (by simp)⟩
lemma onZ_y {τ : G} (hτ : τ ∈ T0) : ((τ * a : G) : G ⧸ D) ∈ Z :=
  (H.mz _).2 ⟨τ, hτ, Or.inr (by simp [H.P.I.a2])⟩

lemma pb (g : G) : ((g * b : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.bD
lemma pc (g : G) : ((g * c : G) : G ⧸ D) = g := QuotientGroup.mk_mul_of_mem g H.cD

/-- All points of a ring hexagon are on the loop. -/
lemma onZ_of_ring {g : G} (h : Ring a b c g) : (g : G ⧸ D) ∈ Z := by
  obtain ⟨τ, hτ, h⟩ := h
  have e : g = τ * (τ⁻¹ * g) := by group
  generalize τ⁻¹ * g = w at *
  subst e
  have h1 := Subgroup.mul_mem _ hτ tT
  rcases H.six h with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using H.onZ_x hτ
  · exact H.onZ_y hτ
  · rw [H.pb]; exact H.onZ_x hτ
  · rw [← mul_assoc, H.pb]; exact H.onZ_y hτ
  · rw [← H.t_cb, ← mul_assoc, ← mul_assoc, H.pb, H.pc]; exact H.onZ_x h1
  · rw [← H.t_c, ← mul_assoc, H.pc]; exact H.onZ_x h1

lemma aD : a ∉ D := by simpa using H.x3 1 (Subgroup.one_mem _)

lemma ne1 (g : G) : (g : G ⧸ D) ≠ (g * a : G) := fun h => H.aD (by simpa using QuotientGroup.eq.1 h)

/-- A flag on `Z` outside the ring leads out of `Z`. -/
lemma off {g : G} (h : (g : G ⧸ D) ∈ Z) (hr : ¬ Ring a b c g) : ((g * a : G) : G ⧸ D) ∉ Z :=
  fun h' => hr (H.ring g ⟨g, by simp [tri], (g * a : G), by simp [tri], H.ne1 g, h, h'⟩)

lemma stepB {g : G} (h : (g : G ⧸ D) ∈ Z) (hr : ¬ Ring a b c g) :
    Rel a b D Z (g * a : G) (g * b * a : G) :=
  Rel.of_tri (g := g) (H.off h hr) (H.off (by rwa [H.pb]) (by rwa [H.ring_mul (Or.inr rfl)]))
    (by simp [tri]) (by simp [tri])

/-- Walk along an `⟨a, c⟩`-coset outside `Z`. -/
lemma pathL (x : G) (n : ℕ) (h : ∀ s ≤ n, ((x * (c * a) ^ s : G) : G ⧸ D) ∉ Z) :
    Rel a b D Z (x : G) (x * (c * a) ^ n : G) := by
  induction n with
  | zero => simpa using Rel.refl (by simpa using h 0 le_rfl)
  | succ n ih =>
    refine (ih fun s hs => h s (by omega)).trans
      (Rel.of_tri (g := x * (c * a) ^ n * c) (h n (by omega)) (h _ le_rfl) ?_ ?_)
    · simp [tri, H.pc]
    · simp [tri, pow_succ, mul_assoc]

lemma xa1 : χ a = -1 := H.P.xa
lemma xca (s : ℕ) : χ ((c * a) ^ s) = 1 := by simp [H.P.xa, H.P.xc]

omit H in
lemma aca_mem (s : ℕ) : a * (c * a) ^ s ∈ Subgroup.closure ({a, c} : Set G) := by
  have ha : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  exact Subgroup.mul_mem _ ha (Subgroup.pow_mem _ (Subgroup.mul_mem _ hc ha) s)

lemma ca_order : orderOf (c * a) = orderOf (a * c) := by
  rw [← orderOf_inv, mul_inv_rev, H.P.ia, H.P.ic]

lemma ne_one' (s : ℕ) : a * (c * a) ^ s ≠ 1 := fun h => by
  have := congrArg χ h
  rw [map_mul, H.xca, H.P.xa, map_one] at this
  exact absurd this (by decide)
lemma ne_ac (s : ℕ) : a * (c * a) ^ s ≠ a * c := fun h => by
  have := congrArg χ h
  rw [map_mul, H.xca, map_mul, H.P.xa, H.P.xc] at this
  exact absurd this (by decide)
lemma ne_ca (s : ℕ) : a * (c * a) ^ s ≠ c * a := fun h => by
  have := congrArg χ h
  rw [map_mul, H.xca, map_mul, H.P.xa, H.P.xc] at this
  exact absurd this (by decide)
lemma eq_c {s : ℕ} (h : a * (c * a) ^ s = c) : orderOf (a * c) ∣ s + 1 := by
  rw [← H.ca_order]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [pow_succ', mul_assoc, h, H.P.I.c2]
lemma eq_a {s : ℕ} (h : a * (c * a) ^ s = a) : orderOf (a * c) ∣ s := by
  rw [← H.ca_order]
  exact orderOf_dvd_of_pow_eq_one (mul_left_cancel (a := a) (by rw [h, mul_one]))
lemma eq_cac {s : ℕ} (h : a * (c * a) ^ s = c * a * c) : orderOf (a * c) ∣ s + 2 := by
  rw [← H.ca_order]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [show s + 2 = (s + 1) + 1 by ring, pow_succ, pow_succ', mul_assoc c a, h]
  simp [mul_assoc, H.P.cc, H.P.I.a2]
lemma cac_eq [Finite G] (h : 2 ≤ orderOf (a * c)) :
    a * (c * a) ^ (orderOf (a * c) - 2) = c * a * c := by
  have h1 : (c * a) ^ (orderOf (a * c) - 2 + 1 + 1) = 1 := by
    rw [show orderOf (a * c) - 2 + 1 + 1 = orderOf (c * a) by rw [H.ca_order]; omega,
      pow_orderOf_eq_one]
  rw [pow_succ, pow_succ', ← eq_inv_iff_mul_eq_one, mul_inv_rev, H.P.ia, H.P.ic] at h1
  calc a * (c * a) ^ (orderOf (a * c) - 2) = c * (c * a * (c * a) ^ (orderOf (a * c) - 2)) := by
        simp only [mul_assoc, H.P.cc]
    _ = _ := by rw [h1, mul_assoc]

omit H in
lemma ring_t {τ x : G} (hτ : τ ∈ T0) (h : x ∈ Subgroup.closure ({a, b} : Set G)) :
    Ring a b c (τ * x) := ⟨τ, hτ, by simpa using h⟩
omit H in
lemma ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
omit H in
lemma mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
lemma ring_c {τ : G} (hτ : τ ∈ T0) : Ring a b c (τ * c) := by
  have := ring_t (Subgroup.mul_mem _ hτ (Subgroup.inv_mem _ tT))
    (Subgroup.mul_mem _ (Subgroup.mul_mem _ ma mb) ma)
  rwa [← H.t_c, mul_assoc, inv_mul_cancel_left] at this
lemma ring_ca {τ : G} (hτ : τ ∈ T0) : Ring a b c (τ * (c * a)) := by
  rw [← mul_assoc]; exact (H.ring_mul (Or.inl rfl)).2 (H.ring_c hτ)

lemma xbc (s : ℕ) : χ ((b * c) ^ s) = 1 := by simp [H.P.xb, H.P.xc]

/-- The elements of `D`. -/
lemma mem_D [Finite G] {δ : G} (h : δ ∈ D) :
    ∃ j < orderOf (b * c), δ = (b * c) ^ j ∨ δ = (b * c) ^ j * b := by
  have hm := orderOf_pos (b * c)
  have key : ∀ n : ℤ, ∃ j < orderOf (b * c), (b * c) ^ n = (b * c) ^ j := fun n => by
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := b * c)).2 (Subgroup.zpow_mem_zpowers _ n)
    exact ⟨i % orderOf (b * c), Nat.mod_lt _ hm, by rw [pow_mod_orderOf]; exact hi.symm⟩
  rw [H.D_eq, mem_dihedral H.P.I.b2 H.P.I.c2] at h
  obtain ⟨n, h | h⟩ := h
  · obtain ⟨j, hj, e⟩ := key n
    exact ⟨j, hj, Or.inl (h.trans e)⟩
  · obtain ⟨j, hj, e⟩ := key (n - 1)
    refine ⟨j, hj, Or.inr ?_⟩
    rw [h, ← e, zpow_sub_one, mul_inv_rev, H.P.ib, H.P.ic]
    simp only [mul_assoc, H.P.I.b2, mul_one]

lemma pow_ne_b (j : ℕ) : (b * c) ^ j ≠ b := fun h => by
  have := congrArg χ h
  rw [H.xbc, H.P.xb] at this; exact absurd this (by decide)
lemma pow_ne_c (j : ℕ) : (b * c) ^ j ≠ c := fun h => by
  have := congrArg χ h
  rw [H.xbc, H.P.xc] at this; exact absurd this (by decide)
lemma pow_mem_D (j : ℕ) : (b * c) ^ j ∈ D := D.pow_mem (D.mul_mem H.bD H.cD) j

lemma nr_x {τ : G} (hτ : τ ∈ T0) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 2 ≤ orderOf (b * c)) :
    ¬ Ring a b c (τ * (b * c) ^ j) := fun h => by
  rcases H.ring_x hτ (H.pow_mem_D j) h with h | h | h | h
  · exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega)
  · exact H.pow_ne_b j h
  · exact H.pow_ne_c j h
  · have : (b * c) ^ (j + 1) = 1 := by
      rw [pow_succ, h]; simp [mul_assoc, H.P.bb, H.P.I.c2]
    exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)) (by omega)

lemma nr_y {τ : G} (hτ : τ ∈ T0) {j : ℕ} (h1 : 1 ≤ j) (h2 : j + 1 ≤ orderOf (b * c)) :
    ¬ Ring a b c (τ * a * (b * c) ^ j) := fun h => by
  rcases H.ring_y hτ (H.pow_mem_D j) h with h | h
  · exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h)) (by omega)
  · exact H.pow_ne_b j h

/-! ### Going around the loop -/

omit H in
lemma walk [Finite G] {f : G → G ⧸ D} (h1 : f 1 ∉ Z)
    (h : ∀ τ ∈ T0, Rel a b D Z (f τ) (f (τ * turn a b c))) {τ : G} (hτ : τ ∈ T0) :
    Rel a b D Z (f 1) (f τ) := by
  obtain ⟨n, rfl⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
  simp only
  induction n with
  | zero => simpa using Rel.refl h1
  | succ n ih =>
    rw [pow_succ]
    exact (ih (Subgroup.pow_mem _ tT n)).trans (h _ (Subgroup.pow_mem _ tT n))

/-- a flag at `Z` outside the ring -/
def Out (a b c : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (g : G) : Prop :=
  (g : G ⧸ D) ∈ Z ∧ ¬ Ring a b c g

lemma out_x (hm : 3 ≤ orderOf (b * c)) {τ : G} (hτ : τ ∈ T0) :
    Out a b c D Z (τ * (b * c)) := by
  constructor
  · rw [QuotientGroup.mk_mul_of_mem _ (D.mul_mem H.bD H.cD)]; exact H.onZ_x hτ
  · simpa using H.nr_x hτ (j := 1) le_rfl (by omega)
lemma out_y (hm : 3 ≤ orderOf (b * c)) {τ : G} (hτ : τ ∈ T0) :
    Out a b c D Z (τ * a * (b * c)) := by
  constructor
  · rw [QuotientGroup.mk_mul_of_mem _ (D.mul_mem H.bD H.cD)]; exact H.onZ_y hτ
  · simpa using H.nr_y hτ (j := 1) le_rfl (by omega)

/-- Every component outside `Z` has a neighbour in `Z`. -/
lemma cover {p : G ⧸ D} (hp : p ∉ Z) : ∃ g, Out a b c D Z g ∧ Rel a b D Z (g * a : G) p := by
  have HP : Pts a b c D := ⟨⟨H.P.I.a2, H.P.I.b2, H.P.braid, H.bD⟩, H.P.I.c2, H.D_eq, H.P.gen, H.aD⟩
  have key := HP.all_of_closed (fun p => p ∈ Z ∨ ∃ g, Out a b c D Z g ∧ Rel a b D Z (g * a : G) p)
    (fun g hg => ?_) (p := ((1 : G) : G ⧸ D)) (Or.inl (H.onZ_x (Subgroup.one_mem _))) p
  · exact key.resolve_left hp
  by_cases h1 : ((g * a : G) : G ⧸ D) ∈ Z
  · exact Or.inl h1
  right
  by_cases h2 : (g : G ⧸ D) ∈ Z
  · refine ⟨g, ⟨h2, fun h => h1 ?_⟩, Rel.refl h1⟩
    exact H.onZ_of_ring ((H.ring_mul (Or.inl rfl)).2 h)
  · obtain ⟨g', h3, h4⟩ := hg.resolve_left h2
    exact ⟨g', h3, h4.trans (Rel.of_tri (g := g) h2 h1 (by simp [tri]) (by simp [tri]))⟩

/-- the point in the component of the `xᵢ` -/
def ox (a b c : G) (D : Subgroup G) : G ⧸ D := ((1 * (b * c) * a : G) : G ⧸ D)

lemma smul_mem {x : G} (hx : x ∈ T0) {p : G ⧸ D} : x • p ∈ Z ↔ p ∈ Z := by
  have key : ∀ x ∈ T0, ∀ p : G ⧸ D, p ∈ Z → x • p ∈ Z := by
    intro x hx p hp
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨τ, hτ, h⟩ := (H.mz g).1 hp
    refine (H.mz (x * g)).2 ⟨x * τ, Subgroup.mul_mem _ hx hτ, ?_⟩
    rwa [show (x * τ)⁻¹ * (x * g) = τ⁻¹ * g by group]
  refine ⟨fun h => ?_, key x hx p⟩
  have := key x⁻¹ (Subgroup.inv_mem _ hx) _ h
  rwa [inv_smul_smul] at this

omit H in
/-- A symmetry that keeps `Z` keeps the components outside `Z`. -/
lemma rel_smul_of {x : G} (hx : ∀ p : G ⧸ D, x • p ∈ Z ↔ p ∈ Z) {p q : G ⧸ D} (h : Rel a b D Z p q) :
    Rel a b D Z (x • p) (x • q) := by
  obtain ⟨hp, hq, h⟩ := h
  let f : outGraph a b D Z →g outGraph a b D Z :=
    { toFun := fun p => ⟨x • p.1, fun h => p.2 ((hx _).1 h)⟩
      map_rel' := by
        rintro p q ⟨h1, g, h2, h3⟩
        refine ⟨fun h => h1 (Subtype.ext (smul_left_cancel x (congrArg Subtype.val h))), x * g, ?_⟩
        exact ⟨(Pts.mem_tri_smul x g p.1).2 h2, (Pts.mem_tri_smul x g q.1).2 h3⟩ }
  exact ⟨_, _, h.map f⟩

lemma rel_smul {x : G} (hx : x ∈ T0) {p q : G ⧸ D} (h : Rel a b D Z p q) :
    Rel a b D Z (x • p) (x • q) := rel_smul_of (fun _ => H.smul_mem hx) h

end LoopX

namespace FlatX
open LoopX
variable (H : FlatX a b c χ D Z)
include H

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- Two flags at a point of `Z` joined by a `c`-edge, both outside the ring. -/
lemma stepC [Finite G] (hl : 2 ≤ orderOf (a * c)) {g : G} (h : (g : G ⧸ D) ∈ Z)
    (h3f : (∀ τ ∈ T0, τ⁻¹ * g ∉ Subgroup.closure {a, c}) → (∀ τ ∈ T0, (τ * b)⁻¹ * g ∉ Subgroup.closure {a, c}) →
      ∀ x ∈ Subgroup.closure {a, c}, (g : G ⧸ D) ∈ Z → ((g * x : G) : G ⧸ D) ∈ Z → x = 1 ∨ x = c)
    (hr : ¬ Ring a b c g) (hr' : ¬ Ring a b c (g * c)) :
    Rel a b D Z (g * a : G) (g * c * a : G) := by
  have key := H.pathL (g * a) (orderOf (a * c) - 2) ?_
  · rwa [mul_assoc g a, H.cac_eq hl, ← mul_assoc, H.pc, ← mul_assoc] at key
  intro s hs hz
  rw [mul_assoc] at hz
  have hcc : ∀ x : G, x * c * c = x := fun x => by rw [mul_assoc, H.P.I.c2, mul_one]
  by_cases h1 : ∃ τ ∈ T0, τ⁻¹ * g ∈ Subgroup.closure ({a, c} : Set G)
  · obtain ⟨τ, hτ, h1⟩ := h1
    have e : g = τ * (τ⁻¹ * g) := by group
    have h2 := H.f1 τ hτ _ h1 (by rwa [← e])
    generalize τ⁻¹ * g = w at *
    subst e
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr (ring_t hτ (Subgroup.one_mem _))
    · exact hr (H.ring_c hτ)
    · exact hr (ring_t hτ ma)
    · rw [← mul_assoc, hcc] at hr'; exact hr' (ring_t hτ ma)
    · exact hr (H.ring_ca hτ)
    · rw [← mul_assoc, hcc] at hr'; exact hr' (H.ring_ca hτ)
  by_cases h3 : ∃ τ ∈ T0, (τ * b)⁻¹ * g ∈ Subgroup.closure ({a, c} : Set G)
  · obtain ⟨τ, hτ, h1⟩ := h3
    have e : g = τ * b * ((τ * b)⁻¹ * g) := by group
    have h2 := H.f2 τ hτ _ h1 (by rwa [← e])
    generalize (τ * b)⁻¹ * g = w at *
    subst e
    have hb := ring_t hτ mb
    rcases h2 with rfl | rfl | rfl | rfl
    · rw [mul_one] at hr; exact hr hb
    · rw [hcc] at hr'; exact hr' hb
    · exact hr ((H.ring_mul (Or.inl rfl)).2 hb)
    · rw [← mul_assoc, hcc] at hr'; exact hr' ((H.ring_mul (Or.inl rfl)).2 hb)
  push Not at h1 h3
  rcases h3f h1 h3 _ (aca_mem s) h hz with h4 | h4
  · exact H.ne_one' s h4
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_c h4)) (by omega)

/-- A run of flags around a point of `Z`, all outside the ring. -/
lemma chain [Finite G] (hl : 2 ≤ orderOf (a * c)) {u : G} (hu : (u : G ⧸ D) ∈ Z) {N : ℕ}
    (h3f : ∀ δ ∈ D, (∀ τ ∈ T0, τ⁻¹ * (u * δ) ∉ Subgroup.closure {a, c}) →
      (∀ τ ∈ T0, (τ * b)⁻¹ * (u * δ) ∉ Subgroup.closure {a, c}) →
      ∀ x ∈ Subgroup.closure {a, c}, ((u * δ : G) : G ⧸ D) ∈ Z → ((u * δ * x : G) : G ⧸ D) ∈ Z → x = 1 ∨ x = c)
    (h1 : ∀ j, 1 ≤ j → j ≤ N → ¬ Ring a b c (u * (b * c) ^ j)) {j : ℕ} (hj : 1 ≤ j) (hN : j ≤ N) :
    Rel a b D Z (u * (b * c) * a : G) (u * (b * c) ^ j * a : G) ∧
    Rel a b D Z (u * (b * c) * a : G) (u * (b * c) ^ j * b * a : G) := by
  have hz : ∀ j, ((u * (b * c) ^ j : G) : G ⧸ D) ∈ Z := fun j => by
    rwa [QuotientGroup.mk_mul_of_mem _ (D.pow_mem (D.mul_mem H.bD H.cD) j)]
  induction j, hj using Nat.le_induction with
  | base =>
    have := H.stepB (hz 1) (h1 1 le_rfl hN)
    rw [pow_one] at this ⊢
    exact ⟨Rel.refl this.1, this⟩
  | succ j hj ih =>
    have h2 := (ih (by omega)).2
    have e : u * (b * c) ^ (j + 1) = u * (b * c) ^ j * b * c := by
      rw [pow_succ]; simp only [mul_assoc]
    have h3 := H.stepC hl (g := u * (b * c) ^ j * b) (by rw [H.pb]; exact hz j)
      (by rw [mul_assoc u]; exact h3f _ (D.mul_mem (D.pow_mem (D.mul_mem H.bD H.cD) j) H.bD))
      (by rw [H.ring_mul (Or.inr rfl)]; exact h1 j hj (by omega))
      (by rw [← e]; exact h1 _ (by omega) hN)
    rw [← e] at h3
    have h4 := h2.trans h3
    exact ⟨h4, h4.trans (H.stepB (hz _) (h1 _ (by omega) hN))⟩

/-- All outside neighbours of `xᵢ` are in one component. -/
lemma around_x [Finite G] (hl : 2 ≤ orderOf (a * c)) {τ g : G} (hτ : τ ∈ T0) (hg : τ⁻¹ * g ∈ D)
    (hr : ¬ Ring a b c g) : Rel a b D Z (τ * (b * c) * a : G) (g * a : G) := by
  have e : g = τ * (τ⁻¹ * g) := by group
  obtain ⟨j, hj, h⟩ := H.mem_D hg
  rw [e] at hr ⊢
  have hbc : (b * c) ^ (orderOf (b * c) - 1) = c * b := by
    have h1 : (b * c) ^ (orderOf (b * c) - 1 + 1) = 1 := by
      rw [Nat.sub_add_cancel (by omega), pow_orderOf_eq_one]
    rw [pow_succ, ← eq_inv_iff_mul_eq_one, mul_inv_rev, H.P.ib, H.P.ic] at h1
    exact h1
  have hj1 : 1 ≤ j := by
    by_contra h0
    obtain rfl : j = 0 := by omega
    refine hr ?_
    rcases h with h | h <;> rw [h]
    · exact ring_t hτ (by simp)
    · rw [pow_zero, one_mul]; exact ring_t hτ mb
  have hj2 : j ≤ orderOf (b * c) - 2 := by
    by_contra h0
    obtain rfl : j = orderOf (b * c) - 1 := by omega
    refine hr ?_
    rcases h with h | h <;> rw [h, hbc]
    · rw [← mul_assoc]; exact (H.ring_mul (Or.inr rfl)).2 (H.ring_c hτ)
    · rw [mul_assoc c, H.P.I.b2, mul_one]; exact H.ring_c hτ
  have key := H.chain hl (H.onZ_x hτ) (fun δ hδ => H.f3x _ ⟨τ, hτ, by rwa [inv_mul_cancel_left]⟩) (fun j h1 h2 => H.nr_x hτ h1 (by omega)) hj1 hj2
  rcases h with h | h <;> rw [h]
  · exact key.1
  · rw [← mul_assoc τ _ b]; exact key.2

/-- the coset `Gᵢ` joins the outside neighbours of `xᵢ` and `xᵢ₊₁` -/
lemma step_x [Finite G] (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) {τ : G}
    (hτ : τ ∈ T0) :
    Rel a b D Z (τ * (b * c) * a : G) (τ * turn a b c * (b * c) * a : G) := by
  have key := H.pathL (τ * b * (a * (c * a))) (orderOf (a * c) - 3) ?_
  · have e : τ * b * (a * (c * a)) * (c * a) ^ (orderOf (a * c) - 3) =
        τ * b * (a * (c * a) ^ (orderOf (a * c) - 2)) := by
      rw [show orderOf (a * c) - 2 = orderOf (a * c) - 3 + 1 by omega, pow_succ']
      simp only [mul_assoc]
    have e1 : τ * b * (a * (c * a)) = τ * turn a b c * (c * b * c) * a := by
      calc _ = τ * (b * a) * c * a := by simp only [mul_assoc]
        _ = _ := by rw [← H.t_cb]; simp only [mul_assoc]
    rw [e, H.cac_eq (by omega), ← mul_assoc _ (c * a) c, H.pc, e1] at key
    have h2 := H.around_x (by omega) (Subgroup.mul_mem _ hτ tT)
      (g := τ * turn a b c * (c * b * c))
      (by rw [inv_mul_cancel_left]; exact D.mul_mem (D.mul_mem H.cD H.bD) H.cD) fun h => by
        rcases H.ring_x (Subgroup.mul_mem _ hτ tT)
          (D.mul_mem (D.mul_mem H.cD H.bD) H.cD) h with h | h | h | h
        · have := congrArg χ h
          rw [map_mul, map_mul, H.P.xb, H.P.xc, map_one] at this; exact absurd this (by decide)
        · have : (b * c) ^ 2 = 1 := by
            rw [pow_two, mul_assoc, ← mul_assoc c, h, H.P.I.b2]
          exact absurd (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one this)) (by omega)
        · have h' := mul_eq_one_iff_eq_inv.1 (mul_right_cancel (h.trans (one_mul c).symm))
          rw [H.P.ib] at h'
          exact H.P.I.bc h'.symm
        · exact H.P.I.c1 (mul_left_cancel (h.trans (mul_one _).symm))
    have e3 : τ * b * (c * a) = τ * (b * c) * a := by simp only [mul_assoc]
    rw [e3] at key
    exact key.symm.trans h2.symm
  intro s hs hz
  have e : τ * b * (a * (c * a)) * (c * a) ^ s = τ * b * (a * (c * a) ^ (s + 1)) := by
    rw [pow_succ']; simp only [mul_assoc]
  rw [e] at hz
  rcases H.f2 τ hτ _ (aca_mem _) hz with h | h | h | h
  · exact H.ne_one' _ h
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_c h)) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_a h)) (by omega)
  · exact H.ne_ac _ h

variable [Finite G]

lemma from_x (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) {τ g : G} (hτ : τ ∈ T0)
    (hg : τ⁻¹ * g ∈ D) (hr : ¬ Ring a b c g) : Rel a b D Z (ox a b c D) (g * a : G) := by
  have h0 := H.out_x hm (Subgroup.one_mem _)
  exact (LoopX.walk (f := fun τ => ((τ * (b * c) * a : G) : G ⧸ D)) (H.off h0.1 h0.2)
    (fun τ hτ => H.step_x hl hm hτ) hτ).trans (H.around_x (by omega) hτ hg hr)

end FlatX

namespace Flat
open LoopX FlatX
variable (H : Flat a b c χ D Z)
include H

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- All outside neighbours of `yᵢ` are in one component. -/
lemma around_y [Finite G] (hl : 2 ≤ orderOf (a * c)) {τ g : G} (hτ : τ ∈ T0)
    (hg : a * (τ⁻¹ * g) ∈ D) (hr : ¬ Ring a b c g) :
    Rel a b D Z (τ * a * (b * c) * a : G) (g * a : G) := by
  have e : g = τ * a * (a * (τ⁻¹ * g)) := by
    calc g = τ * (a * a) * (τ⁻¹ * g) := by rw [H.P.I.a2]; group
      _ = _ := by simp only [mul_assoc]
  obtain ⟨j, hj, h⟩ := H.mem_D hg
  rw [e] at hr ⊢
  have hj1 : 1 ≤ j := by
    by_contra h0
    obtain rfl : j = 0 := by omega
    refine hr ?_
    rcases h with h | h <;> rw [h]
    · rw [pow_zero, mul_one]; exact ring_t hτ ma
    · rw [pow_zero, one_mul]; exact (H.ring_mul (Or.inr rfl)).2 (ring_t hτ ma)
  have key := H.chain hl (H.onZ_y hτ) (fun δ _ => H.f3 (τ * a * δ)) (N := orderOf (b * c) - 1)
    (fun j h1 h2 => H.nr_y hτ h1 (by omega)) hj1 (by omega)
  rcases h with h | h <;> rw [h]
  · exact key.1
  · rw [← mul_assoc (τ * a) _ b]; exact key.2

/-- for `l ≥ 4` the coset `Fᵢ` joins the outside neighbours of `yᵢ₋₁` and `yᵢ` -/
lemma step_y [Finite G] (hl : 4 ≤ orderOf (a * c)) {τ : G} (hτ : τ ∈ T0) :
    Rel a b D Z (τ * a * (b * c) * a : G) (τ * turn a b c * a * (b * c) * a : G) := by
  have hτ' := Subgroup.mul_mem _ hτ (tT (a := a) (b := b) (c := c))
  generalize hσ : τ * turn a b c = σ at *
  have key := H.pathL (σ * (a * (c * a))) (orderOf (a * c) - 4) ?_
  · have e : σ * (a * (c * a)) * (c * a) ^ (orderOf (a * c) - 4) * c =
        τ * a * (b * c) * a := by
      have h1 := H.cac_eq (by omega)
      rw [show orderOf (a * c) - 2 = 1 + (orderOf (a * c) - 4) + 1 by omega, pow_succ, pow_add,
        pow_one] at h1
      have h2 : a * (c * a) * (c * a) ^ (orderOf (a * c) - 4) = c * a * c * (a * c) := by
        rw [← h1]; simp only [mul_assoc, H.P.aa, H.P.I.c2, mul_one]
      calc _ = σ * (a * (c * a) * (c * a) ^ (orderOf (a * c) - 4)) * c := by
            simp only [mul_assoc]
        _ = τ * (turn a b c * (c * a)) * c * a := by
            rw [h2, ← hσ]; simp only [mul_assoc, H.P.I.c2, mul_one]
        _ = _ := by rw [H.t_ca]; simp only [mul_assoc]
    rw [← H.pc (σ * (a * (c * a)) * _), e] at key
    have h2 := H.around_y (by omega) hτ' (g := σ * a * c)
      (by rw [mul_assoc σ, inv_mul_cancel_left, H.P.aa]; exact H.cD) fun h => by
        rcases H.ring_y hτ' H.cD h with h | h
        exacts [H.P.I.c1 h, H.P.I.bc h.symm]
    have e3 : σ * a * c * a = σ * (a * (c * a)) := by simp only [mul_assoc]
    rw [e3] at h2
    exact key.symm.trans h2.symm
  intro s hs hz
  have e : σ * (a * (c * a)) * (c * a) ^ s = σ * (a * (c * a) ^ (s + 1)) := by
    rw [pow_succ']; simp only [mul_assoc]
  rw [e] at hz
  rcases H.f1 σ hτ' _ (aca_mem _) hz with h | h | h | h | h | h
  · exact H.ne_one' _ h
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_c h)) (by omega)
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_a h)) (by omega)
  · exact H.ne_ac _ h
  · exact H.ne_ca _ h
  · exact absurd (Nat.le_of_dvd (by omega) (H.eq_cac h)) (by omega)

variable [Finite G]

/-- a flag at one of the `yᵢ` outside the ring -/
def _root_.HardCase.OutY (a b c : G) (D : Subgroup G) (g : G) : Prop :=
  ∃ τ ∈ Subgroup.zpowers (turn a b c), a * (τ⁻¹ * g) ∈ D ∧ ¬ Ring a b c g

/-! ### Parity -/

/-- If no `yᵢ` is next to the component of the `xᵢ`, its elements form a surface. -/
lemma piece (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c))
    (hy : ∀ g, OutY a b c D g → ¬ Rel a b D Z (ox a b c D) (g * a : G)) :
    Surface.Piece (turn a b c) (b * c) (a * b)
      {g | χ g = 1 ∧ ((∃ τ ∈ T0, τ⁻¹ * g ∈ D) ∨ Rel a b D Z (ox a b c D) (g : G))} := by
  have hbc : b * c ∈ D := D.mul_mem H.bD H.cD
  constructor
  · calc a * b * turn a b c = a * b * a * b * a * c := by simp only [turn, mul_assoc]
      _ = _ := by rw [H.P.braid]; simp only [mul_assoc, H.P.aa, H.P.bb]
  · have h1 : a * b * (a * b) * (a * b) = (a * b * a) * (b * a * b) := by simp only [mul_assoc]
    rw [pow_succ, pow_two, h1, H.P.braid]
    simp only [mul_assoc, H.P.aa, H.P.bb, H.P.I.b2]
  · intro h
    have h1 := H.x1 _ h hbc
    rw [h1, orderOf_one] at hm
    omega
  · rintro g ⟨h1, h2⟩
    refine ⟨by rw [map_mul, h1, H.P.xbc, one_mul], ?_⟩
    rw [QuotientGroup.mk_mul_of_mem _ hbc]
    simpa only [← mul_assoc _ g, D.mul_mem_cancel_right hbc] using h2
  · intro g hg
    refine ⟨?_, Or.inl ⟨g, hg, by simp⟩⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    rw [map_zpow, H.P.xt, one_zpow]
  · rintro g ⟨h1, h2⟩ h3
    have e : g * (a * b) * (b * c) = g * a * c := by simp only [mul_assoc, H.P.bb]
    rw [e]
    refine ⟨⟨by simp [h1, H.P.xa, H.P.xc], ?_⟩, fun h => ?_⟩
    · rw [H.pc]
      have e2 : ∀ τ : G, τ⁻¹ * (g * a * c) = τ⁻¹ * (g * a) * c := fun τ => by
        simp only [mul_assoc]
      simp only [e2, D.mul_mem_cancel_right H.cD]
      rcases h2 with ⟨τ, hτ, h2⟩ | h2
      · by_cases hr : Ring a b c g
        · have e : g = τ * (τ⁻¹ * g) := by group
          rw [e] at hr
          have h4 : g = τ * (c * b) := by
            rcases H.ring_x hτ h2 hr with h | h | h | h <;> rw [h] at e
            · rw [mul_one] at e; exact absurd (e ▸ hτ) h3
            · have h5 : χ τ = 1 := by
                obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
                rw [map_zpow, H.P.xt, one_zpow]
              rw [e, map_mul, h5, H.P.xb] at h1; exact absurd h1 (by decide)
            · have h5 : χ τ = 1 := by
                obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
                rw [map_zpow, H.P.xt, one_zpow]
              rw [e, map_mul, h5, H.P.xc] at h1; exact absurd h1 (by decide)
            · exact e
          left
          refine ⟨τ * (turn a b c)⁻¹, Subgroup.mul_mem _ hτ (Subgroup.inv_mem _ tT), ?_⟩
          have : (τ * (turn a b c)⁻¹)⁻¹ * (g * a) = b := by
            rw [h4]
            calc _ = turn a b c * (c * b) * a := by group
              _ = b := by rw [H.t_cb, mul_assoc, H.P.I.a2, mul_one]
          rw [this]; exact H.bD
        · exact Or.inr (H.from_x hl hm hτ h2 hr)
      · by_cases hz : ((g * a : G) : G ⧸ D) ∈ Z
        · have hr : ¬ Ring a b c (g * a) := fun h =>
            h2.2.1 (H.onZ_of_ring ((H.ring_mul (Or.inl rfl)).1 h))
          obtain ⟨τ, hτ, h5 | h5⟩ := (H.mz _).1 hz
          · exact Or.inl ⟨τ, hτ, h5⟩
          · refine absurd ?_ (hy (g * a) ⟨τ, hτ, h5, hr⟩)
            rwa [mul_assoc g, H.P.I.a2, mul_one]
        · exact Or.inr (h2.trans (Rel.of_tri (g := g) h2.2.1 hz (by simp [tri]) (by simp [tri])))
    · -- `g = τca` is at a point `yᵢ`
      have e1 : g = g * a * c * (c * a) := by
        simp only [mul_assoc, H.P.cc, H.P.I.a2, mul_one]
      generalize g * a * c = τ at *
      have e2 : g = τ * (turn a b c)⁻¹ * a * b := by
        rw [e1]
        calc _ = τ * (turn a b c)⁻¹ * (turn a b c * (c * a)) := by group
          _ = _ := by rw [H.t_ca]; simp only [mul_assoc]
      have hs := Subgroup.mul_mem _ h (Subgroup.inv_mem _ (tT (a := a) (b := b) (c := c)))
      rcases h2 with ⟨σ, hσ, h2⟩ | h2
      · rw [e2] at h2
        simp only [← mul_assoc] at h2
        rw [D.mul_mem_cancel_right H.bD, mul_assoc σ⁻¹] at h2
        exact H.x3 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) hs) h2
      · refine h2.2.1 ?_
        rw [e2, H.pb]; exact H.onZ_y hs

/-! ### Turning the loop -/

/-- If one `yᵢ` is next to the component of the `xᵢ`, all are. -/
lemma all_y (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) {g g' : G}
    (hg : OutY a b c D g) (h : Rel a b D Z (ox a b c D) (g * a : G)) (hg' : OutY a b c D g') :
    Rel a b D Z (ox a b c D) (g' * a : G) := by
  obtain ⟨τ, hτ, h1, h2⟩ := hg
  obtain ⟨τ', hτ', h1', h2'⟩ := hg'
  have hx := Subgroup.mul_mem _ hτ' (Subgroup.inv_mem _ hτ)
  have h3 := H.rel_smul hx (h.trans (H.around_y (by omega) hτ h1 h2).symm)
  have h4 := H.from_x hl hm hx (g := τ' * τ⁻¹ * (b * c))
    (by rw [inv_mul_cancel_left]; exact D.mul_mem H.bD H.cD) (H.out_x hm hx).2
  have e1 : (τ' * τ⁻¹) • ox a b c D = ((τ' * τ⁻¹ * (b * c) * a : G) : G ⧸ D) := by
    rw [ox, Pts.smul_mk]; simp only [mul_assoc, one_mul]
  have e2 : (τ' * τ⁻¹) • ((τ * a * (b * c) * a : G) : G ⧸ D) =
      ((τ' * a * (b * c) * a : G) : G ⧸ D) := by
    rw [Pts.smul_mk]; congr 1; group
  rw [e1, e2] at h3
  exact (h4.trans h3).trans (H.around_y (by omega) hτ' h1' h2')

/-! ### Counting -/

/-- Half of the elements over a set of points are even. -/
lemma card_even (V : Set (G ⧸ D)) :
    {g : G | χ g = 1 ∧ (g : G ⧸ D) ∈ V}.ncard = orderOf (b * c) * V.ncard := by
  set A := {g : G | χ g = 1 ∧ (g : G ⧸ D) ∈ V} with hA
  have h1 : (QuotientGroup.mk ⁻¹' V : Set G) = A ∪ (· * b) '' A := by
    ext g
    simp only [Set.mem_preimage, hA, Set.mem_union, Set.mem_image]
    constructor
    · intro h
      rcases Int.units_eq_one_or (χ g) with h2 | h2
      · exact Or.inl ⟨h2, h⟩
      · refine Or.inr ⟨g * b, ⟨by rw [map_mul, h2, H.P.xb]; rfl, ?_⟩, ?_⟩
        · rw [H.pb]; exact h
        · rw [mul_assoc, H.P.I.b2, mul_one]
    · rintro (h | ⟨g, h, rfl⟩)
      · exact h.2
      · rw [H.pb]; exact h.2
  have h2 : Disjoint A ((· * b) '' A) := by
    rw [Set.disjoint_left]
    rintro _ h ⟨g, h', rfl⟩
    have h3 := h.1
    rw [map_mul, h'.1, H.P.xb] at h3
    exact absurd h3 (by decide)
  have h3 := Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)
  rw [← h1, Set.ncard_image_of_injective _ (mul_left_injective b)] at h3
  have h4 := QuotientGroup.card_preimage_mk D V
  have h5 := PathTheorem.card_dihedral H.P.I
  rw [← H.D_eq] at h5
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, h5, h3] at h4
  have : 2 * A.ncard = 2 * (orderOf (b * c) * V.ncard) := by rw [← mul_assoc, ← h4]; ring
  omega

/-- For `|ac|` even and `|bc|` odd, a component next to no `yᵢ` is even. -/
lemma comp_even (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) (hmo : Odd (orderOf (b * c)))
    (hy : ∀ g, OutY a b c D g → ¬ Rel a b D Z (ox a b c D) (g * a : G)) :
    Even (orderOf (a * c)) ∧ Even {p | Rel a b D Z (ox a b c D) p}.ncard := by
  have S := H.piece hl hm hy
  have : Fintype G := Fintype.ofFinite G
  have e : a * b * (b * c) = a * c := by simp only [mul_assoc, H.P.bb]
  have hle : Even (orderOf (a * c)) := by
    by_contra h
    exact S.not_odd hmo (Nat.not_even_iff_odd.1 h) (pow_orderOf_eq_one _)
      (by rw [e, pow_orderOf_eq_one])
  refine ⟨hle, ?_⟩
  obtain ⟨n, hn⟩ := hle
  have h1 := S.even_card (n := n) (by rw [e, ← two_mul] at *; rw [← hn, pow_orderOf_eq_one])
    (by rw [e]; exact pow_ne_one_of_lt_orderOf (by omega) (by omega))
  set C := {p | Rel a b D Z (ox a b c D) p}
  set V := (QuotientGroup.mk '' (T0 : Set G) : Set (G ⧸ D)) ∪ C with hV
  have h2 : {g | χ g = 1 ∧ ((∃ τ ∈ T0, τ⁻¹ * g ∈ D) ∨ Rel a b D Z (ox a b c D) (g : G))} =
      {g : G | χ g = 1 ∧ (g : G ⧸ D) ∈ V} := by
    ext g
    simp only [hV, C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, SetLike.mem_coe,
      QuotientGroup.eq]
  have h3 : (QuotientGroup.mk '' (T0 : Set G) : Set (G ⧸ D)).ncard = orderOf (turn a b c) := by
    rw [Set.InjOn.ncard_image, ← Nat.card_coe_set_eq]
    · exact Nat.card_zpowers _
    · intro x hx y hy h
      have := H.x1 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx) hy) (QuotientGroup.eq.1 h)
      exact inv_mul_eq_one.1 this
  have h4 : Disjoint (QuotientGroup.mk '' (T0 : Set G) : Set (G ⧸ D)) C := by
    rw [Set.disjoint_left]
    rintro _ ⟨τ, hτ, rfl⟩ h
    exact h.2.1 (H.onZ_x hτ)
  have h5 := Set.ncard_union_eq h4 (Set.toFinite _) (Set.toFinite _)
  rw [← hV, h3] at h5
  have h6 : (T0 : Set G) ⊆ {g : G | χ g = 1 ∧ (g : G ⧸ D) ∈ V} := h2 ▸ S.ht
  have h7 := Set.ncard_sdiff_add_ncard_of_subset h6 (Set.toFinite _)
  rw [h2] at h1
  have h8 : (T0 : Set G).ncard = orderOf (turn a b c) := by
    rw [← Nat.card_coe_set_eq]; exact Nat.card_zpowers _
  rw [H.card_even, h8, h5] at h7
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := hmo
  rw [hi, hj] at h7
  refine (Nat.even_iff.2 ?_)
  have h9 : i + i = 2 * (j * (orderOf (turn a b c) + C.ncard)) + C.ncard := by
    have : (2 * j + 1) * (orderOf (turn a b c) + C.ncard) =
      2 * (j * (orderOf (turn a b c) + C.ncard)) + orderOf (turn a b c) + C.ncard := by ring
    omega
  omega

/-- The Proposition, from the facts collected in `Flat`. -/
theorem sides (hl : 3 ≤ orderOf (a * c)) (hm : 3 ≤ orderOf (b * c)) (hmo : Odd (orderOf (b * c)))
    (hv : Even (Nat.card (G ⧸ D))) (hZ : Even Z.card) :
    (Nat.card (outGraph a b D Z).ConnectedComponent = 1 ∨ Even (orderOf (a * c)) ∧
      Nat.card (outGraph a b D Z).ConnectedComponent = 2) ∧
    ∀ C : (outGraph a b D Z).ConnectedComponent, Even C.supp.ncard := by
  have h1T := Subgroup.one_mem T0
  have hox : ox a b c D ∉ Z := H.off (H.out_x hm h1T).1 (H.out_x hm h1T).2
  have hN : Even (Nat.card {p // p ∉ Z}) := by
    have := Fintype.ofFinite (G ⧸ D)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_coe,
      ← Nat.card_eq_fintype_card]
    have h := Finset.card_le_univ Z
    rw [← Nat.card_eq_fintype_card] at h
    exact (Nat.even_sub h).2 (iff_of_true hv hZ)
  -- every flag out of `Z` is at an `xᵢ` or at a `yᵢ`
  have hcov : ∀ p : {p // p ∉ Z}, Rel a b D Z (ox a b c D) p.1 ∨
      ∃ g, OutY a b c D g ∧ Rel a b D Z (g * a : G) p.1 := by
    intro p
    obtain ⟨g, ⟨h1, h2⟩, h3⟩ := H.cover p.2
    obtain ⟨τ, hτ, h4 | h4⟩ := (H.mz g).1 h1
    · exact Or.inl ((H.from_x hl hm hτ h4 h2).trans h3)
    · exact Or.inr ⟨g, ⟨τ, hτ, h4, h2⟩, h3⟩
  set K : (outGraph a b D Z).ConnectedComponent :=
    (outGraph a b D Z).connectedComponentMk ⟨ox a b c D, hox⟩ with hK
  by_cases hy : ∃ g, OutY a b c D g ∧ Rel a b D Z (ox a b c D) (g * a : G)
  · obtain ⟨g, hg, h⟩ := hy
    have hall : ∀ p : {p // p ∉ Z}, (outGraph a b D Z).connectedComponentMk p = K := fun p => by
      have h1 : Rel a b D Z (ox a b c D) p.1 := by
        rcases hcov p with h1 | ⟨g', h1, h2⟩
        · exact h1
        · exact (H.all_y hl hm hg h h1).trans h2
      exact (SimpleGraph.ConnectedComponent.eq.2 h1.2.2).symm
    have hall' : ∀ C, C = K := fun C => by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h p => exact hall p
    refine ⟨Or.inl ?_, fun C => ?_⟩
    · exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => (hall' x).trans (hall' y).symm⟩, ⟨K⟩⟩
    · have : C.supp = Set.univ := Set.eq_univ_of_forall fun p => by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hall p, hall' C]
      rwa [this, Set.ncard_univ]
  · push Not at hy
    obtain ⟨hle, hn⟩ := H.comp_even hl hm hmo hy
    have hl4 : 4 ≤ orderOf (a * c) := by
      rcases hle with ⟨n, hn⟩; omega
    have ho := H.out_y hm h1T
    have hoy : ((1 * a * (b * c) * a : G) : G ⧸ D) ∉ Z := H.off ho.1 ho.2
    set K' : (outGraph a b D Z).ConnectedComponent :=
      (outGraph a b D Z).connectedComponentMk ⟨_, hoy⟩ with hK'
    have hne : K ≠ K' := fun h => by
      refine hy (1 * a * (b * c)) ⟨1, h1T, ?_, ho.2⟩ ⟨hox, hoy, SimpleGraph.ConnectedComponent.eq.1 h⟩
      simp only [inv_one, one_mul, H.P.aa]; exact D.mul_mem H.bD H.cD
    have hall : ∀ C, C = K ∨ C = K' := fun C => by
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h p =>
        rcases hcov p with h1 | ⟨g, ⟨τ, hτ, h1, h2⟩, h3⟩
        · exact Or.inl (SimpleGraph.ConnectedComponent.eq.2 h1.2.2).symm
        · have h4 := (LoopX.walk (f := fun τ => ((τ * a * (b * c) * a : G) : G ⧸ D)) hoy
            (fun τ hτ => H.step_y hl4 hτ) hτ).trans (H.around_y (by omega) hτ h1 h2)
          exact Or.inr (SimpleGraph.ConnectedComponent.eq.2 (h4.trans h3).2.2).symm
    have e1 : K.supp.ncard = {p | Rel a b D Z (ox a b c D) p}.ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      congr 1; ext p
      simp only [Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hox, hp, SimpleGraph.ConnectedComponent.eq.1 h.symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, (SimpleGraph.ConnectedComponent.eq.2 h3).symm⟩
    have e2 : K'.supp = K.suppᶜ := by
      ext p
      simp only [Set.mem_compl_iff, SimpleGraph.ConnectedComponent.mem_supp_iff]
      constructor
      · intro h h'; exact hne (h'.symm.trans h)
      · intro h; exact (hall _).resolve_left h
    have e3 := Set.ncard_add_ncard_compl K.supp (Set.toFinite _) (Set.toFinite _)
    rw [← e1] at hn
    refine ⟨Or.inr ⟨hle, ?_⟩, fun C => ?_⟩
    · exact Nat.card_eq_two_iff.2 ⟨K, K', hne, Set.eq_univ_of_forall fun C => by simpa using hall C⟩
    · rcases hall C with rfl | rfl
      · exact hn
      · rw [e2]
        rw [← e3] at hN
        exact (Nat.even_add.1 hN).1 hn

end Flat

/-! ### The statements of `LOOP.md` -/

/-- **(F)** of `LOOP.md`: the `⟨a, c⟩`-cosets, as closed walks through points, meet the points of
the loop as little as possible. An element `g` stands for the point `gD`, and `g`, `gc` for the
same visit of the walk. The coset of `tⁱ` is on the loop only at `xᵢ` (elements `tⁱ, tⁱc`), at
`yᵢ` (elements `tⁱa, tⁱac`) and at `yᵢ₋₁` (elements `tⁱca, tⁱcac`); the coset of `tⁱb` only at
`xᵢ` and `xᵢ₊₁`; every other coset is on the loop in at most one visit. -/
structure LoopF (a b c : G) (D : Subgroup G) : Prop where
  face : ∀ i : ℕ, ∀ x ∈ Subgroup.closure {a, c},
    ((turn a b c ^ i * x : G) : G ⧸ D) ∈ loopPoints a b c D →
      x = 1 ∨ x = c ∨ x = a ∨ x = a * c ∨ x = c * a ∨ x = c * a * c
  edge : ∀ i : ℕ, ∀ x ∈ Subgroup.closure {a, c},
    ((turn a b c ^ i * b * x : G) : G ⧸ D) ∈ loopPoints a b c D →
      x = 1 ∨ x = c ∨ x = a ∨ x = a * c
  other : ∀ g, (∀ i : ℕ, (turn a b c ^ i)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    (∀ i : ℕ, (turn a b c ^ i * b)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    ∀ x ∈ Subgroup.closure {a, c}, (g : G ⧸ D) ∈ loopPoints a b c D →
      ((g * x : G) : G ⧸ D) ∈ loopPoints a b c D → x = 1 ∨ x = c

/-- The same with the last condition only for the points `xᵢ`. -/
structure LoopFX (a b c : G) (D : Subgroup G) : Prop where
  face : ∀ i : ℕ, ∀ x ∈ Subgroup.closure {a, c},
    ((turn a b c ^ i * x : G) : G ⧸ D) ∈ loopPoints a b c D →
      x = 1 ∨ x = c ∨ x = a ∨ x = a * c ∨ x = c * a ∨ x = c * a * c
  edge : ∀ i : ℕ, ∀ x ∈ Subgroup.closure {a, c},
    ((turn a b c ^ i * b * x : G) : G ⧸ D) ∈ loopPoints a b c D →
      x = 1 ∨ x = c ∨ x = a ∨ x = a * c
  other : ∀ g, (∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ D) → (∀ i : ℕ, (turn a b c ^ i)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    (∀ i : ℕ, (turn a b c ^ i * b)⁻¹ * g ∉ Subgroup.closure {a, c}) →
    ∀ x ∈ Subgroup.closure {a, c}, (g : G ⧸ D) ∈ loopPoints a b c D →
      ((g * x : G) : G ⧸ D) ∈ loopPoints a b c D → x = 1 ∨ x = c

lemma Loop.loopX [Finite G] (L : Loop a b c χ) (hD : D = Subgroup.closure {b, c})
    (h2k : (loopPoints a b c D).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b D g, ∃ q ∈ tri a b D g, p ≠ q ∧
        p ∈ loopPoints a b c D ∧ q ∈ loopPoints a b c D) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D) : LoopX a b c χ D Z := by
  subst hD
  have hn : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∃ i : ℕ, τ = turn a b c ^ i := fun τ hτ => by
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
    exact ⟨i, hi.symm⟩
  have hp : ∀ i : ℕ, turn a b c ^ i ∈ Subgroup.zpowers (turn a b c) := fun i =>
    Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
  have hE : ∀ τ ∈ Subgroup.zpowers (turn a b c), τ ∈ loopGroup a b c := fun τ hτ => by
    obtain ⟨i, rfl⟩ := hn τ hτ
    exact Subgroup.pow_mem _ Par.turn_mem i
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ha : a⁻¹ = a := L.toPar.ia
  refine ⟨L.toPar, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ hτ h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    refine orderOf_dvd_iff_zpow_eq_one.1 (Loop.dvd_of_distinct h2k false n ?_)
    simp only [Bool.false_eq_true, ite_false, mul_one]
    exact (QuotientGroup.eq.2 (by simpa using h)).symm
  · intro τ hτ h
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
    refine orderOf_dvd_iff_zpow_eq_one.1 (Loop.dvd_of_distinct h2k true n ?_)
    simp only [ite_true]
    exact (QuotientGroup.eq.2 (by rw [ha, ← mul_assoc]; exact h)).symm
  · exact fun τ hτ => L.toPar.lemma1 L.even (hE τ hτ)
  · intro g
    rw [hZ]
    constructor
    · rintro ⟨i, h | h | h | h⟩
      · exact ⟨_, hp i, Or.inl (QuotientGroup.eq.1 h.symm)⟩
      · refine ⟨_, hp i, Or.inr ?_⟩
        have := QuotientGroup.eq.1 h.symm
        rwa [mul_inv_rev, ha, mul_assoc] at this
      · refine ⟨_, hp i, Or.inr ?_⟩
        rw [QuotientGroup.mk_mul_of_mem _ hb] at h
        have := QuotientGroup.eq.1 h.symm
        rwa [mul_inv_rev, ha, mul_assoc] at this
      · refine ⟨_, hp (i + 1), Or.inl (QuotientGroup.eq.1 ?_)⟩
        rw [h, Par.turn_succ, QuotientGroup.mk_mul_of_mem _ hc]
    · rintro ⟨τ, hτ, h⟩
      obtain ⟨i, rfl⟩ := hn τ hτ
      refine ⟨i, h.imp (fun h => (QuotientGroup.eq.2 h).symm) fun h => Or.inl ?_⟩
      exact (QuotientGroup.eq.2 (by rwa [mul_inv_rev, ha, mul_assoc])).symm
  · rintro g ⟨p, hp1, q, hq1, hpq, hp2, hq2⟩
    obtain ⟨i, hi⟩ := hring g ⟨p, hp1, q, hq1, hpq, (hZ p).1 hp2, (hZ q).1 hq2⟩
    exact ⟨_, hp i, hi⟩

lemma Loop.flatX [Finite G] (L : Loop a b c χ) (hD : D = Subgroup.closure {b, c})
    (h2k : (loopPoints a b c D).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b D g, ∃ q ∈ tri a b D g, p ≠ q ∧
        p ∈ loopPoints a b c D ∧ q ∈ loopPoints a b c D) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (hF : LoopFX a b c D) (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D) : FlatX a b c χ D Z := by
  have hX := L.loopX hD h2k hring hZ
  subst hD
  have hn : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∃ i : ℕ, τ = turn a b c ^ i := fun τ hτ => by
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
    exact ⟨i, hi.symm⟩
  have hp : ∀ i : ℕ, turn a b c ^ i ∈ Subgroup.zpowers (turn a b c) := fun i =>
    Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
  refine ⟨hX, ?_, ?_, ?_⟩
  · intro τ hτ x hx h
    obtain ⟨i, rfl⟩ := hn τ hτ
    exact hF.face i x hx ((hZ _).1 h)
  · intro τ hτ x hx h
    obtain ⟨i, rfl⟩ := hn τ hτ
    exact hF.edge i x hx ((hZ _).1 h)
  · rintro g ⟨τ, hτ, h⟩ h1 h2 x hx h3 h4
    obtain ⟨i, rfl⟩ := hn τ hτ
    exact hF.other g ⟨i, h⟩ (fun i => h1 _ (hp i)) (fun i => h2 _ (hp i)) x hx ((hZ _).1 h3) ((hZ _).1 h4)

lemma Loop.flat [Finite G] (L : Loop a b c χ) (hD : D = Subgroup.closure {b, c})
    (h2k : (loopPoints a b c D).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b D g, ∃ q ∈ tri a b D g, p ≠ q ∧
        p ∈ loopPoints a b c D ∧ q ∈ loopPoints a b c D) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (hF : LoopF a b c D) (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c D) : Flat a b c χ D Z := by
  have hp : ∀ i : ℕ, turn a b c ^ i ∈ Subgroup.zpowers (turn a b c) := fun i =>
    Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
  refine ⟨L.flatX hD h2k hring ⟨hF.face, hF.edge, fun g _ => hF.other g⟩ hZ, ?_⟩
  intro g h1 h2 x hx h3 h4
  exact hF.other g (fun i => h1 _ (hp i)) (fun i => h2 _ (hp i)) x hx ((hZ _).1 h3) ((hZ _).1 h4)

lemma Loop.orders [Finite G] (L : Loop a b c χ) (H : Flat a b c χ D Z)
    (hk : 3 ≤ orderOf (turn a b c)) (hmo : Odd (orderOf (b * c))) :
    3 ≤ orderOf (a * c) ∧ 3 ≤ orderOf (b * c) := by
  have P := L.toPar
  have h1 := orderOf_pos (a * c)
  have h2 : orderOf (a * c) ≠ 1 := fun h => P.I.ac (by
    have := mul_eq_one_iff_eq_inv.1 (orderOf_eq_one_iff.1 h); rwa [P.ic] at this)
  have h3 : orderOf (b * c) ≠ 1 := fun h => P.I.bc (by
    have := mul_eq_one_iff_eq_inv.1 (orderOf_eq_one_iff.1 h); rwa [P.ic] at this)
  have h4 : orderOf (a * c) ≠ 2 := fun h => by
    have h5 : a * c * (a * c) = 1 := by rw [← pow_two, ← h, pow_orderOf_eq_one]
    have h6 := eq_inv_of_mul_eq_one_left h5
    rw [mul_inv_rev, P.ia, P.ic] at h6
    -- now `ca = ac`, so `t⁻¹ab = ac`
    have h7 := H.t_ca
    have h8 : a * turn a b c * a = b * c := by
      calc a * turn a b c * a = a * (turn a b c * (a * c)) * c := by
            simp only [mul_assoc, P.I.c2, mul_one]
        _ = _ := by rw [h6, h7]; simp only [P.aa]
    have h9 := H.x2 _ (Subgroup.mem_zpowers _) (by rw [h8]; exact D.mul_mem H.bD H.cD)
    rw [h9, orderOf_one] at hk
    omega
  obtain ⟨j, hj⟩ := hmo
  constructor <;> omega

/-- **Proposition** of section 4 of `LOOP.md`. The loop `(abac)ᵏ`, `k ≥ 3`, has `2k` different
points, `|bc|` is odd, the number of points is even, only the ring hexagons have more than one
point on the loop, and (F) holds. Then the points outside the loop form one component, or `|ac|`
is even and they form two; every component has an even number of points. -/
theorem loop_sides {G : Type u} [Group G] [Fintype G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hk : 3 ≤ orderOf (turn a b c)) (hm : Odd (orderOf (b * c)))
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (hF : LoopF a b c (Subgroup.closure {b, c}))
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c})) :
    (Nat.card (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent = 1 ∨
      Even (orderOf (a * c)) ∧
      Nat.card (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent = 2) ∧
    ∀ C : (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent, Even C.supp.ncard := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have H := L.flat rfl h2k hring hF hZ
  obtain ⟨hl, hm3⟩ := L.orders H hk hm
  refine H.sides hl hm3 hm hv ?_
  have hcard : Z.card = 2 * orderOf (turn a b c) := by
    rw [← h2k, ← Set.ncard_coe_finset]; congr 1; ext p; simp [hZ]
  exact ⟨_, hcard.trans (two_mul _)⟩

lemma tri_of_mem (HP : Pts a b c D) {g x : G} (h : x ∈ Subgroup.closure ({a, b} : Set G)) :
    tri a b D (g * x) = tri a b D g := by
  have hs : ∀ y ∈ ({a, b} : Set G), y⁻¹ = y ∧ ∀ g, tri a b D (g * y) = tri a b D g := by
    rintro y (rfl | rfl)
    exacts [⟨inv_eq_of_mul_eq_one_left HP.a2, HP.tri_a⟩, ⟨inv_eq_of_mul_eq_one_left HP.b2, HP.tri_b⟩]
  induction h using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right x _ y hy h => rw [← mul_assoc, (hs y hy).2, h]
  | mul_inv_cancel x _ y hy h => rw [(hs y hy).1, ← mul_assoc, (hs y hy).2, h]

/-- The end of the proof: at most two components, all even, and the condition (Z2). -/
theorem loop_hamiltonian_of_comps {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (hn : Nat.card (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent ≤ 2)
    (heven : ∀ C : (outGraph a b (Subgroup.closure {b, c}) Z).ConnectedComponent, Even C.supp.ncard)
    (h2 : ∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧
        (outGraph a b (Subgroup.closure {b, c}) Z).Reachable x y) →
      Z2 a b (Subgroup.closure {b, c}) Z B) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨χ, L⟩ := exists_loop ha hb hc hab hac hbc hgen h3 hbip hv
  have haD : a ∉ Subgroup.closure {b, c} := by
    have := L.l1 (e := 1) (d := a) (one_mem _)
    exact fun h => this h (by rw [one_mul, L.I.a2]; exact one_mem _)
  obtain ⟨HP, hZe, hZ4, h1⟩ := loop_setup L rfl hd h2k (fun g hg => by
    obtain ⟨i, hi⟩ := hring g hg
    refine ⟨i, ?_⟩
    rw [← tri_of_mem (g := turn a b c ^ i) ⟨⟨L.I.a2, L.I.b2, L.braid, Subgroup.subset_closure (by simp)⟩, L.I.c2, rfl, L.gen, haD⟩ hi,
      mul_inv_cancel_left]) hZ
  obtain ⟨S, hS, hcard⟩ := theoremLplus HP hd hv hZe hZ4 h1 (by omega) heven h2
  have hZc : (Z : Set (G ⧸ Subgroup.closure {b, c})) = loopPoints a b c _ := by
    ext p; simp [hZ]
  rw [hZc] at hS
  rw [← Set.ncard_coe_finset Z, hZc] at hcard
  exact L.hamiltonian (L.one_cycle_of_distinct h2k) S hS hcard

/-- **Corollary** of section 4 of `LOOP.md`. In the setting of the Proposition, with `d ≥ 6`, there
is a Hamilton cycle if at least `|bc|` triples meet both `B` and the other points outside the
loop, for every set `B` of points outside the loop that is not a union of components. -/
theorem loop_sides_hamiltonian {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (a b c : G) (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite)
    (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    (hd : 6 ≤ (nbrs a (Subgroup.closure {b, c})).ncard)
    (hk : 3 ≤ orderOf (turn a b c)) (hm : Odd (orderOf (b * c)))
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c))
    (hring : ∀ g, (∃ p ∈ tri a b (Subgroup.closure {b, c}) g,
        ∃ q ∈ tri a b (Subgroup.closure {b, c}) g, p ≠ q ∧
          p ∈ loopPoints a b c (Subgroup.closure {b, c}) ∧
          q ∈ loopPoints a b c (Subgroup.closure {b, c})) →
      ∃ i : ℕ, (turn a b c ^ i)⁻¹ * g ∈ Subgroup.closure {a, b})
    (hF : LoopF a b c (Subgroup.closure {b, c}))
    (Z : Finset (G ⧸ Subgroup.closure {b, c}))
    (hZ : ∀ p, p ∈ Z ↔ p ∈ loopPoints a b c (Subgroup.closure {b, c}))
    (h2 : ∀ B : Finset (G ⧸ Subgroup.closure {b, c}), Disjoint B Z →
      (∃ x y : {p // p ∉ Z}, x.1 ∈ B ∧ y.1 ∉ B ∧
        (outGraph a b (Subgroup.closure {b, c}) Z).Reachable x y) →
      Z2 a b (Subgroup.closure {b, c}) Z B) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  obtain ⟨hn, heven⟩ := loop_sides a b c ha hb hc hab hac hbc hgen h3 hbip hv hk hm h2k hring hF Z hZ
  exact loop_hamiltonian_of_comps a b c ha hb hc hab hac hbc hgen h3 hbip hv hd h2k hring Z hZ (by omega) heven h2

end HardCase

#print axioms HardCase.loop_sides
#print axioms HardCase.loop_sides_hamiltonian
