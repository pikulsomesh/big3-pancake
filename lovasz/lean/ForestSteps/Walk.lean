import ShortestLoop.ThmQ
import HardCase.CorollaryL

/-! The loop `W = (abac)ᵏ` with `2k` different points, as a permutation, and its edges. -/

open Finset Equiv ShortestLoop

namespace ForestSteps

variable {G : Type*} [Group G] {a b c : G} {χ : G →* ℤˣ}

open HardCase (turn loopPoints)

/-- The loop has `2k` different points, `k` the order of `t = abac`: the three things that the
proofs use. -/
structure Dist (a b c : G) : Prop where
  x1 : ∀ τ ∈ Subgroup.zpowers (turn a b c), τ ∈ Subgroup.closure ({b, c} : Set G) → τ = 1
  x2 : ∀ τ ∈ Subgroup.zpowers (turn a b c), a⁻¹ * τ * a ∈ Subgroup.closure ({b, c} : Set G) → τ = 1
  x3 : ∀ τ ∈ Subgroup.zpowers (turn a b c), τ * a ∉ Subgroup.closure ({b, c} : Set G)

/-- `Dist` from the number of points. -/
lemma dist_of_card [Finite G]
    (h2k : (loopPoints a b c (Subgroup.closure {b, c})).ncard = 2 * orderOf (turn a b c)) :
    Dist a b c := by
  classical
  set D := Subgroup.closure ({b, c} : Set G) with hD
  have hb : b ∈ D := Subgroup.subset_closure (by simp)
  have hc : c ∈ D := Subgroup.subset_closure (by simp)
  have hk := orderOf_pos (turn a b c)
  have hinj : Function.Injective (HardCase.Loop.pt a b c D) := by
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff, ← Set.ncard_coe_finset,
      Finset.coe_image, Finset.coe_univ, Set.image_univ, HardCase.Loop.range_pt hb hc, h2k]
    simp [mul_comm]
  have key : ∀ τ ∈ Subgroup.zpowers (turn a b c), ∀ s s' : Bool,
      ((τ * if s then a else 1 : G) : G ⧸ D) = ((if s' then a else 1 : G) : G ⧸ D) →
      τ = 1 ∧ s = s' := by
    intro τ hτ s s' h
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
    simp only at hi
    rw [← hi, ← pow_mod_orderOf] at h
    have := hinj (a₁ := (⟨i % orderOf (turn a b c), Nat.mod_lt _ hk⟩, s)) (a₂ := (⟨0, hk⟩, s'))
      (by simpa [HardCase.Loop.pt] using h)
    have h3 : i % orderOf (turn a b c) = 0 := congrArg (fun x => (x.1 : ℕ)) this
    exact ⟨by rw [← hi, ← pow_mod_orderOf, h3, pow_zero], congrArg (fun x => x.2) this⟩
  refine ⟨fun τ hτ h => (key τ hτ false false ?_).1, fun τ hτ h => (key τ hτ true true ?_).1,
    fun τ hτ h => ?_⟩
  · simpa using (QuotientGroup.eq.2 (by simpa using h)).symm
  · simp only [ite_true]
    exact (QuotientGroup.eq.2 (by rw [← mul_assoc]; exact h)).symm
  · have := (key τ hτ true false (by
      simp only [ite_true, Bool.false_eq_true, ite_false]
      exact (QuotientGroup.eq.2 (by simpa using h)).symm)).2
    exact absurd this (by decide)

section
variable (P : Odd3 a b c χ) (H : Dist a b c)
include P

local notation "T0" => Subgroup.zpowers (turn a b c)

lemma chi_T {τ : G} (hτ : τ ∈ T0) : χ τ = 1 := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hτ
  have : χ (turn a b c) = 1 := by simp [turn, P.xa, P.xb, P.xc]
  rw [map_zpow, this, one_zpow]

lemma aa (g : G) : g * a * a = g := by rw [mul_assoc, P.a2, mul_one]
lemma bb (g : G) : g * b * b = g := by rw [mul_assoc, P.b2, mul_one]
lemma cc (g : G) : g * c * c = g := by rw [mul_assoc, P.c2, mul_one]

omit P in
lemma mem_t {g : G} : g * a * b * a * c ∈ T0 ↔ g ∈ T0 := by
  have e : g * a * b * a * c = g * turn a b c := by simp [turn, mul_assoc]
  rw [e]; exact Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers _)

/-- `gcaba` is `g t⁻¹`. -/
lemma mem_t' {g : G} : g * c * a * b * a ∈ T0 ↔ g ∈ T0 := by
  rw [← mem_t (g := g * c * a * b * a)]
  simp only [aa P, bb P, cc P]

open Classical in
/-- One step of the loop. -/
noncomputable def walk (a b c g : G) : G :=
  if g ∈ Subgroup.zpowers (turn a b c) then g * a * b
  else if g * b * a ∈ Subgroup.zpowers (turn a b c) then g * a * c else g

include H

lemma sep {τ : G} (h : τ ∈ T0) : τ * a * b ∉ T0 := fun h' => by
  have h1 := H.x3 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ h') h)
  apply h1
  have : (τ * a * b)⁻¹ * τ * a = b⁻¹ := by group
  rw [this]
  exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))

lemma walk_T {g : G} (h : g ∈ T0) : walk a b c g = g * a * b := by unfold walk; rw [if_pos h]

lemma walk_Tab {g : G} (h : g * b * a ∈ T0) : walk a b c g = g * a * c := by
  have : g ∉ T0 := fun h' => sep P H h (by simpa only [aa P, bb P] using h')
  unfold walk; rw [if_neg this, if_pos h]

/-- The loop as a permutation. Its elements are `tⁱ` and `tⁱab`. -/
noncomputable def loopPerm [Finite G] : Perm G :=
  Equiv.ofBijective (walk a b c) (Finite.injective_iff_bijective.1 fun g h e => by
    classical
    have k1 : ∀ {g : G}, g ∈ T0 → walk a b c g * b * a ∈ T0 ∧ walk a b c g ∉ T0 := fun {g} hg => by
      rw [walk_T P H hg]; exact ⟨by simpa only [aa P, bb P] using hg, sep P H hg⟩
    have k2 : ∀ {g : G}, g * b * a ∈ T0 → walk a b c g ∈ T0 := fun {g} hg => by
      rw [walk_Tab P H hg]
      have := mem_t.2 hg
      simpa only [aa P, bb P] using this
    have k3 : ∀ {g : G}, g ∉ T0 → g * b * a ∉ T0 → walk a b c g = g := fun {g} h1 h2 => by
      unfold walk; rw [if_neg h1, if_neg h2]
    by_cases g1 : g ∈ T0 <;> by_cases h1 : h ∈ T0
    · rw [walk_T P H g1, walk_T P H h1] at e
      exact mul_right_cancel (mul_right_cancel e)
    · exfalso
      by_cases h2 : h * b * a ∈ T0
      · exact (k1 g1).2 (e ▸ k2 h2)
      · have := k1 g1; rw [e, k3 h1 h2] at this; exact h2 this.1
    · exfalso
      by_cases g2 : g * b * a ∈ T0
      · exact (k1 h1).2 (e ▸ k2 g2)
      · have := k1 h1; rw [← e, k3 g1 g2] at this; exact g2 this.1
    · by_cases g2 : g * b * a ∈ T0 <;> by_cases h2 : h * b * a ∈ T0
      · rw [walk_Tab P H g2, walk_Tab P H h2] at e
        exact mul_right_cancel (mul_right_cancel e)
      · have := k2 g2; rw [e, k3 h1 h2] at this; exact absurd this h1
      · have := k2 h2; rw [← e, k3 g1 g2] at this; exact absurd this g1
      · rwa [k3 g1 g2, k3 h1 h2] at e)

variable [Finite G]

lemma lp_T {g : G} (h : g ∈ T0) : loopPerm P H g = g * a * b := walk_T P H h
lemma lp_Tab {g : G} (h : g * b * a ∈ T0) : loopPerm P H g = g * a * c := walk_Tab P H h
lemma lp_fix {g : G} (h1 : g ∉ T0) (h2 : g * b * a ∉ T0) : loopPerm P H g = g := by
  show walk a b c g = g
  unfold walk; rw [if_neg h1, if_neg h2]

lemma ab_ne (g : G) : g * a * b ≠ g := fun h => P.ab (by
  have := mul_eq_left.1 ((mul_assoc g a b).symm.trans h)
  rw [mul_eq_one_iff_eq_inv.1 this]; exact inv_eq_of_mul_eq_one_left P.b2)
lemma ac_ne (g : G) : g * a * c ≠ g := fun h => P.ac (by
  have := mul_eq_left.1 ((mul_assoc g a c).symm.trans h)
  rw [mul_eq_one_iff_eq_inv.1 this]; exact inv_eq_of_mul_eq_one_left P.c2)

lemma lp_moved {g : G} : loopPerm P H g ≠ g ↔ g ∈ T0 ∨ g * b * a ∈ T0 := by
  constructor
  · intro h; by_contra hc; push Not at hc; exact h (lp_fix P H hc.1 hc.2)
  · rintro (h | h)
    · rw [lp_T P H h]; exact ab_ne P H g
    · rw [lp_Tab P H h]; exact ac_ne P H g

lemma lp_b {g : G} : loopPerm P H g = g * a * b ↔ g ∈ T0 := by
  refine ⟨fun h => ?_, lp_T P H⟩
  rcases (lp_moved P H).1 (by rw [h]; exact ab_ne P H g) with h' | h'
  · exact h'
  · rw [lp_Tab P H h'] at h; exact absurd (mul_left_cancel h).symm P.bc

lemma lp_c {g : G} : loopPerm P H g = g * a * c ↔ g * b * a ∈ T0 := by
  refine ⟨fun h => ?_, lp_Tab P H⟩
  rcases (lp_moved P H).1 (by rw [h]; exact ac_ne P H g) with h' | h'
  · rw [lp_T P H h'] at h; exact absurd (mul_left_cancel h) P.bc
  · exact h'

lemma lp_isLoops : IsLoops a b c χ (loopPerm P H) := by
  intro g hg
  rcases (lp_moved P H).1 hg with h | h
  · exact ⟨chi_T P h, Or.inl (lp_T P H h)⟩
  · refine ⟨?_, Or.inr (lp_Tab P H h)⟩
    have := chi_T P h; rw [map_mul, map_mul, P.xa, P.xb] at this; simpa using this

lemma lp_isCycle : (loopPerm P H).IsCycle := by
  have h1 : (1 : G) ∈ T0 := Subgroup.one_mem _
  have two : ∀ τ ∈ T0, (loopPerm P H) ((loopPerm P H) τ) = τ * turn a b c := by
    intro τ hτ
    rw [lp_T P H hτ, lp_Tab P H (by simpa only [aa P, bb P] using hτ)]
    simp only [turn, mul_assoc]
  have hpow : ∀ i : ℕ, ((loopPerm P H) ^ (2 * i)) 1 = turn a b c ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * (i + 1) = 1 + 1 + 2 * i by ring, pow_add, Perm.mul_apply, ih, pow_add,
        Perm.mul_apply, pow_one, two _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i), pow_succ]
  have hT : ∀ τ ∈ T0, (loopPerm P H).SameCycle 1 τ := by
    intro τ hτ
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
    simp only at hi
    exact ⟨(2 * i : ℕ), by rw [zpow_natCast, hpow, hi]⟩
  refine ⟨1, by rw [lp_T P H h1]; exact ab_ne P H 1, fun y hy => ?_⟩
  rcases (lp_moved P H).1 hy with h | h
  · exact hT y h
  · have := (Perm.sameCycle_apply_right (f := loopPerm P H)).2 (hT _ h)
    rw [lp_T P H h] at this
    simpa only [aa P, bb P] using this

end

section
variable [Fintype G] [DecidableEq G] (P : Odd3 a b c χ) (H : Dist a b c)

lemma lp_even : Even (loopPerm P H).support.card := by
  classical
  rw [← ZMod.natCast_eq_zero_iff_even, card_eq_sum_ones, Nat.cast_sum]
  refine sum_involution
    (fun g _ => if g ∈ Subgroup.zpowers (turn a b c) then g * a * b else g * b * a) ?_ ?_ ?_ ?_
  · intro g _; simp; decide
  · intro g _ _ h
    split_ifs at h
    · exact ab_ne P H g h
    · have := ab_ne P H (g * b * a); simp only [aa P, bb P] at this; exact this h.symm
  · intro g hg
    have hg := (lp_moved P H).1 (Perm.mem_support.1 hg)
    rw [Perm.mem_support, lp_moved P H]
    split_ifs with h
    · right; simpa only [aa P, bb P] using h
    · exact Or.inl (hg.resolve_left h)
  · intro g hg
    have hg := (lp_moved P H).1 (Perm.mem_support.1 hg)
    by_cases h : g ∈ Subgroup.zpowers (turn a b c)
    · simp only [if_pos h, if_neg (sep P H h), aa P, bb P]
    · simp only [if_neg h, if_pos (hg.resolve_left h), aa P, bb P]

open Classical in
/-- Characteristic function of `⟨t⟩`. -/
noncomputable def S (a b c g : G) : ZMod 2 := if g ∈ Subgroup.zpowers (turn a b c) then 1 else 0

/-- The edges of the loop. -/
lemma lp_edges (u : G) : edges a b c (loopPerm P H) u 0 = S a b c u + S a b c (u * b * a) +
      S a b c (u * a) + S a b c (u * a * b * a) ∧
    edges a b c (loopPerm P H) u 1 = S a b c (u * a) + S a b c (u * b * a) ∧
    edges a b c (loopPerm P H) u 2 = S a b c (u * a * b * a) + S a b c u := by
  classical
  -- a sum with one term
  have one : ∀ (f : G → ZMod 2) (v : G) (q : Prop) [Decidable q],
      (∀ g ∈ (loopPerm P H).support, f g = if g = v ∧ q then 1 else 0) →
      (q → v ∈ (loopPerm P H).support) → ∑ g ∈ (loopPerm P H).support, f g = if q then 1 else 0 := by
    intro f v q _ hf hq
    rw [sum_congr rfl hf]
    by_cases h : q
    · simp [h, hq h]
    · simp [h]
  have ms : ∀ g, g ∈ (loopPerm P H).support ↔ g ∈ Subgroup.zpowers (turn a b c) ∨
      g * b * a ∈ Subgroup.zpowers (turn a b c) := fun g => by
    rw [Perm.mem_support, lp_moved P H]
  have r0 : ∀ g : G, rt (gen a b c) 0 g = g * a := fun g => rfl
  have ua : ∀ {u g : G}, u = g * a ↔ g = u * a := fun {u g} =>
    ⟨fun h => by rw [h, aa P], fun h => by rw [h, aa P]⟩
  have hsum : ∀ u, (if u ∈ Subgroup.zpowers (turn a b c) ∨ u * b * a ∈ Subgroup.zpowers (turn a b c)
      then (1 : ZMod 2) else 0) = S a b c u + S a b c (u * b * a) := by
    intro u; unfold S
    by_cases h : u ∈ Subgroup.zpowers (turn a b c)
    · have : u * b * a ∉ Subgroup.zpowers (turn a b c) := fun h' => sep P H h' (by
        simpa only [aa P, bb P] using h)
      simp [h, this]
    · simp [h]
  have y1 : ∀ g, (if loopPerm P H g = g * a * b then (1 : Fin 3) else 2) = 1 ↔
      g ∈ Subgroup.zpowers (turn a b c) := fun g => by
    rw [← lp_b P H]; split_ifs with h <;> simp [h]
  have y2 : ∀ g ∈ (loopPerm P H).support, ((if loopPerm P H g = g * a * b then (1 : Fin 3) else 2) = 2 ↔
      g * b * a ∈ Subgroup.zpowers (turn a b c)) := fun g hg => by
    have hb := lp_b P H (g := g)
    have := (ms g).1 hg
    split_ifs with h
    · have h := hb.1 h
      have h' : g * b * a ∉ Subgroup.zpowers (turn a b c) := fun h' => sep P H h' (by
        simpa only [aa P, bb P] using h)
      simp [h']
    · simp [this.resolve_left fun h' => h (hb.2 h')]
  have y0 : ∀ g, (if loopPerm P H g = g * a * b then (1 : Fin 3) else 2) ≠ 0 := fun g => by
    split_ifs <;> decide
  unfold edges swE
  simp only [sum_add_distrib, r0]
  refine ⟨?_, ?_, ?_⟩
  · rw [one _ u (u ∈ Subgroup.zpowers (turn a b c) ∨ u * b * a ∈ Subgroup.zpowers (turn a b c)) ?_
      fun h => (ms _).2 h,
      one _ (u * a) (u * a ∈ Subgroup.zpowers (turn a b c) ∨
        u * a * b * a ∈ Subgroup.zpowers (turn a b c)) ?_ fun h => (ms _).2 h,
      sum_eq_zero, sum_eq_zero, hsum, hsum]
    · ring
    · intro g _; unfold dl; rw [if_neg fun h => y0 g h.2.symm]
    · intro g _; unfold dl; rw [if_neg fun h => y0 g h.2.symm]
    · intro g hg
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [and_iff_left rfl, ua]
      exact ⟨fun h => ⟨h, by rw [← h]; exact (ms g).1 hg⟩, fun h => h.1⟩
    · intro g hg
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [and_iff_left rfl]
      exact ⟨fun h => ⟨h.symm, by rw [h]; exact (ms g).1 hg⟩, fun h => h.1.symm⟩
  · rw [sum_eq_zero, sum_eq_zero, one _ (u * a) (u * a ∈ Subgroup.zpowers (turn a b c)) ?_
      fun h => (ms _).2 (Or.inl h), one _ (u * b * a) (u * b * a ∈ Subgroup.zpowers (turn a b c)) ?_
      fun h => (ms _).2 (Or.inl h)]
    · unfold S; ring
    · intro g _
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [eq_comm (a := (1 : Fin 3)), y1]
      constructor
      · rintro ⟨h1, h2⟩
        rw [lp_T P H h2] at h1
        have : g = u * b * a := by rw [h1, bb P, aa P]
        exact ⟨this, this ▸ h2⟩
      · rintro ⟨rfl, h2⟩
        exact ⟨by rw [lp_T P H h2, aa P, bb P], h2⟩
    · intro g _
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [eq_comm (a := (1 : Fin 3)), y1, ua]
      exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1 ▸ h.2⟩⟩
    · intro g _; unfold dl; rw [if_neg fun h => absurd h.2 (by decide)]
    · intro g _; unfold dl; rw [if_neg fun h => absurd h.2 (by decide)]
  · rw [sum_eq_zero, sum_eq_zero,
      one _ (u * a) (u * a * b * a ∈ Subgroup.zpowers (turn a b c)) ?_ fun h => (ms _).2 (Or.inr h),
      one _ (u * c * a) (u ∈ Subgroup.zpowers (turn a b c)) ?_
        fun h => (ms _).2 (Or.inr ((mem_t' P).2 h))]
    · unfold S; ring
    · intro g hg
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [eq_comm (a := (2 : Fin 3)), y2 g hg]
      constructor
      · rintro ⟨h1, h2⟩
        rw [lp_Tab P H h2] at h1
        have : g = u * c * a := by rw [h1, cc P, aa P]
        refine ⟨this, ?_⟩
        rw [this] at h2; exact (mem_t' P).1 h2
      · rintro ⟨rfl, h2⟩
        have := (mem_t' P).2 h2
        exact ⟨by rw [lp_Tab P H this, aa P, cc P], this⟩
    · intro g hg
      unfold dl
      refine if_congr ?_ rfl rfl
      rw [eq_comm (a := (2 : Fin 3)), y2 g hg, ua]
      exact ⟨fun h => ⟨h.1, h.1 ▸ h.2⟩, fun h => ⟨h.1, h.1 ▸ h.2⟩⟩
    · intro g _; unfold dl; rw [if_neg fun h => absurd h.2 (by decide)]
    · intro g _; unfold dl; rw [if_neg fun h => absurd h.2 (by decide)]

end

end ForestSteps
