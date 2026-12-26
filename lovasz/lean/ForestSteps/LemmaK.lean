import ForestSteps.Walk

/-! Lemma K of `lovasz/FOREST_STEPS.md`: if `|ac|` and `|bc|` are odd, the loop `W` does not
separate the surface. -/

open Finset Equiv ShortestLoop

namespace ForestSteps

variable {G : Type*} [Group G] {a b c : G} {χ : G →* ℤˣ}

open HardCase (turn loopPoints loopGroup)

/-- `g` and `ga` are the ends of an arc of `W`. -/
def OnW (a b c g : G) : Prop := g ∈ loopGroup a b c ∨ g * a ∈ loopGroup a b c

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- Going once around a point: a function that changes only at the step from `u` to `us` is
constant around the point. -/
lemma around [Finite G] {α : Type*} {r s : G} (hr : r * r = 1) (hs : s * s = 1) (xr : χ r = -1)
    (xs : χ s = -1) (f : G → α) (u : G) (h1 : ∀ g, f (g * r) = f g)
    (h2 : ∀ δ ∈ Subgroup.closure ({r, s} : Set G), δ ≠ 1 → δ ≠ s → f (u * δ * s) = f (u * δ)) :
    ∀ δ ∈ Subgroup.closure ({r, s} : Set G), f (u * δ) = f u := by
  have mr : r ∈ Subgroup.closure ({r, s} : Set G) := Subgroup.subset_closure (by simp)
  have ms : s ∈ Subgroup.closure ({r, s} : Set G) := Subgroup.subset_closure (by simp)
  have key : ∀ i : ℕ, i < orderOf (r * s) → f (u * (r * s) ^ i) = f u := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have e : u * (r * s) ^ (i + 1) = u * ((r * s) ^ i * r) * s := by
        rw [pow_succ]; simp only [mul_assoc]
      have hx : χ ((r * s) ^ i * r) = -1 := by simp [xr, xs]
      rw [e, h2 _ (mul_mem (pow_mem (mul_mem mr ms) _) mr) ?_ ?_, ← mul_assoc, h1, ih (by omega)]
      · intro h; rw [h] at hx; simp at hx
      · intro h
        have : (r * s) ^ (i + 1) = 1 := by rw [pow_succ, ← mul_assoc, h, hs]
        exact absurd (orderOf_le_of_pow_eq_one (by omega) this) (by omega)
  -- the step from `u` to `us`, the long way round
  have hus : f (u * s) = f u := by
    have hN := orderOf_pos (r * s)
    have e : u * s * r = u * (r * s) ^ (orderOf (r * s) - 1) := by
      have h3 : (r * s) ^ (orderOf (r * s) - 1) * (r * s) = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hN, pow_orderOf_eq_one]
      have h4 : s * r * (r * s) = 1 := by
        rw [mul_assoc, ← mul_assoc r r s, hr, one_mul, hs]
      rw [mul_assoc, mul_right_cancel (h4.trans h3.symm)]
    rw [← h1, e]; exact key _ (by omega)
  have step : ∀ δ ∈ Subgroup.closure ({r, s} : Set G), f (u * δ * s) = f (u * δ) := by
    intro δ hδ
    by_cases h : δ = 1
    · rw [h, mul_one]; exact hus
    by_cases h' : δ = s
    · rw [h', mul_assoc, hs, mul_one]; exact hus.symm
    exact h2 δ hδ h h'
  have hinv : ∀ y ∈ ({r, s} : Set G), y⁻¹ = y := by
    rintro y (rfl | rfl)
    exacts [inv_eq_of_mul_eq_one_left hr, inv_eq_of_mul_eq_one_left hs]
  have st : ∀ δ ∈ Subgroup.closure ({r, s} : Set G), ∀ y ∈ ({r, s} : Set G),
      f (u * δ) = f u → f (u * (δ * y)) = f u := by
    rintro δ hδ y (rfl | rfl) h
    · rw [← mul_assoc, h1, h]
    · rw [← mul_assoc, step δ hδ, h]
  intro δ hδ
  induction hδ using Subgroup.closure_induction_right with
  | one => rw [mul_one]
  | mul_right δ hδ y hy ih => exact st δ hδ y hy ih
  | mul_inv_cancel δ hδ y hy ih => rw [hinv y hy]; exact st δ hδ y hy ih

section
variable (P : Odd3 a b c χ) (H : Dist a b c)
include P

lemma c_T {g : G} : g * c * a * b * a ∈ T0 ↔ g ∈ T0 := mem_t' P

/-- The arcs of `W` in terms of the powers of `t`. -/
lemma onW_iff {g : G} : OnW a b c g ↔
    g ∈ T0 ∨ g * a * b * a ∈ T0 ∨ g * a ∈ T0 ∨ g * b * a ∈ T0 := by
  have mt : ∀ τ ∈ T0, τ ∈ loopGroup a b c := fun τ hτ => by
    have h1 : turn a b c ∈ loopGroup a b c :=
      mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
    exact (Subgroup.zpowers_le.2 h1) hτ
  have ms : a * b * a ∈ loopGroup a b c := Subgroup.subset_closure (by simp)
  have tc : ∀ {g : G}, g * a * b * a ∈ T0 ↔ g * c ∈ T0 := fun {g} => by
    rw [← c_T P (g := g * c), cc P]
  -- the group is `⟨t⟩ ∪ ⟨t⟩c`
  have hE : ∀ g, g ∈ loopGroup a b c ↔ g ∈ T0 ∨ g * a * b * a ∈ T0 := by
    intro g
    constructor
    · intro hg
      have hs : ∀ y ∈ ({a * b * a, c} : Set G), ∀ g, (g ∈ T0 ∨ g * a * b * a ∈ T0) →
          (g * y ∈ T0 ∨ g * y * a * b * a ∈ T0) := by
        rintro y (rfl | rfl) g (h | h)
        · right; simpa only [← mul_assoc, aa P, bb P] using h
        · left; simpa only [← mul_assoc] using h
        · right; exact (c_T P).2 h
        · left; exact tc.1 h
      have hinv : ∀ y ∈ ({a * b * a, c} : Set G), y⁻¹ = y := by
        rintro y (rfl | rfl)
        · refine inv_eq_of_mul_eq_one_left ?_
          simp only [← mul_assoc]; rw [aa P, bb P, P.a2]
        · exact inv_eq_of_mul_eq_one_left P.c2
      unfold loopGroup at hg
      induction hg using Subgroup.closure_induction_right with
      | one => exact Or.inl (one_mem _)
      | mul_right δ hδ y hy ih => exact hs y hy δ ih
      | mul_inv_cancel δ hδ y hy ih => rw [hinv y hy]; exact hs y hy δ ih
    · rintro (h | h)
      · exact mt _ h
      · have := mul_mem (mt _ h) ms
        simpa only [← mul_assoc, aa P, bb P] using this
  unfold OnW
  rw [hE, hE, aa P, or_assoc]

lemma onW_a {g : G} : OnW a b c (g * a) ↔ OnW a b c g := by
  unfold OnW; rw [aa P]; exact or_comm

include H

/-- The arcs of `W` at the point `τD`. -/
lemma onW_x {τ δ : G} (hτ : τ ∈ T0) (hδ : δ ∈ Subgroup.closure ({b, c} : Set G)) :
    OnW a b c (τ * δ) ↔ δ = 1 ∨ δ = c := by
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have m : ∀ x : G, τ * x ∈ T0 ↔ x ∈ T0 := fun x => Subgroup.mul_mem_cancel_left _ hτ
  rw [onW_iff P]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl (H.x1 _ ((m _).1 h) hδ)
    · right
      have h2 : δ * c ∈ T0 := by
        rw [← m, ← mul_assoc]
        rw [← c_T P (g := τ * δ * c), cc P]; exact h
      have h3 := H.x1 _ h2 (mul_mem hδ hc)
      rw [mul_eq_one_iff_eq_inv.1 h3]; exact inv_eq_of_mul_eq_one_left P.c2
    · exfalso
      rw [mul_assoc, m] at h
      refine H.x3 _ h ?_
      rw [aa P]; exact hδ
    · exfalso
      rw [mul_assoc, mul_assoc, m, ← mul_assoc] at h
      refine H.x3 _ h ?_
      rw [aa P]; exact mul_mem hδ hb
  · rintro (rfl | rfl)
    · left; rwa [mul_one]
    · right; left; exact (c_T P).2 hτ

/-- The arcs of `W` at the point `τaD`. -/
lemma onW_y {τ δ : G} (hτ : τ ∈ T0) (hδ : δ ∈ Subgroup.closure ({b, c} : Set G)) :
    OnW a b c (τ * a * δ) ↔ δ = 1 ∨ δ = b := by
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left P.a2
  have m : ∀ x : G, τ * x ∈ T0 ↔ x ∈ T0 := fun x => Subgroup.mul_mem_cancel_left _ hτ
  have no : ∀ δ ∈ Subgroup.closure ({b, c} : Set G), τ * a * δ ∉ T0 := fun δ hδ h => by
    rw [mul_assoc, m] at h
    refine H.x3 _ (inv_mem h) ?_
    rw [mul_inv_rev, ia, aa P]; exact inv_mem hδ
  have yes : ∀ δ ∈ Subgroup.closure ({b, c} : Set G), τ * a * δ * a ∈ T0 → δ = 1 := fun δ hδ h => by
    rw [mul_assoc, mul_assoc, m, ← mul_assoc] at h
    have := H.x2 _ h (by
      rw [ia]; simp only [← mul_assoc]; rw [P.a2, one_mul, aa P]; exact hδ)
    have e : δ = a * (a * δ * a) * a := by
      simp only [← mul_assoc]; rw [P.a2, one_mul, aa P]
    rw [e, this, mul_one, P.a2]
  rw [onW_iff P]
  constructor
  · rintro (h | h | h | h)
    · exact absurd h (no δ hδ)
    · exfalso
      have h2 : τ * a * δ * c ∈ T0 := by
        rw [← c_T P (g := τ * a * δ * c), cc P]; exact h
      rw [mul_assoc] at h2; exact no _ (mul_mem hδ hc) h2
    · exact Or.inl (yes δ hδ h)
    · right
      have := yes (δ * b) (mul_mem hδ hb) (by rwa [← mul_assoc])
      rw [mul_eq_one_iff_eq_inv.1 this]; exact inv_eq_of_mul_eq_one_left P.b2
  · rintro (rfl | rfl)
    · right; right; left; rwa [mul_one, aa P]
    · right; right; right; rwa [bb P, aa P]

end

section
variable [Fintype G] (P : Odd3 a b c χ) (H : Dist a b c) (O : OddOrders a b c)
include P H O

/-- Lemma K for colourings by 0 and 1. -/
lemma lemma_K_aux (T : G ⧸ Subgroup.closure {a, b} → ZMod 2) (L : G ⧸ Subgroup.closure {a, c} → ZMod 2)
    (hTL : ∀ g : G, ¬ OnW a b c g → T g = L g) (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) :
    (∀ g : G, T g = T (1 : G)) ∧ ∀ g : G, L g = T (1 : G) := by
  classical
  have ma : a ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have mb : b ∈ Subgroup.closure ({a, b} : Set G) := Subgroup.subset_closure (by simp)
  have ma' : a ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have mc' : c ∈ Subgroup.closure ({a, c} : Set G) := Subgroup.subset_closure (by simp)
  have hc : c ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure (by simp)
  have Ta : ∀ g : G, T (g * a : G) = T g := fun g => congrArg T (QuotientGroup.mk_mul_of_mem g ma)
  have Tb : ∀ g : G, T (g * b : G) = T g := fun g => congrArg T (QuotientGroup.mk_mul_of_mem g mb)
  have La : ∀ g : G, L (g * a : G) = L g := fun g => congrArg L (QuotientGroup.mk_mul_of_mem g ma')
  have Lc : ∀ g : G, L (g * c : G) = L g := fun g => congrArg L (QuotientGroup.mk_mul_of_mem g mc')
  -- around `τD` the function `T` is constant
  have TX : ∀ τ ∈ T0, ∀ δ ∈ Subgroup.closure ({b, c} : Set G), T (τ * δ : G) = T τ := by
    intro τ hτ
    refine around P.b2 P.c2 P.xb P.xc (fun g : G => T g) τ Tb fun δ hδ h1 h2 => ?_
    have n1 : ¬ OnW a b c (τ * δ) := fun h => by
      rcases (onW_x P H hτ hδ).1 h with h | h; exacts [h1 h, h2 h]
    have n2 : ¬ OnW a b c (τ * δ * c) := fun h => by
      rw [mul_assoc] at h
      rcases (onW_x P H hτ (mul_mem hδ hc)).1 h with h | h
      · exact h2 ((mul_eq_one_iff_eq_inv.1 h).trans (inv_eq_of_mul_eq_one_left P.c2))
      · exact h1 (mul_eq_right.1 h)
    show T (τ * δ * c : G) = T (τ * δ : G)
    rw [hTL _ n1, hTL _ n2, Lc]
  -- around `τaD` the function `L` is constant
  have LY : ∀ τ ∈ T0, ∀ δ ∈ Subgroup.closure ({b, c} : Set G), L (τ * a * δ : G) = L τ := by
    intro τ hτ δ hδ
    rw [← La τ]
    rw [Set.pair_comm] at hδ
    refine around P.c2 P.b2 P.xc P.xb (fun g : G => L g) (τ * a) Lc (fun δ hδ h1 h2 => ?_) δ hδ
    rw [Set.pair_comm] at hδ
    have n1 : ¬ OnW a b c (τ * a * δ) := fun h => by
      rcases (onW_y P H hτ hδ).1 h with h | h; exacts [h1 h, h2 h]
    have n2 : ¬ OnW a b c (τ * a * δ * b) := fun h => by
      rw [mul_assoc] at h
      rcases (onW_y P H hτ (mul_mem hδ hb)).1 h with h | h
      · exact h2 ((mul_eq_one_iff_eq_inv.1 h).trans (inv_eq_of_mul_eq_one_left P.b2))
      · exact h1 (mul_eq_right.1 h)
    show L (τ * a * δ * b : G) = L (τ * a * δ : G)
    rw [← hTL _ n1, ← hTL _ n2, Tb]
  -- both are constant along the loop
  have Tt : ∀ τ ∈ T0, T (τ * turn a b c : G) = T τ := by
    intro τ hτ
    have h := TX (τ * turn a b c) (mul_mem hτ (Subgroup.mem_zpowers _)) c hc
    rw [← h]
    have : τ * turn a b c * c = τ * a * b * a := by
      simp only [turn, ← mul_assoc]; rw [cc P]
    rw [this, Ta, Tb, Ta]
  have Lt : ∀ τ ∈ T0, L (τ * turn a b c : G) = L τ := by
    intro τ hτ
    have : τ * turn a b c = τ * a * b * a * c := by simp only [turn, ← mul_assoc]
    rw [this, Lc, La, LY τ hτ b hb]
  have hpow : ∀ (f : G → ZMod 2), (∀ τ ∈ T0, f (τ * turn a b c) = f τ) → ∀ τ ∈ T0, f τ = f 1 := by
    intro f hf τ hτ
    obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := turn a b c)).2 hτ
    simp only at hi
    rw [← hi]
    clear hi
    induction i with
    | zero => rw [pow_zero]
    | succ i ih => rw [pow_succ, hf _ (pow_mem (Subgroup.mem_zpowers _) i), ih]
  have T1 : ∀ τ ∈ T0, T (τ : G) = T (1 : G) := hpow (fun g : G => T g) Tt
  have L1 : ∀ τ ∈ T0, L (τ : G) = L (1 : G) := hpow (fun g : G => L g) Lt
  -- points of the loop
  let X : G → Prop := fun g => ∃ τ ∈ T0, τ⁻¹ * g ∈ Subgroup.closure ({b, c} : Set G)
  let Y : G → Prop := fun g => ∃ τ ∈ T0, (τ * a)⁻¹ * g ∈ Subgroup.closure ({b, c} : Set G)
  have TX' : ∀ g, X g → T (g : G) = T (1 : G) := by
    rintro g ⟨τ, hτ, h⟩
    rw [← T1 τ hτ, ← TX τ hτ _ h, mul_inv_cancel_left]
  have LY' : ∀ g, Y g → L (g : G) = L (1 : G) := by
    rintro g ⟨τ, hτ, h⟩
    rw [← L1 τ hτ, ← LY τ hτ _ h, mul_inv_cancel_left]
  have Xd : ∀ g, ∀ δ ∈ Subgroup.closure ({b, c} : Set G), X (g * δ) ↔ X g := fun g δ hδ => by
    simp only [X, ← mul_assoc]
    exact exists_congr fun τ => and_congr_right fun _ => Subgroup.mul_mem_cancel_right _ hδ
  have Yd : ∀ g, ∀ δ ∈ Subgroup.closure ({b, c} : Set G), Y (g * δ) ↔ Y g := fun g δ hδ => by
    simp only [Y, ← mul_assoc]
    exact exists_congr fun τ => and_congr_right fun _ => Subgroup.mul_mem_cancel_right _ hδ
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left P.a2
  have XY : ∀ g, X g → ¬ Y g := by
    rintro g ⟨τ, hτ, h⟩ ⟨σ, hσ, h'⟩
    have := mul_mem h (inv_mem h')
    refine H.x3 (τ⁻¹ * σ) (mul_mem (inv_mem hτ) hσ) ?_
    have e : τ⁻¹ * σ * a = τ⁻¹ * g * ((σ * a)⁻¹ * g)⁻¹ := by group
    rw [e]; exact this
  -- the four kinds of ends of arcs
  have A1 : ∀ g, g ∈ T0 → X g := fun g h => ⟨g, h, by rw [inv_mul_cancel]; exact one_mem _⟩
  have A4 : ∀ g, g * a * b * a ∈ T0 → X g := fun g h => by
    have h2 : g * c ∈ T0 := by rw [← c_T P (g := g * c), cc P]; exact h
    exact (Xd g c hc).1 (A1 _ h2)
  have A2 : ∀ g, g * a ∈ T0 → Y g := fun g h => ⟨g * a, h, by
    rw [aa P, inv_mul_cancel]; exact one_mem _⟩
  have A3 : ∀ g, g * b * a ∈ T0 → Y g := fun g h => (Yd g b hb).1 (A2 _ h)
  have x14 : ∀ g, g ∈ T0 → g * a * b * a ∉ T0 := fun g h h' => by
    have h1 := chi_T P h; have h2 := chi_T P h'
    simp [P.xa, P.xb, h1] at h2
  have x23 : ∀ g, g * a ∈ T0 → g * b * a ∉ T0 := fun g h h' => by
    have h1 := chi_T P h; have h2 := chi_T P h'
    rw [map_mul, P.xa] at h1
    rw [map_mul, map_mul, P.xa, P.xb] at h2
    have : χ g = -1 := by rw [← h1]; simp
    rw [this] at h2; simp at h2
  have hon := fun g => onW_iff P (g := g)
  have T01 : ∀ s t : ZMod 2, s ≠ t → s + t = 1 := by decide
  -- `T = L` everywhere
  have hall : ∀ g : G, T g = L g := by
    by_cases h0 : T (1 : G) = L (1 : G)
    · intro g
      by_cases hg : OnW a b c g
      · -- all arcs of the loop
        have hT0 : ∀ τ ∈ T0, T (τ : G) = L τ := fun τ hτ => by rw [T1 τ hτ, L1 τ hτ, h0]
        rcases (hon g).1 hg with h | h | h | h
        · exact hT0 g h
        · have h2 : g * c ∈ T0 := by rw [← c_T P (g := g * c), cc P]; exact h
          rw [← Lc g, ← hT0 _ h2, TX' _ (A1 _ h2), TX' _ (A4 _ h)]
        · rw [← Ta, ← La, hT0 _ h]
        · rw [LY' _ (A3 _ h), ← Tb, ← Ta, hT0 _ h, L1 _ h]
      · exact hTL g hg
    · -- otherwise the loop is a boundary
      exfalso
      let F : G → ZMod 2 := fun g => if X g then T (1 : G) else if Y g then L (1 : G) else T g
      have offW : ∀ g, ¬ X g → ¬ Y g → T g = L g := fun g h1 h2 => hTL g fun h => by
        rcases (hon g).1 h with h | h | h | h
        exacts [h1 (A1 _ h), h1 (A4 _ h), h2 (A2 _ h), h2 (A3 _ h)]
      have Fd : ∀ y ∈ ({b, c} : Set G), ∀ g, F (g * y) = F g := by
        intro y hy g
        have hy' : y ∈ Subgroup.closure ({b, c} : Set G) := Subgroup.subset_closure hy
        simp only [F, Xd g y hy', Yd g y hy']
        split_ifs with h1 h2
        · rfl
        · rfl
        · rcases hy with rfl | rfl
          · exact Tb g
          · rw [offW _ ((Xd g _ hy').not.2 h1) ((Yd g _ hy').not.2 h2), Lc, offW g h1 h2]
      have Fcl : ∀ δ ∈ Subgroup.closure ({b, c} : Set G), ∀ g, F (g * δ) = F g := by
        intro δ hδ
        induction hδ using Subgroup.closure_induction with
        | mem y hy => exact Fd y hy
        | one => intro g; rw [mul_one]
        | mul x y _ _ hx hy => intro g; rw [← mul_assoc, hy, hx]
        | inv x _ hx => intro g; have := hx (g * x⁻¹); rwa [inv_mul_cancel_right, eq_comm] at this
      let f₃ : G ⧸ Subgroup.closure ({b, c} : Set G) → ZMod 2 := fun p => F p.out
      have hf₃ : ∀ g : G, f₃ g = F g := fun g => by
        have : ((g : G ⧸ Subgroup.closure ({b, c} : Set G)).out : G)⁻¹ * g ∈
            Subgroup.closure ({b, c} : Set G) := QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
        have := Fcl _ this (g : G ⧸ Subgroup.closure ({b, c} : Set G)).out
        rw [mul_inv_cancel_left] at this
        exact this.symm
      have xon : ∀ g, OnW a b c g → T g + L g = 1 := by
        have hT0 : ∀ τ ∈ T0, T (τ : G) + L τ = 1 := fun τ hτ => by
          rw [T1 τ hτ, L1 τ hτ]; exact T01 _ _ h0
        intro g hg
        rcases (hon g).1 hg with h | h | h | h
        · exact hT0 g h
        · have h2 : g * c ∈ T0 := by rw [← c_T P (g := g * c), cc P]; exact h
          rw [← Lc g, TX' _ (A4 _ h), ← TX' _ (A1 _ h2)]; exact hT0 _ h2
        · rw [← Ta, ← La]; exact hT0 _ h
        · rw [LY' _ (A3 _ h), ← Tb, ← Ta, ← L1 _ h]; exact hT0 _ h
      have xoff : ∀ g, ¬ OnW a b c g → T g + L g = 0 := fun g hg => by rw [hTL g hg]; exact two _
      have key : edges a b c (loopPerm P H) = bdry a b c T L f₃ := by
        funext g k
        obtain ⟨e0, e1, e2⟩ := lp_edges P H g
        have hx : T g + L g = S a b c g + S a b c (g * b * a) + S a b c (g * a) +
            S a b c (g * a * b * a) := by
          by_cases h1 : g ∈ T0
          · have h2 := XY g (A1 g h1)
            rw [xon g ((hon g).2 (Or.inl h1))]; unfold S
            rw [if_pos h1, if_neg fun h => h2 (A3 g h), if_neg fun h => h2 (A2 g h), if_neg (x14 g h1)]
            rfl
          by_cases h4 : g * a * b * a ∈ T0
          · have h2 := XY g (A4 g h4)
            rw [xon g ((hon g).2 (by tauto))]; unfold S
            rw [if_neg h1, if_neg fun h => h2 (A3 g h), if_neg fun h => h2 (A2 g h), if_pos h4]
            rfl
          by_cases h2 : g * a ∈ T0
          · rw [xon g ((hon g).2 (by tauto))]; unfold S
            rw [if_neg h1, if_neg (x23 g h2), if_pos h2, if_neg h4]; rfl
          by_cases h3 : g * b * a ∈ T0
          · rw [xon g ((hon g).2 (by tauto))]; unfold S
            rw [if_neg h1, if_pos h3, if_neg h2, if_neg h4]; rfl
          rw [xoff g (by rw [hon]; tauto)]; unfold S
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; rfl
        have two' : ∀ s : ZMod 2, s + s = 0 := two
        fin_cases k
        · show edges a b c (loopPerm P H) g 0 = T g + L g
          rw [e0, hx]
        · show edges a b c (loopPerm P H) g 1 = T g + f₃ g
          rw [e1, hf₃]
          by_cases hX : X g
          · have hY := XY g hX
            have : F g = T (1 : G) := if_pos hX
            rw [this, TX' g hX, two']; unfold S
            rw [if_neg fun h => hY (A2 g h), if_neg fun h => hY (A3 g h)]; rfl
          · have h1 : S a b c g = 0 := if_neg fun h => hX (A1 g h)
            have h4 : S a b c (g * a * b * a) = 0 := if_neg fun h => hX (A4 g h)
            by_cases hY : Y g
            · have : F g = L (1 : G) := by simp only [F, if_neg hX, if_pos hY]
              rw [this, ← LY' g hY, hx, h1, h4]; ring
            · have : F g = T g := by simp only [F, if_neg hX, if_neg hY]
              rw [this, two']; unfold S
              rw [if_neg fun h => hY (A2 g h), if_neg fun h => hY (A3 g h)]; rfl
        · show edges a b c (loopPerm P H) g 2 = L g + f₃ g
          rw [e2, hf₃]
          by_cases hX : X g
          · have hY := XY g hX
            have h2 : S a b c (g * a) = 0 := if_neg fun h => hY (A2 g h)
            have h3 : S a b c (g * b * a) = 0 := if_neg fun h => hY (A3 g h)
            have : F g = T (1 : G) := if_pos hX
            rw [this, ← TX' g hX, add_comm (L g), hx, h2, h3]; ring
          · have h1 : S a b c g = 0 := if_neg fun h => hX (A1 g h)
            have h4 : S a b c (g * a * b * a) = 0 := if_neg fun h => hX (A4 g h)
            rw [h1, h4]
            by_cases hY : Y g
            · have : F g = L (1 : G) := by simp only [F, if_neg hX, if_pos hY]
              rw [this, LY' g hY]; exact (add_zero _).trans (two' _).symm
            · have : F g = T g := by simp only [F, if_neg hX, if_neg hY]
              rw [this, offW g hX hY]; exact (add_zero _).trans (two' _).symm
      exact even_loop_not_bdry P O (lp_isLoops P H) (lp_isCycle P H) (lp_even P H) T L f₃ key
  -- so `T` is constant
  have hconst : ∀ x ∈ Subgroup.closure ({a, b, c} : Set G), ∀ g : G, T (g * x : G) = T g := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      intro g
      rcases hy with rfl | rfl | rfl
      · exact Ta g
      · exact Tb g
      · rw [hall, Lc, hall]
    | one => intro g; rw [mul_one]
    | mul x y _ _ hx hy => intro g; rw [← mul_assoc, hy, hx]
    | inv x _ hx => intro g; have := hx (g * x⁻¹); rwa [inv_mul_cancel_right, eq_comm] at this
  have h1 : ∀ g : G, T g = T (1 : G) := fun g => by
    have := hconst g (hgen ▸ Subgroup.mem_top g) 1
    rwa [one_mul] at this
  exact ⟨h1, fun g => by rw [← hall, h1]⟩

/-- **Lemma K.** The faces of the map are the triangles `g⟨a, b⟩` and the polygons `g⟨a, c⟩`, and
the arc from `gD` to `gaD` has the triangle and the polygon of `g` on its two sides. If a colouring
of the faces changes only across arcs of `W`, that is, across the arcs `e – ea` with
`e ∈ E = ⟨aba, c⟩`, then it is constant. So `W` does not separate the surface. -/
theorem lemma_K {α : Type*} (T : G ⧸ Subgroup.closure {a, b} → α) (L : G ⧸ Subgroup.closure {a, c} → α)
    (hTL : ∀ g : G, g ∉ loopGroup a b c → g * a ∉ loopGroup a b c → T g = L g)
    (hgen : Subgroup.closure ({a, b, c} : Set G) = ⊤) :
    ∃ x, (∀ p, T p = x) ∧ ∀ p, L p = x := by
  classical
  refine ⟨T (1 : G), ?_⟩
  let i : α → ZMod 2 := fun y => if y = T (1 : G) then 1 else 0
  have hi : ∀ y, i y = 1 → y = T (1 : G) := fun y h => by
    by_contra h'; simp only [i, if_neg h'] at h; exact absurd h (by decide)
  obtain ⟨h1, h2⟩ := lemma_K_aux P H O (i ∘ T) (i ∘ L)
    (fun g hg => congrArg i (hTL g (fun h => hg (Or.inl h)) fun h => hg (Or.inr h))) hgen
  have h3 : (i ∘ T) (1 : G) = 1 := if_pos rfl
  constructor
  · intro p; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p; exact hi _ ((h1 g).trans h3)
  · intro p; obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p; exact hi _ ((h2 g).trans h3)

end

end ForestSteps
