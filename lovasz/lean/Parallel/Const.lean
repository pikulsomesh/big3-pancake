import Parallel.Moves
import Parallel.Connect

/-! A fixed number in place of `48 e`. A sparse set `T` of points is chosen first, such that the cosets of `⟨x⟩` at these
points connect all lines and their windows are disjoint. Then the cycle grows along `T`, and every window is used at most
once. -/

set_option linter.unusedSectionVars false

namespace Parallel

open Equiv

variable {C : Type*} [Group C]

/-- The window at `g`: the strands `g * c i`, for the times below `L`. -/
def win {ι : Type*} (r : C) (c : ι → C) (L : ℕ) (g : C) : Set C := {y | ∃ i, ∃ k < L, y = g * c i * r ^ k}

/-- The windows at two different points meet. -/
def clash {ι : Type*} (r : C) (c : ι → C) (L : ℕ) (g g' : C) : Prop :=
  g ≠ g' ∧ ∃ y, y ∈ win r c L g ∧ y ∈ win r c L g'

/-- The number of windows that meet a given one. -/
lemma clash_card [Finite C] {ι : Type*} [Fintype ι] (r : C) (c : ι → C) (L : ℕ) (g : C) :
    {g' | clash r c L g g'}.ncard ≤ Fintype.card ι * Fintype.card ι * (2 * L - 1) := by
  classical
  set F : Finset (ι × ι × ℕ) := Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (2 * L - 1) with hF
  set f : ι × ι × ℕ → C := fun a => g * c a.1 * r ^ ((a.2.2 : ℤ) - ((L - 1 : ℕ) : ℤ)) * (c a.2.1)⁻¹ with hf
  have h1 : {g' | clash r c L g g'} ⊆ (F.image f : Set C) := by
    rintro g' ⟨-, y, ⟨i, k, hk, h1⟩, j, l, hl, h2⟩
    rw [Finset.coe_image]
    refine ⟨(i, j, k + (L - 1) - l), ?_, ?_⟩
    · rw [Finset.mem_coe, hF, Finset.mem_product, Finset.mem_product]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, Finset.mem_range.2 ?_⟩
      show k + (L - 1) - l < 2 * L - 1
      omega
    · simp only [hf]
      have h3 : (((k + (L - 1) - l : ℕ) : ℤ) - ((L - 1 : ℕ) : ℤ)) = (k : ℤ) - l := by omega
      rw [h3, mul_inv_eq_iff_eq_mul, zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc, ← h1, h2,
        mul_inv_cancel_right]
  calc _ ≤ (F.image f : Set C).ncard := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    _ = (F.image f).card := Set.ncard_coe_finset _
    _ ≤ F.card := Finset.card_image_le
    _ = _ := by
      rw [hF, Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_range, mul_assoc]

/-- **Growth.** If every edge of `T` that leaves `U` allows a step inside its free window, the cycle grows until no edge of
`T` leaves it. -/
theorem grow [Finite C] {ι : Type*} {x r z : C} {c : ι → C} {L : ℕ} {T : Set C}
    (hT : Apart (clash r c L) T)
    (step : ∀ S U g, One x r S U → ¬ (g ∈ U ↔ g * z ∈ U) → (∀ i, ∀ k < L, g * c i * r ^ k ∉ S) →
      ∃ S' U', One x r S' U' ∧ U ⊆ U' ∧ (g ∈ U' ∧ g * z ∈ U' ∧ g * x ∈ U') ∧
        ∀ y ∈ S', y ∈ S ∨ ∃ i, ∃ k < L, y = g * c i * r ^ k) :
    ∃ S U, One x r S U ∧ (1 : C) ∈ U ∧ (∀ g ∈ T, (g ∈ U ↔ g * z ∈ U)) ∧
      ((∃ g ∈ U, g * x ∈ U) ∨ U = (Subgroup.zpowers r : Set C)) := by
  classical
  have main : ∀ n : ℕ, ∀ S U : Set C, One x r S U → (1 : C) ∈ U →
      (∀ y ∈ S, ∃ g ∈ T, g ∈ U ∧ g * z ∈ U ∧ y ∈ win r c L g) →
      ((∃ g ∈ U, g * x ∈ U) ∨ U = (Subgroup.zpowers r : Set C)) → Uᶜ.ncard ≤ n →
      ∃ S U, One x r S U ∧ (1 : C) ∈ U ∧ (∀ g ∈ T, (g ∈ U ↔ g * z ∈ U)) ∧
        ((∃ g ∈ U, g * x ∈ U) ∨ U = (Subgroup.zpowers r : Set C)) := by
    intro n
    induction n with
    | zero =>
      intro S U G h1 _ h3 hn
      refine ⟨S, U, G, h1, ?_, h3⟩
      have : U = Set.univ := by
        rw [← Set.compl_empty_iff]
        exact (Set.ncard_eq_zero (Set.toFinite _)).1 (Nat.le_zero.1 hn)
      intro g _; simp [this]
    | succ n ih =>
      intro S U G h1 h2 h3 hn
      by_cases hall : ∀ g ∈ T, (g ∈ U ↔ g * z ∈ U)
      · exact ⟨S, U, G, h1, hall, h3⟩
      · push Not at hall
        obtain ⟨g, hg, hcross⟩ := hall
        have hcross' : ¬ (g ∈ U ↔ g * z ∈ U) := by tauto
        obtain ⟨S', U', G', hU, ⟨g1, g2, g3⟩, hS⟩ := step S U g G hcross' (by
          intro i k hk hs
          obtain ⟨g', hg', h4, h5, h6⟩ := h2 _ hs
          by_cases h7 : g' = g
          · subst h7; exact hcross' (iff_of_true h4 h5)
          · exact hT g' hg' g hg ⟨h7, _, h6, i, k, hk, rfl⟩)
        refine ih S' U' G' (hU h1) ?_ (Or.inl ⟨g, g1, g3⟩) ?_
        · intro y hy
          rcases hS y hy with h | h
          · obtain ⟨g', hg', h4, h5, h6⟩ := h2 y h
            exact ⟨g', hg', hU h4, hU h5, h6⟩
          · exact ⟨g, hg, g1, g2, h⟩
        · have h4 : U'ᶜ ⊂ Uᶜ := by
            refine compl_lt_compl_iff_lt.2 ⟨hU, fun h => hcross' (iff_of_true (h g1) (h g2))⟩
          have := Set.ncard_lt_ncard h4 (Set.toFinite _)
          omega
  refine main _ ∅ (Subgroup.zpowers r : Set C) ?_ (one_mem _) (by simp) (Or.inr rfl) le_rfl
  have hinv : Inv x (∅ : Set C) := fun g => by simp
  have hz : ∀ k : ℕ, (sw x r ∅ hinv ^ k) 1 = r ^ k := fun k => by
    have := run (r := r) hinv (g := 1) (d := k) (by simp) k le_rfl
    simpa using this
  refine ⟨hinv, fun g => ?_, Set.empty_subset _, ?_⟩
  · simp only [SetLike.mem_coe]
    exact Subgroup.mul_mem_cancel_right _ (Subgroup.mem_zpowers r)
  · have key : ∀ u ∈ (Subgroup.zpowers r : Set C), (sw x r ∅ hinv).SameCycle 1 u := by
      intro u hu
      have h1 := (isOfFinOrder_of_finite r).mem_powers_iff_mem_zpowers.2 hu
      obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 h1
      rw [← hz k]
      exact (Perm.sameCycle_pow_right).2 (Perm.SameCycle.refl _ _)
    intro u hu v hv
    exact (key u hu).symm.trans (key v hv)

lemma clash_symm {ι : Type*} {r : C} {c : ι → C} {L : ℕ} (g g' : C) (h : clash r c L g g') :
    clash r c L g' g := by
  obtain ⟨h1, y, h2, h3⟩ := h; exact ⟨h1.symm, y, h3, h2⟩

lemma clash_irrefl {ι : Type*} {r : C} {c : ι → C} {L : ℕ} (g : C) : ¬ clash r c L g g := fun h => h.1 rfl

/-- **Everything on one cycle**, when `r ^ e` has order at least 735. -/
theorem one_cycle' [Finite C] {x r : C} {e M : ℕ} (H : Hyp x r e) (hr : orderOf r = e * M) (hM : 735 ≤ M)
    (gen : ∀ V : Set C, V.Nonempty → (∀ g ∈ V, g * x ∈ V) → (∀ g ∈ V, g * r ∈ V) → V = Set.univ) :
    ∃ S, ∃ hS : Inv x S, ∀ u v, (sw x r S hS).SameCycle u v := by
  have x4 := H.x4
  have he := H.he
  have v0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have v1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have v2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have v3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have p0 : ∀ g : C, g * x ^ ((0 : Fin 4) : ℕ) = g := fun g => by rw [v0, pow_zero, mul_one]
  have p1 : ∀ g : C, g * x ^ ((1 : Fin 4) : ℕ) = g * x := fun g => by rw [v1, pow_one]
  set E := Subgroup.closure ({r, x ^ 2} : Set C) with hE
  have rE : r ∈ E := Subgroup.subset_closure (by simp)
  have xE : x ^ 2 ∈ E := Subgroup.subset_closure (by simp)
  by_cases hA : x * r * x ∈ E
  · -- `x` normalizes `E`: single steps are enough
    obtain ⟨T, hT, hc⟩ := exists_connecting r (x ^ 2)
      (adj := clash r (fun s : Fin 4 => x ^ (s : ℕ)) (2 * e + 1)) clash_symm clash_irrefl
      (clash_card r _ _) (by
        rw [Fintype.card_fin, hr]
        have : e * 735 ≤ e * M := Nat.mul_le_mul_left e hM
        omega)
    obtain ⟨S, U, G, h1, h2, h3⟩ := grow (x := x) (z := x ^ 2) hT (by
      intro S U g G hcross free
      obtain ⟨o, ho, ho'⟩ : ∃ o : Fin 4, g * x ^ (o : ℕ) ∈ U ∧ g * x ^ ((o + 2 : Fin 4) : ℕ) ∉ U := by
        by_cases h : g ∈ U
        · exact ⟨0, by rw [p0]; exact h, fun h' => hcross (iff_of_true h h')⟩
        · refine ⟨2, ?_, by show g * x ^ ((0 : Fin 4) : ℕ) ∉ U; rw [p0]; exact h⟩
          show g * x ^ 2 ∈ U
          tauto
      obtain ⟨S', U', G', hU, hs, hS⟩ := G.single H g free o ho ho'
      refine ⟨S', U', G', hU, ⟨?_, hs 2, ?_⟩, hS⟩
      · have := hs 0; rwa [p0] at this
      · have := hs 1; rwa [p1] at this)
    have x2 := hc U G.line h2
    have UE : ∀ h ∈ E, ∀ g, g * h ∈ U ↔ g ∈ U := by
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · exact G.line
        · exact fun g => (x2 g).symm
      | one => simp
      | mul y z _ _ h1 h2 => intro g; rw [← mul_assoc, h2, h1]
      | inv y _ h1 => intro g; rw [← h1]; simp
    obtain ⟨g0, hg0, hg0x⟩ : ∃ g ∈ U, g * x ∈ U := by
      rcases h3 with h | h
      · exact h
      · exfalso
        have := (x2 1).1 h1
        rw [one_mul, h] at this
        exact H.x2 this
    have conj : ∀ h ∈ E, x⁻¹ * h * x ∈ E := by
      have xi : x⁻¹ = x ^ 2 * x := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ, ← pow_succ']; exact x4
      intro h hh
      induction hh using Subgroup.closure_induction with
      | mem y hy =>
        rcases hy with rfl | rfl
        · rw [xi]
          have : x ^ 2 * x * y * x = x ^ 2 * (x * y * x) := by simp only [mul_assoc]
          rw [this]; exact mul_mem xE hA
        · have : x⁻¹ * x ^ 2 * x = x ^ 2 := by group
          rw [this]; exact xE
      | one => simp
      | mul y z _ _ h1 h2 =>
        have : x⁻¹ * (y * z) * x = x⁻¹ * y * x * (x⁻¹ * z * x) := by group
        rw [this]; exact mul_mem h1 h2
      | inv y _ h1 =>
        have : x⁻¹ * y⁻¹ * x = (x⁻¹ * y * x)⁻¹ := by group
        rw [this]; exact inv_mem h1
    have cov : {h : C | h ∈ E ∨ x⁻¹ * h ∈ E} = Set.univ := by
      apply gen
      · exact ⟨1, Or.inl (one_mem _)⟩
      · rintro g (h | h)
        · right; rw [← mul_assoc]; exact conj g h
        · left
          have : g * x = x ^ 2 * (x⁻¹ * (x⁻¹ * g) * x) := by group
          rw [this]; exact mul_mem xE (conj _ h)
      · rintro g (h | h)
        · left; exact mul_mem h rE
        · right; rw [← mul_assoc]; exact mul_mem h rE
    have all : ∀ g, g ∈ U := by
      intro g
      have : g0⁻¹ * g ∈ {h : C | h ∈ E ∨ x⁻¹ * h ∈ E} := by rw [cov]; trivial
      rcases this with h | h
      · have := (UE _ h g0).2 hg0; rwa [mul_inv_cancel_left] at this
      · have := (UE _ h (g0 * x)).2 hg0x
        rwa [mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left] at this
    exact ⟨S, G.inv, fun u v => G.one u (all u) v (all v)⟩
  · -- otherwise two cosets of `⟨x⟩` can share exactly one line
    have hx : x ∉ E := fun h => hA (mul_mem (mul_mem h rE) h)
    have h1e : 1 < e := by
      rcases Nat.lt_or_ge 1 e with h | h
      · exact h
      · exfalso
        have he1 : e = 1 := by omega
        have hc := H.cen
        rw [he1, pow_one] at hc
        apply hA
        rw [hc, mul_assoc, ← pow_two]; exact mul_mem rE xE
    obtain ⟨T, hT, hc⟩ := exists_connecting r x
      (adj := clash r (arm x r) (3 * e + 2)) clash_symm clash_irrefl (clash_card r _ _) (by
        rw [Fintype.card_fin, hr]
        have : e * 735 ≤ e * M := Nat.mul_le_mul_left e hM
        omega)
    set i7 : Fin 4 → Fin 7 := ![0, 1, 2, 3] with hi7
    have harm : ∀ s : Fin 4, arm x r (i7 s) = x ^ (s : ℕ) := by
      intro s; fin_cases s
      · exact (pow_zero x).symm
      · exact (pow_one x).symm
      · rfl
      · rfl
    have b0 : ∀ g : C, g * arm x r 0 = g := fun g => mul_one g
    have b1 : ∀ g : C, g * arm x r 1 = g * x := fun g => rfl
    have b2 : ∀ g : C, g * arm x r 2 = g * x ^ 2 := fun g => rfl
    have b3 : ∀ g : C, g * arm x r 3 = g * x ^ 3 := fun g => rfl
    obtain ⟨S, U, G, h1, h2, -⟩ := grow (x := x) (z := x) hT (by
      intro S U g G hcross free
      have sing : ∀ o : Fin 4, g * x ^ (o : ℕ) ∈ U → g * x ^ ((o + 2 : Fin 4) : ℕ) ∉ U →
          ∃ S' U', One x r S' U' ∧ U ⊆ U' ∧ (g ∈ U' ∧ g * x ∈ U' ∧ g * x ∈ U') ∧
            ∀ y ∈ S', y ∈ S ∨ ∃ i, ∃ k < 3 * e + 2, y = g * arm x r i * r ^ k := by
        intro o ho ho'
        obtain ⟨S', U', G', hU, hs, hS⟩ := G.single H g (fun s k hk => by
          have := free (i7 s) k (by omega); rwa [harm] at this) o ho ho'
        have q0 := hs 0
        have q1 := hs 1
        rw [p0] at q0; rw [p1] at q1
        refine ⟨S', U', G', hU, ⟨q0, q1, q1⟩, fun y hy => ?_⟩
        rcases hS y hy with h | ⟨s, k, hk, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i7 s, k, by omega, by rw [harm]; exact h⟩
      by_cases h02 : g ∈ U ↔ g * x ^ 2 ∈ U
      · by_cases h13 : g * x ∈ U ↔ g * x ^ 3 ∈ U
        · obtain ⟨S', U', G', hU, hs, hS⟩ := G.double H rE xE hx hA g free (by rw [b0, b2]; exact h02)
            (by rw [b1, b3]; exact h13) (by rw [b0, b1]; exact hcross)
          have q0 := hs 0
          have q1 := hs 1
          rw [b0] at q0; rw [b1] at q1
          exact ⟨S', U', G', hU, ⟨q0, q1, q1⟩, hS⟩
        · by_cases h : g * x ∈ U
          · exact sing 1 (by rw [p1]; exact h) (fun h' => h13 (iff_of_true h h'))
          · refine sing 3 ?_ (by show g * x ^ ((1 : Fin 4) : ℕ) ∉ U; rw [p1]; exact h)
            show g * x ^ 3 ∈ U
            tauto
      · by_cases h : g ∈ U
        · exact sing 0 (by rw [p0]; exact h) (fun h' => h02 (iff_of_true h h'))
        · refine sing 2 ?_ (by show g * x ^ ((0 : Fin 4) : ℕ) ∉ U; rw [p0]; exact h)
          show g * x ^ 2 ∈ U
          tauto)
    have x1 := hc U G.line h2
    have all : U = Set.univ := gen U ⟨1, h1⟩ (fun g hg => (x1 g).1 hg) (fun g hg => (G.line g).2 hg)
    exact ⟨S, G.inv, fun u v => G.one u (by rw [all]; trivial) v (by rw [all]; trivial)⟩

end Parallel
