import PancakeBounds.ThreeRigid

/-!
# The counting part: one scale

Counting lemmas for blocks and zones.
-/

namespace Pancake.Three
open Finset Classical

/-- few letters lie in blocks with a given number mod `μ` -/
theorem cnt_mod (n D μ r : ℤ) (hD : 0 < D) (hμ : 0 < μ) (hn : 0 ≤ n) : (#{x ∈ Ico 0 n | (x / D) % μ = r} : ℤ) ≤ n / μ + D := by
  have h : #{x ∈ Ico 0 n | (x / D) % μ = r} ≤ #(Ico 0 (n / μ + D)) := by
    refine card_le_card_of_injOn (fun x => x / D / μ * D + x % D) ?_ ?_
    · intro x hx
      obtain ⟨h1, -⟩ := mem_filter.1 (mem_coe.1 hx)
      rw [mem_Ico] at h1
      have h3 := Int.emod_nonneg x hD.ne'
      have h4 := Int.emod_lt_of_pos x hD
      have h5 : 0 ≤ x / D / μ := Int.ediv_nonneg (Int.ediv_nonneg h1.1 hD.le) hμ.le
      have h6 : x / D / μ * D ≤ n / μ := by
        rw [Int.le_ediv_iff_mul_le hμ]
        have a1 := Int.ediv_mul_le (x / D) hμ.ne'
        have a2 := Int.ediv_mul_le x hD.ne'
        nlinarith
      refine mem_coe.2 (mem_Ico.2 ⟨by positivity, ?_⟩)
      change x / D / μ * D + x % D < _
      omega
    · intro x hx y hy hxy
      obtain ⟨-, h1⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨-, h2⟩ := mem_filter.1 (mem_coe.1 hy)
      change x / D / μ * D + x % D = y / D / μ * D + y % D at hxy
      have a1 : x % D = y % D := by
        have := congrArg (· % D) hxy
        simpa [Int.add_emod, Int.mul_emod_left] using this
      have a2 : x / D / μ = y / D / μ := by
        rw [a1] at hxy
        exact mul_right_cancel₀ hD.ne' (add_right_cancel hxy)
      have a3 : x / D = y / D := by rw [← Int.mul_ediv_add_emod (x / D) μ, ← Int.mul_ediv_add_emod (y / D) μ, a2, h1, h2]
      rw [← Int.mul_ediv_add_emod x D, ← Int.mul_ediv_add_emod y D, a3, a1]
  rw [Int.card_Ico] at h
  have h1 : 0 ≤ n / μ := Int.ediv_nonneg hn hμ.le
  omega

theorem div_block {D i x : ℤ} (hD : 0 < D) : x / D = i ↔ D * i ≤ x ∧ x < D * i + D := by
  rw [Int.ediv_eq_iff_of_pos hD]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- few blocks have many exceptional letters -/
theorem fiber (n D : ℤ) (hD : 0 < D) (B : Finset ℤ) (hB : B ⊆ Ico 0 (n / D)) (W : ℤ → Prop) (K c : ℕ)
    (h : ∀ i ∈ B, c ≤ K * #{y ∈ Ico (D * i) (D * i + D) | W y}) : #B * c ≤ K * #{y ∈ Ico 0 n | W y} := by
  have h1 : #B • c ≤ ∑ i ∈ B, K * #{y ∈ Ico (D * i) (D * i + D) | W y} := card_nsmul_le_sum _ _ _ h
  have h2 : ∑ i ∈ B, #{y ∈ Ico (D * i) (D * i + D) | W y} ≤ #{y ∈ Ico 0 n | W y} := by
    rw [← card_biUnion]
    · refine card_le_card fun y hy => ?_
      obtain ⟨i, h3, h4⟩ := mem_biUnion.1 hy
      obtain ⟨h5, h6⟩ := mem_filter.1 h4
      obtain ⟨h7, h8⟩ := mem_Ico.1 (hB h3)
      rw [mem_Ico] at h5
      have h9 := Int.mul_ediv_self_le (x := n) hD.ne'
      refine mem_filter.2 ⟨mem_Ico.2 ⟨by nlinarith, by nlinarith⟩, h6⟩
    · intro i _ j _ hij
      refine disjoint_left.2 fun y h3 h4 => hij ?_
      have h5 := mem_Ico.1 (mem_filter.1 h3).1
      have h6 := mem_Ico.1 (mem_filter.1 h4).1
      rw [← (div_block hD).2 h5, ← (div_block hD).2 h6]
  rw [← mul_sum, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-- few letters lie in blocks with a bad zone -/
theorem bad_blocks (n D : ℤ) (hD : 0 < D) (hn : 0 ≤ n) (Bad : ℤ → Prop) (W : ℤ → Prop) (K c : ℕ)
    (h : ∀ i, Bad i → c ≤ K * #{y ∈ Ico (D * i) (D * i + D) | W y}) :
    (c : ℤ) * #{x ∈ Ico 0 n | Bad (x / D)} ≤ c * D + D * (K * #{y ∈ Ico 0 n | W y}) := by
  set B : Finset ℤ := {i ∈ Ico 0 (n / D) | Bad i}
  have h1 := fiber n D hD B (filter_subset _ _) W K c fun i hi => h i (mem_filter.1 hi).2
  have h2 : ({x ∈ Ico 0 n | Bad (x / D)} : Finset ℤ) ⊆ Ico (D * (n / D)) (D * (n / D) + D) ∪ B.biUnion fun i => Ico (D * i) (D * i + D) := by
    intro x hx
    obtain ⟨h3, h4⟩ := mem_filter.1 hx
    rw [mem_Ico] at h3
    have h5 := (div_block hD).1 (rfl : x / D = x / D)
    have h6 := (div_block hD).1 (rfl : n / D = n / D)
    rw [mem_union]
    by_cases h7 : x / D < n / D
    · exact Or.inr (mem_biUnion.2 ⟨x / D, mem_filter.2 ⟨mem_Ico.2 ⟨Int.ediv_nonneg h3.1 hD.le, h7⟩, h4⟩, mem_Ico.2 h5⟩)
    · have h8 : x / D = n / D := le_antisymm (Int.ediv_le_ediv hD h3.2.le) (not_lt.1 h7)
      exact Or.inl (mem_Ico.2 (h8 ▸ h5))
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  have h4 : #(B.biUnion fun i => Ico (D * i) (D * i + D)) ≤ #B * D.toNat := card_biUnion_le_card_mul _ _ _ fun i _ => by simp
  have h5 : #(Ico (D * (n / D)) (D * (n / D) + D)) = D.toNat := by simp
  have h6 : (#{x ∈ Ico 0 n | Bad (x / D)} : ℤ) ≤ D + #B * D := by
    have : #{x ∈ Ico 0 n | Bad (x / D)} ≤ D.toNat + #B * D.toNat := by omega
    have h7 : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD.le
    have h8 := (Nat.cast_le (α := ℤ)).2 this
    simpa only [Nat.cast_add, Nat.cast_mul, h7] using h8
  have h7 : (#B : ℤ) * c ≤ K * #{y ∈ Ico 0 n | W y} := by exact_mod_cast h1
  have h8 : (0 : ℤ) ≤ c := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h6 h8, mul_le_mul_of_nonneg_left h7 hD.le]

/-- a letter and its words of near letters stay inside the zone -/
theorem within_of {H G L : ℤ} {p : Equiv.Perm ℤ} {x a r : ℤ} (h1 : ∀ u, Ball p 50 x u → u / H = x / H → |u - x| ≤ G)
    (h2 : G + 10 ≤ x % L) (h3 : x % L + G + 10 ≤ L) (ha : a ≤ L * (x / L)) (hr : L * (x / L) + L ≤ r) : Within H p 50 x a r := by
  intro u hu hi
  have h4 := abs_le.1 (h1 u hu hi)
  have h5 := Int.mul_ediv_add_emod x L
  constructor <;> omega

theorem ball_fin (p : Equiv.Perm ℤ) (x : ℤ) (k : ℕ) : ∃ T : Finset ℤ, #T ≤ 6 ^ k ∧ ∀ y, Ball p k x y → y ∈ T := by
  induction k with
  | zero => exact ⟨{x}, by simp, fun y h => by cases h; simp⟩
  | succ k ih =>
    obtain ⟨T, h1, h2⟩ := ih
    refine ⟨T ∪ T.image (· + 1) ∪ T.image (· - 1) ∪ T.image p ∪ T.image p.symm, ?_, ?_⟩
    · have := card_four _ T T (· + 1) (· - 1) p p.symm (subset_refl (T ∪ T.image (· + 1) ∪ T.image (· - 1) ∪ T.image p ∪ T.image p.symm))
      rw [pow_succ]; omega
    · rintro y ⟨z, h3, h4⟩
      have h5 := h2 z h3
      simp only [mem_union, mem_image]
      rcases h4 with rfl | h4 | h4 | h4 | h4
      · exact Or.inl (Or.inl (Or.inl (Or.inl h5)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, h5, h4.symm⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨z, h5, h4.symm⟩))
      · exact Or.inl (Or.inr ⟨z, h5, h4.symm⟩)
      · exact Or.inr ⟨z, h5, by rw [← h4]; simp⟩

/-- a place depends on few phases -/
theorem place_few {H : ℤ} {p : Equiv.Perm ℤ} {Gd : (ℤ → ZMod 3) → ℤ → Prop} {Gd₂ : ℤ → ℤ → Prop} {Dp : ℤ → Prop} {χ : ℤ → ZMod 3} {R a : ℤ}
    (h : Place H p (Loc H p Gd) Gd₂ Dp χ R a) :
    ∃ D : Finset ℤ, #D ≤ 1 + 3 * 6 ^ 50 ∧ ∀ φ : ℤ → ZMod 3, (∀ j ∈ D, φ j = χ j) → Place H p Gd Gd₂ Dp φ R a := by
  obtain ⟨h0, h | ⟨x₁, x₁', x₂, x₂', x₃, x₃', g1, g2, g3, hw⟩⟩ := h
  · refine ⟨{a / H}, by simp, fun φ hφ => ⟨h0, Or.inl ?_⟩⟩
    rw [hφ _ (mem_singleton_self _)]; exact h
  · obtain ⟨T₁, a1, b1⟩ := ball_fin p x₁ 50
    obtain ⟨T₂, a2, b2⟩ := ball_fin p x₂ 50
    obtain ⟨T₃, a3, b3⟩ := ball_fin p x₃ 50
    refine ⟨{a / H} ∪ T₁.image (· / H) ∪ T₂.image (· / H) ∪ T₃.image (· / H), ?_, fun φ hφ => ⟨h0, Or.inr ⟨x₁, x₁', x₂, x₂', x₃, x₃', ?_⟩⟩⟩
    · have c1 := card_union_le ({a / H} ∪ T₁.image (· / H) ∪ T₂.image (· / H)) (T₃.image (· / H))
      have c2 := card_union_le ({a / H} ∪ T₁.image (· / H)) (T₂.image (· / H))
      have c3 := card_union_le {a / H} (T₁.image (· / H))
      have c4 := card_image_le (s := T₁) (f := (· / H))
      have c5 := card_image_le (s := T₂) (f := (· / H))
      have c6 := card_image_le (s := T₃) (f := (· / H))
      rw [card_singleton] at c3
      omega
    · simp only [mem_union, mem_singleton, mem_image] at hφ
      have g : ∀ {c x x'} {T : Finset ℤ}, (∀ y, Ball p 50 x y → y ∈ T) → (∀ y ∈ T, φ (y / H) = χ (y / H)) → Grp (Loc H p Gd) Gd₂ χ c x x' →
          Grp Gd Gd₂ φ c x x' := by
        rintro c x x' T h1 h2 ⟨h3, h4, h5⟩
        refine ⟨h3, h4, h5.imp (fun h => ⟨h.1, h.2 φ fun y h6 _ => h2 y (h1 y h6)⟩) id⟩
      rw [hφ (a / H) (Or.inl (Or.inl (Or.inl rfl)))]
      exact ⟨g b1 (fun y hy => hφ _ (Or.inl (Or.inl (Or.inr ⟨y, hy, rfl⟩)))) g1, g b2 (fun y hy => hφ _ (Or.inl (Or.inr ⟨y, hy, rfl⟩))) g2,
        g b3 (fun y hy => hφ _ (Or.inr ⟨y, hy, rfl⟩)) g3, hw⟩
end Pancake.Three
