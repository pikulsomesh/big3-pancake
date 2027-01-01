import HardCase.LoopSides

/-! For `|ac|` and `|bc|` odd, a path outside the loop `(abac)ᵏ` joins one of the points `xᵢ` to one of the points `yⱼ`.
Otherwise the elements at the points `xᵢ` and at the points that they reach form a surface, which is impossible by
`HardCase/LoopParity.lean`. Nothing is assumed about the `⟨a, c⟩`-cosets. -/

namespace OrderFiveNine

universe u

open TheoremD HardCase
open Classical

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ} {D : Subgroup G} {Z : Finset (G ⧸ D)}

local notation "T0" => Subgroup.zpowers (turn a b c)

/-- `p` is joined to an exit of one of the points `xᵢ` -/
def FromX (a b c : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) (p : G ⧸ D) : Prop :=
  ∃ g, (∃ τ ∈ Subgroup.zpowers (turn a b c), τ⁻¹ * g ∈ D) ∧ ¬ LoopX.Ring a b c g ∧ HardCase.Rel a b D Z (g * a : G) p

lemma piece (H : LoopX a b c χ D Z) (hm : 3 ≤ orderOf (b * c)) (hy : ∀ g, OutY a b c D g → ¬ FromX a b c D Z (g * a : G)) :
    Surface.Piece (turn a b c) (b * c) (a * b)
      {g | χ g = 1 ∧ ((∃ τ ∈ T0, τ⁻¹ * g ∈ D) ∨ FromX a b c D Z (g : G))} := by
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
      rcases h2 with ⟨τ, hτ, h2⟩ | ⟨g0, h0, h0', h2⟩
      · by_cases hr : LoopX.Ring a b c g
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
          refine ⟨τ * (turn a b c)⁻¹, Subgroup.mul_mem _ hτ (Subgroup.inv_mem _ (Subgroup.mem_zpowers _)), ?_⟩
          have : (τ * (turn a b c)⁻¹)⁻¹ * (g * a) = b := by
            rw [h4]
            calc _ = turn a b c * (c * b) * a := by group
              _ = b := by rw [H.t_cb, mul_assoc, H.P.I.a2, mul_one]
          rw [this]; exact H.bD
        · have hz : ((g * a : G) : G ⧸ D) ∉ Z := H.off ((H.mz g).2 ⟨τ, hτ, Or.inl h2⟩) hr
          exact Or.inr ⟨g, ⟨τ, hτ, h2⟩, hr, .refl hz⟩
      · by_cases hz : ((g * a : G) : G ⧸ D) ∈ Z
        · have hr : ¬ LoopX.Ring a b c (g * a) := fun h =>
            h2.2.1 (H.onZ_of_ring ((H.ring_mul (Or.inl rfl)).1 h))
          obtain ⟨τ, hτ, h5 | h5⟩ := (H.mz _).1 hz
          · exact Or.inl ⟨τ, hτ, h5⟩
          · refine absurd ?_ (hy (g * a) ⟨τ, hτ, h5, hr⟩)
            rw [mul_assoc g, H.P.I.a2, mul_one]
            exact ⟨g0, h0, h0', h2⟩
        · exact Or.inr ⟨g0, h0, h0', h2.trans (Rel.of_tri (g := g) h2.2.1 hz (by simp [tri]) (by simp [tri]))⟩
    · -- `g = τca` is at a point `yᵢ`
      have e1 : g = g * a * c * (c * a) := by
        simp only [mul_assoc, H.P.cc, H.P.I.a2, mul_one]
      generalize g * a * c = τ at *
      have e2 : g = τ * (turn a b c)⁻¹ * a * b := by
        rw [e1]
        calc _ = τ * (turn a b c)⁻¹ * (turn a b c * (c * a)) := by group
          _ = _ := by rw [H.t_ca]; simp only [mul_assoc]
      have hs := Subgroup.mul_mem _ h (Subgroup.inv_mem _ (Subgroup.mem_zpowers (turn a b c)))
      rcases h2 with ⟨σ, hσ, h2⟩ | ⟨g0, h0, h0', h2⟩
      · rw [e2] at h2
        simp only [← mul_assoc] at h2
        rw [D.mul_mem_cancel_right H.bD, mul_assoc σ⁻¹] at h2
        exact H.x3 _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) hs) h2
      · refine h2.2.1 ?_
        rw [e2, H.pb]; exact H.onZ_y hs

/-- **Parity.** An exit of a point `xᵢ` and an exit of a point `yⱼ` are joined outside the loop. -/
theorem parity_link [Finite G] (H : LoopX a b c χ D Z) (hl : Odd (orderOf (a * c))) (hm : 3 ≤ orderOf (b * c)) (hmo : Odd (orderOf (b * c))) :
    ∃ g g', (∃ τ ∈ T0, τ⁻¹ * g ∈ D) ∧ ¬ LoopX.Ring a b c g ∧ OutY a b c D g' ∧ HardCase.Rel a b D Z (g * a : G) (g' * a : G) := by
  by_contra hne
  have S := piece H hm fun g' hg' ⟨g, h1, h2, h3⟩ => hne ⟨g, g', h1, h2, hg', h3⟩
  have : Fintype G := Fintype.ofFinite G
  have e : a * b * (b * c) = a * c := by simp only [mul_assoc, H.P.bb]
  exact S.not_odd hmo hl (pow_orderOf_eq_one _) (by rw [e, pow_orderOf_eq_one])

end OrderFiveNine
