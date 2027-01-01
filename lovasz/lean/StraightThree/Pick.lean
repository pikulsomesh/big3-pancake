import StraightThree.Rainbow
import StraightRot.Two

/-! The choice of pairwise separate hexagons if `m = 3`: they exist, or the number of points is odd
(`STRAIGHT_THREE.md`, section 5). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

/-- The point of `x` is on a free hexagon with `s^j a D` or with `s^j b D`. -/
def Out (D : Subgroup G) (a b s : G) (j : ℤ) (x : G) : Prop :=
  ∃ v, Fre D a b v ∧ (Co D (s ^ j * a) v ∨ Co D (s ^ j * b) v) ∧ ∃ y, (y = a ∨ y = b) ∧ Co D (v * y) x

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

/-- **One hexagon for every pair, or one set of points.** If `m ≥ 2` and there are no rings, such hexagons
exist, or the free hexagons at all pairs `s^j a D`, `s^j b D` have the same other points. -/
lemma pick_or (h4 : 2 ≤ m) (h : ¬ RSe D a b s) : (∃ w, Pick D a b s m w) ∨
    ∀ i j : Fin m, ∀ x, Out D a b s ((i : ℕ) : ℤ) x → Out D a b s ((j : ℕ) : ℤ) x := by
  have hab := g.ab_ne
  let sd : Bool → G := fun β => if β then a else b
  have sd_or : ∀ β, sd β = a ∨ sd β = b := fun β => by cases β <;> simp [sd]
  have sd_inj : ∀ β β', sd β = sd β' → β = β' := fun β β' h => by
    cases β <;> cases β' <;> simp [sd, hab, hab.symm] at h ⊢
  have sd_not : ∀ β, sd β = a ∧ sd (!β) = b ∨ sd β = b ∧ sd (!β) = a := fun β => by
    cases β <;> simp [sd]
  let K := Bool × Fin (m - 1)
  let vx : Fin m → K → G := fun j p => s ^ ((j : ℕ) : ℤ) * sd p.1 * s ^ ((p.2 : ℕ) + 1)
  let pt : Fin m → K × Bool → G ⧸ D := fun j q => ((vx j q.1 * sd q.2 : G) : G ⧸ D)
  have hlt : ∀ i : Fin (m - 1), (i : ℕ) + 1 < m := fun i => by have := i.2; omega
  have hco : ∀ (j : Fin m) (p : K), Co D (s ^ ((j : ℕ) : ℤ) * sd p.1) (vx j p) := fun j p =>
    Co.of_mem _ (D.pow_mem g.sD _)
  have hF : ∀ (j : Fin m) (p : K), Fre D a b (vx j p) := fun j p => by
    rcases p with ⟨β, i⟩
    cases β
    · exact g.fre_swap.2 (by simpa [vx, sd] using g.swap.fre_nat ((j : ℕ) : ℤ) (Nat.succ_pos i) (hlt i))
    · simpa [vx, sd] using g.fre_nat ((j : ℕ) : ℤ) (Nat.succ_pos i) (hlt i)
  have hχ : ∀ (j : Fin m) (p : K), χ (vx j p) = 1 := fun j p => by
    change χ (s ^ ((j : ℕ) : ℤ) * sd p.1 * s ^ ((p.2 : ℕ) + 1)) = 1
    rw [g.χm, g.χm, g.χsj, g.χy (sd_or _), ← zpow_natCast, g.χsj]; decide
  -- two selected points of one class
  have hinj : ∀ j, Function.Injective (pt j) := by
    rintro j ⟨⟨β₁, i⟩, β⟩ ⟨⟨β₁', i'⟩, β'⟩ he
    have he : Co D (vx j (β₁, i) * sd β) (vx j (β₁', i') * sd β') := co_iff.2 he
    have h1 := hco j (β₁, i)
    have h2 := hco j (β₁', i')
    have hsame : β₁ = β₁' := by
      cases β₁ <;> cases β₁'
      · rfl
      · exact absurd he.symm (g.ring_RS h (hF _ _) (hF _ _) h2 h1 (sd_or _) (sd_or _))
      · exact absurd he (g.ring_RS h (hF _ _) (hF _ _) h1 h2 (sd_or _) (sd_or _))
      · rfl
    subst hsame
    obtain ⟨k1, k2⟩ := g.same_hex ((hχ _ _).trans (hχ _ _).symm) (sd_or _) (sd_or _) (h1.symm.trans h2) he
    obtain rfl := sd_inj _ _ k1
    obtain ⟨u, hu, hu'⟩ := g.zx' (vx j (β₁, i)) k2
    rw [mul_inv_cancel_left] at hu'
    have h3 := g.pos_eq hu hu'
    have h4 := dvd_small (hlt i) (hlt i') h3
    obtain rfl : i = i' := Fin.ext (by omega)
    rfl
  let N : Fin m → Finset (G ⧸ D) := fun j => univ.image (pt j)
  let μ : Fin m → G ⧸ D → G ⧸ D := fun j q =>
    if h : ∃ p, pt j p = q then pt j (h.choose.1, !h.choose.2) else q
  have hμ : ∀ j p, μ j (pt j p) = pt j (p.1, !p.2) := fun j p => by
    have h' : ∃ p', pt j p' = pt j p := ⟨p, rfl⟩
    have h1 := hinj j h'.choose_spec
    simp only [μ, h', dite_true]
    rw [h1]
  have hmem : ∀ j q, q ∈ N j ↔ ∃ p, pt j p = q := fun j q => by simp [N]
  have hcard : ∀ j, (N j).card + 4 = 4 * Fintype.card (Fin m) := fun j => by
    rw [card_image_of_injective _ (hinj j), card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  rcases rainbow_or (N := N) (μ := μ)
    (fun j q hq => by
      obtain ⟨p, rfl⟩ := (hmem j q).1 hq
      rw [hμ]; exact (hmem _ _).2 ⟨_, rfl⟩)
    (fun j q hq => by
      obtain ⟨p, rfl⟩ := (hmem j q).1 hq
      rw [hμ, hμ, Bool.not_not])
    (fun j q hq => by
      obtain ⟨p, rfl⟩ := (hmem j q).1 hq
      rw [hμ]; intro he
      have := congrArg Prod.snd (hinj j he)
      simp at this)
    hcard (by rw [Fintype.card_fin]; exact h4) with ⟨x, hx, hd⟩ | hN
  swap
  · -- the same points
    refine Or.inr fun i j x hx => ?_
    have h1 : ∀ (j : Fin m) x, Out D a b s ((j : ℕ) : ℤ) x ↔ (x : G ⧸ D) ∈ N j := by
      intro j x
      rw [hmem]
      constructor
      · rintro ⟨v, hFv, hv, y, hy, hyx⟩
        -- the position of the hexagon of `v`
        obtain ⟨β₁, hβ₁⟩ : ∃ β₁, Co D (s ^ ((j : ℕ) : ℤ) * sd β₁) v := by
          rcases hv with hv | hv
          exacts [⟨true, by simpa [sd] using hv⟩, ⟨false, by simpa [sd] using hv⟩]
        obtain ⟨v', hv'F, hv'1, y', hy', hv'x⟩ : ∃ v', Fre D a b v' ∧
            (∃ k : ℤ, v' = s ^ ((j : ℕ) : ℤ) * sd β₁ * s ^ k) ∧ ∃ y', (y' = a ∨ y' = b) ∧
              Co D (v' * y') x := by
          obtain ⟨k, hk | hk⟩ := g.dih _ hβ₁
          · exact ⟨v, hFv, ⟨k, by rw [← hk, mul_inv_cancel_left]⟩, y, hy, hyx⟩
          · refine ⟨v * t, g.fre_t hFv, ⟨k, ?_⟩, ?_⟩
            · calc v * t = s ^ ((j : ℕ) : ℤ) * sd β₁ * ((s ^ ((j : ℕ) : ℤ) * sd β₁)⁻¹ * v) * t := by
                    rw [mul_inv_cancel_left]
                _ = _ := by rw [hk, mul_assoc, mul_assoc (s ^ k), g.t2, mul_one]
            · rcases hy with rfl | rfl
              · refine ⟨b, Or.inr rfl, Co.trans ?_ hyx⟩
                rw [mul_assoc, g.tb']; exact g.bt_co v
              · refine ⟨a, Or.inl rfl, Co.trans ?_ hyx⟩
                rw [mul_assoc, g.ta']; exact g.at_co v
        obtain ⟨k, hk⟩ := hv'1
        obtain ⟨i, hi, u, hu, hsu⟩ := g.split k
        have hi0 : i ≠ 0 := by
          rintro rfl
          obtain ⟨u', hu', hu''⟩ := g.zx' (s ^ ((j : ℕ) : ℤ) * sd β₁) hu
          rw [pow_zero, one_mul] at hsu
          have h5 : v' = u' * s ^ ((j : ℕ) : ℤ) * sd β₁ := by rw [hk, hsu, hu'', mul_assoc u']
          have h6 : u' * s ^ ((j : ℕ) : ℤ) ∈ D := D.mul_mem (g.ND hu') (g.sjD _)
          have h7 : v' * sd β₁ ∈ D := by
            rw [h5, mul_assoc]
            have : sd β₁ * sd β₁ = 1 := by rcases sd_or β₁ with e | e <;> rw [e]; exacts [g.a2, g.b2]
            rw [this, mul_one]; exact h6
          rcases sd_or β₁ with e | e <;> rw [e] at h7
          exacts [hv'F.2.1 h7, hv'F.2.2 h7]
        obtain ⟨β, rfl⟩ : ∃ β, y' = sd β := by
          rcases hy' with rfl | rfl
          exacts [⟨true, by simp [sd]⟩, ⟨false, by simp [sd]⟩]
        refine ⟨((β₁, ⟨i - 1, by omega⟩), β), co_iff.1 (Co.trans ?_ hv'x)⟩
        have h5 : v' = vx j (β₁, ⟨i - 1, by omega⟩) * u := by
          change _ = s ^ ((j : ℕ) : ℤ) * sd β₁ * s ^ (i - 1 + 1) * u
          rw [hk, hsu, Nat.sub_add_cancel (by omega), mul_assoc (s ^ ((j : ℕ) : ℤ) * sd β₁)]
        obtain ⟨u', hu', hu''⟩ := g.zx' (vx j (β₁, ⟨i - 1, by omega⟩)) hu
        rw [h5, hu'', mul_assoc u']
        exact g.co_N hu'
      · rintro ⟨⟨p, β⟩, hp⟩
        refine ⟨vx j p, hF j p, ?_, sd β, sd_or β, co_iff.2 hp⟩
        have := hco j p
        rcases sd_or p.1 with e | e <;> rw [e] at this
        exacts [Or.inl this, Or.inr this]
    rw [h1] at hx ⊢
    rwa [← hN i j]
  refine Or.inl ?_
  have hx' : ∀ j, ∃ p, pt j p = x j := fun j => (hmem j _).1 (hx j)
  choose q hq using hx'
  refine ⟨fun j => vx j (q j).1, ⟨fun j => ⟨(q j).1.2 + 1, Nat.succ_pos _, hlt _, ?_⟩, ?_⟩⟩
  · rcases sd_or (q j).1.1 with e | e
    · left; change _ * sd _ * _ = _; rw [e]
    · right; change _ * sd _ * _ = _; rw [e]
  · intro i j hij y y' hy hy' hc
    have hsd : ∀ y, (y = a ∨ y = b) → ∃ β, y = sd β := by
      rintro y (rfl | rfl)
      exacts [⟨true, by simp [sd]⟩, ⟨false, by simp [sd]⟩]
    obtain ⟨β, rfl⟩ := hsd y hy
    obtain ⟨β', rfl⟩ := hsd y' hy'
    have hin : ∀ j β, pt j ((q j).1, β) ∈ ({x j, μ j (x j)} : Finset (G ⧸ D)) := fun j β => by
      rw [← hq j, hμ, mem_insert, mem_singleton]
      by_cases h1 : β = (q j).2
      · left; rw [h1]
      · right; rw [Bool.eq_not.2 h1]
    have h1 := hin i β
    have h2 := hin j β'
    have h3 : pt i ((q i).1, β) = pt j ((q j).1, β') := co_iff.1 hc
    rw [h3] at h1
    exact disjoint_left.1 (hd i j hij) h1 h2

end Geo

end Straight
