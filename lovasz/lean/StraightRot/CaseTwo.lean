import StraightRot.Hexagon
import StraightRot.Rainbow

/-! The case without rings of three hexagons: every merged pair of points gets its own hexagon
(`STRAIGHT_OVERLAP.md`, section 4). -/

namespace Straight

universe u

open Finset
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G]

/-- One free hexagon for every pair `s^j a D`, `s^j b D`, and no two of them have a common point. -/
structure Pick (D : Subgroup G) (a b s : G) (m : ℕ) (w : Fin m → G) : Prop where
  pos : ∀ j : Fin m, ∃ i : ℕ, 0 < i ∧ i < m ∧
    (w j = s ^ ((j : ℕ) : ℤ) * a * s ^ i ∨ w j = s ^ ((j : ℕ) : ℤ) * b * s ^ i)
  dis : ∀ i j : Fin m, i ≠ j → ∀ y y', (y = a ∨ y = b) → (y' = a ∨ y' = b) → ¬ Co D (w i * y) (w j * y')

lemma Pick.swap {D : Subgroup G} {a b s : G} {m : ℕ} {w : Fin m → G} (W : Pick D a b s m w) :
    Pick D b a s m w where
  pos j := by obtain ⟨i, h1, h2, h3⟩ := W.pos j; exact ⟨i, h1, h2, h3.symm⟩
  dis i j h y y' hy hy' := W.dis i j h y y' hy.symm hy'.symm

lemma co_iff {D : Subgroup G} {x y : G} : Co D x y ↔ (x : G ⧸ D) = (y : G ⧸ D) := QuotientGroup.eq.symm

namespace Geo
variable {a b c t s z : G} {m : ℕ} {D : Subgroup G} {χ : G → ZMod 2} (g : Geo a b c t s z m D χ)
include g

/-- If there are no rings, the other two points of a free hexagon at a neighbour of `D` are not neighbours. -/
lemma outer (h : ¬ RSe D a b s) {v y : G} (hF : Fre D a b v) (h1 : IsR D a s v ∨ IsR D b s v)
    (hy : y = a ∨ y = b) : ¬ IsR D a s (v * y) ∧ ¬ IsR D b s (v * y) := by
  rcases h1 with h1 | h1
  · refine ⟨g.ring_RR h hF h1 hy, fun h2 => h ⟨v, hF, h1, ?_⟩⟩
    rcases hy with rfl | rfl
    exacts [Or.inl h2, Or.inr h2]
  · have h' : ¬ RSe D b a s := fun h2 => h (g.swap.rse_swap h2)
    refine ⟨fun h2 => h' ⟨v, g.fre_swap.1 hF, h1, ?_⟩, g.swap.ring_RR h' (g.fre_swap.1 hF) h1 hy.symm⟩
    rcases hy with rfl | rfl
    exacts [Or.inr h2, Or.inl h2]

lemma ab_ne : a ≠ b := fun h => g.ne_ab 1 (Co.of_eq (by rw [h]))

lemma third (x : G) {y y' : G} (hy : y = a ∧ y' = b ∨ y = b ∧ y' = a) : Co D (x * y * y') (x * y') := by
  rcases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [mul_assoc]
  exacts [g.at_co x, g.bt_co x]

/-- **One hexagon for every pair.** If `m ≥ 4` and there are no rings, such hexagons exist. -/
lemma exists_pick (h4 : 4 ≤ m) (h : ¬ RSe D a b s) : ∃ w, Pick D a b s m w := by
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
  have hcard : ∀ j, 4 * Fintype.card (Fin m) ≤ (N j).card + 4 := fun j => by
    rw [card_image_of_injective _ (hinj j), card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨x, hx, hd⟩ := rainbow (N := N) (μ := μ)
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
    hcard (by rw [Fintype.card_fin]; exact h4) (by
      intro i j hij q hq hq' he
      obtain ⟨p, rfl⟩ := (hmem i q).1 hq
      obtain ⟨p', hp'⟩ := (hmem j _).1 hq'
      rw [hμ, ← hp', hμ] at he
      have h1 : Co D (vx i p.1 * sd p.2) (vx j p'.1 * sd p'.2) := co_iff.2 hp'.symm
      have h2 : Co D (vx i p.1 * sd !p.2) (vx j p'.1 * sd !p'.2) := co_iff.2 he
      have h3 := ((g.third (vx i p.1) (sd_not p.2)).trans h2).trans (g.third (vx j p'.1) (sd_not p'.2)).symm
      obtain ⟨k1, k2⟩ := g.same_hex (by rw [g.χm (vx i p.1), g.χm (vx j p'.1), hχ, hχ, g.χy (sd_or _), g.χy (sd_or _)])
        (sd_or _) (sd_or _) h1 h3
      have h5 := sd_inj _ _ k1
      have h6 : p.2 = p'.2 := by simpa using h5
      have h7 := g.zx (sd p.2) k2
      have e : sd p.2 * ((vx i p.1 * sd p.2)⁻¹ * (vx j p'.1 * sd p'.2)) * (sd p.2)⁻¹ =
          (vx i p.1)⁻¹ * vx j p'.1 := by rw [← h6]; group
      rw [e] at h7
      have h8 : Co D (vx i p.1) (vx j p'.1) := g.ND h7
      have h9 := ((hco i p.1).trans h8).trans (hco j p'.1).symm
      have hne : ¬ (m : ℤ) ∣ ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ) := fun h => hij (Fin.ext (dvd_small i.2 j.2 h))
      rcases sd_or p.1.1 with e1 | e1 <;> rcases sd_or p'.1.1 with e2 | e2 <;> rw [e1, e2] at h9
      · exact hne (g.sa_co h9)
      · exact g.not_RS ⟨_, h9⟩ ⟨_, Co.refl _⟩
      · exact g.not_RS ⟨_, h9.symm⟩ ⟨_, Co.refl _⟩
      · exact hne (g.swap.sa_co h9))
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
