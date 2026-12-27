import ShortRel.SixRots

/-! The six points of the walk, and the reduction of the forest to groups where `(bc)ᵈ = 1`, `d` the number
of neighbours of a point (`lovasz/SIX_POINTS.md`, sections 2 and 4). -/

namespace ShortRel

open HardCase
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {χ : G →* ℤˣ}

lemma ncard_six (X : SixPts a b c) : (sixPoints a b c (Subgroup.closure {b, c})).ncard = 6 := by
  have e : sixPoints a b c (Subgroup.closure {b, c}) =
      (fun k => ((start a (six b c) k : G) : G ⧸ Subgroup.closure {b, c})) '' (Finset.range 6 : Set ℕ) := by
    ext x
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by simpa using hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, by simpa using hk, rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro k hk l hl h
  exact X.dist k (by simpa using hk) l (by simpa using hl) (QuotientGroup.eq.1 h)

/-- The two inner triples start at steps `0` and `3`. -/
lemma six_tri (R : Rel a b c) {k : ℕ} (hk : k = 0 ∨ k = 3) :
    tri a b (Subgroup.closure {b, c}) (start a (six b c) k * c) =
      {((start a (six b c) k : G) : G ⧸ Subgroup.closure {b, c}),
        ((start a (six b c) (k + 1) : G) : G ⧸ Subgroup.closure {b, c}),
        ((start a (six b c) (k + 2) : G) : G ⧸ Subgroup.closure {b, c})} := by
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have s0 : six b c k = c := by rcases hk with rfl | rfl <;> simp [six]
  have s1 : six b c (k + 1) = b := by rcases hk with rfl | rfl <;> simp [six]
  have e1 : start a (six b c) (k + 1) = start a (six b c) k * c * a := by rw [start, s0]
  have e2 : start a (six b c) (k + 2) = start a (six b c) k * c * b * a * b := by
    rw [show k + 2 = k + 1 + 1 from rfl, start, s1, e1]
    simp only [mul_assoc]
    rw [show a * (b * a) = b * (a * b) by simpa only [mul_assoc] using R.braid]
  rw [e1, e2, tri]
  rw [QuotientGroup.mk_mul_of_mem _ hcD, QuotientGroup.mk_mul_of_mem _ hbD]
  congr!

lemma start_six (R : Rel a b c) : start a (six b c) 6 = 1 := by
  have e : start a (six b c) 6 = c * (a * b * a) * c * a * (c * (a * b * a) * c * a) := by
    simp [start, six, mul_assoc]
  rw [e]
  calc _ = c * (a * b * a) * c * a * (a * (c * (a * b * a) * c)) := by rw [R.sa]
    _ = 1 := by simp only [mul_assoc, R.aa, R.bb, R.cc, R.c2]

/-- Every point of the walk has a neighbour on the walk. -/
lemma six_nb (R : Rel a b c) {x : G ⧸ Subgroup.closure {b, c}}
    (hx : x ∈ sixPoints a b c (Subgroup.closure {b, c})) :
    ∃ h : G, (h : G ⧸ Subgroup.closure {b, c}) = x ∧
      ((h * a : G) : G ⧸ Subgroup.closure {b, c}) ∈ sixPoints a b c (Subgroup.closure {b, c}) := by
  obtain ⟨k, hk, rfl⟩ := hx
  refine ⟨start a (six b c) k * six b c k, QuotientGroup.mk_mul_of_mem _ ?_, ?_⟩
  · unfold six; split_ifs <;> exact Subgroup.subset_closure (by simp)
  · change ((start a (six b c) (k + 1) : G) : G ⧸ Subgroup.closure {b, c}) ∈ _
    rcases (by omega : k + 1 < 6 ∨ k + 1 = 6) with h | h
    · exact ⟨k + 1, h, rfl⟩
    · rw [h, start_six R]; exact ⟨0, by omega, rfl⟩

lemma pts_of [Fintype G] (P : Par a b c χ) (haD : a ∉ Subgroup.closure {b, c}) :
    Pts a b c (Subgroup.closure {b, c}) :=
  ⟨⟨P.I.a2, P.I.b2, P.braid, Subgroup.subset_closure (by simp)⟩, P.I.c2, rfl, P.gen, haD⟩

/-- The forest for the six points of the walk. -/
def HasForest (a b c : G) : Prop :=
  ∃ S : Finset G, JoinsAll a b (sixPoints a b c (Subgroup.closure {b, c})) S ∧
    2 * S.card + 6 = Nat.card (G ⧸ Subgroup.closure {b, c})

/-- Divide by the rotations that fix two neighbours: it is enough to find the forest if `(bc)ᵈ = 1`. -/
theorem forest_of_quot [Fintype G] (P : Par a b c χ) (R : Rel a b c)
    (haD : a ∉ Subgroup.closure {b, c}) (hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c})))
    {d : ℕ} (hdn : (nbrs a (Subgroup.closure {b, c})).ncard = d) (hd : 6 ≤ d)
    (hf : ∀ (H : Type u) [Group H] [Fintype H] (a b c : H) (χ : H →* ℤˣ), Par a b c χ → Rel a b c →
      a ∉ Subgroup.closure {b, c} → Even (Nat.card (H ⧸ Subgroup.closure {b, c})) →
      (nbrs a (Subgroup.closure {b, c})).ncard = d → (b * c) ^ d = 1 → HasForest a b c) :
    HasForest a b c := by
  have X := six_pts P R haD (by omega)
  have hn := ncard_six X
  have hpow := pow_nbrs P R
  set K := rots a b c χ with hK
  have : K.Normal := rots_normal P
  have hbD : b ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hcD : c ∈ Subgroup.closure {b, c} := Subgroup.subset_closure (by simp)
  have hKD : ∀ x ∈ K, x ∈ Subgroup.closure {b, c} := fun x hx => hx.1
  let π := QuotientGroup.mk' K
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective K
  have hker : π.ker = K := QuotientGroup.ker_mk' K
  have hmD : (Subgroup.closure {b, c}).map π = Subgroup.closure {π b, π c} := map_D π
  have hmem : ∀ g : G, π g ∈ Subgroup.closure {π b, π c} → g ∈ Subgroup.closure {b, c} := by
    intro g h
    rw [← hmD] at h
    obtain ⟨d, h1, h2⟩ := h
    have h3 : d⁻¹ * g ∈ K := QuotientGroup.eq.1 h2
    have := Subgroup.mul_mem _ h1 (hKD _ h3)
    rwa [mul_inv_cancel_left] at this
  -- the points stay the same
  have hinj : Function.Injective (down π (Subgroup.closure {b, c})) := by
    intro x y h
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [down_mk, down_mk, QuotientGroup.eq, ← map_inv, ← map_mul, hmD] at h
    exact QuotientGroup.eq.2 (hmem _ h)
  have hsur : Function.Surjective (down π (Subgroup.closure {b, c})) := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, rfl⟩ := hπ x
    exact ⟨g, rfl⟩
  have hcard : Nat.card (G ⧸ Subgroup.closure {b, c}) =
      Nat.card ((G ⧸ K) ⧸ (Subgroup.closure {b, c}).map π) :=
    Nat.card_congr (Equiv.ofBijective _ ⟨hinj, hsur⟩)
  have hnb : (nbrs a (Subgroup.closure {b, c})).ncard =
      (nbrs (π a) ((Subgroup.closure {b, c}).map π)).ncard := by
    rw [← Set.ncard_image_of_injective _ hinj]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨π x, Subgroup.mem_map_of_mem π hx, by rw [down_mk, map_mul]⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by rw [down_mk, map_mul]⟩
  -- the relations stay true
  have R' : Rel (π a) (π b) (π c) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [← map_mul]
    · rw [R.a2, map_one]
    · rw [R.b2, map_one]
    · rw [R.c2, map_one]
    · rw [R.braid]
    · rw [R.sa]
    · rw [R.sb]
  have hle : K ≤ χ.ker := fun x hx => hx.2.2
  let χ' : G ⧸ K →* ℤˣ := QuotientGroup.lift K χ fun x hx => hle hx
  have hχ : ∀ g, χ' (π g) = χ g := fun g => rfl
  have ne1 : ∀ x : G, χ x = -1 → π x ≠ 1 := fun x hx h => by
    have := hχ x
    rw [h, map_one, hx] at this
    exact absurd this (by decide)
  have ne2 : ∀ x y : G, x⁻¹ * y ∉ K → π x ≠ π y := fun x y h h' => h (QuotientGroup.eq.1 h')
  have P' : Par (π a) (π b) (π c) χ' := by
    refine ⟨⟨R'.a2, R'.b2, R'.c2, ne1 a P.xa, ne1 b P.xb, ne1 c P.xc, ne2 a b fun h => haD ?_,
      ne2 a c fun h => haD ?_, ne2 b c fun h => ?_⟩, R'.braid, ?_, P.xa, P.xb, P.xc⟩
    · have := hKD _ h
      rw [P.ia] at this; exact (Subgroup.mul_mem_cancel_right _ hbD).1 this
    · have := hKD _ h
      rw [P.ia] at this; exact (Subgroup.mul_mem_cancel_right _ hcD).1 this
    · refine X.rot 1 (by omega) (by omega) ?_
      have := h.2.1
      rwa [P.ia, P.ib, ← pow_one (b * c)] at this
    · have : (Subgroup.closure ({a, b, c} : Set G)).map π = ⊤ := by
        rw [P.gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]; exact hπ
      rwa [MonoidHom.map_closure, Set.image_insert_eq, Set.image_pair] at this
  have hbc : (π b * π c) ^ (nbrs a (Subgroup.closure {b, c})).ncard = 1 := by
    rw [← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 hpow
  obtain ⟨S, hS, hSc⟩ := hf (G ⧸ K) (π a) (π b) (π c) χ' P' R' (fun h => haD (hmem a h))
    (by rw [← hmD, ← hcard]; exact hv) (by rw [← hmD, ← hnb]; exact hdn) (by rw [← hdn]; exact hbc)
  have X' := six_pts P' R' (fun h => haD (hmem a h)) (by rw [← hmD, ← hnb]; omega)
  have hn' := ncard_six X'
  rw [← hmD] at hS hSc hn'
  obtain ⟨T, hT, hTc⟩ := lift_forest (D := Subgroup.closure {b, c}) hπ
    ⟨P.I.a2, P.I.b2, P.braid, hbD⟩
    (fun n hn => rots_a P (by rw [hker] at hn; exact hn)) (fun n hn => rots_b P (by rw [hker] at hn; exact hn))
    (show (sixPoints (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π)).Nonempty from
      ⟨_, 0, by omega, rfl⟩) hS (by rw [hn']; exact hSc)
  have e : down π (Subgroup.closure {b, c}) ⁻¹'
      sixPoints (π a) (π b) (π c) ((Subgroup.closure {b, c}).map π) =
      sixPoints a b c (Subgroup.closure {b, c}) := by
    ext x
    constructor
    · rintro ⟨k, hk, h⟩
      refine ⟨k, hk, hinj ?_⟩
      rw [h, down_mk, six_lift]
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, hk, by rw [down_mk, six_lift]⟩
  rw [e] at hT hTc
  exact ⟨T, hT, by rw [← hTc, hn]⟩

end ShortRel
