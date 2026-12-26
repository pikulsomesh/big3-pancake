import HardCase.TheoremH

/-! Lifting a spanning forest of triples from a quotient `G → H` whose kernel `N` is inverted by
`a` and `b` (`lovasz/SHORT_RELATIONS.md`, section 3). -/

namespace ShortRel

open HardCase

universe u v

variable {G : Type u} [Group G] {H : Type v} [Group H] {a b c : G} {D : Subgroup G}

/-- The points of `H` below the points of `G`. -/
def down (φ : G →* H) (D : Subgroup G) : G ⧸ D → H ⧸ D.map φ :=
  Quotient.map' φ fun x y h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem φ h

@[simp] lemma down_mk (φ : G →* H) (g : G) : down φ D (g : G ⧸ D) = (φ g : H ⧸ D.map φ) := rfl

lemma down_eq {φ : G →* H} {g g' : G} :
    ((φ g : H) : H ⧸ D.map φ) = φ g' ↔ ∃ n ∈ φ.ker, (g' : G ⧸ D) = (g * n : G) := by
  rw [QuotientGroup.eq, ← map_inv, ← map_mul]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨g⁻¹ * g' * d⁻¹, by rw [MonoidHom.mem_ker, map_mul, ← h, ← map_mul]; simp, ?_⟩
    rw [QuotientGroup.eq]
    have : g'⁻¹ * (g * (g⁻¹ * g' * d⁻¹)) = d⁻¹ := by group
    rw [this]; exact D.inv_mem hd
  · rintro ⟨n, hn, h⟩
    refine ⟨n⁻¹ * (g⁻¹ * g'), ?_, by rw [map_mul, map_inv, MonoidHom.mem_ker.1 hn]; simp⟩
    have := QuotientGroup.eq.1 h.symm
    rwa [mul_inv_rev, mul_assoc] at this

/-- The number of points of `G` above one point of `H`. -/
noncomputable def deg (φ : G →* H) (D : Subgroup G) : ℕ := Nat.card (φ.ker ⧸ D.subgroupOf φ.ker)

lemma card_above [Finite G] {φ : G →* H} (hφ : Function.Surjective φ) (p : H ⧸ D.map φ) :
    (down φ D ⁻¹' {p}).ncard = deg φ D := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨g, rfl⟩ := hφ h
  let f : φ.ker ⧸ D.subgroupOf φ.ker → G ⧸ D := Quotient.lift (fun n => ((g * n.1 : G) : G ⧸ D))
    fun x y hxy => by
      have h1 : x⁻¹ * y ∈ D.subgroupOf φ.ker := QuotientGroup.leftRel_apply.1 hxy
      rw [QuotientGroup.eq]
      have : (g * x.1)⁻¹ * (g * y.1) = ((x⁻¹ * y : φ.ker) : G) := by
        push_cast; group
      rw [this]; exact h1
  have hf : ∀ n : φ.ker, f n = ((g * n.1 : G) : G ⧸ D) := fun _ => rfl
  have hinj : Function.Injective f := by
    intro x y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    intro h
    rw [hf, hf, QuotientGroup.eq] at h
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have : (g * x.1)⁻¹ * (g * y.1) = ((x⁻¹ * y : φ.ker) : G) := by
      push_cast; group
    rwa [this] at h
  have hr : Set.range f = down φ D ⁻¹' {((φ g : H) : H ⧸ D.map φ)} := by
    ext q
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective q
    rw [Set.mem_preimage, down_mk, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact (down_eq.2 ⟨x.1, x.2, by rw [← hx, hf]⟩).symm
    · intro h
      obtain ⟨n, hn, h⟩ := down_eq.1 h.symm
      exact ⟨((⟨n, hn⟩ : φ.ker) : φ.ker ⧸ D.subgroupOf φ.ker), by rw [hf, h]⟩
  rw [← hr, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, deg]

/-- The number of points above a set of points. -/
lemma card_preimage [Finite G] [Finite H] {φ : G →* H} (hφ : Function.Surjective φ)
    (P : Set (H ⧸ D.map φ)) : (down φ D ⁻¹' P).ncard = P.ncard * deg φ D := by
  classical
  induction P, Set.toFinite P using Set.Finite.induction_on with
  | empty => simp
  | @insert p P hp hP ih =>
    rw [Set.insert_eq, Set.preimage_union, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
      ih, card_above hφ, ← Set.insert_eq, Set.ncard_insert_of_notMem hp hP]
    · ring
    · exact Disjoint.preimage _ (Set.disjoint_singleton_left.2 hp)

lemma card_points [Finite G] [Finite H] {φ : G →* H} (hφ : Function.Surjective φ) :
    Nat.card (G ⧸ D) = Nat.card (H ⧸ D.map φ) * deg φ D := by
  have := card_preimage (D := D) hφ Set.univ
  rwa [Set.preimage_univ, Set.ncard_univ, Set.ncard_univ] at this

/-- **Lifting.** A set of triples of `H` that joins everything after the points of `P` are
contracted, and has the size of a forest, lifts to `G`. -/
theorem lift_forest [Fintype G] [Finite H] {φ : G →* H} (hφ : Function.Surjective φ)
    (E : Hex a b D) (ha : ∀ n ∈ φ.ker, a * n * a = n⁻¹) (hb : ∀ n ∈ φ.ker, b * n * b = n⁻¹)
    {P : Set (H ⧸ D.map φ)} (hP : P.Nonempty) {S : Finset H}
    (hS : JoinsAll (φ a) (φ b) P S) (hc : 2 * S.card + P.ncard = Nat.card (H ⧸ D.map φ)) :
    ∃ T : Finset G, JoinsAll a b (down φ D ⁻¹' P) T ∧
      2 * T.card + (down φ D ⁻¹' P).ncard = Nat.card (G ⧸ D) := by
  classical
  choose σ hσ using hφ
  have na : ∀ n ∈ φ.ker, n * a = a * n⁻¹ := fun n hn => by
    rw [← ha n hn]; simp only [← mul_assoc, E.a2, one_mul]
  have nb : ∀ n ∈ φ.ker, n * b = b * n⁻¹ := fun n hn => by
    rw [← hb n hn]; simp only [← mul_assoc, E.b2, one_mul]
  let Q := φ.ker ⧸ D.subgroupOf φ.ker
  have : Finite Q := inferInstance
  have : Fintype Q := Fintype.ofFinite Q
  let f : H × Q → G := fun x => σ x.1 * (Quotient.out x.2 : φ.ker).1
  have hφf : ∀ x, φ (f x) = x.1 := fun x => by
    simp only [f, map_mul, hσ, MonoidHom.mem_ker.1 (Quotient.out x.2 : φ.ker).2, mul_one]
  have hf : Function.Injective f := by
    intro x y h
    have h1 : x.1 = y.1 := by rw [← hφf, ← hφf, h]
    refine Prod.ext h1 ?_
    simp only [f, h1] at h
    have h2 := Subtype.ext (mul_left_cancel h)
    rw [← Quotient.out_eq x.2, ← Quotient.out_eq y.2, h2]
  let T : Finset G := (S ×ˢ (Finset.univ : Finset Q)).image f
  -- a lift of a chosen flag has the triple of a chosen lift
  have hT : ∀ (R : Setoid (G ⧸ D)), Glues a b (down φ D ⁻¹' P) T R → ∀ g : G, φ g ∈ S →
      R (g : G) (g * a : G) ∧ R (g : G) (g * b * a : G) := by
    intro R hR g hg
    have hn : (σ (φ g))⁻¹ * g ∈ φ.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hσ]; simp
    let q : Q := ((⟨_, hn⟩ : φ.ker) : φ.ker ⧸ D.subgroupOf φ.ker)
    let m := (Quotient.out q : φ.ker).1
    have hm : m ∈ φ.ker := (Quotient.out q : φ.ker).2
    have h1 : m⁻¹ * ((σ (φ g))⁻¹ * g) ∈ D := by
      have := QuotientGroup.eq.1 (show ((Quotient.out q : φ.ker) : φ.ker ⧸ D.subgroupOf φ.ker) = q
        from Quotient.out_eq q)
      exact this
    set d := m⁻¹ * ((σ (φ g))⁻¹ * g) with hd
    have hdk : d ∈ φ.ker := φ.ker.mul_mem (φ.ker.inv_mem hm) hn
    have hs : f (φ g, q) ∈ T := Finset.mem_image_of_mem f (Finset.mem_product.2 ⟨hg, Finset.mem_univ _⟩)
    have hg' : g = f (φ g, q) * d := by simp only [f, hd, m]; group
    have h2 := hR.2 _ hs
    set s := f (φ g, q)
    have e1 : (g : G ⧸ D) = (s : G) := by rw [hg']; exact QuotientGroup.mk_mul_of_mem _ h1
    have e2 : ((g * a : G) : G ⧸ D) = (s * a : G) := by
      rw [hg', mul_assoc, na d hdk, ← mul_assoc]
      exact QuotientGroup.mk_mul_of_mem _ (D.inv_mem h1)
    have e3 : ((g * b * a : G) : G ⧸ D) = (s * b * a : G) := by
      have : s * d * b * a = s * b * a * d := by
        calc s * d * b * a = s * (d * b) * a := by simp only [mul_assoc]
          _ = s * b * (d⁻¹ * a) := by rw [nb d hdk]; simp only [mul_assoc]
          _ = s * b * a * d := by
            rw [na _ (φ.ker.inv_mem hdk), inv_inv]; simp only [mul_assoc]
      rw [hg', this]
      exact QuotientGroup.mk_mul_of_mem _ h1
    rw [e1, e2, e3]; exact h2
  refine ⟨T, ?_, ?_⟩
  · intro R hR
    -- the points of `H` all of whose lifts are joined to `Z`
    let good : H ⧸ D.map φ → Prop := fun p => ∀ q, down φ D q = p → ∀ z ∈ down φ D ⁻¹' P, R q z
    have h1 : ∀ p ∈ P, good p := fun p hp q hq z hz => hR.1 q (by rw [Set.mem_preimage, hq]; exact hp) z hz
    have key : ∀ x y : G, (∀ g : G, φ g ∈ S → R (g * x : G) (g * y : G)) → ∀ h ∈ S,
        good (h * φ x : H) → good (h * φ y : H) := by
      intro x y hxy h hh hg q hq z hz
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
      have h2 : ((φ (σ h * y) : H) : H ⧸ D.map φ) = φ g₀ := by rw [map_mul, hσ]; exact hq.symm
      obtain ⟨n, hn, h3⟩ := down_eq.1 h2
      let g := σ h * y * n * y⁻¹
      have hg1 : φ g = h := by
        simp only [g, map_mul, hσ, MonoidHom.mem_ker.1 hn, map_inv]; group
      have h4 : g * y = σ h * y * n := by simp only [g]; group
      rw [h3, ← h4]
      exact R.trans (R.symm (hxy g (by rwa [hg1]))) (hg _ (by rw [down_mk, map_mul, hg1]) z hz)
    let R' : Setoid (H ⧸ D.map φ) := ⟨fun p q => good p ↔ good q,
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h h' => h.trans h'⟩⟩
    have hR' : ∀ x y, R' x y := by
      refine hS R' ⟨fun x hx y hy => iff_of_true (h1 x hx) (h1 y hy), fun h hh => ⟨?_, ?_⟩⟩
      · have e : ∀ g : G, φ g ∈ S → R (g * 1 : G) (g * a : G) := fun g hg => by
          rw [mul_one]; exact (hT R hR g hg).1
        have k1 := key 1 a e h hh
        have k2 := key a 1 (fun g hg => R.symm (e g hg)) h hh
        rw [map_one, mul_one] at k1 k2
        exact ⟨k1, k2⟩
      · have e : ∀ g : G, φ g ∈ S → R (g * 1 : G) (g * (b * a) : G) := fun g hg => by
          rw [mul_one, ← mul_assoc]; exact (hT R hR g hg).2
        have k1 := key 1 (b * a) e h hh
        have k2 := key (b * a) 1 (fun g hg => R.symm (e g hg)) h hh
        rw [map_one, mul_one, map_mul, ← mul_assoc] at k1 k2
        exact ⟨k1, k2⟩
    obtain ⟨p₀, hp₀⟩ := hP
    obtain ⟨h₀, rfl⟩ := QuotientGroup.mk_surjective p₀
    have hz : ((σ h₀ : G) : G ⧸ D) ∈ down φ D ⁻¹' P := by
      rw [Set.mem_preimage, down_mk, hσ]; exact hp₀
    have hall : ∀ q, R q (σ h₀ : G) := fun q =>
      ((hR' _ (down φ D q)).1 (h1 _ hp₀)) q rfl _ hz
    exact fun x y => R.trans (hall x) (R.symm (hall y))
  · have h1 : T.card = S.card * deg φ D := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_univ,
        ← Nat.card_eq_fintype_card]; rfl
    rw [h1, card_preimage fun h => ⟨σ h, hσ h⟩, card_points (φ := φ) fun h => ⟨σ h, hσ h⟩, ← hc]
    ring

end ShortRel
