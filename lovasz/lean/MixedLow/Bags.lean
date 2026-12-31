import MixedAll.Bags

/-! Bags of a mixed 3-chain: a bag with three points contains a point in two bands, a bag with four
points contains two of them. -/

namespace MixedLow

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders
open ShortChains hiding tp bagOf
open SmallTurns hiding Hx
open Dense hiding ham_or_normal
open DenseSharp hiding ham_or_normal
open ChainsQ.Mix MixedAll
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 3 → G} {i : ZMod 3 → ℕ} {neg : ZMod 3 → Prop} {s : ZMod 3 → Bool}

/-- If `d` is the only point in two bands of its component, then all other points of the component are
the other ends of the bands at `d`. -/
lemma comp_of_one {d : G ⧸ D} (h1 : ∀ d', (Bs a b c D g i) d d' → d' ∈ Dbl a b c D g i → d' = d)
    (hne : ∀ p q, Bd a b c D g i p q → p ≠ q)
    {q : G ⧸ D} (h : (Bs a b c D g i) d q) : q = d ∨ Bd a b c D g i d q := by
  have step : ∀ p q, Bd a b c D g i p q → (Bs a b c D g i) d p → (p = d ∨ Bd a b c D g i d p) →
      q = d ∨ Bd a b c D g i d q := by
    rintro p q hb h2 (rfl | h3)
    · exact Or.inr hb
    · by_cases hq : q = d
      · exact Or.inl hq
      · exact absurd (h1 p h2 ⟨d, q, h3.symm, hb, hq⟩).symm (hne _ _ h3)
  have key : ∀ p q, Relation.EqvGen (Bd a b c D g i) p q → (Bs a b c D g i) d p →
      ((p = d ∨ Bd a b c D g i d p) ↔ (q = d ∨ Bd a b c D g i d q)) := by
    intro p q h
    induction h with
    | rel x y h =>
      exact fun h2 => ⟨step x y h h2, step y x h.symm
        ((Bs a b c D g i).trans h2 (Relation.EqvGen.rel _ _ h))⟩
    | refl x => exact fun _ => Iff.rfl
    | symm x y h ih =>
      exact fun h2 => (ih ((Bs a b c D g i).trans h2 (Relation.EqvGen.symm _ _ h))).symm
    | trans x y z h1 h2 ih1 ih2 =>
      exact fun h3 => (ih1 h3).trans (ih2 ((Bs a b c D g i).trans h3 h1))
  exact (key d q h ((Bs a b c D g i).refl _)).1 (Or.inl rfl)

section
variable [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (T : Two a b D)
  (B : Bas a b c D χ 3 g i neg) (S : Sol a b c D g i neg s) (R : Nice a b c D g i neg)
  {Z : Type} [Fintype Z] {f : G ⧸ D → Z} {e : Z → G} (K : Clu a b c D g i neg f e)

include H xb xc T B S R K

/-- The points in two bands of a bag. -/
noncomputable def dbs (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (i : ZMod 3 → ℕ)
    (neg : ZMod 3 → Prop) (f : G ⧸ D → Z) (e : Z → G) (x : BagT a b c D g i neg f e) :
    Finset (G ⧸ D) :=
  (DF a b c D g i).filter fun d => bagOf a b c D g i neg f e d = x

lemma bag_of_bs {p q : G ⧸ D} (hp0 : ¬ OnC a b c D g i neg p) (h : (Bs a b c D g i) p q) :
    bagOf a b c D g i neg f e q = bagOf a b c D g i neg f e p := by
  refine Subtype.ext ?_
  simp only [ChainsQ.Mix.bagOf]
  rw [ChainsQ.Mix.lab_off f hp0, ChainsQ.Mix.lab_off f (bs_off R h hp0)]
  congr 2
  exact (Quotient.sound h).symm

/-- A bag with four points contains two points in two bands. -/
lemma two_dbs (x : BagT a b c D g i neg f e)
    (h4 : 4 ≤ (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card) :
    2 ≤ (dbs a b c D g i neg f e x).card := by
  obtain ⟨d, hd, hdx⟩ := bag_dbl H xb xc T B S R K x (by omega)
  set C := bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x with hC
  obtain ⟨p, hp⟩ : C.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨p1, p2⟩ := mem_bp.1 hp
  have hp0 : ¬ OnC a b c D g i neg p := fun h => p1 (mem_Xm.2 (Or.inl (Or.inl h)))
  -- all points of the bag are in the component of `p` and not in three bands
  have same : ∀ q ∈ C, (Bs a b c D g i) p q ∧ ¬ Tri (oth a b c D g i) q := by
    intro q hq
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    rcases bag_eq K p1 q1 (p2.trans q2.symm) with ⟨z, s₁, s₂, rfl, rfl⟩ | ⟨-, c2, h1⟩
    · exfalso
      have h4 : C ⊆ {tp a b D e (z, false), tp a b D e (z, true)} := by
        intro r hr
        obtain ⟨r1, r2⟩ := mem_bp.1 hr
        rcases bag_eq K p1 r1 (p2.trans r2.symm) with ⟨z', s₃, s₄, h5, rfl⟩ | ⟨h5, -, -⟩
        · have h6 := K.sep _ _ (Quotient.exact (congrArg (Quotient.mk (Bs a b c D g i)) h5))
          obtain rfl : z = z' := congrArg Prod.fst h6
          cases s₄ <;> simp
        · exact absurd rfl (h5 (z, s₁))
      have := (Finset.card_le_card h4).trans Finset.card_le_two
      omega
    · exact ⟨h1, fun h => q1 (mem_Xm.2 (Or.inr ⟨h, c2⟩))⟩
  have hdbl : ∀ d', (Bs a b c D g i) p d' → d' ∈ Dbl a b c D g i → d' ∈ dbs a b c D g i neg f e x :=
    fun d' h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩,
      (bag_of_bs H xb xc T B S R K hp0 h1).trans p2⟩
  -- the component of `p` contains a point in two bands
  obtain ⟨d, hpd, hd⟩ : ∃ d, (Bs a b c D g i) p d ∧ d ∈ Dbl a b c D g i := by
    by_contra! hD
    have h5 : C ⊆ insert p (Finset.univ.image fun k => oth a b c D g i k p) := by
      intro q hq
      rcases bs_cases (same q hq).1 hD with rfl | ⟨k, h6⟩
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_univ _,
          oth_eq H xb xc T B h6⟩)
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.1 (by
      rw [Finset.card_erase_of_mem hp]; omega : 1 < (C.erase p).card)
    have e1 := (bs_cases (same q (Finset.mem_of_mem_erase hq)).1 hD).resolve_left
      (Finset.ne_of_mem_erase hq)
    have e2 := (bs_cases (same r (Finset.mem_of_mem_erase hr)).1 hD).resolve_left
      (Finset.ne_of_mem_erase hr)
    exact hD p ((Bs a b c D g i).refl _) ⟨q, r, e1, e2, hqr.symm⟩
  by_contra hlt
  have hone := Finset.card_le_one.1 (by omega : (dbs a b c D g i neg f e x).card ≤ 1)
  have h1 : ∀ d', (Bs a b c D g i) d d' → d' ∈ Dbl a b c D g i → d' = d := fun d' h2 h3 =>
    hone _ (hdbl d' ((Bs a b c D g i).trans hpd h2) h3) _ (hdbl d hpd hd)
  have h5 : ∀ q ∈ C, q = d ∨ ∃ k, oth a b c D g i k d = q := by
    intro q hq
    rcases comp_of_one h1 (fun _ _ h => Bd.ne H xb xc T B h)
      ((Bs a b c D g i).trans ((Bs a b c D g i).symm hpd) (same q hq).1) with h | ⟨k, h6⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, oth_eq H xb xc T B h6⟩
  have h6 : (Finset.univ.image fun k => oth a b c D g i k d).card ≤ 3 :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
  have h7 : C ⊆ Finset.univ.image fun k => oth a b c D g i k d := by
    intro q hq
    rcases h5 q hq with rfl | ⟨k, h⟩
    · have h8 := (same q hq).2
      unfold Tri at h8
      push Not at h8
      obtain ⟨k, hk⟩ := h8
      exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩
    · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩
  have := Finset.card_le_card h7
  omega

/-- The points of a bag, except two, are at most as many as its points in two bands. -/
lemma sub_two_le (x : BagT a b c D g i neg f e) :
    (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card - 2 ≤
      (dbs a b c D g i neg f e x).card := by
  have h1 := (bag_size H xb xc T B S R K x).1
  by_cases h4 : 4 ≤ (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card
  · have := two_dbs H xb xc T B S R K x h4; omega
  by_cases h3 : 3 ≤ (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card
  · obtain ⟨d, hd, hdx⟩ := bag_dbl H xb xc T B S R K x h3
    have : 0 < (dbs a b c D g i neg f e x).card :=
      Finset.card_pos.2 ⟨d, Finset.mem_filter.2 ⟨hd, hdx⟩⟩
    omega
  · omega

/-- The points off `Xm` of the components with a point in two bands: at most three for each such
point. -/
lemma card_YF_off : ((YF a b c D g i).filter fun p => p ∉ Xm a b c D g i neg e).card ≤
    3 * (DF a b c D g i).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := bagOf a b c D g i neg f e) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
    Finset.card_eq_sum_card_fiberwise (s := DF a b c D g i) (f := bagOf a b c D g i neg f e)
      (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases Finset.eq_empty_or_nonempty (((YF a b c D g i).filter fun p =>
    p ∉ Xm a b c D g i neg e).filter fun p => bagOf a b c D g i neg f e p = x) with h | ⟨q, hq⟩
  · rw [h, Finset.card_empty]; exact Nat.zero_le _
  have h1 : (((YF a b c D g i).filter fun p => p ∉ Xm a b c D g i neg e).filter fun p =>
      bagOf a b c D g i neg f e p = x).card ≤
      (bp (Xm a b c D g i neg e) (bagOf a b c D g i neg f e) x).card :=
    Finset.card_le_card fun p hp => mem_bp.2
      ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2, (Finset.mem_filter.1 hp).2⟩
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hq
  obtain ⟨h4, h5⟩ := Finset.mem_filter.1 h2
  obtain ⟨d, hd, hqd⟩ := (Finset.mem_filter.1 h4).2
  have hq0 : ¬ OnC a b c D g i neg q := fun h => h5 (mem_Xm.2 (Or.inl (Or.inl h)))
  have h6 : 0 < (dbs a b c D g i neg f e x).card := Finset.card_pos.2 ⟨d, Finset.mem_filter.2
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩, (bag_of_bs H xb xc T B S R K hq0 hqd).trans h3⟩⟩
  have h7 := sub_two_le H xb xc T B S R K x
  unfold dbs at h6 h7
  omega

end

end MixedLow
