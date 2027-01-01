import ReflLiftAb.Layer
import Mathlib.Combinatorics.Hall.Basic

/-! The lifting theorem when the number of points of the quotient is odd and the fibres are even. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift Classical

universe u v

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b : G} {D : Subgroup G} {φ : G →* Q}

/-- The walk contains all points above its points. -/
theorem coverB [Finite G] [Finite Q] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {j : ℕ} (hj : 0 < j) (hf : deg φ D = 2 * j) {P : Set (Q ⧸ D.map φ)}
    {W : Set (G ⧸ D)} (hW : ∀ p ∈ P, Fb φ D p ⊆ W) {e : Q} (h1 : ((e : Q) : Q ⧸ D.map φ) ∈ P)
    (h2 : ((e * φ a : Q) : Q ⧸ D.map φ) ∉ P) (h3 : ((e * φ b * φ a : Q) : Q ⧸ D.map φ) ∉ P)
    (hne : ((e * φ a : Q) : Q ⧸ D.map φ) ≠ (e * φ b * φ a : Q)) {E₁ E₂ : List Q}
    (k1 : Pr2 (φ a) (φ b) (D.map φ) (P ∪ {((e * φ a : Q) : Q ⧸ D.map φ)}) E₁)
    (k2 : Pr2 (φ a) (φ b) (D.map φ) (P ∪ {((e * φ b * φ a : Q) : Q ⧸ D.map φ)}) E₂) :
    ∃ T : Finset G, T.card ≤ j + E₁.length * j + E₂.length * j ∧ ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D),
      (∀ x ∈ W, R z x) → Gl a b T R → ∀ q, R z q := by
  have hfib : ∀ p, (Fb φ D p).ncard = 2 * j := fun p => by rw [card_above hφ, hf]
  obtain ⟨X, hX, hX'⟩ := Set.exists_subset_card_eq (s := Fb φ D (e * φ a : Q)) (n := j) (by rw [hfib]; omega)
  obtain ⟨Y, hY, hY'⟩ := Set.exists_subset_card_eq (s := Fb φ D (e * φ b * φ a : Q)) (n := j) (by rw [hfib]; omega)
  obtain ⟨T₀, t1, t2⟩ := rest H hN hX hY (by rw [hX', hY'])
  rw [hX'] at t1
  have hL' : (Fb φ D (e * φ b * φ a : Q) \ Y).ncard = j := by
    have := Set.ncard_sdiff_add_ncard_of_subset hY (Set.toFinite _)
    rw [hfib, hY'] at this; omega
  obtain ⟨T₁, L, s1, s2, s3, s4⟩ := layer H hφ hN hc hj (by omega) (u₀ := (e * φ b * φ a : Q)) Set.sdiff_subset hL' E₁ _
    (W ∪ X) k1 (by
      have ne : ∀ p, (Fb φ D p).Nonempty := fun p => (Set.ncard_pos (Set.toFinite _)).1 (by rw [hfib]; omega)
      rintro p (hp | hp)
      · obtain ⟨q, hq⟩ := ne p; exact ⟨q, Or.inl (hW p hp hq), hq⟩
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hX']; exact hj)
        exact ⟨q, Or.inr hq, (hX hq).trans hp.symm⟩)
  have s3 := s3 (by rintro (h | h); exacts [h3 h, hne h.symm])
  let M : Set (G ⧸ D) := {x | x ∈ L ∧ down φ D x ≠ (e * φ a : Q)} ∪ X
  obtain ⟨T₂, r1, r2⟩ := pairs (o := j) (W := M) H hφ hN E₂ _ (fun p hp => by
    by_cases h : p = (e * φ a : Q)
    · have : M ∩ down φ D ⁻¹' {p} = X := by
        ext x; constructor
        · rintro ⟨hx | hx, hx'⟩
          exacts [absurd (hx'.trans h) hx.2, hx]
        · exact fun hx => ⟨Or.inr hx, by rw [h]; exact hX hx⟩
      rw [this, hX']
    · have : M ∩ down φ D ⁻¹' {p} = L ∩ Fb φ D p := by
        ext x; constructor
        · rintro ⟨hx | hx, hx'⟩
          exacts [⟨hx.1, hx'⟩, absurd (hx'.symm.trans (hX hx)) h]
        · rintro ⟨hx, hx'⟩
          exact ⟨Or.inl ⟨hx, fun h' => h (hx'.symm.trans h')⟩, hx'⟩
      rw [this]; exact s2 p (by rintro (h' | h'); exacts [hp (Or.inl h'), h h'])) k2.pr
  rw [hf, show 2 * j - j = j by omega] at r1
  refine ⟨T₀ ∪ T₁ ∪ T₂, ?_, fun R z hz hT => ?_⟩
  · have u1 := Finset.card_union_le (T₀ ∪ T₁) T₂
    have u2 := Finset.card_union_le T₀ T₁
    omega
  have g0 := t2 R z (fun q hq => hz q (hW _ h1 hq)) fun f hf =>
    hT f (Finset.mem_union_left _ (Finset.mem_union_left _ hf))
  have g1 := s4 R z (by rintro x (hx | hx); exacts [hz x hx, g0 x (Or.inl hx)]) fun f hf =>
    hT f (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
  refine r2 R z ?_ (fun q hq => ?_) fun f hf => hT f (Finset.mem_union_right _ hf)
  · rintro x (hx | hx); exacts [g1 x hx.1, g0 x (Or.inl hx)]
  · rcases hq with hq | hq
    · exact hz q (hW _ hq rfl)
    · by_cases hy : q ∈ Y
      · exact g0 q (Or.inr hy)
      · refine g1 q ?_
        have : q ∈ Fb φ D (e * φ b * φ a : Q) \ Y := ⟨hq, hy⟩
        rw [← s3] at this
        exact this.1

/-- At most half of the points above a point of the walk are on the walk. -/
theorem coverA [Finite G] [Finite Q] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {j o : ℕ} (o0 : 0 < o) (hoj : o ≤ j) (hf : deg φ D = 2 * j) {P : Set (Q ⧸ D.map φ)}
    {W : Set (G ⧸ D)} (hW : ∀ p ∈ P, (W ∩ Fb φ D p).ncard = o) {e : Q}
    (h2 : ((e * φ a : Q) : Q ⧸ D.map φ) ∈ P) (h3 : ((e * φ b * φ a : Q) : Q ⧸ D.map φ) ∈ P) {E₁ E₂ : List Q}
    (k1 : Pr2 (φ a) (φ b) (D.map φ) (P ∪ {((e : Q) : Q ⧸ D.map φ)}) E₁)
    (k2 : Pr (φ a) (φ b) (D.map φ) (Pᶜ ∪ cor (φ a) (φ b) (D.map φ) e) E₂) :
    ∃ T : Finset G, T.card ≤ (3 * j - o) + E₁.length * (2 * j) + E₂.length * (2 * j - o) ∧
      ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D), (∀ x ∈ W, R z x) → Gl a b T R → ∀ q, R z q := by
  have Hq := Hex.map H φ
  have hfib : ∀ p, (Fb φ D p).ncard = 2 * j := fun p => by rw [card_above hφ, hf]
  have hj : 0 < j := by omega
  have hout : ∀ p ∈ P, (Fb φ D p \ W).ncard = 2 * j - o := fun p hp => by
    have h5 := Set.ncard_inter_add_ncard_sdiff_eq_ncard (Fb φ D p) W (Set.toFinite _)
    rw [Set.inter_comm, hW p hp, hfib] at h5; omega
  -- first part
  obtain ⟨w, hw, hw'⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hW _ h2]; exact o0)
  obtain ⟨β, hβ⟩ := matching' H hφ hN hc (q := w) (e := e * φ a * φ b) (p₂ := (e * φ b * φ a : Q)) (p₃ := (e : Q))
    (by rw [show down φ D w = _ from hw']; exact (Hq.pb _).symm) (by rw [Hq.aba]; exact Hq.pb _) (by rw [Hq.bb, Hq.aa])
  obtain ⟨M, hM, hM'⟩ := Set.exists_subset_card_eq (s := Fb φ D (e * φ b * φ a : Q) \ W) (n := j)
    (by rw [hout _ h3]; omega)
  have hM1 : ∀ x : ↥M, x.1 ∈ Fb φ D (e * φ b * φ a : Q) := fun x => (hM x.2).1
  let γ : ↥M → ↥(Fb φ D (e : Q)) := fun x => β ⟨x.1, hM1 x⟩
  have hγ : Function.Injective (fun x => (γ x).1) := fun x y h => by
    have := congrArg Subtype.val (β.injective (Subtype.ext h)); exact Subtype.ext this
  obtain ⟨T₁, t1, t2⟩ := family (a := a) (b := b) (X := M) (f1 := fun _ => w) (f2 := fun x => x.1)
    (f3 := fun x => (γ x).1) (fun x => hβ ⟨x.1, hM1 x⟩)
  rw [hM'] at t1
  -- second part
  set B : Set (G ⧸ D) := Fb φ D (e : Q) \ Set.range (fun x => (γ x).1) with hB
  have cB : B.ncard = j := by
    have h5 := Set.ncard_sdiff_add_ncard_of_subset (s := Set.range (fun x => (γ x).1)) (t := Fb φ D (e : Q))
      (by rintro _ ⟨x, rfl⟩; exact (γ x).2) (Set.toFinite _)
    rw [hfib, ← Set.image_univ, Set.ncard_image_of_injective _ hγ, Set.ncard_univ, Nat.card_coe_set_eq, hM',
      Set.image_univ] at h5
    rw [hB]; omega
  choose δ hδ using fun y : ↥B => matching' H hφ hN hc (q := y.1) (e := e) (p₂ := (e * φ a : Q))
    (p₃ := (e * φ b * φ a : Q)) y.2.1 rfl rfl
  set C₁ : Set (G ⧸ D) := (W ∩ Fb φ D (e * φ b * φ a : Q)) ∪ M with hC₁
  have cC : C₁.ncard = o + j := by
    rw [hC₁, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), hW _ h3, hM']
    exact Set.disjoint_left.2 fun x hx hx' => (hM hx').2 hx.1
  have := Fintype.ofFinite (G ⧸ D)
  let opt : ↥B → Finset (G ⧸ D) := fun y =>
    Finset.univ.filter fun x => x ∉ W ∧ ∃ h : x ∈ Fb φ D (e * φ a : Q), (δ y ⟨x, h⟩).1 ∈ C₁
  have copt : ∀ y, j ≤ (opt y).card := fun y => by
    have h5 : (fun c : ↥C₁ => ((δ y).symm ⟨c.1, by
        rcases c.2 with h | h
        exacts [h.2, (hM h).1]⟩).1) '' Set.univ ⊆ (opt y : Set (G ⧸ D)) ∪ (W ∩ Fb φ D (e * φ a : Q)) := by
      rintro _ ⟨c, -, rfl⟩
      by_cases hcW : ((δ y).symm ⟨c.1, by
        rcases c.2 with h | h
        exacts [h.2, (hM h).1]⟩).1 ∈ W
      · exact Or.inr ⟨hcW, ((δ y).symm _).2⟩
      · refine Or.inl (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcW, ((δ y).symm _).2, ?_⟩))
        rw [Subtype.coe_eta, Equiv.apply_symm_apply]; exact c.2
    have h6 := (Set.ncard_le_ncard h5 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_image_of_injective _ (fun c c' h => by
      have := congrArg Subtype.val ((δ y).symm.injective (Subtype.ext h)); exact Subtype.ext this), Set.ncard_univ,
      Nat.card_coe_set_eq, cC, hW _ h2, Set.ncard_coe_finset] at h6
    omega
  obtain ⟨ι, hι, hι'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective opt).1 fun s => by
    rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · simp
    · have h5 : s.card ≤ j := by
        have := Fintype.ofFinite ↥B
        refine (Finset.card_le_univ s).trans ?_
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, cB]
      exact h5.trans ((copt y).trans (Finset.card_le_card (Finset.subset_biUnion_of_mem opt hy)))
  have hι2 : ∀ y, ι y ∉ W ∧ ∃ h : ι y ∈ Fb φ D (e * φ a : Q), (δ y ⟨ι y, h⟩).1 ∈ C₁ := fun y =>
    (Finset.mem_filter.1 (hι' y)).2
  obtain ⟨T₂, r1, r2⟩ := family (a := a) (b := b) (X := B) (f1 := fun y => y.1) (f2 := fun y => ι y)
    (f3 := fun y => (δ y ⟨ι y, (hι2 y).2.1⟩).1) (fun y => hδ y ⟨ι y, (hι2 y).2.1⟩)
  rw [cB] at r1
  -- third part
  have cX : ((Fb φ D (e * φ a : Q) \ W) \ Set.range ι).ncard = j - o := by
    have h5 := Set.ncard_sdiff_add_ncard_of_subset (s := Set.range ι) (t := Fb φ D (e * φ a : Q) \ W)
      (by rintro _ ⟨y, rfl⟩; exact ⟨(hι2 y).2.1, (hι2 y).1⟩) (Set.toFinite _)
    rw [hout _ h2, ← Set.image_univ, Set.ncard_image_of_injective _ hι, Set.ncard_univ, Nat.card_coe_set_eq, cB,
      Set.image_univ] at h5
    omega
  have cY : ((Fb φ D (e * φ b * φ a : Q) \ W) \ M).ncard = j - o := by
    have h5 := Set.ncard_sdiff_add_ncard_of_subset hM (Set.toFinite _)
    rw [hout _ h3, hM'] at h5; omega
  obtain ⟨T₃, v1, v2⟩ := rest H hN (e := e) (X := (Fb φ D (e * φ a : Q) \ W) \ Set.range ι)
    (Y := (Fb φ D (e * φ b * φ a : Q) \ W) \ M) (fun x hx => hx.1.1) (fun x hx => hx.1.1) (by rw [cX, cY])
  rw [cX] at v1
  -- the forest
  obtain ⟨T₄, L, s1, s2, -, s4⟩ := layer H hφ hN hc (j := 2 * j) (by omega) (by omega) (u₀ := (e : Q))
    (L₀ := Fb φ D (e : Q)) subset_rfl (hfib _) E₁ _ (W ∪ Fb φ D (e : Q)) k1 (by
      rintro p (hp | hp)
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hW p hp]; exact o0)
        exact ⟨q, Or.inl hq.1, hq.2⟩
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hfib (e : Q)]; omega)
        exact ⟨q, Or.inr hq, (show down φ D q = _ from hq).trans hp.symm⟩)
  obtain ⟨T₅, x1, x2⟩ := pairs (o := o) (W := W) H hφ hN E₂ _ (fun p hp => hW p (by
    by_contra h; exact hp (Or.inl h))) k2
  rw [hf] at x1
  refine ⟨T₁ ∪ T₂ ∪ T₃ ∪ T₄ ∪ T₅, ?_, fun R z hz hT => ?_⟩
  · have u1 := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃ ∪ T₄) T₅
    have u2 := Finset.card_union_le (T₁ ∪ T₂ ∪ T₃) T₄
    have u3 := Finset.card_union_le (T₁ ∪ T₂) T₃
    have u4 := Finset.card_union_le T₁ T₂
    omega
  have g1 : ∀ x : ↥M, R z x.1 ∧ R z (γ x).1 := fun x => by
    have := t2 R (fun f hf => hT f (by simp [hf])) x
    exact ⟨R.trans (hz w hw) this.1, R.trans (hz w hw) this.2⟩
  have g2 : ∀ y : ↥B, R z y.1 ∧ R z (ι y) := fun y => by
    have h5 := r2 R (fun f hf => hT f (by simp [hf])) y
    have h6 : R z (δ y ⟨ι y, (hι2 y).2.1⟩).1 := by
      rcases (hι2 y).2.2 with h | h
      exacts [hz _ h.1, (g1 ⟨_, h⟩).1]
    have h7 := R.trans h6 (R.symm h5.2)
    exact ⟨h7, R.trans h7 h5.1⟩
  have g3 : ∀ q, down φ D q = (e : Q) → R z q := fun q hq => by
    by_cases h : q ∈ Set.range (fun x => (γ x).1)
    · obtain ⟨x, rfl⟩ := h; exact (g1 x).2
    · exact (g2 ⟨q, hq, h⟩).1
  have g4 := v2 R z g3 (fun f hf => hT f (by simp [hf]))
  have g5 := s4 R z (by rintro x (hx | hx); exacts [hz x hx, g3 x hx]) (fun f hf => hT f (by simp [hf]))
  refine x2 R z hz (fun q hq => ?_) fun f hf => hT f (by simp [hf])
  by_cases hqW : q ∈ W
  · exact hz q hqW
  have base : down φ D q ∈ cor (φ a) (φ b) (D.map φ) e → R z q := by
    rintro (hq | hq | hq)
    · exact g3 q hq
    · by_cases h : q ∈ Set.range ι
      · obtain ⟨y, rfl⟩ := h; exact (g2 y).2
      · exact g4 q (Or.inl ⟨⟨hq, hqW⟩, h⟩)
    · by_cases h : q ∈ M
      · exact (g1 ⟨q, h⟩).1
      · exact g4 q (Or.inr ⟨⟨hq, hqW⟩, h⟩)
  rcases hq with hq | hq
  · by_cases h : down φ D q = (e : Q)
    · exact g3 q h
    · refine g5 q ?_
      have h5 : L ∩ Fb φ D (down φ D q) = Fb φ D (down φ D q) := by
        refine Set.eq_of_subset_of_ncard_le Set.inter_subset_right ?_ (Set.toFinite _)
        rw [hfib, s2 _ (by rintro (h' | h'); exacts [hq h', h h'])]
      have h6 : q ∈ L ∩ Fb φ D (down φ D q) := by rw [h5]; rfl
      exact h6.1
  · exact base hq
end

end ReflLiftAb
