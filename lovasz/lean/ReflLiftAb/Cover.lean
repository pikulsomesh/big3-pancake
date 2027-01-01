import ReflLiftAb.Odd

/-! Forests of a cover with fibres of two points. -/

namespace ReflLiftAb

open HardCase ShortRel NormalLift Classical

universe u v

section
variable {G : Type u} [Group G] {Q : Type v} [Group Q] {a b : G} {D : Subgroup G} {φ : G →* Q}

/-- As `coverB`, for two parts `X`, `Y` of two fibres that are given. -/
theorem coverC [Finite G] [Finite Q] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ deg φ D) {j : ℕ} (hj : 0 < j) (hf : deg φ D = 2 * j) {P : Set (Q ⧸ D.map φ)}
    {W : Set (G ⧸ D)} (hW : ∀ p ∈ P, Fb φ D p ⊆ W) {q₀ q₁ : Q ⧸ D.map φ}
    (h3 : q₁ ∉ P) (hne : q₀ ≠ q₁) {X Y : Set (G ⧸ D)} (hX : X ⊆ Fb φ D q₀) (hX' : X.ncard = j)
    (hY : Y ⊆ Fb φ D q₁) (hY' : Y.ncard = j) {E₁ E₂ : List Q}
    (k1 : Pr2 (φ a) (φ b) (D.map φ) (P ∪ {q₀}) E₁)
    (k2 : Pr2 (φ a) (φ b) (D.map φ) (P ∪ {q₁}) E₂) :
    ∃ T : Finset G, T.card ≤ E₁.length * j + E₂.length * j ∧ ∀ (R : Setoid (G ⧸ D)) (z : G ⧸ D),
      (∀ x ∈ W, R z x) → (∀ x, x ∈ X ∨ x ∈ Y → R z x) → Gl a b T R → ∀ q, R z q := by
  have hfib : ∀ p, (Fb φ D p).ncard = 2 * j := fun p => by rw [card_above hφ, hf]
  have hL' : (Fb φ D q₁ \ Y).ncard = j := by
    have := Set.ncard_sdiff_add_ncard_of_subset hY (Set.toFinite _)
    rw [hfib, hY'] at this; omega
  obtain ⟨T₁, L, s1, s2, s3, s4⟩ := layer H hφ hN hc hj (by omega) (u₀ := q₁) Set.sdiff_subset hL' E₁ _
    (W ∪ X) k1 (by
      have ne : ∀ p, (Fb φ D p).Nonempty := fun p => (Set.ncard_pos (Set.toFinite _)).1 (by rw [hfib]; omega)
      rintro p (hp | hp)
      · obtain ⟨q, hq⟩ := ne p; exact ⟨q, Or.inl (hW p hp hq), hq⟩
      · obtain ⟨q, hq⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [hX']; exact hj)
        exact ⟨q, Or.inr hq, (hX hq).trans hp.symm⟩)
  have s3 := s3 (by rintro (h | h); exacts [h3 h, hne h.symm])
  let M : Set (G ⧸ D) := {x | x ∈ L ∧ down φ D x ≠ q₀} ∪ X
  obtain ⟨T₂, r1, r2⟩ := pairs (o := j) (W := M) H hφ hN E₂ _ (fun p hp => by
    by_cases h : p = q₀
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
  refine ⟨T₁ ∪ T₂, ?_, fun R z hz g0 hT => ?_⟩
  · have u1 := Finset.card_union_le T₁ T₂
    omega
  have g1 := s4 R z (by rintro x (hx | hx); exacts [hz x hx, g0 x (Or.inl hx)]) fun f hf =>
    hT f (Finset.mem_union_left _ hf)
  refine r2 R z ?_ (fun q hq => ?_) fun f hf => hT f (Finset.mem_union_right _ hf)
  · rintro x (hx | hx); exacts [g1 x hx.1, g0 x (Or.inl hx)]
  · rcases hq with hq | hq
    · exact hz q (hW _ hq rfl)
    · by_cases hy : q ∈ Y
      · exact g0 q (Or.inr hy)
      · refine g1 q ?_
        have : q ∈ Fb φ D q₁ \ Y := ⟨hq, hy⟩
        rw [← s3] at this
        exact this.1


/-- Forests of a cover with two points in each fibre, relative to the two fibres above `p₀, p₁`, and relative to these and one
point above each of `q₀, q₁`. -/
theorem two_cover [Finite G] [Finite Q] (H : Hex a b D) (hφ : Function.Surjective φ) (hN : Two a D φ)
    (hc : Nat.card ↥(φ.ker ⊓ D) ≤ 2) (hf : deg φ D = 2) {p₀ p₁ q₀ q₁ y : Q ⧸ D.map φ} (hp : p₀ ≠ p₁)
    (n0 : q₀ ∉ ({p₀, p₁} : Set (Q ⧸ D.map φ))) (n1 : q₁ ∉ ({p₀, p₁} : Set (Q ⧸ D.map φ))) (ny : y ∉ ({p₀, p₁} : Set (Q ⧸ D.map φ)))
    (n2 : q₀ ≠ q₁) (n3 : q₁ ≠ y) {e : Q} (e0 : ((e : Q) : Q ⧸ D.map φ) = p₀) (e1 : ((e * φ a : Q) : Q ⧸ D.map φ) = q₁)
    (e2 : ((e * φ b * φ a : Q) : Q ⧸ D.map φ) = y)
    (F : ∀ q, q = q₀ ∨ q = q₁ ∨ q = y → ∃ S : Finset Q, JoinsAll (φ a) (φ b) ({p₀, p₁} ∪ {q} : Set (Q ⧸ D.map φ)) S ∧
      2 * S.card + 3 ≤ Nat.card (Q ⧸ D.map φ)) :
    (∀ W : Set (G ⧸ D), (∀ x, down φ D x = p₀ ∨ down φ D x = p₁ → x ∈ W) →
      ∃ T : Finset G, JoinsAll a b W T ∧ 2 * T.card + 4 ≤ Nat.card (G ⧸ D)) ∧
    ∀ W : Set (G ⧸ D), (∀ x, down φ D x = p₀ ∨ down φ D x = p₁ → x ∈ W) → (∃ x ∈ W, down φ D x = q₀) → (∃ x ∈ W, down φ D x = q₁) →
      ∃ T : Finset G, JoinsAll a b W T ∧ 2 * T.card + 6 ≤ Nat.card (G ⧸ D) := by
  have Hq := Hex.map H φ
  have cp := card_points (D := D) hφ
  rw [hf] at cp
  have getE : ∀ q, q = q₀ ∨ q = q₁ ∨ q = y → ∃ E : List Q, 2 * E.length + 3 ≤ Nat.card (Q ⧸ D.map φ) ∧
      Pr2 (φ a) (φ b) (D.map φ) ({p₀, p₁} ∪ {q}) E := fun q hq => by
    obtain ⟨S, s1, s2⟩ := F q hq
    have hq' : q ∉ ({p₀, p₁} : Set (Q ⧸ D.map φ)) := by rcases hq with rfl | rfl | rfl <;> assumption
    have c3 : ({p₀, p₁} ∪ {q} : Set (Q ⧸ D.map φ)).ncard = 3 := by
      rw [Set.union_singleton, Set.ncard_insert_of_notMem hq' (Set.toFinite _), Set.ncard_pair hp]
    have c4 := card_le Hq _ _ _ rfl ⟨q, Or.inr rfl⟩ s1
    rw [c3] at c4
    obtain ⟨E, u1, u2⟩ := order Hq S.card S _ rfl ⟨q, Or.inr rfl⟩ s1 (by rw [c3]; omega)
    exact ⟨E, by omega, u2⟩
  obtain ⟨E₀, u0, v0⟩ := getE _ (Or.inl rfl)
  obtain ⟨E₁, u1, v1⟩ := getE _ (Or.inr (Or.inl rfl))
  obtain ⟨E₂, u2, v2⟩ := getE _ (Or.inr (Or.inr rfl))
  have hW' : ∀ W : Set (G ⧸ D), (∀ x, down φ D x = p₀ ∨ down φ D x = p₁ → x ∈ W) →
      ∀ p ∈ ({p₀, p₁} : Set (Q ⧸ D.map φ)), Fb φ D p ⊆ W := by
    rintro W hW p (rfl | rfl) x hx
    exacts [hW x (Or.inl hx), hW x (Or.inr hx)]
  have ne : ∃ x, down φ D x = p₀ := by
    obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite _)).1 (by rw [card_above (φ := φ) (D := D) hφ p₀, hf]; norm_num)
    exact ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := ne
  refine ⟨fun W hW => ?_, fun W hW ⟨x, hx, hx'⟩ ⟨x', hy, hy'⟩ => ?_⟩
  · subst e0 e1 e2
    obtain ⟨T, t1, t2⟩ := coverB (j := 1) H hφ hN (by rw [hf]; exact hc) (by norm_num) hf (P := {_, p₁}) (hW' W hW) (Or.inl rfl) n1 ny n3 v1 v2
    refine ⟨T, fun R hR p q => ?_, by omega⟩
    have := t2 R x₀ (fun x hx => hR.1 _ (hW _ (Or.inl hx₀)) _ hx) hR.2
    exact R.trans (R.symm (this p)) (this q)
  · obtain ⟨T, t1, t2⟩ := coverC (j := 1) H hφ hN (by rw [hf]; exact hc) (by norm_num) hf (P := {p₀, p₁}) (hW' W hW) n1 n2
      (X := {x}) (Y := {x'}) (by rintro _ rfl; exact hx') (Set.ncard_singleton _) (by rintro _ rfl; exact hy') (Set.ncard_singleton _) v0 v1
    refine ⟨T, fun R hR p q => ?_, by omega⟩
    have := t2 R x₀ (fun x hx => hR.1 _ (hW _ (Or.inl hx₀)) _ hx) (by
      rintro _ (rfl | rfl); exacts [hR.1 _ (hW _ (Or.inl hx₀)) _ hx, hR.1 _ (hW _ (Or.inl hx₀)) _ hy]) hR.2
    exact R.trans (R.symm (this p)) (this q)
end

end ReflLiftAb
