import Order4.Count
import HardCase.TheoremL

/-! A loop through four points, for a group: from the parity formula for the contracted triples to
a normal form for all triples. -/

namespace Order4

universe u

open Finset HardCase
open Classical

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)}

omit [Fintype G] in
lemma ctri_card (H : Pts a b c D) (t : {g : G // Pts.Kept a b D Z g}) :
    (Pts.ctri a b D Z t).card = 3 := by
  rw [Pts.ctri, card_image_of_injOn, H.tri_card]
  intro p hp q hq h
  by_contra hne
  refine hne ((proj_inj h).resolve_right fun ⟨hp', hq'⟩ => ?_)
  have : 1 < ((tri a b D t.1).filter fun p => p ∈ Z).card :=
    one_lt_card.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩, q, mem_filter.2 ⟨hq, hq'⟩, hne⟩
  exact absurd t.2 (by unfold Pts.Kept; omega)

lemma card_opt : Fintype.card (Option {p // p ∉ Z}) + Z.card = Nat.card (G ⧸ D) + 1 := by
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe,
    Nat.card_eq_fintype_card]
  have := card_le_univ Z
  omega

/-- A normal form for the triples with the points of `Z` merged gives one for all triples, in which `Z` lies in one
part. The points of `Z` are not merged, so they count with weight one. -/
theorem normal_all (H : Pts a b c D) {s : G ⧸ D} (hs : s ∈ Z) {e : ℕ} (N : Normal (Pts.ctri a b D Z) e) :
    ∃ N : Normal (tri a b D) (e + 1) Z.card, ∀ z ∈ Z, N.π z = N.π s := by
  have hZ0 : Z.Nonempty := ⟨s, hs⟩
  have hV := card_opt (Z := Z)
  have := N.fin
  let o := N.π none
  let π : G ⧸ D → N.P := fun p => N.π (proj Z p)
  have hπ : ∀ p ∈ Z, π p = o := fun p hp => by simp only [π, o, proj_none.2 hp]
  let 𝓑 := N.𝓑 ∪ (univ.erase o).image fun Y => {o, Y}
  obtain ⟨𝓒, k1, k2, k3, k4⟩ := exists_merged
    (fun s => ∃ t, s = (tri a b D t).image π ∧ 2 ≤ s.card) 𝓑 (by
      intro B hB
      rcases mem_union.1 hB with hB | hB
      · exact N.two_le B hB
      · obtain ⟨Y, hY, rfl⟩ := mem_image.1 hB
        rw [card_pair (ne_of_mem_erase hY).symm]) (by
      rintro _ ⟨t, rfl, ht⟩
      by_cases hk : Pts.Kept a b D Z t
      · have e : (tri a b D t).image π = (Pts.ctri a b D Z ⟨t, hk⟩).image N.π := by
          rw [Pts.ctri, image_image]; rfl
        rw [e] at ht ⊢
        obtain ⟨B, hB, h⟩ := N.cover ⟨t, hk⟩ ht
        exact ⟨B, mem_union_left _ hB, h⟩
      · unfold Pts.Kept at hk
        have h1 := card_filter_add_card_filter_not (s := tri a b D t) (fun p => p ∈ Z)
        rw [H.tri_card] at h1
        have h2 : ((tri a b D t).filter fun p => ¬ p ∈ Z).card ≤ 1 := by omega
        have h3 : ∀ p ∈ tri a b D t, π p ≠ o → p ∈ (tri a b D t).filter fun p => ¬ p ∈ Z :=
          fun p hp h => mem_filter.2 ⟨hp, fun h' => h (hπ p h')⟩
        obtain ⟨Y, hY, hYo⟩ : ∃ Y ∈ (tri a b D t).image π, Y ≠ o := by
          by_contra hn
          push Not at hn
          have : (tri a b D t).image π ⊆ {o} := fun Y hY => mem_singleton.2 (hn Y hY)
          have := card_le_card this
          rw [card_singleton] at this
          omega
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hY
        refine ⟨{o, π p}, mem_union_right _ (mem_image_of_mem (fun Y => ({o, Y} : Finset N.P))
          (mem_erase.2 ⟨hYo, mem_univ _⟩)), fun Y hY => ?_⟩
        obtain ⟨q, hq, rfl⟩ := mem_image.1 hY
        by_cases hq' : π q = o
        · simp [hq']
        · rw [card_le_one.1 h2 q (h3 q hq hq') p (h3 p hp hYo)]
          simp)
  have hsum : ∑ B ∈ 𝓑, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := by
    have h1 := sum_union_inter (s₁ := N.𝓑)
      (s₂ := (univ.erase o).image fun Y => ({o, Y} : Finset N.P)) (f := fun B => wt B.card)
    have h2 : ∑ B ∈ (univ.erase o).image (fun Y => ({o, Y} : Finset N.P)), wt B.card = 0 := by
      refine sum_eq_zero fun B hB => ?_
      obtain ⟨Y, hY, rfl⟩ := mem_image.1 hB
      rw [card_pair (ne_of_mem_erase hY).symm]; rfl
    change ∑ B ∈ N.𝓑 ∪ _, wt B.card ≤ _
    omega
  let M : Normal (tri a b D) (e + 1) Z.card :=
    { P := N.P
      fin := N.fin
      π := π
      surj := fun Y => by
        obtain ⟨x, rfl⟩ := N.surj Y
        obtain ⟨p, rfl⟩ := proj_surj hZ0 x
        exact ⟨p, rfl⟩
      𝓑 := 𝓒
      two_le := k1
      cover := fun t ht => k2 _ ⟨t, rfl, ht⟩
      inter := k3
      count := by
        have := N.count
        rw [← Nat.card_eq_fintype_card (α := G ⧸ D)]
        omega }
  exact ⟨M, fun z hz => (hπ z hz).trans (hπ s hs).symm⟩

/-- A forest of triples with at most one point in `Z`, when `Z` is merged, that leaves `e` components, and a normal form
that shows that no forest leaves fewer. For either parity. -/
theorem forest_and_part (H : Pts a b c D) {s : G ⧸ D} (hs : s ∈ Z) :
    ∃ (S : Finset {g : G // Pts.Kept a b D Z g}) (e : ℕ), IsForest (Pts.ctri a b D Z) S ∧ 0 < e ∧
      2 * S.card + Z.card + e = Nat.card (G ⧸ D) + 1 ∧
      ∃ N : Normal (tri a b D) (e + 1) Z.card, ∀ z ∈ Z, N.π z = N.π s := by
  obtain ⟨S, hS, hlt, ⟨N⟩⟩ := forest_and_normal Graphic.graphicParity (Pts.ctri a b D Z) (ctri_card H) Fintype.card_pos
  have hV := card_opt (Z := Z)
  exact ⟨S, _, hS, by omega, by omega, normal_all H hs N⟩

/-- A forest that joins everything to the points of `Z`, or a normal form for all triples in which
`Z` lies in one part. The points of `Z` are not merged, so they count with weight one. The number of
points of `Z` has the parity of the number of all points. -/
theorem forest_or_part' (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D) + Z.card))
    {s : G ⧸ D} (hs : s ∈ Z) :
    (∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D)) ∨
    ∃ N : Normal (tri a b D) 4 Z.card, ∀ z ∈ Z, N.π z = N.π s := by
  have hZ0 : Z.Nonempty := ⟨s, hs⟩
  have hV := card_opt (Z := Z)
  have hodd : Odd (Fintype.card (Option {p // p ∉ Z})) := by
    obtain ⟨x, hx⟩ := hv
    by_contra h
    rw [Nat.not_odd_iff_even] at h
    obtain ⟨z, hz⟩ := h
    omega
  rcases forest_or_normal Graphic.graphicParity (Pts.ctri a b D Z) (ctri_card H) hodd with
    ⟨S, hS, hcard⟩ | ⟨⟨N⟩⟩
  · left
    refine ⟨S.image Subtype.val, Pts.joinsAll hZ0 ?_, ?_⟩
    · rw [IsForest, Nat.card_eq_fintype_card] at hS
      have h3 : classes (joinS (Pts.ctri a b D Z) (S : Set _)) = 1 := by omega
      have := (Nat.card_eq_one_iff_unique.1 h3).1
      exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
    · rw [card_image_of_injective _ Subtype.val_injective]
      omega
  right
  exact normal_all H hs N

theorem forest_or_part (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D))) (hZe : Even Z.card)
    {s : G ⧸ D} (hs : s ∈ Z) :
    (∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D)) ∨
    ∃ N : Normal (tri a b D) 4 Z.card, ∀ z ∈ Z, N.π z = N.π s :=
  forest_or_part' H (hv.add hZe) hs

/-- A forest that joins everything to the four points, or a normal form for all triples. -/
theorem forest_or_four (H : Pts a b c D) (hd : 6 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D))) (hZ4 : Z.card = 4) {s : G ⧸ D} (hs : s ∈ Z)
    (hedge : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ ∃ t, x ∈ tri a b D t ∧ y ∈ tri a b D t) :
    (∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + 4 = Nat.card (G ⧸ D)) ∨
    ∃ N : Normal (tri a b D) 4 4, Four (tri a b D) s (3 * Nat.card D) (nbrs a D).ncard Z N := by
  have key := forest_or_part H hv (by rw [hZ4]; decide) hs
  rw [hZ4] at key
  refine key.imp id fun ⟨M, hM⟩ => ⟨M, ?_⟩
  have hm : 0 < Nat.card D := Nat.card_pos
  exact
    { card3 := H.tri_card
      mpos := by omega
      six := hd
      deg := fun x _ => by convert H.deg_eq x
      codeg := fun x y _ _ h => by
        have := H.codeg_le x y h
        unfold Pts.cod at this
        convert this
      cut := fun A hA h3 => by
        have h4 : Z ⊆ Aᶜ := fun z hz => mem_compl.2 (hA z hz)
        have h5 := card_le_card h4
        have h6 := H.cut_bound hd A h3 (by omega)
        unfold Pts.cr at h6
        convert h6
      mem := hs
      card4 := hZ4
      same := hM
      deg' := fun x => by convert H.deg_eq x
      codeg' := fun x y h => by
        have := H.codeg_le x y h
        unfold Pts.cod at this
        convert this
      edge := hedge }

/-- The forest exists, unless `d = 6` and any two of the four points have a common triple. -/
theorem forest_or_six (H : Pts a b c D) (hd : 6 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D))) (hZ4 : Z.card = 4)
    (hedge : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧ ∃ t, x ∈ tri a b D t ∧ y ∈ tri a b D t) :
    (∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + 4 = Nat.card (G ⧸ D)) ∨
    (nbrs a D).ncard = 6 ∧
      ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → ∃ t, x ∈ tri a b D t ∧ y ∈ tri a b D t := by
  obtain ⟨s, hs⟩ := card_pos.1 (by omega : 0 < Z.card)
  exact (forest_or_four H hd hv hZ4 hs hedge).imp id fun ⟨_, F⟩ => F.six_pairs

end Order4
