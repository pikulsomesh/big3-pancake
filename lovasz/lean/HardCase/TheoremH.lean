import HardCase.EvenCriterion
import HardCase.Cuts

/-! The Proposition of section 3 and Theorem H of `lovasz/EVEN.md`, and Lemma 7 of
`lovasz/UNIFORM.md`, for a group. The last two are cases of one statement, `contraction_eighth`.
Triples are counted once for each of the six elements of their hexagon, so "one unit", `m = |bc|` triples, is
`3 * Nat.card D`. -/

namespace HardCase

universe u

open Finset
open Classical

variable {G : Type u} [Group G] [Fintype G]

/-- **(T)**: every point outside `Z` lies on at most `1/6` unit of triples that meet `Z`. -/
def CondT (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop :=
  ∀ p, p ∉ Z → 6 * (univ.filter fun g => p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card ≤
    3 * Nat.card D

/-- **(K)**: if `B` and the rest of the points outside `Z` both have at least three points, at least
`2.3` units of triples that do not meet `Z` meet both. -/
def CondK (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop :=
  ∀ B : Finset (G ⧸ D), Disjoint B Z → 3 ≤ B.card → 3 ≤ (univ.filter fun p => p ∉ B ∧ p ∉ Z).card →
    23 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card

/-- **(M)**: at least three units of triples have exactly one point in `Z`. -/
def CondM (a b : G) (D : Subgroup G) (Z : Finset (G ⧸ D)) : Prop :=
  3 * (3 * Nat.card D) ≤ (univ.filter fun g => ((tri a b D g).filter fun p => p ∈ Z).card = 1).card

variable {a b c : G} {D : Subgroup G} {Z : Finset (G ⧸ D)}

namespace Pts

omit [Fintype G] in
lemma none_ctri {t : {g : G // Kept a b D Z g}} :
    none ∈ ctri a b D Z t ↔ ∃ p ∈ tri a b D t.1, p ∈ Z := by
  simp only [ctri, mem_image, proj_none]

omit [Fintype G] in
/-- The size of a contracted triple that is kept. -/
lemma card_ctri (H : Pts a b c D) (t : {g : G // Kept a b D Z g}) :
    (ctri a b D Z t).card = 3 := by
  rw [ctri, card_image_of_injOn, H.tri_card]
  intro p hp q hq h
  by_contra hne
  refine hne ((proj_inj h).resolve_right fun ⟨hp', hq'⟩ => ?_)
  have : 1 < ((tri a b D t.1).filter fun p => p ∈ Z).card :=
    one_lt_card.2 ⟨p, mem_filter.2 ⟨hp, hp'⟩, q, mem_filter.2 ⟨hq, hq'⟩, hne⟩
  exact absurd t.2 (by unfold Kept; omega)

lemma card_kept_le {Q : G → Prop} [DecidablePred Q]
    [DecidablePred fun t : {g : G // Kept a b D Z g} => Q t.1] :
    (univ.filter fun t : {g : G // Kept a b D Z g} => Q t.1).card ≤ (univ.filter Q).card :=
  card_le_card_of_injOn (fun t => t.1) (fun t ht => by simpa using ht)
    fun _ _ _ _ h => Subtype.ext h

lemma odd_contracted (hv : Even (Nat.card (G ⧸ D))) (hZ : Even Z.card) :
    Odd (Fintype.card (Option {p // p ∉ Z})) := by
  have e : Fintype.card {p // p ∉ Z} = Fintype.card (G ⧸ D) - Z.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have := card_le_univ Z
  rw [Nat.card_eq_fintype_card] at hv
  rw [Fintype.card_option, e]
  exact ((Nat.even_sub this).2 (iff_of_true hv hZ)).add_one

/-- the points of `A` before the contraction -/
lemma lift_set (hZ : Z.Nonempty) (A : Finset (Option {p // p ∉ Z})) (hA : none ∉ A) :
    ∃ A' : Finset (G ⧸ D), (∀ p, p ∈ A' ↔ proj Z p ∈ A) ∧ (∀ p ∈ A', p ∉ Z) ∧ A.card ≤ A'.card := by
  refine ⟨univ.filter fun p => proj Z p ∈ A, fun p => by simp, fun p hp hpZ => hA ?_, ?_⟩
  · rw [← proj_none.2 hpZ]; exact (mem_filter.1 hp).2
  · refine (card_le_card (t := (univ.filter fun p => proj Z p ∈ A).image (proj Z))
      fun x hx => ?_).trans card_image_le
    obtain ⟨p, rfl⟩ := proj_surj hZ x
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)

/-- A spanning forest of the contracted system, as a set of triples of the group. -/
lemma forest_back (hZ0 : Z.Nonempty) {S : Finset {g : G // Kept a b D Z g}}
    (hS : IsForest (ctri a b D Z) S)
    (hcard : 2 * S.card + 1 = Fintype.card (Option {p // p ∉ Z})) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  refine ⟨S.image Subtype.val, joinsAll hZ0 ?_, ?_⟩
  · rw [IsForest, Nat.card_eq_fintype_card] at hS
    have h3 : classes (joinS (ctri a b D Z) (S : Set _)) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.1 h3).1
    exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
  · rw [card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card]
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe] at hcard
    have := card_le_univ Z
    omega

lemma sysE (H : Pts a b c D) (hd : 32 ≤ (nbrs a D).ncard) (hv : Even (Nat.card (G ⧸ D)))
    (hZ : Even Z.card) (hZ0 : Z.Nonempty)
    (hT1 : ∀ p, p ∉ Z → 6 * (univ.filter fun g => p ∈ tri a b D g ∧ ¬ Kept a b D Z g).card ≤
      3 * Nat.card D)
    (hT2 : ∀ p, p ∉ Z → 4 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D)
    (hK : ∀ B : Finset (G ⧸ D), Disjoint B Z → 4 ≤ B.card →
      4 ≤ (univ.filter fun p => p ∉ B ∧ p ∉ Z).card →
      23 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
        (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card)
    (hM : CondM a b D Z) :
    SysE (ctri a b D Z) none (3 * Nat.card D) (nbrs a D).ncard where
  card3 := card_ctri H
  mpos := by have : 0 < Nat.card D := Nat.card_pos; omega
  d32 := hd
  odd := odd_contracted hv hZ
  deg_le x hx := by
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctri]
    rw [← H.deg_eq q.1]
    exact card_kept_le (Q := fun g => q.1 ∈ tri a b D g)
  light x hx := by
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctri]
    have h1 := hT1 q.1 q.2
    have h2 := H.deg_eq q.1
    rw [← card_filter_add_card_filter_not (fun g => Kept a b D Z g), filter_filter,
      filter_filter] at h2
    have h3 : (univ.filter fun g => q.1 ∈ tri a b D g ∧ Kept a b D Z g).card ≤
        (univ.filter fun t : {g : G // Kept a b D Z g} => q.1 ∈ tri a b D t.1).card := by
      rw [← card_image_of_injective (univ.filter fun t : {g : G // Kept a b D Z g} =>
        q.1 ∈ tri a b D t.1) Subtype.val_injective]
      refine card_le_card fun g hg => ?_
      obtain ⟨-, h4, h5⟩ := mem_filter.1 hg
      exact mem_image.2 ⟨⟨g, h5⟩, mem_filter.2 ⟨mem_univ _, h4⟩, rfl⟩
    omega
  light2 x hx := by
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [mem_ctri, none_ctri]
    rw [card_kept (Q := fun g => q.1 ∈ tri a b D g ∧ ¬ ∃ p ∈ tri a b D g, p ∈ Z)]
    · have h1 := hT2 q.1 q.2
      have h2 := H.deg_eq q.1
      rw [← card_filter_add_card_filter_not (fun g => ∃ p ∈ tri a b D g, p ∈ Z), filter_filter,
        filter_filter] at h2
      omega
    · rintro g ⟨-, hg⟩
      unfold Kept
      rw [filter_false_of_mem fun p hp hpZ => hg ⟨p, hp, hpZ⟩]; simp
  codeg x y hx hy hxy := by
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [mem_ctri]
    refine le_trans (Nat.mul_le_mul_left _ (card_kept_le
      (Q := fun g => p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g))) ?_
    exact H.codeg_le p.1 q.1 fun h => hxy (by rw [Subtype.ext h])
  cutK A hA h3 h3' := by
    obtain ⟨A', hA', hdis, hcard⟩ := lift_set hZ0 A hA
    have h4 : (univ.filter fun x => x ∉ A ∧ x ≠ none).card ≤
        (univ.filter fun p => p ∉ A' ∧ p ∉ Z).card := by
      refine (card_le_card (t := (univ.filter fun p => p ∉ A' ∧ p ∉ Z).image (proj Z))
        fun x hx => ?_).trans card_image_le
      obtain ⟨p, rfl⟩ := proj_surj hZ0 x
      obtain ⟨-, hx1, hx2⟩ := mf.1 hx
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h => hx1 ((hA' p).1 h),
        fun h => hx2 (proj_none.2 h)⟩)
    refine (hK A' (disjoint_left.2 hdis) (h3.trans hcard) (h3'.trans (by convert h4))).trans
      (le_of_eq ?_)
    simp only [ex_ctri, none_ctri, ← hA']
    rw [card_kept (Q := fun g => (¬ ∃ p ∈ tri a b D g, p ∈ Z) ∧ (∃ p ∈ tri a b D g, p ∈ A') ∧
      ∃ p ∈ tri a b D g, p ∉ A')]
    · congr 3; ext g; simp only [not_exists, not_and]
    · rintro g ⟨hg, -⟩
      unfold Kept
      rw [filter_false_of_mem fun p hp hpZ => hg ⟨p, hp, hpZ⟩]; simp
  star_deg := by
    have h1 := card_kept (Z := Z) (Q := fun g => ((tri a b D g).filter fun p => p ∈ Z).card = 1)
      fun g hg => hg.le
    have h2 := hM
    unfold CondM at h2
    rw [← h1] at h2
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (card_le_card (s := univ.filter fun
      t : {g : G // Kept a b D Z g} => ((tri a b D t.1).filter fun p => p ∈ Z).card = 1)
      fun t ht => ?_))
    · omega
    obtain ⟨p, hp⟩ := card_pos.1 (by rw [(mem_filter.1 ht).2]; exact Nat.one_pos)
    exact mf.2 ⟨mem_univ _, none_ctri.2 ⟨p, mem_filter.1 hp⟩⟩

end Pts

/-- **The Proposition in section 3 of `EVEN.md`.** Let `v` and `|Z|` be even, `d ≥ 42`, and suppose
(T), (K) and (M). After `Z` is contracted there are `(v - |Z|)/2` triples that join everything. -/
theorem even_criterion (H : Pts a b c D) (hd : 42 ≤ (nbrs a D).ncard)
    (hv : Even (Nat.card (G ⧸ D))) (hZ : Even Z.card) (hZ0 : Z.Nonempty) (hT : CondT a b D Z)
    (hK : CondK a b D Z) (hM : CondM a b D Z) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have hT1 : ∀ p, p ∉ Z → 6 * (univ.filter fun g =>
      p ∈ tri a b D g ∧ ¬ Pts.Kept a b D Z g).card ≤ 3 * Nat.card D := fun p hp => by
    refine le_trans (Nat.mul_le_mul_left 6 (card_le_card fun g hg => ?_)) (hT p hp)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hg
    unfold Pts.Kept at h2
    obtain ⟨q, hq⟩ := card_pos.1 (by omega : 0 < ((tri a b D g).filter fun p => p ∈ Z).card)
    exact mem_filter.2 ⟨mem_univ _, h1, q, mem_filter.1 hq⟩
  obtain ⟨S, hS, hcard⟩ := (H.sysE (by omega) hv hZ hZ0 hT1 (fun p hp => by
    have := hT p hp; omega) (fun B h1 h2 h3 => hK B h1 (by omega) (by omega)) hM).exists_forest
  exact Pts.forest_back hZ0 hS hcard

/-- The triples at a point `p` that meet a set `Z` without `p`. -/
lemma Pts.meet_le (H : Pts a b c D) {p : G ⧸ D} {Z : Finset (G ⧸ D)} (hp : p ∉ Z) :
    (nbrs a D).ncard * (univ.filter fun g => p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card ≤
      Z.card * (2 * (3 * Nat.card D)) := by
  have h1 : (univ.filter fun g => p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card ≤
      ∑ q ∈ Z, cod a b D p q := by
    refine (card_le_card (t := Z.biUnion fun q => univ.filter fun g =>
      p ∈ tri a b D g ∧ q ∈ tri a b D g) fun g hg => ?_).trans card_biUnion_le
    obtain ⟨-, h2, q, h3, h4⟩ := mem_filter.1 hg
    exact mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _, h2, h3⟩⟩
  refine (Nat.mul_le_mul_left _ h1).trans ?_
  rw [mul_sum, ← smul_eq_mul (a := Z.card), ← sum_const]
  exact sum_le_sum fun q hq => H.codeg_le p q fun h => hp (h ▸ hq)

/-- A form of **Lemma S** of `EVEN.md`: (K) holds for sets with four to `d/2` points. -/
lemma Pts.lemmaS (H : Pts a b c D) (hd : 32 ≤ (nbrs a D).ncard)
    (hT : ∀ p, p ∉ Z → 4 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D)
    {B : Finset (G ⧸ D)} (hB : Disjoint B Z) (h3 : 4 ≤ B.card)
    (hle : 2 * B.card ≤ (nbrs a D).ncard) :
    23 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card := by
  have h1 := H.cr_ge B
  have h2 : cr a b D B ≤ (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card +
      ∑ p ∈ B, (univ.filter fun g => p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card := by
    refine le_trans (card_le_card (t := _ ∪ B.biUnion fun p => univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z) fun g hg => ?_) ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
    obtain ⟨-, ⟨p, hp, hpB⟩, h5⟩ := mem_filter.1 hg
    by_cases h4 : ∃ q ∈ tri a b D g, q ∈ Z
    · exact mem_union_right _ (mem_biUnion.2 ⟨p, hpB, mem_filter.2 ⟨mem_univ _, hp, h4⟩⟩)
    · push Not at h4
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, ⟨p, hp, hpB⟩, h5⟩)
  have h4 : 4 * ∑ p ∈ B, (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card ≤ B.card * (3 * Nat.card D) := by
    rw [mul_sum, ← smul_eq_mul (a := B.card), ← sum_const]
    exact sum_le_sum fun p hp => hT p (disjoint_left.1 hB hp)
  have hm : 0 < 3 * Nat.card D := by have : 0 < Nat.card D := Nat.card_pos; omega
  generalize 3 * Nat.card D = m at *
  generalize (nbrs a D).ncard = d at *
  generalize (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
      (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card = y at *
  generalize ∑ p ∈ B, (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card = z at *
  generalize cr a b D B = x at *
  generalize B.card = k at *
  have h1' : (k : ℚ) * m * d ≤ x * d + k * (k - 1) * m := by
    have : ((k - 1 : ℕ) : ℚ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [← this]; exact_mod_cast h1
  have h2' : (x : ℚ) ≤ y + z := by exact_mod_cast h2
  have h4' : (4 : ℚ) * z ≤ k * m := by exact_mod_cast h4
  have hd' : (32 : ℚ) ≤ d := by exact_mod_cast hd
  have h3' : (4 : ℚ) ≤ k := by exact_mod_cast h3
  have hle' : (2 : ℚ) * k ≤ d := by exact_mod_cast hle
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have g1 : (k * m * (3 / 4 * d - (k - 1)) : ℚ) ≤ y * d := by nlinarith
  have g2 : (23 / 10 * d : ℚ) ≤ k * (3 / 4 * d - (k - 1)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h3') (sub_nonneg.2 hle')]
  have g3 : (23 / 10 * d * m : ℚ) ≤ y * d := by
    calc _ ≤ k * (3 / 4 * d - (k - 1)) * (m : ℚ) := mul_le_mul_of_nonneg_right g2 hm'.le
      _ = k * m * (3 / 4 * d - (k - 1)) := by ring
      _ ≤ _ := g1
  have g4 : (23 / 10 * m : ℚ) ≤ y := by
    refine le_of_mul_le_mul_right ?_ (show (0 : ℚ) < d by linarith)
    linarith
  have : (23 * m : ℚ) ≤ 10 * y := by linarith
  exact_mod_cast this

/-- (K) for a set `Z` of at most `d/8` points. -/
lemma Pts.cut_eighth (H : Pts a b c D) (hd : 32 ≤ (nbrs a D).ncard)
    (hZd : 8 * Z.card ≤ (nbrs a D).ncard)
    (hT2 : ∀ p, p ∉ Z → 4 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D) :
    ∀ B : Finset (G ⧸ D), Disjoint B Z → 4 ≤ B.card →
      4 ≤ (univ.filter fun p => p ∉ B ∧ p ∉ Z).card →
      23 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
        (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card := by
  have hm : 0 < 3 * Nat.card D := by have : 0 < Nat.card D := Nat.card_pos; omega
  intro B hB h3 h3'
  by_cases h1 : 2 * B.card ≤ (nbrs a D).ncard
  · exact H.lemmaS (by omega) hT2 hB h3 h1
  set B' := univ.filter fun p => p ∉ B ∧ p ∉ Z with hB'
  by_cases h2 : 2 * B'.card ≤ (nbrs a D).ncard
  · have := H.lemmaS (by omega) hT2 (B := B')
      (disjoint_left.2 fun p hp => (mem_filter.1 hp).2.2) h3' h2
    refine this.trans (Nat.mul_le_mul_left _ (card_le_card fun g hg => ?_))
    obtain ⟨-, k1, ⟨p, hp, hpB⟩, q, hq, hqB⟩ := mem_filter.1 hg
    refine mem_filter.2 ⟨mem_univ _, k1, ⟨q, hq, ?_⟩, p, hp, (mem_filter.1 hpB).2.1⟩
    by_contra h
    exact hqB (mem_filter.2 ⟨mem_univ _, h, k1 q hq⟩)
  · push Not at h1 h2
    have h4 := H.cut_ninth (by omega) B (by omega) (by
      have : B'.card ≤ Bᶜ.card := card_le_card fun p hp => mem_compl.2 (mem_filter.1 hp).2.1
      omega)
    have h5 : Pts.cr a b D B ≤ (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
        (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card +
        ∑ p ∈ Z, (univ.filter fun g => p ∈ tri a b D g).card := by
      refine le_trans (card_le_card (t := _ ∪ Z.biUnion fun p => univ.filter fun g =>
        p ∈ tri a b D g) fun g hg => ?_) ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _))
      obtain ⟨-, h5⟩ := mem_filter.1 hg
      by_cases h4 : ∃ q ∈ tri a b D g, q ∈ Z
      · obtain ⟨q, hq, hqZ⟩ := h4
        exact mem_union_right _ (mem_biUnion.2 ⟨q, hqZ, mem_filter.2 ⟨mem_univ _, hq⟩⟩)
      · push Not at h4
        exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h4, h5⟩)
    rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul] at h5
    have h6 := Nat.mul_le_mul_right (3 * Nat.card D) hZd
    have h7 := Nat.mul_le_mul_right (3 * Nat.card D) (show 32 ≤ (nbrs a D).ncard by omega)
    nlinarith

/-- **The contraction lemma for short gadgets.** `v` is even and `Z` is any even set of at least
four and at most `d/8` points. After `Z` is contracted there are `(v - |Z|)/2` triples that join
everything. This contains Theorem H of `EVEN.md` and Lemma 7 of `UNIFORM.md`. -/
theorem contraction_eighth (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D)))
    (hZ : Even Z.card) (hZ4 : 4 ≤ Z.card) (hZd : 8 * Z.card ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  have hm : 0 < 3 * Nat.card D := by have : 0 < Nat.card D := Nat.card_pos; omega
  have hT2 : ∀ p, p ∉ Z → 4 * (univ.filter fun g => p ∈ tri a b D g ∧
      ∃ q ∈ tri a b D g, q ∈ Z).card ≤ 3 * Nat.card D := by
    intro p hp
    have h1 := H.meet_le hp
    have h2 := Nat.mul_le_mul_right (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z).card hZd
    refine le_of_mul_le_mul_left (?_ : 2 * Z.card * _ ≤ 2 * Z.card * _) (by omega)
    nlinarith
  have hT1 : ∀ p, p ∉ Z → 6 * (univ.filter fun g =>
      p ∈ tri a b D g ∧ ¬ Pts.Kept a b D Z g).card ≤ 3 * Nat.card D := by
    intro p hp
    have h1 : 2 * (univ.filter fun g => p ∈ tri a b D g ∧ ¬ Pts.Kept a b D Z g).card ≤
        ∑ q ∈ Z, Pts.cod a b D p q := by
      simp only [Pts.cod, card_filter _ (univ : Finset G)]
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun g _ => ?_
      rw [← card_filter]
      split_ifs with h
      · obtain ⟨h2, h3⟩ := h
        unfold Pts.Kept at h3
        push Not at h3
        refine le_trans (Nat.succ_le_of_lt h3) (card_le_card fun q hq => ?_)
        obtain ⟨h4, h5⟩ := mem_filter.1 hq
        exact mem_filter.2 ⟨h5, h2, h4⟩
      · exact Nat.zero_le _
    have h2 : (nbrs a D).ncard * ∑ q ∈ Z, Pts.cod a b D p q ≤ Z.card * (2 * (3 * Nat.card D)) := by
      rw [mul_sum, ← smul_eq_mul (a := Z.card), ← sum_const]
      exact sum_le_sum fun q hq => H.codeg_le p q fun h => hp (h ▸ hq)
    have h3 := Nat.mul_le_mul hZd h1
    refine le_of_mul_le_mul_left (?_ : 2 * Z.card * _ ≤ 2 * Z.card * _) (by omega)
    nlinarith
  -- the triples at a point of `Z` with another point in `Z`
  have hz : ∀ p ∈ Z, 4 * (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z.erase p).card ≤ 3 * Nat.card D := by
    intro p hp
    have h1 := H.meet_le (notMem_erase p Z)
    have h0 : (Z.erase p).card ≤ Z.card := card_le_card (erase_subset _ _)
    have h2 := Nat.mul_le_mul_right (univ.filter fun g =>
      p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z.erase p).card hZd
    have h3 := Nat.mul_le_mul_right (2 * (3 * Nat.card D)) h0
    refine le_of_mul_le_mul_left (?_ : 2 * Z.card * _ ≤ 2 * Z.card * _) (by omega)
    nlinarith
  have hZ0 : Z.Nonempty := card_pos.1 (by omega)
  suffices hs : (∀ B : Finset (G ⧸ D), Disjoint B Z → 4 ≤ B.card →
      4 ≤ (univ.filter fun p => p ∉ B ∧ p ∉ Z).card →
      23 * (3 * Nat.card D) ≤ 10 * (univ.filter fun g => (∀ p ∈ tri a b D g, p ∉ Z) ∧
        (∃ p ∈ tri a b D g, p ∈ B) ∧ ∃ p ∈ tri a b D g, p ∉ B).card) ∧ CondM a b D Z by
    obtain ⟨S, hS, hcard⟩ := (H.sysE (by omega) hv hZ hZ0 hT1 hT2 hs.1 hs.2).exists_forest
    exact Pts.forest_back hZ0 hS hcard
  refine ⟨?_, ?_⟩
  · exact H.cut_eighth (by omega) hZd hT2
  · have h1 : ∑ p ∈ Z, (univ.filter fun g => p ∈ tri a b D g).card ≤
        (univ.filter fun g => ((tri a b D g).filter fun p => p ∈ Z).card = 1).card +
        ∑ p ∈ Z, (univ.filter fun g =>
          p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ Z.erase p).card := by
      simp only [card_filter]
      rw [sum_comm, sum_comm (s := Z), ← sum_add_distrib]
      refine sum_le_sum fun g _ => ?_
      rw [← card_filter, ← card_filter, ← card_filter]
      have e : Z.filter (fun p => p ∈ tri a b D g) = (tri a b D g).filter fun p => p ∈ Z := by
        ext p; simp [and_comm]
      by_cases h : ((tri a b D g).filter fun p => p ∈ Z).card = 1
      · rw [e, ite_eq_left h, h]; exact Nat.le_add_right _ _
      · refine le_trans (card_le_card fun p hp => ?_) (Nat.le_add_left _ _)
        have hp' := hp
        rw [e] at hp'
        have : 1 < ((tri a b D g).filter fun p => p ∈ Z).card := by
          have := card_pos.2 ⟨p, hp'⟩; omega
        obtain ⟨q, hq, hqp⟩ := exists_mem_ne this p
        obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨hq1, hq2⟩ := mem_filter.1 hq
        exact mem_filter.2 ⟨hp1, hp2, q, hq1, mem_erase.2 ⟨hqp, hq2⟩⟩
    rw [sum_congr rfl fun p _ => H.deg_eq p, sum_const, smul_eq_mul] at h1
    have h2 := sum_le_sum hz
    rw [← mul_sum, sum_const, smul_eq_mul] at h2
    have h3 := Nat.mul_le_mul_right (3 * Nat.card D) hZ4
    unfold CondM
    omega

/-- **Theorem H** of `EVEN.md`: `v` is even, `d ≥ 48`, and `Z` is any even set of at least four and
at most `d/12` points. After `Z` is contracted there are `(v - |Z|)/2` triples that join
everything. -/
theorem theoremH (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D)))
    (hZ : Even Z.card) (hZ4 : 4 ≤ Z.card) (hZd : 12 * Z.card ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) :=
  contraction_eighth H hv hZ hZ4 (by omega)

/-- **Lemma 7** of `UNIFORM.md`: `v` is even, `Z` is any even set of `λ ≥ 4` points, and
`d ≥ 2λ²`. After `Z` is contracted there are `(v - λ)/2` triples that join everything. -/
theorem lemma7 (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D)))
    (hZ : Even Z.card) (hZ4 : 4 ≤ Z.card) (hZd : 2 * Z.card ^ 2 ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧
      2 * S.card + Z.card = Nat.card (G ⧸ D) :=
  contraction_eighth H hv hZ hZ4 (by nlinarith)

end HardCase

#print axioms HardCase.even_criterion
#print axioms HardCase.lemma7
#print axioms HardCase.theoremH
