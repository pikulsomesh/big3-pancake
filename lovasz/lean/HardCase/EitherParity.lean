import HardCase.TwoPoints
import HardCase.ShortWords

/-! Hamilton cycles from short closed walks of either parity: `a x₁ a x₂ ⋯ a x_r = 1` with every
`xᵢ ∈ {b, c}`, both letters used, `r` different points and `4 ≤ r ≤ d/12`. For even `r` this is the
Corollary of Theorem H in `lovasz/EVEN.md`. -/

namespace HardCase

universe u

open TheoremD hiding Good Good.const Good.connected
open Finset

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

lemma JoinsTwo.symm {Z₁ Z₂ : Set (G ⧸ D)} {S : Finset G} (h : JoinsTwo a b Z₁ Z₂ S) :
    JoinsTwo a b Z₂ Z₁ S := fun R h1 h2 h3 => h R h2 h1 h3

section Count
open Classical
variable [Fintype G]

/-- The triples used: at most one point in `M ∪ N`, and none in `N` other than `z`. -/
def Used (a b : G) (D : Subgroup G) (M N : Finset (G ⧸ D)) (z : G ⧸ D) (g : G) : Prop :=
  ((tri a b D g).filter fun p => p ∈ M ∪ N).card ≤ 1 ∧ ∀ q ∈ tri a b D g, q ∈ N → q = z

variable {M N : Finset (G ⧸ D)} {z : G ⧸ D}

omit [Fintype G] in
lemma Used.kept {g : G} (h : Used a b D M N z g) : Pts.Kept a b D ((M ∪ N).erase z) g :=
  le_trans (card_le_card fun p hp => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨h1, mem_of_mem_erase h2⟩) h.1

/-- A used triple, after the points of `M ∪ N` other than `z` are contracted. -/
noncomputable def utri (a b : G) (D : Subgroup G) (M N : Finset (G ⧸ D)) (z : G ⧸ D)
    (t : {g : G // Used a b D M N z g}) : Finset (Option {p // p ∉ (M ∪ N).erase z}) :=
  Pts.ctri a b D _ ⟨t.1, t.2.kept⟩

omit [Fintype G] in
/-- Triples that meet `M ∪ N` in at most one point `q`, which is `z` or in `M`, are used. -/
lemma used_of {g : G} {q : G ⧸ D} (hq : q ∈ N → q = z)
    (h : ∀ p ∈ tri a b D g, p ∉ (M ∪ N).erase q) : Used a b D M N z g := by
  have h1 : ∀ p ∈ tri a b D g, p ∈ M ∪ N → p = q := fun p hp hpZ => by
    by_contra hne; exact h p hp (mem_erase.2 ⟨hne, hpZ⟩)
  refine ⟨card_le_one.2 fun p hp p' hp' => ?_, fun p hp hpN => ?_⟩
  · obtain ⟨h2, h3⟩ := mem_filter.1 hp
    obtain ⟨h2', h3'⟩ := mem_filter.1 hp'
    exact (h1 p h2 h3).trans (h1 p' h2' h3').symm
  · have h2 := h1 p hp (mem_union_right _ hpN)
    rw [h2]; exact hq (h2 ▸ hpN)

omit [Group G] in
lemma card_used {P Q : G → Prop} [DecidablePred Q]
    [DecidablePred fun t : {g : G // P g} => Q t.1] (h : ∀ g, Q g → P g) :
    (univ.filter fun t : {g : G // P g} => Q t.1).card = (univ.filter Q).card := by
  refine card_bij (fun t _ => t.1) (fun t ht => by simpa using ht)
    (fun _ _ _ _ h => Subtype.ext h) (fun g hg => ?_)
  have := (mem_filter.1 hg).2
  exact ⟨⟨g, h g this⟩, by simpa using this, rfl⟩

omit [Group G] in
lemma card_used_le {P Q : G → Prop} [DecidablePred Q]
    [DecidablePred fun t : {g : G // P g} => Q t.1] :
    (univ.filter fun t : {g : G // P g} => Q t.1).card ≤ (univ.filter Q).card :=
  card_le_card_of_injOn (fun t => t.1) (fun t ht => by simpa using ht)
    fun _ _ _ _ h => Subtype.ext h

/-- The triples at `q` with another point in `M ∪ N`. -/
lemma few_blocked (H : Pts a b c D) (hd : 12 * (M ∪ N).card ≤ (nbrs a D).ncard)
    (hne : (M ∪ N).Nonempty) (q : G ⧸ D) :
    6 * (univ.filter fun g => q ∈ tri a b D g ∧ ∃ p ∈ tri a b D g, p ∈ (M ∪ N).erase q).card ≤
      3 * Nat.card D := by
  have h1 := H.meet_le (notMem_erase q (M ∪ N))
  have h0 : ((M ∪ N).erase q).card ≤ (M ∪ N).card := card_le_card (erase_subset _ _)
  have h2 := Nat.mul_le_mul_right (univ.filter fun g =>
    q ∈ tri a b D g ∧ ∃ p ∈ tri a b D g, p ∈ (M ∪ N).erase q).card hd
  have h3 := Nat.mul_le_mul_right (2 * (3 * Nat.card D)) h0
  have h4 : 0 < (M ∪ N).card := card_pos.2 hne
  refine le_of_mul_le_mul_left (?_ : 2 * (M ∪ N).card * _ ≤ 2 * (M ∪ N).card * _) (by omega)
  nlinarith

/-- The other triples at `q`. -/
lemma many_free (H : Pts a b c D) (hd : 12 * (M ∪ N).card ≤ (nbrs a D).ncard)
    (hne : (M ∪ N).Nonempty) (q : G ⧸ D) :
    5 * (3 * Nat.card D) ≤ 6 * (univ.filter fun g =>
      q ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∉ (M ∪ N).erase q).card := by
  have h1 := few_blocked H hd hne q
  have h2 := H.deg_eq q
  rw [← card_filter_add_card_filter_not (fun g => ∃ p ∈ tri a b D g, p ∈ (M ∪ N).erase q),
    filter_filter, filter_filter] at h2
  simp only [not_exists, not_and] at h2
  omega

lemma sysU (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D))) (hMN : Disjoint M N) (hz : z ∈ N)
    (hM : 3 ≤ M.card) (hodd : Odd (M ∪ N).card) (hd : 12 * (M ∪ N).card ≤ (nbrs a D).ncard) :
    SysE (utri a b D M N z) none (3 * Nat.card D) (nbrs a D).ncard := by
  have hzZ : z ∈ M ∪ N := mem_union_right _ hz
  have hne : (M ∪ N).Nonempty := ⟨z, hzZ⟩
  have hcard : ((M ∪ N).erase z).card + 1 = (M ∪ N).card := card_erase_add_one hzZ
  have hMc : M.card ≤ ((M ∪ N).erase z).card := card_le_card fun p hp =>
    mem_erase.2 ⟨fun h => disjoint_left.1 hMN hp (h ▸ hz), mem_union_left _ hp⟩
  have hd32 : 32 ≤ (nbrs a D).ncard := by omega
  have hZ0 : ((M ∪ N).erase z).Nonempty := card_pos.1 (by omega)
  -- points outside the contracted set
  have hout : ∀ q, q ∉ (M ∪ N).erase z → (q ∈ N → q = z) ∧
      (M ∪ N).erase z ⊆ (M ∪ N).erase q := by
    intro q hq
    have h1 : q ∈ M ∪ N → q = z := fun h => by
      by_contra hne; exact hq (mem_erase.2 ⟨hne, h⟩)
    exact ⟨fun h => h1 (mem_union_right _ h), fun p hp => mem_erase.2
      ⟨fun h => hq (h ▸ hp), mem_of_mem_erase hp⟩⟩
  have hfree : ∀ q, q ∉ (M ∪ N).erase z → ∀ g, (∀ p ∈ tri a b D g, p ∉ (M ∪ N).erase q) →
      Used a b D M N z g ∧ ¬ ∃ p ∈ tri a b D g, p ∈ (M ∪ N).erase z := fun q hq g h =>
    ⟨used_of (hout q hq).1 h, fun ⟨p, hp, hpZ⟩ => h p hp ((hout q hq).2 hpZ)⟩
  have hmem : ∀ (t : {g : G // Used a b D M N z g}) (q : {p // p ∉ (M ∪ N).erase z}),
      some q ∈ utri a b D M N z t ↔ q.1 ∈ tri a b D t.1 := fun t q => Pts.mem_ctri
  have hnone : ∀ t : {g : G // Used a b D M N z g},
      none ∈ utri a b D M N z t ↔ ∃ p ∈ tri a b D t.1, p ∈ (M ∪ N).erase z :=
    fun t => Pts.none_ctri
  have hdeg : ∀ q, q ∉ (M ∪ N).erase z → 5 * (3 * Nat.card D) ≤
      6 * (univ.filter fun t : {g : G // Used a b D M N z g} => q ∈ tri a b D t.1 ∧
        ¬ ∃ p ∈ tri a b D t.1, p ∈ (M ∪ N).erase z).card := by
    intro q hq
    refine (many_free H hd hne q).trans (Nat.mul_le_mul_left _ ?_)
    rw [← card_used (P := Used a b D M N z) (Q := fun g => q ∈ tri a b D g ∧
      ∀ p ∈ tri a b D g, p ∉ (M ∪ N).erase q) (fun g hg => (hfree q hq g hg.2).1)]
    exact card_le_card fun t ht => by
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨mem_univ _, h1, (hfree q hq t.1 h2).2⟩
  refine ⟨fun t => H.card_ctri _, ?_, hd32, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < Nat.card D := Nat.card_pos; omega
  · refine Pts.odd_contracted hv ?_
    rw [← hcard] at hodd
    rcases Nat.even_or_odd ((M ∪ N).erase z).card with h | h
    · exact h
    · exact absurd hodd (Nat.not_odd_iff_even.2 h.add_one)
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [hmem]
    rw [← H.deg_eq q.1]
    exact card_used_le (Q := fun g => q.1 ∈ tri a b D g)
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [hmem]
    refine (hdeg q.1 q.2).trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.1⟩
  · intro x hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    simp only [hmem, hnone]
    have := hdeg q.1 q.2
    omega
  · intro x y hx hy hxy
    obtain ⟨p, rfl⟩ := Option.ne_none_iff_exists'.1 hx
    obtain ⟨q, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    simp only [hmem]
    refine le_trans (Nat.mul_le_mul_left _ (card_used_le
      (Q := fun g => p.1 ∈ tri a b D g ∧ q.1 ∈ tri a b D g))) ?_
    exact H.codeg_le p.1 q.1 fun h => hxy (by rw [Subtype.ext h])
  · intro A hA h3 h3'
    obtain ⟨A', hA', hdis, hcard'⟩ := Pts.lift_set hZ0 A hA
    have h4 : (univ.filter fun x => x ∉ A ∧ x ≠ none).card ≤
        (univ.filter fun p => p ∉ A' ∧ p ∉ (M ∪ N).erase z).card := by
      refine (card_le_card (t := (univ.filter fun p => p ∉ A' ∧ p ∉ (M ∪ N).erase z).image
        (proj ((M ∪ N).erase z))) fun x hx => ?_).trans card_image_le
      obtain ⟨p, rfl⟩ := proj_surj hZ0 x
      obtain ⟨-, hx1, hx2⟩ := mf.1 hx
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h => hx1 ((hA' p).1 h),
        fun h => hx2 (proj_none.2 h)⟩)
    have hK := H.cut_eighth (Z := (M ∪ N).erase z) hd32 (by omega) fun p hp => by
      have h5 := few_blocked H hd hne p
      have h6 : (univ.filter fun g => p ∈ tri a b D g ∧
          ∃ q ∈ tri a b D g, q ∈ (M ∪ N).erase z).card ≤ (univ.filter fun g =>
          p ∈ tri a b D g ∧ ∃ q ∈ tri a b D g, q ∈ (M ∪ N).erase p).card :=
        card_le_card fun g hg => by
          obtain ⟨-, h1, q, h2, h3⟩ := mem_filter.1 hg
          exact mem_filter.2 ⟨mem_univ _, h1, q, h2, (hout p hp).2 h3⟩
      omega
    refine (hK A' (disjoint_left.2 hdis) (h3.trans hcard') (h3'.trans (by convert h4))).trans
      (Nat.mul_le_mul_left _ ?_)
    rw [← card_used (P := Used a b D M N z) (Q := fun g => (∀ p ∈ tri a b D g,
      p ∉ (M ∪ N).erase z) ∧ (∃ p ∈ tri a b D g, p ∈ A') ∧ ∃ p ∈ tri a b D g, p ∉ A')
      (fun g hg => used_of (q := z) (fun _ => rfl) hg.1)]
    refine card_le_card fun t ht => ?_
    obtain ⟨-, h5, ⟨p, hp, hpA⟩, q, hq, hqA⟩ := mem_filter.1 ht
    refine mf.2 ⟨mem_univ _, fun h => ?_, ⟨proj _ p, mem_image_of_mem _ hp, (hA' p).1 hpA⟩,
      proj _ q, mem_image_of_mem _ hq, fun h => hqA ((hA' q).2 h)⟩
    obtain ⟨p', hp', hpZ⟩ := (hnone t).1 h
    exact h5 p' hp' hpZ
  · -- the triples that meet `M` in one point and nothing else of `M ∪ N`
    let F : G ⧸ D → Finset G := fun q => univ.filter fun g =>
      q ∈ tri a b D g ∧ ∀ p ∈ tri a b D g, p ∉ (M ∪ N).erase q
    have h1 : (M.biUnion F).card = ∑ q ∈ M, (F q).card := by
      refine card_biUnion fun p hp q hq hpq => disjoint_left.2 fun g hg hg' => ?_
      exact (mem_filter.1 hg').2.2 p (mem_filter.1 hg).2.1
        (mem_erase.2 ⟨hpq, mem_union_left _ hp⟩)
    have h2 : M.card * (5 * (3 * Nat.card D)) ≤ 6 * ∑ q ∈ M, (F q).card := by
      rw [mul_sum, ← smul_eq_mul (a := M.card), ← sum_const]
      exact sum_le_sum fun q _ => many_free H hd hne q
    have h3 : (M.biUnion F).card ≤
        (univ.filter fun t : {g : G // Used a b D M N z g} => none ∈ utri a b D M N z t).card := by
      have h4 : ∀ g ∈ M.biUnion F, Used a b D M N z g ∧
          ∃ p ∈ tri a b D g, p ∈ (M ∪ N).erase z := by
        intro g hg
        obtain ⟨q, hq, hg⟩ := mem_biUnion.1 hg
        obtain ⟨-, h5, h6⟩ := mem_filter.1 hg
        have hqN : q ∉ N := disjoint_left.1 hMN hq
        exact ⟨used_of (fun h => absurd h hqN) h6, q, h5, mem_erase.2
          ⟨fun h => hqN (h ▸ hz), mem_union_left _ hq⟩⟩
      have h5 := card_used (P := Used a b D M N z) (Q := fun g => g ∈ M.biUnion F)
        fun g hg => (h4 g hg).1
      have h7 : (univ.filter fun g => g ∈ M.biUnion F) = M.biUnion F := by ext; simp
      rw [h7] at h5
      rw [← h5]
      exact card_le_card fun t ht => mf.2 ⟨mem_univ _, (hnone t).2 (h4 _ (mem_filter.1 ht).2).2⟩
    have h6 := Nat.mul_le_mul_right (5 * (3 * Nat.card D)) hM
    refine le_trans ?_ (Nat.mul_le_mul_left 2 (h3.trans (le_of_eq (by congr!))))
    omega

/-- **Contraction to two points.** `v` is even, `M` and `N` are disjoint, together an odd number
`λ ≤ d/12` of points, `M` has at least three and `N` at least one. There are `(v + 1 - λ)/2`
triples, each with at most one point in `M ∪ N`, that join everything after `M` and `N` are
contracted to one point each. -/
theorem contraction_two (H : Pts a b c D) (hv : Even (Nat.card (G ⧸ D))) (hMN : Disjoint M N)
    (hN : N.Nonempty) (hM : 3 ≤ M.card) (hodd : Odd (M ∪ N).card)
    (hd : 12 * (M ∪ N).card ≤ (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsTwo a b (M : Set (G ⧸ D)) N S ∧
      (∀ g ∈ S, ((tri a b D g).filter fun p => p ∈ M ∪ N).card ≤ 1) ∧
      2 * S.card + M.card + N.card = Nat.card (G ⧸ D) + 1 := by
  obtain ⟨z, hz⟩ := hN
  obtain ⟨S, hS, hcard⟩ := (sysU H hv hMN hz hM hodd hd).exists_forest
  have hall : ∀ x y, joinS (utri a b D M N z) (S : Set _) x y := by
    rw [IsForest, Nat.card_eq_fintype_card] at hS
    have h3 : classes (joinS (utri a b D M N z) (S : Set _)) = 1 := by omega
    have := (Nat.card_eq_one_iff_unique.1 h3).1
    exact fun x y => Quotient.exact (Subsingleton.elim (Quotient.mk _ x) (Quotient.mk _ y))
  refine ⟨S.image Subtype.val, ?_, fun g hg => ?_, ?_⟩
  · intro R hR1 hR2 hRS
    -- `p` stands for its class if it is not in `N` or equals `z`
    have hrep : ∀ x : Option {p // p ∉ (M ∪ N).erase z}, ∃ p, proj _ p = x ∧ (p ∈ N → p = z) := by
      intro x
      cases x with
      | none =>
        obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < M.card)
        have hpN : p ∉ N := disjoint_left.1 hMN hp
        exact ⟨p, proj_none.2 (mem_erase.2 ⟨fun h => hpN (h ▸ hz), mem_union_left _ hp⟩),
          fun h => absurd h hpN⟩
      | some q =>
        refine ⟨q.1, proj_some.2 rfl, fun h => ?_⟩
        by_contra hne
        exact q.2 (mem_erase.2 ⟨hne, mem_union_right _ h⟩)
    have hlift : ∀ p q, (p ∈ N → p = z) → (q ∈ N → q = z) →
        proj ((M ∪ N).erase z) p = proj ((M ∪ N).erase z) q → R p q := by
      have hM' : ∀ p, (p ∈ N → p = z) → p ∈ (M ∪ N).erase z → p ∈ M := fun p h1 h2 => by
        obtain ⟨h3, h4⟩ := mem_erase.1 h2
        exact (mem_union.1 h4).resolve_right fun h => h3 (h1 h)
      intro p q hp hq h
      rcases proj_inj h with rfl | ⟨h1, h2⟩
      · exact R.refl _
      · exact hR1 p (hM' p hp h1) q (hM' q hq h2)
    let R' : Setoid (Option {p // p ∉ (M ∪ N).erase z}) :=
      { r := fun x y => ∀ p q, (p ∈ N → p = z) → (q ∈ N → q = z) → proj _ p = x → proj _ q = y →
          R p q
        iseqv := ⟨fun x p q hp hq h1 h2 => hlift p q hp hq (h1.trans h2.symm),
          fun h p q hp hq h1 h2 => R.symm (h q p hq hp h2 h1),
          fun {x y w} h h' p q hp hq h1 h2 => by
            obtain ⟨r, hr, hrN⟩ := hrep y
            exact R.trans (h p r hp hrN h1 hr) (h' r q hrN hq hr h2)⟩ }
    have hle : joinS (utri a b D M N z) (S : Set _) ≤ R' := by
      refine Setoid.eqvGen_le fun x y ⟨t, ht, hx, hy⟩ p q hp hq h1 h2 => ?_
      have h3 := hRS t.1 (mem_image_of_mem _ ht)
      have h4 : ∀ r ∈ tri a b D t.1, R (t.1 : G ⧸ D) r := by
        intro r hr
        simp only [tri, mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        exacts [R.refl _, h3.1, h3.2]
      obtain ⟨p', hp', rfl⟩ := mem_image.1 hx
      obtain ⟨q', hq', rfl⟩ := mem_image.1 hy
      exact R.trans (hlift _ _ hp (t.2.2 p' hp') h1) (R.trans (R.symm (h4 p' hp'))
        (R.trans (h4 q' hq') (hlift _ _ (t.2.2 q' hq') hq h2.symm)))
    have hz' : ∀ p, R p z := by
      intro p
      by_cases hp : p ∈ N
      · exact hR2 p hp z hz
      · exact hle (hall _ _) p z (fun h => absurd h hp) (fun _ => rfl) rfl rfl
    exact fun x y => R.trans (hz' x) (R.symm (hz' y))
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hg
    exact t.2.1
  · have h1 := card_erase_add_one (mem_union_right M hz)
    rw [card_union_of_disjoint hMN] at h1
    have h2 := card_le_univ ((M ∪ N).erase z)
    rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_coe] at hcard
    rw [card_image_of_injective _ Subtype.val_injective, Nat.card_eq_fintype_card]
    omega

end Count

open Classical in
/-- **Hamilton cycles from short words of either parity.** `a x₁ a x₂ ⋯ a x_r = 1` with every
`xᵢ ∈ {b, c}` and both letters used, the `r` points on the walk are different, and
`4 ≤ r ≤ d/12`, where `d` is the number of neighbours of a point. -/
theorem mixed_walk_cycle {G : Type u} [Group G] [Fintype G]
    [DecidableEq G] (a b c : G)
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    (r : ℕ) (x : ℕ → G) (W : ShortWalk a b c (Subgroup.closure {b, c}) r x)
    (hxb : ∃ i < r, x i = b) (hxc : ∃ i < r, x i = c)
    (hr4 : 4 ≤ r) (hd : 12 * r ≤ (nbrs a (Subgroup.closure {b, c})).ncard) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  rcases Nat.even_or_odd r with hr | hr
  · exact short_walk_cycle a b c ha hb hc hab hac hbc hgen h3 r x W hr hr4 (by omega)
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip
  by_cases hv : Even (Nat.card (G ⧸ Subgroup.closure {b, c}))
  swap
  · exact cycle_of_odd I ha hb hc hgen h3 hv
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  set D := Subgroup.closure {b, c} with hD
  have hbD : b ∈ D := Subgroup.subset_closure (by simp)
  have hcD : c ∈ D := Subgroup.subset_closure (by simp)
  have H : Pts a b c D := ⟨⟨I.a2, I.b2, braid, hbD⟩, I.c2, rfl, hgen, notMem_of_degree (by omega)⟩
  obtain ⟨col, hG, hcol⟩ := W.good_col I hbD hcD rfl
  let Z : G → Finset (G ⧸ D) := fun y => ((range r).filter fun i => x i = y).image
    fun i => ((walk a x (i + 1) : G) : G ⧸ D)
  have hmem : ∀ y p, p ∈ Z y ↔ ∃ i < r, x i = y ∧ p = (walk a x (i + 1) : G) := by
    intro y p
    simp only [Z, mem_image, mem_filter, mem_range, and_assoc, eq_comm (a := p)]
  have hdis : Disjoint (Z b) (Z c) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, hi, h1, h2⟩ := (hmem _ _).1 hp
    obtain ⟨j, hj, h1', h2'⟩ := (hmem _ _).1 hp'
    have := W.distinct' i j hi hj (h2.symm.trans h2')
    subst this
    exact hbc (h1.symm.trans h1')
  have hunion : Z b ∪ Z c = walkPoints a D r x := by
    ext p
    rw [mem_union, hmem, hmem, mem_walkPoints]
    constructor
    · have key : ∀ i < r, ∃ j < r, ((walk a x (i + 1) : G) : G ⧸ D) = (walk a x j : G) := by
        intro i hi
        by_cases h : i + 1 = r
        · exact ⟨0, by omega, by rw [h, W.closed]; rfl⟩
        · exact ⟨i + 1, by omega, rfl⟩
      rintro (⟨i, hi, -, rfl⟩ | ⟨i, hi, -, rfl⟩) <;> exact key i hi
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, h⟩ : ∃ j < r, ((walk a x i : G) : G ⧸ D) = (walk a x (j + 1) : G) := by
        rcases Nat.eq_zero_or_pos i with rfl | h0
        · exact ⟨r - 1, by omega, by rw [Nat.sub_add_cancel (by omega), W.closed]; rfl⟩
        · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h0]⟩
      rcases W.letters j with h1 | h1
      exacts [Or.inl ⟨j, hj, h1, h⟩, Or.inr ⟨j, hj, h1, h⟩]
  have hcard : (Z b ∪ Z c).card = r := by rw [hunion]; exact W.card_points
  have hcard' := hcard
  rw [card_union_of_disjoint hdis] at hcard'
  have hb0 : (Z b).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxb; exact ⟨_, (hmem _ _).2 ⟨i, hi, h, rfl⟩⟩
  have hc0 : (Z c).Nonempty := by
    obtain ⟨i, hi, h⟩ := hxc; exact ⟨_, (hmem _ _).2 ⟨i, hi, h, rfl⟩⟩
  obtain ⟨S, hS, hfree, hScard⟩ : ∃ S : Finset G, JoinsTwo a b (Z b : Set (G ⧸ D)) (Z c) S ∧
      (∀ g ∈ S, ((tri a b D g).filter fun p => p ∈ Z b ∪ Z c).card ≤ 1) ∧
      2 * S.card + (Z b).card + (Z c).card = Nat.card (G ⧸ D) + 1 := by
    obtain ⟨n, hn⟩ := hr
    by_cases h : 3 ≤ (Z b).card
    · exact contraction_two H hv hdis hc0 h (by rw [hcard]; exact ⟨n, hn⟩) (by rwa [hcard])
    · obtain ⟨S, h1, h2, h4⟩ := contraction_two H hv hdis.symm hb0 (by omega)
        (by rw [union_comm, hcard]; exact ⟨n, hn⟩) (by rwa [union_comm, hcard])
      exact ⟨S, h1.symm, by rwa [union_comm], by omega⟩
  have hcolZ : ∀ g, col g ≠ a → ((g : G ⧸ D) ∈ Z b ∧ col g = b) ∨
      ((g : G ⧸ D) ∈ Z c ∧ col g = c) := by
    intro g hg
    obtain ⟨i, hi, h1, h2⟩ := hcol g hg
    rcases W.letters i with h | h
    · exact Or.inl ⟨(hmem _ _).2 ⟨i, hi, h, h1⟩, h2.trans h⟩
    · exact Or.inr ⟨(hmem _ _).2 ⟨i, hi, h, h1⟩, h2.trans h⟩
  rw [← hunion] at hG
  have hfix : ∀ e ∈ S, ∀ y ∈ PathTheorem.hexagon a b e, col y = a := by
    intro e he y hy
    by_contra hya
    have h1 : col (y * a) ≠ a := by
      intro h
      have h2 := (hG.valid (y * a)).2
      rw [h, mul_assoc, I.a2, mul_one] at h2
      exact hya h2
    have hZ : ∀ g, col g ≠ a → (g : G ⧸ D) ∈ Z b ∪ Z c := fun g hg =>
      mem_union.2 ((hcolZ g hg).imp And.left And.left)
    have h2 : tri a b D y = tri a b D e := by
      rcases PathTheorem.mem_hexagon.1 hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [H.tri_a, H.tri_b]
    have h4 := card_le_one.1 (hfree e he) (y : G ⧸ D)
      (mem_filter.2 ⟨by rw [← h2]; simp [tri], hZ y hya⟩) (y * a : G)
      (mem_filter.2 ⟨by rw [← h2]; simp [tri], hZ _ h1⟩)
    exact H.ne1 y h4
  obtain ⟨col', hv', hr'⟩ := two_points H.toHex I rfl xa xb xc hb0 hc0 hdis hG hcolZ hfix hS hScard
  exact I.hamiltonian hv' hr'

end HardCase

#print axioms HardCase.mixed_walk_cycle
