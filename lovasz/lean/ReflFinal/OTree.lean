import ReflFinal.OLines
import ReflBlow.Cut
import EvenFull.Tree

/-! The tree of hexagons on all points but a few, a few of them joined in pairs: each pair is on a hexagon with one of the
points left out. -/

namespace ReflFinal.Od

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open EvenRefl (Fl nbrs_card2)
open EvenFull (two_lines geoL)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open ReflBlow (cut_third)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- The tree for bags of at most two points. -/
lemma tree_bag [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (hD : Nat.card D = 2 * orderOf (c * b)) {X₀ : Finset (G ⧸ D)} {V : Type u} [Fintype V]
    {bag : G ⧸ D → V} (surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x) (two : ∀ x, (bp X₀ bag x).card ≤ 2)
    {n' e : ℕ} (near : ∀ p, p ∉ X₀ → (univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ n')
    (c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ e) (hm : 10000 ≤ orderOf (c * b))
    (hsz : 38 * n' ≤ 15 * orderOf (c * b)) (hX : 19 * X₀.card ≤ 3 * orderOf (c * b))
    (he : 38 * e ≤ 3 * orderOf (c * b)) (hPc : orderOf (c * b) ≤ Fintype.card (G ⧸ D))
    (hodd : Odd (Fintype.card V)) :
    ∃ S' : Finset G, (∀ e ∈ S', ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S' ∧ 2 * S'.card + 1 = Nat.card V := by
  have B := sys_mk (geoL H xb xc E) (deg_hx H xb xc) hPc (cut_third H E hD) hm hsz he hX
      surj two near c2
  rcases forest_or_normal Graphic.graphicParity
    (fun t : {t : Hx a b // Usable (trh a b D) X₀ bag t} => (trh a b D t.1).image bag) B.card3 hodd with
    ⟨S, s1, s2⟩ | ⟨⟨N⟩⟩
  · exact ReflEvenCore.joins_eq H s1 s2
  · exact (no_normal B N).elim

/-- **The tree.** `X₀` is a set of few points; the points `z t false` and `z t true` are joined. -/
theorem tree_few [Fintype G] (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (E : Fl a b c D χ r n)
    (hD : Nat.card D = 2 * orderOf (c * b)) {X₀ : Finset (G ⧸ D)}
    {σ : Type*} (R : Finset σ) (z : σ → Bool → G ⧸ D) (hz : ∀ t ∈ R, ∀ s, z t s ∉ X₀)
    (hdis : ∀ t ∈ R, ∀ t' ∈ R, ∀ s s', z t s = z t' s' → t = t' ∧ s = s')
    (hm0 : 10000 ≤ orderOf (c * b)) (hpl : ∀ t ∈ R, ∃ e : G, (e : G ⧸ D) ∈ X₀ ∧ ∀ s, z t s ∈ tri a b D e)
    (hsz : 38 * (2 * X₀.card + R.card) ≤ 15 * orderOf (c * b))
    (hX : 19 * X₀.card ≤ 3 * orderOf (c * b))
    (hR : 38 * R.card ≤ 3 * orderOf (c * b))
    (hodd : Odd (Nat.card {p // p ∉ X₀} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      2 * S.card + 1 = Nat.card {p // p ∉ X₀} - R.card ∧
      ∀ Q : Setoid (G ⧸ D), (∀ e ∈ S, Q (e : G ⧸ D) (e * a : G) ∧ Q (e : G ⧸ D) (e * b * a : G)) →
        (∀ t ∈ R, Q (z t false) (z t true)) → ∀ p q, p ∉ X₀ → q ∉ X₀ → Q p q := by
  set m := orderOf (c * b) with hm
  let V : Type u := {p // p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true}
  have cV : Nat.card V = Nat.card {p // p ∉ X₀} - R.card := by
    have h1 : Nat.card {p // p ∉ X₀} = (univ.filter fun p => p ∉ X₀).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h2 : Nat.card V = ((univ.filter fun p => p ∉ X₀) \ R.image fun t => z t true).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext p
      simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_image, not_exists, not_and]
      exact and_congr_right fun _ => ⟨fun h t ht h' => h t ht h'.symm, fun h t ht h' => h t ht h'.symm⟩
    rw [h1, h2, card_sdiff_of_subset, card_image_of_injOn]
    · exact fun t ht t' ht' h => (hdis t ht t' ht' _ _ h).1
    · intro p hp
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hp
      exact mem_filter.2 ⟨mem_univ _, hz t ht _⟩
  rw [← cV] at hodd ⊢
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Nat.card_of_isEmpty] at hodd
    exact absurd hodd (by decide)
  obtain ⟨w₀⟩ := hne
  have zf : ∀ t ∈ R, z t false ∉ X₀ ∧ ∀ t' ∈ R, z t false ≠ z t' true := fun t ht =>
    ⟨hz t ht _, fun t' ht' h => absurd (hdis t ht t' ht' _ _ h).2 (by simp)⟩
  let bag : G ⧸ D → V := fun p => if h : p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true then ⟨p, h⟩ else
    if h : ∃ t ∈ R, p = z t true then ⟨z h.choose false, zf _ h.choose_spec.1⟩ else w₀
  have b1 : ∀ p, p ∉ X₀ → (∀ t ∈ R, p ≠ z t true) → (bag p).1 = p := fun p h h' => by
    simp only [bag, dite_eq_left (show p ∉ X₀ ∧ ∀ t ∈ R, p ≠ z t true from ⟨h, h'⟩)]
  have b2 : ∀ t ∈ R, (bag (z t true)).1 = z t false := fun t ht => by
    have h : ∃ t' ∈ R, z t true = z t' true := ⟨t, ht, rfl⟩
    have h1 : ¬ (z t true ∉ X₀ ∧ ∀ t' ∈ R, z t true ≠ z t' true) := fun h => h.2 t ht rfl
    simp only [bag, dite_eq_right h1, dite_eq_left h]
    rw [← (hdis t ht _ h.choose_spec.1 _ _ h.choose_spec.2).1]
  have b3 : ∀ t ∈ R, (bag (z t false)).1 = z t false := fun t ht => b1 _ (zf t ht).1 (zf t ht).2
  -- two points of a bag
  have key : ∀ p q, p ∉ X₀ → q ∉ X₀ → p ≠ q → bag p = bag q →
      ∃ t ∈ R, ∃ s, p = z t s ∧ q = z t (!s) := by
    intro p q hp hq hne h
    have h := congrArg Subtype.val h
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht] at h
      refine ⟨t, ht, true, rfl, ?_⟩
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact absurd (by rw [(hdis t ht t' ht' _ _ h).1]) hne
      · push Not at h2
        rw [b1 q hq h2] at h; exact h.symm
    · push Not at h1
      rw [b1 p hp h1] at h
      by_cases h2 : ∃ t ∈ R, q = z t true
      · obtain ⟨t', ht', rfl⟩ := h2
        rw [b2 t' ht'] at h
        exact ⟨t', ht', false, h, rfl⟩
      · push Not at h2
        rw [b1 q hq h2] at h; exact absurd h hne
  have fV : Fintype V := Fintype.ofFinite _
  have two : ∀ x, (bp X₀ bag x).card ≤ 2 := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, s, hs, h1, h2, h3⟩ := Finset.two_lt_card.1 hcon
    obtain ⟨p1, p2⟩ := mem_bp.1 hp
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    obtain ⟨s1, s2⟩ := mem_bp.1 hs
    obtain ⟨t, ht, i, e1, e2⟩ := key p q p1 q1 h1 (p2.trans q2.symm)
    obtain ⟨t', ht', i', e3, e4⟩ := key p s p1 s1 h2 (p2.trans s2.symm)
    obtain ⟨rfl, rfl⟩ := hdis t ht t' ht' _ _ (e1.symm.trans e3)
    exact h3 (e2.trans e4.symm)
  set N := 2 * X₀.card + R.card with hN
  -- the lines at a point that are not usable
  have near : ∀ p, p ∉ X₀ → (univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ N := by
    intro p hp
    let Ux := X₀.biUnion fun q => univ.filter fun t : Hx a b => p ≠ q ∧ (p ∈ trh a b D t ∧ q ∈ trh a b D t)
    let Ur := R.biUnion fun o => univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ (∀ s, z o s ∈ trh a b D t) ∧ ∀ q ∈ trh a b D t, q ∉ X₀
    have h : (univ.filter fun t : Hx a b => p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t) ⊆ Ux ∪ Ur := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := mem_filter.1 ht
      by_cases h3 : ∃ q ∈ trh a b D t, q ∈ X₀
      · obtain ⟨q, h3, h4⟩ := h3
        exact mem_union_left _ (mem_biUnion.2 ⟨q, h4, mem_filter.2 ⟨mem_univ _,
          fun h => hp (by rw [h]; exact h4), h1, h3⟩⟩)
      push Not at h3
      obtain ⟨q, hq, q', hq', hqq, hne⟩ : ∃ q ∈ trh a b D t, ∃ q' ∈ trh a b D t,
          bag q = bag q' ∧ q ≠ q' := by
        by_contra hcon
        push Not at hcon
        exact h2 ⟨h3, hcon⟩
      obtain ⟨t', ht', s, e1, e2⟩ := key q q' (h3 q hq) (h3 q' hq') hne hqq
      refine mem_union_right _ (mem_biUnion.2 ⟨t', ht', mem_filter.2 ⟨mem_univ _, h1, fun s' => ?_, h3⟩⟩)
      cases s <;> cases s'
      exacts [e1 ▸ hq, e2 ▸ hq', e2 ▸ hq', e1 ▸ hq]
    have cUx : Ux.card ≤ X₀.card * 2 := card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q _ => by
      by_cases h : p = q
      · simp [h]
      · refine (card_le_card fun t ht => ?_).trans (two_lines H E h)
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩)
    have cUr : Ur.card ≤ R.card * 1 := card_biUnion_le.trans (sum_le_card_nsmul _ _ 1 fun o ho => by
      obtain ⟨e, e1, e2⟩ := hpl o ho
      have hne : z o false ≠ z o true := fun h => absurd (hdis o ho o ho _ _ h).2 (by simp)
      have h1 := two_lines H E hne
      have he : hx a b e ∈ univ.filter fun t : Hx a b => z o false ∈ trh a b D t ∧ z o true ∈ trh a b D t :=
        mem_filter.2 ⟨mem_univ _, by rw [trh_hx H]; exact e2 _, by rw [trh_hx H]; exact e2 _⟩
      have h2 : (univ.filter fun t : Hx a b =>
          p ∈ trh a b D t ∧ (∀ s, z o s ∈ trh a b D t) ∧ ∀ q ∈ trh a b D t, q ∉ X₀) ⊆
          (univ.filter fun t : Hx a b => z o false ∈ trh a b D t ∧ z o true ∈ trh a b D t).erase (hx a b e) := by
        intro t ht
        obtain ⟨-, -, h3, h4⟩ := mem_filter.1 ht
        refine mem_erase.2 ⟨fun h => h4 (e : G ⧸ D) ?_ e1, mem_filter.2 ⟨mem_univ _, h3 _, h3 _⟩⟩
        rw [h, trh_hx H]; simp [tri]
      have h3 := card_le_card h2
      rw [card_erase_of_mem he] at h3
      omega)
    have h3 := (card_le_card h).trans (card_union_le _ _)
    omega
  -- the number of pairs
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ R.card := by
    have h1 : ∀ x, (bp X₀ bag x).card - 1 ≤ (R.filter fun t => bag (z t true) = x).card := by
      intro x
      rcases Nat.lt_or_ge 1 (bp X₀ bag x).card with h | h
      · obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.1 h
        obtain ⟨p1, p2⟩ := mem_bp.1 hp
        obtain ⟨q1, q2⟩ := mem_bp.1 hq
        obtain ⟨t, ht, s, e1, e2⟩ := key p q p1 q1 hne (p2.trans q2.symm)
        have : 0 < (R.filter fun t => bag (z t true) = x).card :=
          card_pos.2 ⟨t, mem_filter.2 ⟨ht, by cases s; exacts [e2 ▸ q2, e1 ▸ p2]⟩⟩
        have := two x
        omega
      · omega
    refine (sum_le_sum fun x _ => h1 x).trans ?_
    rw [← card_eq_sum_card_fiberwise (f := fun t => bag (z t true)) fun _ _ => mem_coe.2 (mem_univ _)]
  have hPc : m ≤ Fintype.card (G ⧸ D) := by
    rw [hm, ← nbrs_card2 H E hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨S, s1, s2, s3⟩ := tree_bag H xb xc E hD
    (fun w => ⟨w.1, w.2.1, Subtype.ext (b1 _ w.2.1 w.2.2)⟩) two (n' := N) (e := R.card) near c2
    hm0 (by omega) (by omega) hR hPc hodd
  refine ⟨S, s1, s3, fun Q hQ hQ' p q hp hq => ?_⟩
  have b4 : ∀ p, p ∉ X₀ → Q p (bag p).1 := by
    intro p hp
    by_cases h1 : ∃ t ∈ R, p = z t true
    · obtain ⟨t, ht, rfl⟩ := h1
      rw [b2 t ht]; exact Q.symm (hQ' t ht)
    · push Not at h1
      rw [b1 p hp h1]
  have h := s2 (Q.comap Subtype.val) (fun e he => by
    have k : ∀ p ∈ tri a b D e, Q p (bag p).1 := fun p hp => b4 p (s1 e he p hp)
    have k1 := k (e : G ⧸ D) (by simp [tri])
    have k2 := k ((e * a : G) : G ⧸ D) (by simp [tri])
    have k3 := k ((e * b * a : G) : G ⧸ D) (by simp [tri])
    exact ⟨Q.trans (Q.symm k1) (Q.trans (hQ e he).1 k2),
      Q.trans (Q.symm k1) (Q.trans (hQ e he).2 k3)⟩) (bag p) (bag q)
  exact Q.trans (b4 p hp) (Q.trans h (Q.symm (b4 q hq)))


/-- The tree on the untouched points, found in a quotient. -/
theorem tree_quot {Q : Type u} [Group Q] {π : G →* Q} [Fintype G] [Fintype Q] (hπ : Function.Surjective π) (hK : π.ker ≤ D)
    (Hq : Pts (π a) (π b) (π c) (D.map π)) {χq : Q →* ℤˣ} (yb : χq (π b) = -1) (yc : χq (π c) = -1)
    {r : Q} {n : ℕ} (E : Fl (π a) (π b) (π c) (D.map π) χq r n)
    (hD : Nat.card (D.map π) = 2 * orderOf (π c * π b)) {X₀ : Finset (G ⧸ D)}
    {σ : Type*} (R : Finset σ) (z : σ → Bool → G ⧸ D) (hz : ∀ t ∈ R, ∀ s, z t s ∉ X₀)
    (hdis : ∀ t ∈ R, ∀ t' ∈ R, ∀ s s', z t s = z t' s' → t = t' ∧ s = s')
    (hm0 : 10000 ≤ orderOf (π c * π b)) (hpl : ∀ t ∈ R, ∃ e : G, (e : G ⧸ D) ∈ X₀ ∧ ∀ s, z t s ∈ tri a b D e)
    (hsz : 38 * (2 * X₀.card + R.card) ≤ 15 * orderOf (π c * π b))
    (hX₀ : 19 * X₀.card ≤ 3 * orderOf (π c * π b))
    (hR : 38 * R.card ≤ 3 * orderOf (π c * π b))
    (hodd : Odd (Nat.card {p // p ∉ X₀} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      2 * S.card + 1 = Nat.card {p // p ∉ X₀} - R.card ∧
      ∀ Z : Setoid (G ⧸ D), (∀ e ∈ S, Z (e : G ⧸ D) (e * a : G) ∧ Z (e : G ⧸ D) (e * b * a : G)) →
        (∀ t ∈ R, Z (z t false) (z t true)) → ∀ p q, p ∉ X₀ → q ∉ X₀ → Z p q := by
  obtain ⟨φ, hφ⟩ := EvenRefl.exists_points (D := D) hπ hK
  obtain ⟨l, hl⟩ := hπ.hasRightInverse
  have li : Function.Injective l := hl.injective
  have hX : ∀ p, φ p ∈ X₀.image φ ↔ p ∉ X₀ → False := fun p => by
    rw [mem_image]
    constructor
    · rintro ⟨q, h, e⟩; rw [← φ.injective e]; exact fun h' => h' h
    · exact fun h => ⟨p, by_contra h, rfl⟩
  have hX' : ∀ p, φ p ∉ X₀.image φ ↔ p ∉ X₀ := fun p => by rw [hX]; tauto
  have cX : (X₀.image φ).card = X₀.card := card_image_of_injective _ φ.injective
  have cO : Nat.card {p // p ∉ X₀.image φ} = Nat.card {p // p ∉ X₀} :=
    (Nat.card_congr (φ.subtypeEquiv fun p => (hX' p).symm)).symm
  obtain ⟨S, s1, s2, s3⟩ := tree_few Hq yb yc E hD (X₀ := X₀.image φ) R (fun t s => φ (z t s))
    (fun t ht s => (hX' _).2 (hz t ht s))
    (fun t ht t' ht' s s' h => hdis t ht t' ht' s s' (φ.injective h)) hm0 (fun t ht => by
      obtain ⟨e, e1, e2⟩ := hpl t ht
      refine ⟨π e, ?_, fun s => ?_⟩
      · rw [← hφ]; exact mem_image_of_mem _ e1
      · have := e2 s
        simp only [tri, mem_insert, mem_singleton] at this ⊢
        rw [← map_mul, ← map_mul, ← map_mul, ← hφ, ← hφ, ← hφ]
        exact this.imp (congrArg φ) (Or.imp (congrArg φ) (congrArg φ))) (by rwa [cX]) (by rwa [cX]) hR (by rwa [cO])
  rw [cO] at s2
  refine ⟨S.image l, fun e he p hp => ?_, by rw [card_image_of_injective _ li]; exact s2,
    fun Z h1 h2 p q hp hq => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := mem_image.1 he
    have key : ∀ y : G, ((π y : Q) : Q ⧸ D.map π) ∈ tri (π a) (π b) (D.map π) g → (y : G ⧸ D) ∉ X₀ :=
      fun y hy => (hX' _).1 (by rw [hφ]; exact s1 g hg _ hy)
    simp only [tri, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact key _ (by rw [hl g]; simp [tri])
    · exact key _ (by rw [map_mul, hl g]; simp [tri])
    · exact key _ (by rw [map_mul, map_mul, hl g]; simp [tri])
  · have hs : ∀ x : G, φ.symm (π x : Q ⧸ D.map π) = (x : G ⧸ D) := fun x => by
      rw [← hφ, φ.symm_apply_apply]
    have h3 := s3 (Z.comap φ.symm) (fun g hg => by
      have h4 := h1 (l g) (mem_image_of_mem _ hg)
      simp only [Setoid.comap_rel]
      rw [← hs, ← hs, ← hs, map_mul, map_mul, map_mul, hl g] at h4
      exact h4) (fun t ht => by
      simp only [Setoid.comap_rel, φ.symm_apply_apply]
      exact h2 t ht) (φ p) (φ q) ((hX' p).2 hp) ((hX' q).2 hq)
    simpa only [Setoid.comap_rel, φ.symm_apply_apply] using h3


end ReflFinal.Od
