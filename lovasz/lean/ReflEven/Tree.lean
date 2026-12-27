import ReflEven.Pick
import ReflDense.Bags

/-! The tree of hexagons, if the curve has small turns: too few points are in pairs for an
obstruction. -/

namespace ReflEven

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open Reflection hiding card_cm card_dirty2 card_spc exists_at exists_he exists_h0 exists_choice2
open ReflDense hiding card_cm card_dirty2 card_spc exists_at exists_he exists_cho3 exists_choice3
open HardCase.Pts (cr)
open ManyNeighbours (bp mem_bp Usable trh mem_trh trh_hx deg_hx Hx)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

section
variable [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
  (xc : χ c = -1) (E : Fl a b c D χ r n) (R : Ring a b c D χ g i neg)
include H xb xc E R

/-- **The tree on bags.** A bag is a clean point, or the two ends of a band; at most `T` hexagons at
a point outside `X₀` are over a band. -/
theorem tree_col {V : Type u} [Fintype V] {X₀ : Finset (G ⧸ D)} {bag : G ⧸ D → V}
    (surj : ∀ x, ∃ p, p ∉ X₀ ∧ bag p = x) (hP : ∀ k, (g k : G ⧸ D) ∈ X₀)
    (hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q)
    (huniq : ∀ p q q', p ∉ X₀ → Bd a b c D g i p q → Bd a b c D g i p q' → q' = q)
    {J T M N : ℕ} (hJ : ∀ k, i k ≤ J) (hX : X₀.card ≤ M)
    (hT : ∀ v : G, (v : G ⧸ D) ∉ X₀ → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hLN : J ≤ N) (hm : 10 ^ 30 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset G, (∀ e ∈ S, ∀ p ∈ tri a b D e, p ∉ X₀) ∧
      JoinsV a b (fun x : G => bag (x : G ⧸ D)) S ∧ 2 * S.card + 1 ≤ Nat.card V := by
  set m := orderOf (c * b) with hmdef
  let tr : {t : Hx a b // Usable (trh a b D) X₀ bag t} → Finset (G ⧸ D) := fun t => trh a b D t.1
  let Np : ZMod 2 → Finset (G ⧸ D) := fun k => (Set.toFinite (Bp a b c D g i k)).toFinset
  have cNp : ∀ k, (Np k).card ≤ 2 * J := fun k => by
    have := card_Bp (a := a) (b := b) (c := c) (D := D) (g := g) hJ k
    rwa [Set.ncard_eq_toFinset_card _ (Set.toFinite _)] at this
  -- the points of a bag
  have bag2 : ∀ {p q}, p ∉ X₀ → q ∉ X₀ → bag p = bag q → q ≠ p → ∃ k, p ∈ Np k := by
    intro p q hp hq h hne
    obtain ⟨k, hk⟩ := (hsm p q hp hq h).resolve_left hne
    exact ⟨k, (Set.Finite.mem_toFinset _).2 ⟨q, hk⟩⟩
  have two : ∀ x, (bp X₀ bag x).card ≤ 2 := by
    intro x
    by_contra hcon
    push Not at hcon
    obtain ⟨p, hp, q, hq, s, hs, h1, h2, h3⟩ := Finset.two_lt_card.1 hcon
    obtain ⟨p1, p2⟩ := mem_bp.1 hp
    obtain ⟨q1, q2⟩ := mem_bp.1 hq
    obtain ⟨s1, s2⟩ := mem_bp.1 hs
    have b1 := (hsm p q p1 q1 (p2.trans q2.symm)).resolve_left h1.symm
    have b2 := (hsm p s p1 s1 (p2.trans s2.symm)).resolve_left h2.symm
    exact h3 (huniq p q s p1 b1 b2).symm
  -- the lines that are not usable
  have near : ∀ p, p ∉ X₀ → (Finset.univ.filter fun t : Hx a b =>
      p ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t).card ≤ N := by
    intro p hp
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective p
    let Q := X₀ ∪ (bp X₀ bag (bag (v : G ⧸ D))).erase (v : G ⧸ D)
    have hvb : (v : G ⧸ D) ∈ bp X₀ bag (bag (v : G ⧸ D)) := mem_bp.2 ⟨hp, rfl⟩
    have cQ : Q.card ≤ M + 1 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add hX ?_)
      rw [Finset.card_erase_of_mem hvb]
      have := two (bag (v : G ⧸ D)); omega
    have h : (Finset.univ.filter fun t : Hx a b =>
        (v : G ⧸ D) ∈ trh a b D t ∧ ¬ Usable (trh a b D) X₀ bag t) ⊆
        (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
          ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)) ∪
          (Nn a b c D g i v).image fun j => hx a b (v * (c * b) ^ j) := by
      intro t ht
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ht
      have key : ∀ q ∈ Q, (v : G ⧸ D) ≠ q → q ∈ trh a b D t → t ∈
          (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
            ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)) ∪
            (Nn a b c D g i v).image fun j => hx a b (v * (c * b) ^ j) := fun q hq hne h =>
        Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨q, hq,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hne, h1, h⟩⟩)
      by_cases h3 : ∃ q ∈ trh a b D t, q ∈ X₀
      · obtain ⟨q, h3, h4⟩ := h3
        exact key q (Finset.mem_union_left _ h4) (fun h => hp (by rw [h]; exact h4)) h3
      push Not at h3
      obtain ⟨p, hpt, q, hqt, hpq, hne⟩ : ∃ p ∈ trh a b D t, ∃ q ∈ trh a b D t,
          bag p = bag q ∧ p ≠ q := by
        by_contra hcon
        push Not at hcon
        exact h2 ⟨h3, hcon⟩
      by_cases e1 : (v : G ⧸ D) = p
      · refine key q (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by rw [e1]; exact hne.symm,
          mem_bp.2 ⟨h3 q hqt, by rw [e1]; exact hpq.symm⟩⟩)) (by rw [e1]; exact hne) hqt
      by_cases e2 : (v : G ⧸ D) = q
      · refine key p (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨by rw [e2]; exact hne,
          mem_bp.2 ⟨h3 p hpt, by rw [e2]; exact hpq⟩⟩)) (by rw [e2]; exact hne.symm) hpt
      obtain ⟨j, hj, rfl⟩ := hx_at H xb xc (mem_trh.1 h1)
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_filter.2
        ⟨Finset.mem_range.2 hj, ?_⟩, rfl⟩)
      obtain ⟨s, hs⟩ := on_nb H (mem_trh.1 hpt) (by rw [p_pow H]; exact Ne.symm e1)
      obtain ⟨s', hs'⟩ := on_nb H (mem_trh.1 hqt) (by rw [p_pow H]; exact Ne.symm e2)
      have hB := (hsm p q (h3 p hpt) (h3 q hqt) hpq).resolve_left hne.symm
      rw [hs, hs'] at hB
      cases s <;> cases s'
      · exact absurd (hs.trans hs'.symm) hne
      · exact hB
      · exact hB.symm
      · exact absurd (hs.trans hs'.symm) hne
    refine ((Finset.card_le_card h).trans (Finset.card_union_le _ _)).trans ?_
    have h4 : (Q.biUnion fun q => Finset.univ.filter fun t : Hx a b => (v : G ⧸ D) ≠ q ∧
          ((v : G ⧸ D) ∈ trh a b D t ∧ q ∈ trh a b D t)).card ≤ Q.card * 2 := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ 2 fun q _ => ?_)
      by_cases h : (v : G ⧸ D) = q
      · simp [h]
      · refine (Finset.card_le_card fun t ht => ?_).trans (two_lines H E h)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 ht).2.2⟩
    have h5 := (Finset.card_image_le (s := Nn a b c D g i v)
      (f := fun j => hx a b (v * (c * b) ^ j))).trans (hT v hp)
    omega
  have N1 : 1 ≤ N := by omega
  -- the number of pairs
  have c2 : ∑ x, ((bp X₀ bag x).card - 1) ≤ 4 * J + N := by
    have h1 : ∀ x, (bp X₀ bag x).card - 1 ≤ ((Np 0 ∪ Np 1).filter fun p => bag p = x).card := by
      intro x
      rcases Nat.lt_or_ge 1 (bp X₀ bag x).card with h | h
      · refine (Nat.sub_le _ _).trans (Finset.card_le_card fun p hp => ?_)
        obtain ⟨q, hq, hne⟩ := Finset.exists_mem_ne h p
        obtain ⟨p1, p2⟩ := mem_bp.1 hp
        obtain ⟨q1, q2⟩ := mem_bp.1 hq
        refine Finset.mem_filter.2 ⟨?_, p2⟩
        obtain ⟨k, hk⟩ := bag2 p1 q1 (p2.trans q2.symm) hne
        rcases t2 0 k with rfl | rfl
        exacts [Finset.mem_union_left _ hk, Finset.mem_union_right _ hk]
      · omega
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [← Finset.card_eq_sum_card_fiberwise (f := bag) fun _ _ => Finset.mem_coe.2
      (Finset.mem_univ _)]
    have := Finset.card_union_le (Np 0) (Np 1)
    have := cNp 0
    have := cNp 1
    omega
  have hPc : m ≤ Fintype.card (G ⧸ D) := by
    rw [hmdef, ← nbrs_card2 H E hD, ← Nat.card_eq_fintype_card]
    exact Set.ncard_le_card _
  have B : BagL tr X₀ bag m N (4 * J) :=
    toBagL (geoL H xb xc E) (deg_hx H xb xc) hPc (cut_hx H E hD) N1 hm (by omega) (by omega) surj
      two near c2 (by
        rw [Finset.sum_eq_zero fun x _ => by have := two x; omega]; exact Nat.zero_le _)
  rcases forest_or_normal Graphic.graphicParity (fun t => (tr t).image bag) B.H.card3 hodd with
    ⟨S, s1, s2⟩ | hNm
  · exact ManyNeighbours.joins_of_forest H s1 s2
  obtain ⟨Nm⟩ := hNm
  exfalso
  obtain ⟨n1, -, -, -, -, n6, -⟩ := numbers B Nm
  omega

include I xa

/-- **The tree on the cycles.** -/
theorem tree_of_red_col {E₀ : Finset G} {Rm : Set (Cyl a b c g i neg)}
    (K : Red a b c D g i neg E₀ Rm) {J T M N : ℕ} (hJ : ∀ k, i k ≤ J)
    (hM : {p | Av a b c D g i neg Rm p}.ncard ≤ M)
    (hT : ∀ v : G, ¬ Av a b c D g i neg Rm (v : G ⧸ D) → (Nn a b c D g i v).card ≤ T)
    (hN : 2 * M + 2 + T ≤ N) (hLN : J ≤ N) (hm : 10 ^ 30 * N ≤ orderOf (c * b))
    (hD : Nat.card D = 2 * orderOf (c * b)) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset G, E₀ ⊆ S ∧ (∀ e ∈ S, ∀ x ∈ hexagon a b e, col0 a b c g i neg x = a) ∧
      JoinsV a b (cyl a b c g i neg) S ∧ 2 * S.card + 1 ≤ Nat.card (Cyl a b c g i neg) := by
  have hodd := odd_cycles H I xa xb xc E R hv
  let W : Type u := {z : Cyl a b c g i neg // z ∉ Rm}
  have hW : Nat.card W + 2 * E₀.card = Nat.card (Cyl a b c g i neg) := by
    rw [← K.card, add_comm]
    have := Set.ncard_add_ncard_compl Rm
    rwa [← Nat.card_coe_set_eq Rmᶜ] at this
  have hWodd : Odd (Nat.card W) := by
    obtain ⟨n, hn⟩ := hodd
    exact ⟨n - E₀.card, by omega⟩
  have hWne : Nonempty W := by
    by_contra h
    have : IsEmpty W := not_nonempty_iff.1 h
    rw [Nat.card_of_isEmpty] at hWodd
    exact absurd hWodd (by decide)
  obtain ⟨w₀⟩ := hWne
  let bag : G ⧸ D → W := fun p => if h : cy a b c D g i neg p ∉ Rm then ⟨_, h⟩ else w₀
  let X₀ : Finset (G ⧸ D) := (Set.toFinite {p | Av a b c D g i neg Rm p}).toFinset
  have hX : ∀ p, p ∉ X₀ ↔ ¬ Dirty a b c D g i neg p ∧ cy a b c D g i neg p ∉ Rm := fun p => by
    simp only [X₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Av, not_or]
  have hbag : ∀ p, p ∉ X₀ → (bag p).1 = cy a b c D g i neg p := fun p hp => by
    simp only [bag]; rw [dite_eq_left ((hX p).1 hp).2]
  have hsm : ∀ p q, p ∉ X₀ → q ∉ X₀ → bag p = bag q → Sm a b c D g i p q := fun p q hp hq h => by
    have := congrArg Subtype.val h
    rw [hbag p hp, hbag q hq] at this
    exact (cy_iff H I xa xb xc E R ((hX p).1 hp).1 ((hX q).1 hq).1).1 this
  have hXc : X₀.card ≤ M := by
    rwa [Set.ncard_eq_toFinset_card {p | Av a b c D g i neg Rm p}] at hM
  have : Fintype W := Fintype.ofFinite _
  obtain ⟨S, s1, s2, s3⟩ := tree_col H xb xc E R (V := W) (X₀ := X₀) (bag := bag) (fun w => by
      obtain ⟨p, h1, h2⟩ := exists_clean H I xa xb xc E R fun h => w.2 (K.spc _ h)
      have h3 : p ∉ X₀ := (hX p).2 ⟨h1, by rw [h2]; exact w.2⟩
      exact ⟨p, h3, Subtype.ext (by rw [hbag p h3, h2])⟩)
    (fun k => by
      by_contra h; exact ((hX _).1 h).1 (dirtyP k)) hsm
    (fun p q q' hp h h' => clean_uniq H xb xc E R ((hX p).1 hp).1 h h') hJ hXc
    (fun v hv => hT v fun h => ((hX _).1 hv).2 (h.resolve_left ((hX _).1 hv).1)) hN hLN hm hD
    (by rwa [← Nat.card_eq_fintype_card])
  have hcl : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (x : G ⧸ D) ∉ X₀ := fun e he x hx' =>
    s1 e he _ ((mem_tri_hx H).2 ⟨x, hx', rfl⟩)
  refine ⟨E₀ ∪ S, Finset.subset_union_left, fun e he => ?_, fun Q hQ => ?_, ?_⟩
  · rcases Finset.mem_union.1 he with he | he
    · exact K.free e he
    · refine untouched_of H R fun k hk => ?_
      obtain ⟨y, h1, h2⟩ := hk
      have := (hX _).1 (hcl e he y h1)
      rw [h2] at this
      exact this.1 (dirtyP k)
  · have key : ∀ e ∈ S, ∀ x : G, hx a b x = hx a b e → (bag (x : G ⧸ D)).1 = cyl a b c g i neg x :=
      fun e he x hx' => by
        have := hcl e he x hx'
        rw [hbag _ this, cy_eq H I xa xb xc E R ((hX _).1 this).1]
    have j1 := s2 (Q.comap Subtype.val) (fun e he => by
      have h1 := hQ e (Finset.mem_union_right _ he)
      rw [← key e he e rfl, ← key e he (e * a) (hx_a H e),
        ← key e he (e * b * a) (by rw [hx_a H, hx_b H])] at h1
      exact h1)
    have j2 : ∀ z : Cyl a b c g i neg, ∃ w, w ∉ Rm ∧ Q z w := fun z => by
      by_cases hz : z ∈ Rm
      · exact K.join Q (fun e he => hQ e (Finset.mem_union_left _ he)) z hz
      · exact ⟨z, hz, Q.refl z⟩
    intro x y
    obtain ⟨x', h1, h2⟩ := j2 x
    obtain ⟨y', h3, h4⟩ := j2 y
    exact Q.trans h2 (Q.trans (j1 ⟨x', h1⟩ ⟨y', h3⟩) (Q.symm h4))
  · have := Finset.card_union_le E₀ S
    omega

end

end ReflEven
