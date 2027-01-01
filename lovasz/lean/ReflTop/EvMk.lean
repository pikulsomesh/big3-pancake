import EvenSparse.LinMk

/-! The hexagons modulo `K₀` as a system of lines, as in `EvenSparse`: only few of them have all points on
bands, if the bands are short or points on a common hexagon have few common neighbours. -/

namespace ReflTop

set_option linter.unusedSectionVars false

open EvenSparse hiding lin_mk dirty_card
open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open OddOverlap (Ker)
open Reflection (BK Bd Cm Dirty Fl t2 u1 mem_of_map)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Dense (ColCommon)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

section
variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ}
  {g : ZMod 2 → G} {i : ZMod 2 → ℕ} {neg : ZMod 2 → Prop}

/-- The number of special points. -/
lemma dirty_card (H : Pts a b c D) (xb : χ b = -1) (xc : χ c = -1) (R : Wk a b c D χ g i neg) {J : ℕ}
    (hC : {p | Cm a b c D g i p}.ncard ≤ J) : (univ.filter fun p => Dirty a b c D g i neg p).card ≤ 4 + 3 * J := by
  let C : Finset (G ⧸ D) := univ.filter fun p => Cm a b c D g i p
  have cC : C.card ≤ J := by
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_setOf] at hC
  have hC : ∀ p, Cm a b c D g i p → p ∈ C := fun p hp => mem_filter.2 ⟨mem_univ _, hp⟩
  have hF : ∀ x : ZMod 2 × (G ⧸ D), ∃ p, ∀ q, BK a b c D g i x.1 x.2 q → q = p := fun x => by
    by_cases h : ∃ p, BK a b c D g i x.1 x.2 p
    · obtain ⟨p, hp⟩ := h; exact ⟨p, fun q hq => bk_uniq H xb xc R hq hp⟩
    · exact ⟨x.2, fun q hq => absurd ⟨q, hq⟩ h⟩
  choose F hF using hF
  have h : (univ.filter fun p => Dirty a b c D g i neg p) ⊆
      (((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D)) ∪
        (univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D)) ∪
      (C ∪ ((univ : Finset (ZMod 2)) ×ˢ C).image F) := by
    intro p hp
    rcases (mem_filter.1 hp).2 with (⟨k, hk⟩ | ⟨k, -, hk⟩) | h1 | ⟨q, ⟨k, hk⟩, h1⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image.2 ⟨k, mem_univ _, hk.symm⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨k, mem_univ _, hk.symm⟩))
    · exact mem_union_right _ (mem_union_left _ (hC p h1))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(k, q), mem_product.2 ⟨mem_univ _, hC q h1⟩,
        (hF (k, q) p hk.symm).symm⟩))
  have c2 : (univ : Finset (ZMod 2)).card = 2 := by simp [ZMod.card]
  have h1 := (card_le_card h).trans (card_union_le _ _)
  have h2 := card_union_le ((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D))
    ((univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D))
  have h3 := card_union_le C (((univ : Finset (ZMod 2)) ×ˢ C).image F)
  have h4 : ((univ : Finset (ZMod 2)).image fun k => (g k : G ⧸ D)).card ≤ 2 := card_image_le.trans c2.le
  have h5 : ((univ : Finset (ZMod 2)).image fun k => ((nxt a b c g i k : G) : G ⧸ D)).card ≤ 2 :=
    card_image_le.trans c2.le
  have h6 : (((univ : Finset (ZMod 2)) ×ˢ C).image F).card ≤ 2 * C.card := by
    refine card_image_le.trans ?_; rw [card_product, c2]
  omega

end

variable {G Q Q₀ : Type u} [Group G] [Group Q] [Group Q₀] [Fintype G] {a b c : G}
  {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ}
  {neg : ZMod 2 → Prop} {m : ℕ} {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ} {col : G → G}


variable [Fintype Q] [Fintype Q₀]

/-- The points of the bands at each point of the curve. -/
lemma _root_.EvenSparse.Dat.band_set (A : Dat a b c D χ π χq g i neg m) {N : ℕ} (hi : ∀ k, i k + 1 ≤ N) :
    ∃ (Bp : ZMod 2 → Finset (G ⧸ D)) (y : ZMod 2 → G ⧸ D), (∀ k, (Bp k).card ≤ 2 * N) ∧
      (∀ k, ∀ q ∈ Bp k, Nb a D (y k) q) ∧ ∀ q, BandPt a b c D m A.col q → ∃ k, q ∈ Bp k := by
  have hP : ∀ k, ∃ y : G, π y = g k := fun k => A.hπ (g k)
  choose y hy using hP
  have hyp : ∀ k (j : ℕ) s, π (nb a b (y k * (c * b) ^ j) s) = nb (π a) (π b) (g k * (π c * π b) ^ j) s :=
    fun k j s => by cases s <;> simp [nb, hy]
  refine ⟨fun k => (Finset.Icc 1 (i k + 1) ×ˢ (univ : Finset Bool)).image fun t =>
    ((nb a b (y k * (c * b) ^ t.1) t.2 : G) : G ⧸ D), fun k => (y k : G ⧸ D), fun k => ?_, fun k q hq => ?_,
    fun q hq => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_bool, Nat.card_Icc]
    have := hi k; omega
  · obtain ⟨t, -, rfl⟩ := mem_image.1 hq
    refine nb_of_on A.H (fun h => ?_) (show On a b D (y k : G ⧸ D) (hx a b (y k * (c * b) ^ t.1)) from
      ⟨_, rfl, p_pow A.H _ _⟩) (On.nb A.H _ _)
    exact nb_ne A.H (y k * (c * b) ^ t.1) t.2 (by rw [← h, p_pow A.H])
  · -- a cut edge at the point
    have key : ∀ u : G, A.col u = b → ∃ k, ∃ j ∈ Finset.Icc 1 (i k + 1), ∃ s,
        (u : G ⧸ D) = (nb a b (y k * (c * b) ^ j) s : G) := by
      intro u hu
      rw [A.pc (by simp)] at hu
      unfold col0 at hu
      split_ifs at hu with h1 h2
      · exact absurd hu.symm A.Iq.bc
      · obtain ⟨v, hv, h3⟩ := h2
        have h4 : (π u : Q ⧸ D.map π) = v := by
          rcases h3 with h3 | h3 <;> rw [h3]; rw [A.Hq.pb]
        rcases hv with ⟨k, j, j0, hj, h5 | h5⟩ | ⟨k, -, h5⟩
        · refine ⟨k, j, Finset.mem_Icc.2 ⟨j0, by omega⟩, true, ?_⟩
          rw [A.pt_iff, hyp, h4, h5]; simp [nb]
        · refine ⟨k, j, Finset.mem_Icc.2 ⟨j0, by omega⟩, false, ?_⟩
          rw [A.pt_iff, hyp, h4, h5, A.Hq.pb]; simp [nb]
        · refine ⟨k, i k + 1, Finset.mem_Icc.2 ⟨by omega, le_rfl⟩, true, ?_⟩
          rw [A.pt_iff, hyp, h4, h5]; simp [nb, nxt]
      · exact absurd hu A.Iq.ab
    obtain ⟨x, Bx, h⟩ := hq
    have h6 : ∃ u : G, A.col u = b ∧ (u : G ⧸ D) = q := by
      rcases h with rfl | rfl
      · refine ⟨x * a * b, ?_, A.H.pb _⟩
        have := (Bx.p0 0).1
        rwa [mul_zero, zpow_zero, mul_one] at this
      · refine ⟨x * b * a, ?_, rfl⟩
        have := (Bx.q0 0).1
        rwa [mul_zero, zpow_zero, mul_one] at this
    obtain ⟨u, hu, rfl⟩ := h6
    obtain ⟨k, j, hj, s, h7⟩ := key u hu
    exact ⟨k, mem_image.2 ⟨(j, s), mem_product.2 ⟨hj, mem_univ _⟩, h7.symm⟩⟩

omit [Group Q] [Fintype Q] in
/-- Lines with all points on bands. -/
lemma few_band (B : Quo a b c D π₀ χ₀ ρ n) {L N : ℕ} (hL : ColCommon a D L) (y : ZMod 2 → G ⧸ D)
    (Bp : ZMod 2 → Finset (G ⧸ D)) (b1 : ∀ k, (Bp k).card ≤ 2 * N) (b2 : ∀ k, ∀ q ∈ Bp k, Nb a D (y k) q) :
    (univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, q ∈ Bp k).card ≤ 8 * (N * L) := by
  have h : (univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, q ∈ Bp k) ⊆
      (univ : Finset (ZMod 2)).biUnion fun k => (Bp k).biUnion fun p =>
        (univ.filter fun q => Nb a D (y k) q ∧ Nb a D p q).biUnion fun q =>
          univ.filter fun t => p ≠ q ∧ p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t := by
    intro t ht
    have ht := (mem_filter.1 ht).2
    obtain ⟨x, x', z, h1, h2, h3, e⟩ := card_eq_three.1 (B.card3 t)
    have mx : x ∈ ptl a b D π₀ t := by rw [e]; simp
    have my : x' ∈ ptl a b D π₀ t := by rw [e]; simp
    have mz : z ∈ ptl a b D π₀ t := by rw [e]; simp
    obtain ⟨k, hk⟩ := ht x mx
    obtain ⟨l, hl⟩ := ht x' my
    obtain ⟨o, ho⟩ := ht z mz
    have key : ∀ k p q, p ≠ q → p ∈ ptl a b D π₀ t → q ∈ ptl a b D π₀ t → p ∈ Bp k → q ∈ Bp k →
        t ∈ (univ : Finset (ZMod 2)).biUnion fun k => (Bp k).biUnion fun p =>
          (univ.filter fun q => Nb a D (y k) q ∧ Nb a D p q).biUnion fun q =>
            univ.filter fun t => p ≠ q ∧ p ∈ ptl a b D π₀ t ∧ q ∈ ptl a b D π₀ t := fun k p q hne hp hq h4 h5 =>
      mem_biUnion.2 ⟨k, mem_univ _, mem_biUnion.2 ⟨p, h4, mem_biUnion.2 ⟨q,
        mem_filter.2 ⟨mem_univ _, b2 k q h5, B.nb_iff.2 ⟨hne, t, hp, hq⟩⟩, mem_filter.2 ⟨mem_univ _, hne, hp, hq⟩⟩⟩⟩
    have pig : k = l ∨ k = o ∨ l = o := (by decide : ∀ k l o : ZMod 2, k = l ∨ k = o ∨ l = o) k l o
    rcases pig with rfl | rfl | rfl
    exacts [key _ x x' h1 mx my hk hl, key _ x z h2 mx mz hk ho, key _ x' z h3 my mz hl ho]
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (4 * (N * L)) fun k _ => ?_).trans ?_))
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2 * L) fun p hp => ?_).trans ?_)
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun q hq => ?_).trans ?_)
      · by_cases hne : p = q
        · simp [hne]
        · exact (card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩).trans (B.two p q hne)
      · rw [smul_eq_mul, mul_comm]
        exact Nat.mul_le_mul_left _ (common_card hL (b2 k p hp))
    · rw [smul_eq_mul]
      refine (Nat.mul_le_mul_right _ (b1 k)).trans (le_of_eq (by ring))
  · rw [card_univ, ZMod.card, smul_eq_mul]; exact le_of_eq (by ring)

/-- **The system of lines.** -/
theorem lin_mk (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L J N K : ℕ} (hL : ColCommon a D L)
    (hC : {p | Cm (π a) (π b) (π c) (D.map π) g i p}.ncard ≤ J) (hi : ∀ k, i k + 1 ≤ N)
    (hK : 8 * (N * L) ≤ K * orderOf (π₀ c * π₀ b)) (hm : 10 * (J + L + 1) ≤ orderOf (π₀ c * π₀ b)) :
    ∃ (l : Hx (π₀ a) (π₀ b) → G) (X : Finset (G ⧸ D)), X.card ≤ 4 + 3 * J ∧
      (∀ t, hx (π₀ a) (π₀ b) (π₀ (l t)) = t) ∧ Lin A.ctx (ptl a b D π₀) l X (orderOf (π₀ c * π₀ b)) K := by
  obtain ⟨l, hl⟩ := exists_lift (π₀ := π₀) A.ctx B.hπ
  let X : Finset (G ⧸ D) := univ.filter fun p => ∃ z : G, (z : G ⧸ D) = p ∧ ¬ Nice a b c D m A.col z
  have hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z := fun z => by
    rw [mem_filter]
    constructor
    · rintro ⟨-, y, h1, h2⟩ h3; exact h2 (A.ctx.nice_pt h3 h1.symm)
    · exact fun h => ⟨mem_univ _, z, rfl, h⟩
  have cX : X.card ≤ 4 + 3 * J := by
    obtain ⟨φ, hφ⟩ := exists_points (D := D) A.hπ A.hK
    refine le_trans ?_ (dirty_card A.Hq A.yb A.yc A.R hC)
    rw [← card_image_of_injective X φ.injective]
    refine card_le_card fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨-, z, rfl, hz⟩ := mem_filter.1 hp
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [hφ]
    by_contra h
    exact hz (A.nice h)
  have legs : ∀ t p, p ∈ ptl a b D π₀ t ↔ ∃ u, Leg a b (l t) u ∧ (u : G ⧸ D) = p := fun t p => by
    have := B.legs (l t) p
    rwa [(hl t).1] at this
  have nice : ∀ t, Disjoint (ptl a b D π₀ t) X → ∀ z : G, (z : G ⧸ D) ∈ ptl a b D π₀ t → Nice a b c D m A.col z :=
    fun t ht z hz => by
      by_contra h
      exact disjoint_left.1 ht hz ((hX z).2 h)
  refine ⟨l, X, cX, fun t => (hl t).1, legs, B.deg, B.two, B.cut, ?_, hX, ?_, ?_, ?_⟩
  · have := B.big hL
    omega
  · intro t t' κ hκ h
    have h1 : π₀ κ = 1 := MonoidHom.mem_ker.1 (hle (by rwa [A.hker]))
    rw [← (hl t).1, ← (hl t').1, h, map_mul, h1, one_mul]
  · -- the lift is good
    intro t ht
    refine (hl t).2 ?_
    by_contra hcon
    have hng : ¬ Gd A.ctx (l t) := fun h => hcon ⟨_, (hl t).1, h⟩
    unfold Gd at hng
    push Not at hng
    obtain ⟨u, u', hu, hu', hne, h⟩ := hng
    have mu := (legs t _).2 ⟨u, hu, rfl⟩
    have mu' := (legs t _).2 ⟨u', hu', rfl⟩
    have nu := nice t ht u mu
    have nu' := nice t ht u' mu'
    -- both are on one band
    have main : ∀ u u' : G, (u : G ⧸ D) ∈ ptl a b D π₀ t → (u' : G ⧸ D) ∈ ptl a b D π₀ t → ∀ x,
        Bnd a b c m A.col x → (u : G ⧸ D) = (x * a : G) → (u' : G ⧸ D) = (x * b * a : G) → False := by
      intro u u' mu mu' x Bx e1 e2
      have hne : (π₀ u : Q₀ ⧸ D.map π₀) ≠ π₀ u' := fun h3 => by
        rw [← B.pt_iff, e1, e2] at h3; exact A.H.ne3 _ h3
      obtain ⟨z, z1, z2, z3⟩ := flagOn B.H hne (mem_trh.1 (B.mem_ptl.1 mu)) (mem_trh.1 (B.mem_ptl.1 mu'))
      have q1 : ((π₀ (x * a * b) : Q₀) : Q₀ ⧸ D.map π₀) = z := by
        rw [z2, ← B.pt_iff, e1, A.H.pb]
      have q2 : ((π₀ (x * a * b) * π₀ a : Q₀) : Q₀ ⧸ D.map π₀) = (z * π₀ a : Q₀) := by
        rw [z3, ← map_mul, ← B.pt_iff, e2, br A.ctx.rel, A.H.pb]
      rcases B.E.flag B.H q1 q2 with h3 | h3
      · have h4 : hx (π₀ a) (π₀ b) (π₀ x) = t := by
          rw [← z1, h3, map_mul, map_mul, hx_b B.H, hx_a B.H]
        have := nice t ht x (by rw [← h4]; exact (B.legs x _).2 ⟨x, Or.inl rfl, rfl⟩)
        exact A.ctx.not_nice_x Bx rfl this
      · have h4 : hx (π₀ a) (π₀ b) (π₀ (x * a * b * ρ)) = t := by rw [← z1, h3, ← map_mul]
        refine hcon ⟨_, h4, second_good A.ctx P Bx fun v hv => nice t ht v ?_⟩
        rw [← h4]; exact (B.legs _ _).2 ⟨v, hv, rfl⟩
    have h1 := (A.ctx.pts_eq nu (u' : G ⧸ D)).1 ⟨u', rfl, nu', h.symm⟩
    have h2 : BandPt a b c D m A.col (u : G ⧸ D) := by
      rw [← A.ctx.oth_eq]
      rcases h1 with h1 | h1
      · exact absurd h1.symm hne
      · rw [← h1]; exact hne.symm
    obtain ⟨x, Bx, h3⟩ := h2
    obtain ⟨ε, he, h4⟩ := A.ctx.band_arc h3
    obtain ⟨κ, hκ, h5⟩ := A.ctx.rel_iff.1 h
    have h6 := A.ctx.arc_pt (Arc.closed A.ctx.rel Bx (A.ctx.sh2 he h4 hκ) h5)
    rcases h6 with h6 | h6 | h6
    · rcases h3 with h3 | h3
      · exact hne (h3.trans h6.symm)
      · exact main u' u mu' mu x Bx h6 h3
    · rcases h3 with h3 | h3
      · exact main u u' mu mu' x Bx h3 h6
      · exact hne (h3.trans h6.symm)
    · exact A.ctx.not_nice_x Bx h6 nu'
  · -- lines with three points on bands
    obtain ⟨Bp, y, b1, b2, b3⟩ := A.band_set hi
    refine le_trans (card_le_card fun t ht => ?_) ((few_band B hL y Bp b1 b2).trans hK)
    exact mem_filter.2 ⟨mem_univ _, fun q hq => b3 q ((mem_filter.1 ht).2.2 q hq)⟩

end ReflTop
