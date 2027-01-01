import ReflTop.EvMk
import EvenSparse.Cyc
import ReflSharp.TwCut

/-! The hexagons modulo `K₀` as a system of lines, as in `EvenSparse`: only few of them have all points on
bands, if the bands are short or points on a common hexagon have few common neighbours. -/

namespace ReflSharp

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

variable {G Q Q₀ : Type u} [Group G] [Group Q] [Group Q₀] [Fintype G] {a b c : G}
  {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ}
  {neg : ZMod 2 → Prop} {m : ℕ} {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ} {col : G → G}


variable [Fintype Q] [Fintype Q₀]

omit [Fintype Q] [Group Q] in
/-- The cut bound for sets with at least `|bc|/32` points, `|bc|` in the quotient. -/
lemma quo_cut (B : Quo a b c D π₀ χ₀ ρ n) (C : Finset (G ⧸ D)) (h1 : orderOf (π₀ c * π₀ b) ≤ 32 * C.card)
    (h2 : orderOf (π₀ c * π₀ b) ≤ 32 * Cᶜ.card) : orderOf (π₀ c * π₀ b) * orderOf (π₀ c * π₀ b) ≤
      34 * (univ.filter fun t => (∃ p ∈ ptl a b D π₀ t, p ∈ C) ∧ ∃ p ∈ ptl a b D π₀ t, p ∉ C).card := by
  obtain ⟨φ, hφ⟩ := exists_points (D := D) B.hπ B.hK
  have hc : (C.image φ)ᶜ = Cᶜ.image φ := by
    ext q
    obtain ⟨p, rfl⟩ := φ.surjective q
    simp only [mem_compl, mem_image, φ.apply_eq_iff_eq, exists_eq_right]
  have := Tw.cut_thirty B.H B.E B.hD (C.image φ) (by rwa [card_image_of_injective _ φ.injective])
    (by rw [hc]; rwa [card_image_of_injective _ φ.injective])
  refine this.trans (Nat.mul_le_mul_left _ (card_le_card fun t ht => ?_))
  obtain ⟨-, ⟨p, p1, p2⟩, q, q1, q2⟩ := mem_filter.1 ht
  obtain ⟨p, rfl⟩ := φ.surjective p
  obtain ⟨q, rfl⟩ := φ.surjective q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  refine mem_filter.2 ⟨mem_univ _, ⟨_, B.mem_ptl.2 (by rw [← hφ]; exact p1), ?_⟩, _,
    B.mem_ptl.2 (by rw [← hφ]; exact q1), fun h => q2 (mem_image_of_mem _ h)⟩
  obtain ⟨z, z1, z2⟩ := mem_image.1 p2
  exact φ.injective z2 ▸ z1

omit [Group Q] [Fintype Q] in
/-- Lines with all points on bands. -/
lemma few_band (B : Quo a b c D π₀ χ₀ ρ n) {L N : ℕ} (hL : ColCommon a D L) (y : ZMod 2 → G ⧸ D)
    (Bp : ZMod 2 → Finset (G ⧸ D)) (b1 : ∀ k, (Bp k).card ≤ 2 * N) (b2 : ∀ k, ∀ q ∈ Bp k, Nb a D (y k) q) :
    (univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, q ∈ Bp k).card ≤ 4 * (N * L) := by
  -- ordered pairs of points on one band
  let Y : Finset ((ZMod 2 × (G ⧸ D)) × (G ⧸ D)) := ((univ : Finset (ZMod 2 × (G ⧸ D))).filter fun x => x.2 ∈ Bp x.1).biUnion
    fun x => (univ.filter fun q => (Nb a D (y x.1) q ∧ Nb a D x.2 q)).image fun q => (x, q)
  have cY : Y.card ≤ 4 * (N * L) := by
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ L fun x hx => card_image_le.trans
      (common_card hL (b2 x.1 x.2 (mem_filter.1 hx).2))).trans ?_)
    have h1 : ((univ : Finset (ZMod 2 × (G ⧸ D))).filter fun x => x.2 ∈ Bp x.1).card ≤ 4 * N := by
      have h2 : ((univ : Finset (ZMod 2 × (G ⧸ D))).filter fun x => x.2 ∈ Bp x.1) ⊆
          (univ : Finset (ZMod 2)).biUnion fun k => (Bp k).image fun p => (k, p) := by
        rintro ⟨k, p⟩ h
        exact mem_biUnion.2 ⟨k, mem_univ _, mem_image.2 ⟨p, (mem_filter.1 h).2, rfl⟩⟩
      refine (card_le_card h2).trans (card_biUnion_le.trans ((sum_le_card_nsmul _ _ (2 * N) fun k _ =>
        card_image_le.trans (b1 k)).trans ?_))
      rw [card_univ, ZMod.card, smul_eq_mul]; omega
    rw [smul_eq_mul]
    exact (Nat.mul_le_mul_right _ h1).trans (le_of_eq (by ring))
  have h := card_mul_le_card_mul (s := univ.filter fun t => ∀ q ∈ ptl a b D π₀ t, ∃ k, q ∈ Bp k) (t := Y)
    (fun t x => x.1.2 ≠ x.2 ∧ x.1.2 ∈ ptl a b D π₀ t ∧ x.2 ∈ ptl a b D π₀ t) (m := 2) (n := 2)
    (fun t ht => by
      have ht := (mem_filter.1 ht).2
      obtain ⟨x, x', z, h1, h2, h3, e⟩ := card_eq_three.1 (B.card3 t)
      have mx : x ∈ ptl a b D π₀ t := by rw [e]; simp
      have my : x' ∈ ptl a b D π₀ t := by rw [e]; simp
      have mz : z ∈ ptl a b D π₀ t := by rw [e]; simp
      obtain ⟨k, hk⟩ := ht x mx
      obtain ⟨l, hl⟩ := ht x' my
      obtain ⟨o, ho⟩ := ht z mz
      have key : ∀ k p q, p ≠ q → p ∈ ptl a b D π₀ t → q ∈ ptl a b D π₀ t → p ∈ Bp k → q ∈ Bp k →
          2 ≤ (Y.filter fun x => x.1.2 ≠ x.2 ∧ x.1.2 ∈ ptl a b D π₀ t ∧ x.2 ∈ ptl a b D π₀ t).card := by
        intro k p q hne hp hq h4 h5
        have one : ∀ p q, p ≠ q → p ∈ ptl a b D π₀ t → q ∈ ptl a b D π₀ t → p ∈ Bp k → q ∈ Bp k →
            ((k, p), q) ∈ Y.filter fun x => x.1.2 ≠ x.2 ∧ x.1.2 ∈ ptl a b D π₀ t ∧ x.2 ∈ ptl a b D π₀ t :=
          fun p q hne hp hq h4 h5 => mem_filter.2 ⟨mem_biUnion.2 ⟨(k, p), mem_filter.2 ⟨mem_univ _, h4⟩,
            mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, b2 k q h5, B.nb_iff.2 ⟨hne, t, hp, hq⟩⟩, rfl⟩⟩, hne, hp, hq⟩
        have hpr : ((k, p), q) ≠ ((k, q), p) := fun h => hne (Prod.mk.inj (Prod.mk.inj h).1).2
        refine (card_pair hpr).symm.le.trans (card_le_card fun x hx => ?_)
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [one p q hne hp hq h4 h5, one q p hne.symm hq hp h5 h4]
      have pig : k = l ∨ k = o ∨ l = o := (by decide : ∀ k l o : ZMod 2, k = l ∨ k = o ∨ l = o) k l o
      rcases pig with rfl | rfl | rfl
      exacts [key _ x x' h1 mx my hk hl, key _ x z h2 mx mz hk ho, key _ x' z h3 my mz hl ho])
    (fun x _ => by
      by_cases hne : x.1.2 = x.2
      · refine le_of_eq_of_le (card_eq_zero.2 (filter_eq_empty_iff.2 fun t _ h => h.1 hne)) (Nat.zero_le _)
      · exact (card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2.2⟩).trans (B.two _ _ hne))
  omega

/-- **The system of lines.** -/
theorem lin_mk (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L J N K : ℕ} (hL : ColCommon a D L)
    (hC : {p | Cm (π a) (π b) (π c) (D.map π) g i p}.ncard ≤ J) (hi : ∀ k, i k + 1 ≤ N)
    (hK : 4 * (N * L) ≤ K * orderOf (π₀ c * π₀ b)) (hm : 10 * (J + L + 1) ≤ orderOf (π₀ c * π₀ b)) :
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
    refine le_trans ?_ (ReflTop.dirty_card A.Hq A.yb A.yc A.R hC)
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

/-- **Two hexagons at each special vertex.** All their other vertices are different. -/
theorem slots (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L : ℕ} (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) (hM : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b))
    {X : Finset (G ⧸ D)} (hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z)
    (hm : 40 * (X.card + 1) + 2 * L + J < orderOf (π₀ c * π₀ b)) :
    ∃ f : {v // ¬ A.ctx.Outv v} × Bool → G, (∀ o, Quotient.mk A.ctx.setd (f o) = o.1.1 ∧
        (∀ x ∈ hexagon a b (f o), A.col x = a) ∧ ∀ s, Nice a b c D m A.col (nb a b (f o) s)) ∧
      ∀ o o' s s', Quotient.mk A.ctx.setd (nb a b (f o) s) = Quotient.mk A.ctx.setd (nb a b (f o') s') →
        o = o' ∧ s = s' := by
  set ι := {v // ¬ A.ctx.Outv v} × Bool
  have : Fintype {v // ¬ A.ctx.Outv v} := Fintype.ofFinite _
  have hc : (univ : Finset ι).card ≤ 4 * X.card := by
    have := card_spec A hX
    rw [Nat.card_eq_fintype_card] at this
    rw [card_univ, Fintype.card_prod, Fintype.card_bool]; omega
  have key : ∀ S : Finset ι, ∃ f : ι → G, (∀ o ∈ S, Quotient.mk A.ctx.setd (f o) = o.1.1 ∧
        (∀ x ∈ hexagon a b (f o), A.col x = a) ∧ ∀ s, Nice a b c D m A.col (nb a b (f o) s)) ∧
      ∀ o ∈ S, ∀ o' ∈ S, ∀ s s',
        Quotient.mk A.ctx.setd (nb a b (f o) s) = Quotient.mk A.ctx.setd (nb a b (f o') s') → o = o' ∧ s = s' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp⟩
    | insert o S ho ih =>
      obtain ⟨f, f1, f2⟩ := ih
      let Y : Finset (G ⧸ D) := (S ×ˢ (univ : Finset Bool)).biUnion fun t =>
        {((nb a b (f t.1) t.2 : G) : G ⧸ D), oth a b c D m A.col (nb a b (f t.1) t.2 : G)}
      have cY : Y.card ≤ 4 * (4 * X.card) := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ 2 fun t _ => card_le_two).trans ?_)
        rw [card_product, card_univ, Fintype.card_bool, smul_eq_mul]
        have := (card_le_univ S).trans hc
        omega
      obtain ⟨e, e1, e2, e3, e4⟩ := one_slot A B P hle hL hJ hn hM hX o.1.2 Y (by omega)
      have hY : ∀ o' ∈ S, ∀ s s',
          Quotient.mk A.ctx.setd (nb a b e s) ≠ Quotient.mk A.ctx.setd (nb a b (f o') s') := by
        intro o' ho' s s' h
        refine (e3 s).2 (mem_biUnion.2 ⟨(o', s'), mem_product.2 ⟨ho', mem_univ _⟩, ?_⟩)
        rw [mem_insert, mem_singleton]
        exact (A.ctx.pts_eq ((f1 o' ho').2.2 s') _).1 ⟨_, rfl, (e3 s).1, h⟩
      have g1 : Function.update f o e o = e := Function.update_self ..
      have g2 : ∀ o' ∈ S, Function.update f o e o' = f o' := fun o' ho' =>
        Function.update_of_ne (by rintro rfl; exact ho ho') ..
      refine ⟨Function.update f o e, fun o' ho' => ?_, fun o' ho' o'' ho'' s s' h => ?_⟩
      · rcases mem_insert.1 ho' with rfl | ho'
        · rw [g1]; exact ⟨e1, e2, fun s => (e3 s).1⟩
        · rw [g2 _ ho']; exact f1 _ ho'
      · rcases mem_insert.1 ho' with rfl | h1 <;> rcases mem_insert.1 ho'' with rfl | h2
        · rw [g1] at h
          refine ⟨rfl, ?_⟩
          cases s <;> cases s'
          exacts [rfl, absurd h e4, absurd h.symm e4, rfl]
        · rw [g1, g2 _ h2] at h; exact absurd h (hY _ h2 _ _)
        · rw [g1, g2 _ h1] at h; exact absurd h.symm (hY _ h1 _ _)
        · rw [g2 _ h1, g2 _ h2] at h; exact f2 _ h1 _ h2 _ _ h
  obtain ⟨f, f1, f2⟩ := key univ
  exact ⟨f, fun o => f1 o (mem_univ _), fun o o' => f2 o (mem_univ _) o' (mem_univ _)⟩

end ReflSharp
