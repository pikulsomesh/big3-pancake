import EvenSparse.Lines

/-! The hexagons modulo `K₀` with good lifts satisfy the conditions of the tree lemma. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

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

/-- The points of the hexagon of `e` are on different vertices. -/
def Gd (T : Ctx a b c D χ m col) (e : G) : Prop := ∀ u u', Leg a b e u → Leg a b e u' → (u : G ⧸ D) ≠ u' →
  Quotient.mk T.setd u ≠ Quotient.mk T.setd u'

/-- The element `ρ` is a reflection `(cb)^M b`, and `(aρ)²` generates `⟨(cb)^m⟩`. -/
structure Rho (a b c : G) (m : ℕ) (ρ : G) : Prop where
  sq : ρ * ρ = 1
  eq : ∃ M : ℤ, ρ = (c * b) ^ M * b ∧ ¬ (m : ℤ) ∣ M
  hz : ∃ u : ℤ, a * ρ * a = (c * b) ^ (m * u : ℤ) * ρ ∧ u % 2 = 1

/-- The second hexagon at a band is good. -/
lemma second_good (T : Ctx a b c D χ m col) (P : Rho a b c m ρ) {x : G} (B : Bnd a b c m col x)
    (hn : ∀ u, Leg a b (x * a * b * ρ) u → Nice a b c D m col u) : Gd T (x * a * b * ρ) := by
  obtain ⟨M, hM, hM'⟩ := P.eq
  obtain ⟨w, hw, hw'⟩ := P.hz
  have H := T.H
  obtain ⟨ε, he, h1, h2⟩ := second (x := x) T.rel hM hM' hw hw'
  have hρ : ρ ∈ D := by rw [hM]; exact mul_mem (cb_D H M) H.b_mem
  have p1 : ((x * a * b * ρ : G) : G ⧸ D) = (x * a : G) := by
    rw [QuotientGroup.mk_mul_of_mem _ hρ, H.pb]
  have p2 : ((x * a * b * ρ * a : G) : G ⧸ D) = (x * b * a : G) := by
    have e : x * a * b * ρ * a = x * b * a * b * (a * ρ * a) := by
      rw [← br T.rel]
      simp only [mul_assoc]
      rw [← mul_assoc a a, H.a2, one_mul]
    rw [e, hw, QuotientGroup.mk_mul_of_mem _ (mul_mem (cb_D H _) hρ), H.pb]
  set e := x * a * b * ρ with hee
  have n1 : (e : G ⧸ D) ≠ (e * a : G) := H.ne1 e
  have n2 : (e : G ⧸ D) ≠ (e * b * a : G) := H.ne2 e
  have n3 : ((e * a : G) : G ⧸ D) ≠ (e * b * a : G) := H.ne3 e
  have he' : 1 - ε = 0 ∨ 1 - ε = 1 := by omega
  have opp : Quotient.mk T.setd e ≠ Quotient.mk T.setd (e * a) := fun h => by
    have := (T.arc_iff B he he' h1 h2).1 (T.rel_iff.1 h)
    omega
  -- a vertex of the band has only the two points
  have key : ∀ {z : G} {ε : ℤ}, (ε = 0 ∨ ε = 1) → Arc a b c m x ε z → ∀ u, Leg a b e u →
      Quotient.mk T.setd z = Quotient.mk T.setd u → u = e ∨ u = e * a := by
    intro z ε he hz u hu h
    obtain ⟨κ, hκ, h3⟩ := T.rel_iff.1 h
    have h4 := T.arc_pt (Arc.closed T.rel B (T.sh2 he hz hκ) h3)
    rcases hu with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rcases h4 with h4 | h4 | h4
      · exact absurd (p1.trans h4.symm) n2
      · exact absurd (p2.trans h4.symm) n3
      · exact absurd (hn _ (Or.inr (Or.inr rfl))) (T.not_nice_x B h4)
  intro u u' hu hu' hne h
  have c1 : ∀ u', Leg a b e u' → Quotient.mk T.setd e = Quotient.mk T.setd u' → u' = e := fun u' hu' h =>
    (key he h1 u' hu' h).resolve_right fun h3 => opp (h3 ▸ h)
  have c2 : ∀ u', Leg a b e u' → Quotient.mk T.setd (e * a) = Quotient.mk T.setd u' → u' = e * a :=
    fun u' hu' h => (key he' h2 u' hu' h).resolve_left fun h3 => opp (h3 ▸ h).symm
  rcases hu with rfl | rfl | rfl
  · exact hne (by rw [c1 u' hu' h])
  · exact hne (by rw [c2 u' hu' h])
  · rcases hu' with rfl | rfl | rfl
    · exact n2 (by rw [c1 _ (Or.inr (Or.inr rfl)) h.symm])
    · exact n3 (by rw [c2 _ (Or.inr (Or.inr rfl)) h.symm])
    · exact hne rfl

/-- A lift of a hexagon, good if there is a good one. -/
lemma exists_lift (T : Ctx a b c D χ m col) (hπ : Function.Surjective π₀) :
    ∃ l : Hx (π₀ a) (π₀ b) → G, ∀ t, hx (π₀ a) (π₀ b) (π₀ (l t)) = t ∧
      ((∃ e, hx (π₀ a) (π₀ b) (π₀ e) = t ∧ Gd T e) → Gd T (l t)) := by
  have : ∀ t : Hx (π₀ a) (π₀ b), ∃ e, hx (π₀ a) (π₀ b) (π₀ e) = t ∧
      ((∃ e, hx (π₀ a) (π₀ b) (π₀ e) = t ∧ Gd T e) → Gd T e) := fun t => by
    by_cases h : ∃ e, hx (π₀ a) (π₀ b) (π₀ e) = t ∧ Gd T e
    · obtain ⟨e, h1, h2⟩ := h; exact ⟨e, h1, fun _ => h2⟩
    · obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective t
      obtain ⟨e, rfl⟩ := hπ y
      exact ⟨e, hy, fun h' => absurd h' h⟩
  choose l hl using this
  exact ⟨l, hl⟩

variable [Fintype Q] [Fintype Q₀]

/-- **The system of lines.** -/
theorem lin_mk (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L : ℕ} (hL : ColCommon a D L) (hm : 10 * (L + 1) ≤ orderOf (π₀ c * π₀ b)) :
    ∃ (l : Hx (π₀ a) (π₀ b) → G) (X : Finset (G ⧸ D)), X.card ≤ 4 + 3 * L ∧
      (∀ t, hx (π₀ a) (π₀ b) (π₀ (l t)) = t) ∧ Lin A.ctx (ptl a b D π₀) l X (orderOf (π₀ c * π₀ b)) (12 * L) := by
  obtain ⟨l, hl⟩ := exists_lift (π₀ := π₀) A.ctx B.hπ
  let X : Finset (G ⧸ D) := univ.filter fun p => ∃ z : G, (z : G ⧸ D) = p ∧ ¬ Nice a b c D m A.col z
  have hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z := fun z => by
    rw [mem_filter]
    constructor
    · rintro ⟨-, y, h1, h2⟩ h3; exact h2 (A.ctx.nice_pt h3 h1.symm)
    · exact fun h => ⟨mem_univ _, z, rfl, h⟩
  have cX : X.card ≤ 4 + 3 * L := by
    obtain ⟨φ, hφ⟩ := exists_points (D := D) A.hπ A.hK
    refine le_trans ?_ (dirty_card A.Hq A.yb A.yc A.R (ReflDense.col_quot A.hπ A.hK hL))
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
    have hP : ∀ k, ∃ y : G, (π y : Q ⧸ D.map π) = g k := fun k => by
      obtain ⟨y, hy⟩ := A.hπ (g k); exact ⟨y, by rw [hy]⟩
    choose y hy using hP
    refine le_trans (card_le_card fun t ht => ?_) (B.few hL fun k => (y k : G ⧸ D))
    refine mem_filter.2 ⟨mem_univ _, fun q hq => ?_⟩
    obtain ⟨k, x, h1, h2⟩ := A.band_nb ((mem_filter.1 ht).2.2 q hq)
    refine ⟨k, ?_⟩
    rwa [show ((y k : G) : G ⧸ D) = x by rw [A.pt_iff, hy, h1]]

end EvenSparse
