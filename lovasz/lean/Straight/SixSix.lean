import Straight.Main
import Straight.Alt

/-! Two elements `a, b` of order 6 (`STRAIGHT.md`, Theorem 3). Every group element is written twice,
once on the hexagon `x⟨a⟩` and once on `x⟨b⟩`, and the two copies are joined by a link. Points are the
cosets of `D = ⟨a³, b³⟩`. -/

namespace Straight

universe u

open Finset SimpleGraph
open Classical

set_option linter.unusedSectionVars false

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

/-! ### From one circle on the two copies to a Hamilton cycle -/

section
variable {V : Type u} [Fintype V] {Z : Hexes (V × Bool)}

/-- **From one circle to a Hamilton cycle, two copies of every vertex.** At a vertex of `P` both
edges of the first copy are used, at every other vertex one edge of each copy. -/
theorem ham_two (hτ : ∀ x, Z.τ x = (x.1, !x.2)) (hα : ∀ x, (Z.α x).2 = x.2)
    (hβ : ∀ x, (Z.β x).2 = x.2) {P₁ : V → Prop} {cr : V × Bool → Prop}
    (W : Z.Good (fun x => P₁ x.1) cr)
    (hcr : ∀ x, P₁ (Z.α x).1 ∨ P₁ (Z.β x).1 → (cr x ↔ x.2 = false))
    {st : V × Bool → Fin 3} (hs : W.sys.Inv st) (h2 : ∀ x, Z.Free (fun x => P₁ x.1) x → st x ≠ 2)
    (h : W.sys.OC (fun x => P₁ x.1) st) (X : SimpleGraph V) (hXα : ∀ x, X.Adj x.1 (Z.α x).1)
    (hXβ : ∀ x, X.Adj x.1 (Z.β x).1)
    (hne : ∀ x : V, (Z.α (x, false)).1 ≠ (Z.α (x, true)).1 ∧ (Z.α (x, false)).1 ≠ (Z.β (x, true)).1 ∧
      (Z.β (x, false)).1 ≠ (Z.α (x, true)).1 ∧ (Z.β (x, false)).1 ≠ (Z.β (x, true)).1) (v : V) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  set P : V × Bool → Prop := fun x => P₁ x.1 with hP
  have hPx : ∀ x, P x ↔ P₁ x.1 := fun _ => Iff.rfl
  have mkα : ∀ x, ((Z.α x).1, x.2) = Z.α x := fun x => Prod.ext rfl (hα x).symm
  have mkβ : ∀ x, ((Z.β x).1, x.2) = Z.β x := fun x => Prod.ext rfl (hβ x).symm
  have hoP : ∀ x, P (Z.α (Z.β x)) ↔ P (Z.α x) := fun x => by rw [← Z.oα]; exact W.Po_iff
  have hoP' : ∀ x, P (Z.β (Z.α x)) ↔ P (Z.β x) := fun x => by rw [← Z.oβ]; exact W.Po_iff
  -- the state at a free hexagon
  have free : ∀ x, ¬ P x → ¬ P (Z.α x) → ¬ P (Z.β x) →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ Z.Free P (W.sys.pair st x) := by
    intro x h1 h3 h4
    have hF : W.sys.Fr x := ⟨h1, h3, h4⟩
    rcases Sys.fin3 (st x) with h0 | h0 | h0
    · rw [Sys.pair_zero hF h0]; exact ⟨Or.inl rfl, W.sys.Frα _ hF⟩
    · rw [Sys.pair_one hF h0]; exact ⟨Or.inr rfl, W.sys.Frβ _ hF⟩
    · exact absurd h0 (h2 x hF)
  -- the edge on the first copy
  let A : V × Bool → V × Bool := fun x =>
    if P (Z.α x) then Z.α x else if P (Z.β x) then Z.β x else W.sys.pair st x
  have A1 : ∀ {x}, P (Z.α x) → A x = Z.α x := fun h => by simp only [A, h, ite_true]
  have A2 : ∀ {x}, P (Z.β x) → A x = Z.β x := fun {x} h => by
    have h' : ¬ P (Z.α x) := fun h1 => W.not_both h1 h
    simp only [A, h, h', ite_true, ite_false]
  have A3 : ∀ {x}, ¬ P (Z.α x) → ¬ P (Z.β x) → A x = W.sys.pair st x := fun h h' => by
    simp only [A, h, h', ite_false]
  have hA : ∀ x, ¬ P x → A x = Z.α x ∨ A x = Z.β x := fun x hx => by
    by_cases h3 : P (Z.α x)
    · exact Or.inl (A1 h3)
    by_cases h4 : P (Z.β x)
    · exact Or.inr (A2 h4)
    rw [A3 h3 h4]; exact (free x hx h3 h4).1
  -- the edge on the second copy
  have hB : ∀ x, x.2 = true → ¬ P x →
      (W.sys.pair st x = Z.α x ∨ W.sys.pair st x = Z.β x) ∧ ¬ P (W.sys.pair st x) := by
    intro x hx h1
    have hb : ¬ Z.Free P x → W.sys.pair st x = Z.base P cr x := fun hF => Sys.pair_out (Y := W.sys) hF
    by_cases h3 : P (Z.α x)
    · have hc : ¬ cr x := fun h => by rw [(hcr x (Or.inl h3)).1 h] at hx; exact Bool.noConfusion hx
      rw [hb fun hF => hF.2.1 h3, W.base_α' h3 hc]
      exact ⟨Or.inr rfl, W.not_both h3⟩
    by_cases h4 : P (Z.β x)
    · have hc : ¬ cr x := fun h => by rw [(hcr x (Or.inr h4)).1 h] at hx; exact Bool.noConfusion hx
      rw [hb fun hF => hF.2.2 h4, W.base_β' h4 hc]
      exact ⟨Or.inl rfl, h3⟩
    · exact ⟨(free x h1 h3 h4).1, (free x h1 h3 h4).2.1⟩
  have side : ∀ {x y}, (y = Z.α x ∨ y = Z.β x) → (y.1, x.2) = y := by
    rintro x y (rfl | rfl)
    exacts [mkα x, mkβ x]
  let u : V → V := fun x => if P₁ x then (Z.α (x, false)).1 else (A (x, false)).1
  let w : V → V := fun x => if P₁ x then (Z.β (x, false)).1 else (W.sys.pair st (x, true)).1
  have u1 : ∀ {x}, P₁ x → u x = (Z.α (x, false)).1 := fun h => by simp only [u, h, ite_true]
  have u2 : ∀ {x}, ¬ P₁ x → u x = (A (x, false)).1 := fun h => by simp only [u, h, ite_false]
  have w1 : ∀ {x}, P₁ x → w x = (Z.β (x, false)).1 := fun h => by simp only [w, h, ite_true]
  have w2 : ∀ {x}, ¬ P₁ x → w x = (W.sys.pair st (x, true)).1 := fun h => by
    simp only [w, h, ite_false]
  refine ham_of_partners X u w (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_) (fun x => ?_)
    (fun f fu fw => ?_) v
  · by_cases h1 : P₁ x
    · rw [u1 h1]; exact hXα (x, false)
    · rw [u2 h1]
      rcases hA (x, false) h1 with h3 | h3 <;> rw [h3]
      exacts [hXα (x, false), hXβ (x, false)]
  · by_cases h1 : P₁ x
    · rw [w1 h1]; exact hXβ (x, false)
    · rw [w2 h1]
      rcases (hB (x, true) rfl h1).1 with h3 | h3 <;> rw [h3]
      exacts [hXα (x, true), hXβ (x, true)]
  · by_cases h1 : P₁ x
    · rw [u1 h1, w1 h1]
      intro h3
      exact Z.αβ_ne (x, false) (by rw [← mkα, ← mkβ, h3])
    · rw [u2 h1, w2 h1]
      obtain ⟨n1, n2, n3, n4⟩ := hne x
      rcases hA (x, false) h1 with h3 | h3 <;> rcases (hB (x, true) rfl h1).1 with h4 | h4 <;>
        rw [h3, h4]
      exacts [n1, n2, n3, n4]
  · by_cases h1 : P₁ x
    · left
      have h3 : ¬ P₁ (Z.α (x, false)).1 := W.Pα (x, false) h1
      rw [u1 h1, u2 h3, mkα (x, false), A1 (by rw [Z.αα]; exact h1), Z.αα]
    · have h5 := side (hA (x, false) h1)
      by_cases h3 : P (Z.α (x, false))
      · left
        rw [u2 h1]
        rw [A1 h3] at h5 ⊢
        rw [u1 h3]; change x = (Z.α ((Z.α (x, false)).1, (x, false).2)).1
        rw [h5, Z.αα]
      by_cases h4 : P (Z.β (x, false))
      · right
        rw [u2 h1]
        rw [A2 h4] at h5 ⊢
        rw [w1 h4]; change x = (Z.β ((Z.β (x, false)).1, (x, false).2)).1
        rw [h5, Z.ββ]
      · left
        obtain ⟨h6, h7, h8⟩ := (free (x, false) h1 h3 h4).2
        rw [u2 h1]
        rw [A3 h3 h4] at h5 ⊢
        rw [u2 h6]
        change x = (A ((W.sys.pair st (x, false)).1, (x, false).2)).1
        rw [h5, A3 h7 h8, Sys.pair_pair hs]
  · by_cases h1 : P₁ x
    · left
      have h3 : ¬ P₁ (Z.β (x, false)).1 := W.Pβ (x, false) h1
      rw [w1 h1, u2 h3, mkβ (x, false), A2 (by rw [Z.ββ]; exact h1), Z.ββ]
    · right
      obtain ⟨h3, h4⟩ := hB (x, true) rfl h1
      have h5 := side h3
      rw [w2 h1, w2 h4]
      change x = (W.sys.pair st ((W.sys.pair st (x, true)).1, (x, true).2)).1
      rw [h5, Sys.pair_pair hs]
  · -- a function that respects the partners is constant
    have h3 := h (fun x => if P x then 0 else f x.1) (fun x => ?_) (fun x => ?_)
    · have h4 : ∀ x, ∃ y, ¬ P₁ y ∧ f y = f x := fun x => by
        by_cases h1 : P₁ x
        · exact ⟨_, W.Pα (x, false) h1, by have := fu x; rwa [u1 h1] at this⟩
        · exact ⟨x, h1, rfl⟩
      intro x y
      obtain ⟨x', hx, hx'⟩ := h4 x
      obtain ⟨y', hy, hy'⟩ := h4 y
      have := h3 (x', false) (y', false) hx hy
      simp only [hP, hx, hy, ite_false] at this
      rw [← hx', ← hy', this]
    · change (if P (Z.τ x) then 0 else f (Z.τ x).1) = if P x then 0 else f x.1
      simp only [hP, hτ]
    · change (if P (W.sys.pair st x) then 0 else f (W.sys.pair st x).1) = if P x then 0 else f x.1
      by_cases h1 : P x
      · have hb : W.sys.pair st x = Z.base P cr x := Sys.pair_out (Y := W.sys) fun hF => hF.1 h1
        rw [hb, Hexes.base_P h1]; simp only [h1, W.Po _ h1, ite_true]
      obtain ⟨g, s⟩ := x
      cases s
      · have hb : ¬ Z.Free P (g, false) → W.sys.pair st (g, false) = Z.base P cr (g, false) :=
          fun hF => Sys.pair_out (Y := W.sys) hF
        have h4 := fu g
        rw [u2 h1] at h4
        by_cases h3 : P (Z.α (g, false))
        · rw [hb fun hF => hF.2.1 h3, W.base_α h3 ((hcr _ (Or.inl h3)).2 rfl)]
          rw [A1 h3] at h4
          have h5 := fw (Z.α (g, false)).1
          rw [w1 h3, mkα (g, false)] at h5
          simp only [h1, W.Pβ _ h3, ite_false, h5, h4]
        by_cases h3' : P (Z.β (g, false))
        · rw [hb fun hF => hF.2.2 h3', W.base_β h3' ((hcr _ (Or.inr h3')).2 rfl)]
          rw [A2 h3'] at h4
          have h5 := fu (Z.β (g, false)).1
          rw [u1 h3', mkβ (g, false)] at h5
          simp only [h1, W.Pα _ h3', ite_false, h5, h4]
        · rw [A3 h3 h3'] at h4
          simp only [h1, (free _ h1 h3 h3').2.1, ite_false, h4]
      · have h4 := fw g
        rw [w2 h1] at h4
        simp only [h1, (hB (g, true) rfl h1).2, ite_false, h4]

end

/-! ### The hexagons and the points -/

variable {G : Type u} [Group G] {g : Bool → G} {col : Bool → G → ZMod 2}

/-- The hexagons of two elements of order 6, on two copies of the group. -/
noncomputable def hexes66 (hg : ∀ s, orderOf (g s) = 6)
    (hc : ∀ s x, col s (x * g s) = col s x + 1) : Hexes (G × Bool) where
  τ x := (x.1, !x.2)
  α x := (alt (g x.2) (col x.2) 0 x.1, x.2)
  β x := (alt (g x.2) (col x.2) 1 x.1, x.2)
  ττ x := Prod.ext rfl (Bool.not_not _)
  αα x := Prod.ext (alt_alt (hc x.2) 0 x.1) rfl
  ββ x := Prod.ext (alt_alt (hc x.2) 1 x.1) rfl
  braid x := by
    have h6 : g x.2 ^ 6 = 1 := hg x.2 ▸ pow_orderOf_eq_one (g x.2)
    exact Prod.ext ((alt_three (hc x.2) h6 0 x.1).trans (alt_three (hc x.2) h6 1 x.1).symm) rfl
  τ_ne x h := Bool.not_ne_self x.2 (congrArg Prod.snd h)
  α_ne x h := alt_ne (hc x.2) 0 x.1 (congrArg Prod.fst h)
  β_ne x h := alt_ne (hc x.2) 1 x.1 (congrArg Prod.fst h)
  αβ_ne x h := alt_alt_ne (hc x.2)
    (pow_ne_one_of_lt_orderOf (by decide) (by rw [hg]; decide)) x.1 (congrArg Prod.fst h)
  o_ne x h := by
    have h6 : g x.2 ^ 6 = 1 := hg x.2 ▸ pow_orderOf_eq_one (g x.2)
    have h1 := (alt_three (hc x.2) h6 0 x.1).symm.trans (congrArg Prod.fst h)
    exact pow_ne_one_of_lt_orderOf (by decide) (by rw [hg]; decide : 3 < orderOf (g x.2))
      (by simpa using h1)
  τα_ne x h := Bool.not_ne_self x.2 (congrArg Prod.snd h)
  τβ_ne x h := Bool.not_ne_self x.2 (congrArg Prod.snd h)

section
variable (hg : ∀ s, orderOf (g s) = 6) (hc : ∀ s x, col s (x * g s) = col s x + 1)

lemma hexes66_o (x : G × Bool) : (hexes66 hg hc).o x = (x.1 * g x.2 ^ 3, x.2) :=
  Prod.ext (alt_three (hc x.2) (hg x.2 ▸ pow_orderOf_eq_one (g x.2)) 0 x.1) rfl

/-- The vertices on a point: two copies of a coset. -/
lemma card_copies [Fintype G] {D : Subgroup G} (q : G ⧸ D) :
    (univ.filter fun x : G × Bool => (x.1 : G ⧸ D) = q).card = 2 * Nat.card D ∧
    (univ.filter fun x : G × Bool => (x.1 : G ⧸ D) = q ∧ x.2 = false).card = Nat.card D := by
  have h1 : (univ.filter fun x : G × Bool => (x.1 : G ⧸ D) = q) =
      (univ.filter fun x : G => (x : G ⧸ D) = q) ×ˢ (univ : Finset Bool) := by
    ext x; simp
  have h2 : (univ.filter fun x : G × Bool => (x.1 : G ⧸ D) = q ∧ x.2 = false) =
      (univ.filter fun x : G => (x : G ⧸ D) = q) ×ˢ ({false} : Finset Bool) := by
    ext x; rw [mem_product, mem_filter, mem_filter, mem_singleton]; simp
  rw [h1, h2, card_product, card_product, card_coset]
  simp [mul_comm]

include hg in
lemma card66 [Finite G] : Nat.card (Subgroup.closure {g false ^ 3, g true ^ 3}) =
    2 * orderOf (g false ^ 3 * g true ^ 3) := by
  have h33 : ∀ s, g s ^ 3 * g s ^ 3 = 1 := fun s => by
    rw [← pow_add, show 3 + 3 = orderOf (g s) from (hg s).symm, pow_orderOf_eq_one]
  have h31 : ∀ s, g s ^ 3 ≠ 1 := fun s =>
    pow_ne_one_of_lt_orderOf (by decide) (by rw [hg]; decide)
  exact card_two (h33 _) (h33 _) (h31 _) (h31 _)

/-- The points of `a, b`, if neither is in `D`. -/
lemma circles66 [Fintype G] {D : Subgroup G} (hD : D = Subgroup.closure {g false ^ 3, g true ^ 3})
    (hgen : Subgroup.closure {g false, g true} = ⊤) (hg1 : ∀ s, g s ∉ D) :
    Circles (hexes66 hg hc) (fun x => (x.1 : G ⧸ D)) (2 * orderOf (g false ^ 3 * g true ^ 3)) := by
  have ho : ∀ s, g s ^ 3 ∈ D := fun s => by
    rw [hD]; cases s <;> exact Subgroup.subset_closure (by simp)
  have hmk : ∀ (x : G) {d : G}, d ∈ D → ((x * d : G) : G ⧸ D) = x := fun x d hd =>
    QuotientGroup.mk_mul_of_mem x hd
  refine ⟨fun x => rfl, fun x => ?_, fun x => alt_out (hg1 x.2) 0 x.1,
    fun x => alt_out (hg1 x.2) 1 x.1, fun x => alt_out2 (ho x.2) (hg1 x.2) x.1,
    fun q => ?_, fun f q k1 k2 x y hx hy => ?_, fun R hR p q hp => ?_⟩
  · rw [hexes66_o]; exact hmk x.1 (ho x.2)
  · rw [(card_copies q).1, hD, card66 hg]
  · -- a function on the two copies of a coset
    have e1 : ∀ z : G × Bool, (z.1 : G ⧸ D) = q → f z = f (z.1, false) := by
      rintro ⟨z, s⟩ hz
      cases s
      · rfl
      · exact (k1 (z, true) hz).symm
    have e2 : ∀ (s : Bool) (z : G), (z : G ⧸ D) = q → f (z * g s ^ 3, false) = f (z, false) := by
      intro s z hz
      have h3 := k2 (z, s) hz
      rw [hexes66_o] at h3
      rw [← e1 (z * g s ^ 3, s) ((hmk z (ho s)).trans hz), h3, e1 (z, s) hz]
    rw [e1 x hx, e1 y hy]
    refine const_coset hD (fun z => f (z, false)) q (fun z hz y hy => ?_) x.1 y.1 hx hy
    rcases hy with rfl | rfl
    exacts [e2 false z hz, e2 true z hz]
  · refine con_of (Z := hexes66 hg hc) (fun x => rfl)
      (fun x => by rw [hexes66_o]; exact hmk x.1 (ho x.2))
      (fun q => by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨(x, false), rfl⟩)
      (fun R r1 r2 r3 x y hx => ?_) R hR p q hp
    have e : ∀ z : G, R (z, false) ↔ R (z, true) := fun z => ⟨r1 (z, false), r1 (z, true)⟩
    have e' : ∀ (z : G) s, R (z, s) ↔ R (z, false) := fun z s => by cases s; exacts [Iff.rfl, (e z).symm]
    have hs : ∀ s z, R (z, s) → R (z * g s, s) ∧ R (z * (g s)⁻¹, s) := fun s =>
      alt_closed (g := g s) (col := col s) (R := fun z => R (z, s)) (fun z h => r2 (z, s) h)
        fun z h => r3 (z, s) h
    have hs' : ∀ s z, R (z, false) → R (z * g s, false) ∧ R (z * (g s)⁻¹, false) := fun s z h =>
      ⟨(e' _ s).1 (hs s z ((e' z s).2 h)).1, (e' _ s).1 (hs s z ((e' z s).2 h)).2⟩
    obtain ⟨x, s⟩ := x
    obtain ⟨y, t⟩ := y
    refine (e' y t).2 (conn_of_gen hgen (fun z => R (z, false)) ?_ ?_ x y ((e' x s).1 hx))
    · rintro z y (rfl | rfl) hz
      exacts [(hs' false z hz).1, (hs' true z hz).1]
    · rintro z y (rfl | rfl) hz
      exacts [(hs' false z hz).2, (hs' true z hz).2]

/-- Two points are on at most one hexagon. -/
lemma ps66 [Fintype G] {D : Subgroup G} (hD : D = Subgroup.closure {g false ^ 3, g true ^ 3})
    (hgen : Subgroup.closure {g false, g true} = ⊤)
    (h1 : ∀ s, ∀ d ∈ D, (g s)⁻¹ * d * g s ∈ D → d = 1 ∨ d = g s ^ 3)
    (h2 : ∀ s, ∀ d ∈ D, g s * d * g s ∉ D)
    (h3 : ∀ d ∈ D, g false * d * g true ∉ D) (h4 : ∀ d ∈ D, (g false)⁻¹ * d * g true ∉ D) :
    PS (hexes66 hg hc) (fun x => (x.1 : G ⧸ D)) (2 * orderOf (g false ^ 3 * g true ^ 3)) := by
  have hg1 : ∀ s, g s ∉ D := fun s h => h2 s _ h (D.mul_mem (D.mul_mem h h) h)
  refine ⟨circles66 hg hc hD hgen hg1, ?_⟩
  -- hexagons of different kinds
  have key : ∀ x y : G, (x : G ⧸ D) = y →
      ((alt (g false) (col false) 0 x : G) : G ⧸ D) ≠ (alt (g true) (col true) 0 y : G) := by
    intro x y h h'
    have hd := QuotientGroup.eq.1 h
    have hd' := QuotientGroup.eq.1 h'
    obtain ⟨d, rfl⟩ : ∃ d, y = x * d := ⟨x⁻¹ * y, (mul_inv_cancel_left _ _).symm⟩
    rw [inv_mul_cancel_left] at hd
    unfold alt at hd'
    split_ifs at hd'
    · refine h4 d hd ?_
      convert hd' using 1; group
    · refine h3 _ hd' ?_
      convert hd using 1; group
    · refine h3 d hd ?_
      convert hd' using 1; group
    · refine h4 _ hd' ?_
      convert hd using 1; group
  rintro ⟨x, s⟩ ⟨y, t⟩ h h'
  cases s <;> cases t
  · exact Prod.ext (alt_one (hc false) (h1 false) (h2 false) 0 h h') rfl
  · exact absurd h' (key x y h)
  · exact absurd h'.symm (key y x h.symm)
  · exact Prod.ext (alt_one (hc true) (h1 true) (h2 true) 0 h h') rfl

/-- Left multiplication. The two kinds of hexagons are the two copies. -/
lemma symm66 [Fintype G] {D : Subgroup G} (n : ℕ) (hn : Nat.card D = n) :
    Symm (hexes66 hg hc) (fun x => (x.1 : G ⧸ D)) (fun x => x.2 = false) n G where
  act γ := ⟨(Equiv.mulLeft γ).prodCongr (Equiv.refl Bool), fun x => by
    have hm : ∀ z : G, ((γ * z : G) : G ⧸ D) = γ • (z : G ⧸ D) := fun _ => rfl
    change ({((γ * x.1 : G) : G ⧸ D), ((alt (g x.2) (col x.2) 0 (γ * x.1) : G) : G ⧸ D),
      ((alt (g x.2) (col x.2) 1 (γ * x.1) : G) : G ⧸ D)} : Finset (G ⧸ D)) =
      ({(x.1 : G ⧸ D), ((alt (g x.2) (col x.2) 0 x.1 : G) : G ⧸ D),
        ((alt (g x.2) (col x.2) 1 x.1 : G) : G ⧸ D)} : Finset (G ⧸ D)).image (γ • ·)
    simp only [image_insert, image_singleton, ← hm]
    congr 1
    rw [pair_alt (fun z : G => ((z : G) : G ⧸ D)), pair_alt (fun z : G => ((γ * z : G) : G ⧸ D)),
      mul_assoc, mul_assoc]⟩
  trans x y hxy := by
    obtain ⟨x, s⟩ := x
    obtain ⟨y, t⟩ := y
    obtain rfl : s = t := by cases s <;> cases t <;> simp_all
    have h : ∀ z : G, (y * x⁻¹) • ((x * z : G) : G ⧸ D) = ((y * z : G) : G ⧸ D) := fun z => by
      change ((y * x⁻¹ * (x * z) : G) : G ⧸ D) = _
      congr 1; group
    have h1 : (y * x⁻¹) • (x : G ⧸ D) = (y : G ⧸ D) := by
      have := h 1; rwa [mul_one, mul_one] at this
    refine ⟨y * x⁻¹, h1, ?_⟩
    change ((y * x⁻¹) • ((alt (g s) (col s) 0 x : G) : G ⧸ D) = (alt (g s) (col s) 0 y : G) ∧
      (y * x⁻¹) • ((alt (g s) (col s) 1 x : G) : G ⧸ D) = (alt (g s) (col s) 1 y : G)) ∨
      ((y * x⁻¹) • ((alt (g s) (col s) 0 x : G) : G ⧸ D) = (alt (g s) (col s) 1 y : G) ∧
      (y * x⁻¹) • ((alt (g s) (col s) 1 x : G) : G ⧸ D) = (alt (g s) (col s) 0 y : G))
    rcases alt_or (g := g s) (col := col s) x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases alt_or (g := g s) (col := col s) y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4]
    exacts [Or.inl ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inr ⟨h _, h _⟩, Or.inl ⟨h _, h _⟩]
  crα _ := Iff.rfl
  crβ _ := Iff.rfl
  kind := Or.inr fun q => by rw [← hn]; convert (card_copies q).2

end

/-- The last step of both parts of Theorem 3. -/
lemma finish66 [Fintype G] [DecidableEq G] (hg : ∀ s, orderOf (g s) = 6)
    (hc : ∀ s x, col s (x * g s) = col s x + 1)
    (hab : g false ≠ g true) (hab' : g false * g true ≠ 1) {P₁ : G → Prop} {cr : G × Bool → Prop}
    (W : (hexes66 hg hc).Good (fun x => P₁ x.1) cr)
    (hcr : ∀ x, P₁ ((hexes66 hg hc).α x).1 ∨ P₁ ((hexes66 hg hc).β x).1 → (cr x ↔ x.2 = false))
    {st : G × Bool → Fin 3} (hs : W.sys.Inv st) (h : W.sys.OC (fun x => P₁ x.1) st)
    (h2 : ∀ x, (hexes66 hg hc).Free (fun x => P₁ x.1) x → st x ≠ 2) :
    ∃ v, ∃ w : (mulCayley ({g false, g true} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  have g1 : ∀ s, g s ≠ 1 := fun s h => by have := hg s; rw [h, orderOf_one] at this; omega
  have hA : (1 : G) ∉ ({g false, g true} : Set G) := by
    rintro (h | h)
    exacts [g1 _ h.symm, g1 _ h.symm]
  have hmem : ∀ s, g s ∈ ({g false, g true} : Set G) := fun s => by cases s <;> simp
  -- the four neighbours of a vertex differ
  have hne : ∀ i j (x : G), alt (g false) (col false) i x ≠ alt (g true) (col true) j x := by
    intro i j x h
    unfold alt at h
    split_ifs at h <;> have h := mul_left_cancel h
    · exact hab h
    · exact hab' (by rw [h, inv_mul_cancel])
    · exact hab' (by rw [← h, mul_inv_cancel])
    · exact hab (inv_injective h)
  obtain ⟨p, hp⟩ := ham_two (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) W hcr hs h2 h
    (mulCayley ({g false, g true} : Set G)) (fun x => adj_alt hA (hmem x.2) _ 0 x.1)
    (fun x => adj_alt hA (hmem x.2) _ 1 x.1)
    (fun x => ⟨hne 0 0 x, hne 0 1 x, hne 1 0 x, hne 1 1 x⟩) 1
  exact ⟨1, p, by convert hp⟩

/-- **Theorem 3 (b)** of `STRAIGHT.md`: an odd number of points. A finite group is generated by `a` and
`b` of order 6, with `a ≠ b` and `ab ≠ 1`. If `D = ⟨a³, b³⟩` has odd index and neither `a` nor `b` is in
`D`, the Cayley graph has a Hamilton cycle. -/
theorem hamilton_cycle_six_six_odd [Fintype G] [DecidableEq G] (a b : G) (ha : orderOf a = 6)
    (hb : orderOf b = 6) (hab : a ≠ b) (hab' : a * b ≠ 1) (hgen : Subgroup.closure {a, b} = ⊤)
    (hDa : a ∉ Subgroup.closure {a ^ 3, b ^ 3}) (hDb : b ∉ Subgroup.closure {a ^ 3, b ^ 3})
    (hn : Odd (Subgroup.closure {a ^ 3, b ^ 3}).index) :
    ∃ v, ∃ w : (mulCayley ({a, b} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  let g : Bool → G := fun s => cond s b a
  have hg : ∀ s, orderOf (g s) = 6 := fun s => by cases s; exacts [ha, hb]
  choose col hc using fun s => exists_col (g s) (by rw [hg]; decide)
  have H := circles66 (g := g) hg hc rfl hgen fun s => by cases s; exacts [hDa, hDb]
  have S := symm66 (g := g) hg hc _ (card66 hg)
  obtain ⟨st, h1, h2, h3⟩ := H.oc_odd S (by rwa [← Nat.card_eq_fintype_card])
  exact finish66 (g := g) hg hc hab hab' (P₁ := fun _ => False) (cr := fun _ => True) _
    (fun x h => by rcases h with h | h <;> exact h.elim) h1 h2 fun x _ => h3 x

/-- **Theorem 3 (a)** of `STRAIGHT.md`. A finite group is generated by `a` and `b` of order 6. Let
`D = ⟨a³, b³⟩`. Suppose that two cosets of `D` are met together by at most one coset of `⟨a⟩` or `⟨b⟩`;
that is, for `d` in `D`, `a⁻¹da` is in `D` only for `d = 1` and `d = a³`, `b⁻¹db` only for `d = 1` and
`d = b³`, and `ada`, `bdb`, `adb`, `a⁻¹db` are never in `D`. If `|a³b³| ≥ 3`, then the Cayley graph has
a Hamilton cycle. -/
theorem hamilton_cycle_six_six [Fintype G] [DecidableEq G] (a b : G) (ha : orderOf a = 6)
    (hb : orderOf b = 6) (hgen : Subgroup.closure {a, b} = ⊤)
    (h1 : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, a⁻¹ * d * a ∈ Subgroup.closure {a ^ 3, b ^ 3} →
      d = 1 ∨ d = a ^ 3)
    (h1' : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, b⁻¹ * d * b ∈ Subgroup.closure {a ^ 3, b ^ 3} →
      d = 1 ∨ d = b ^ 3)
    (h2 : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, a * d * a ∉ Subgroup.closure {a ^ 3, b ^ 3})
    (h2' : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, b * d * b ∉ Subgroup.closure {a ^ 3, b ^ 3})
    (h3 : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, a * d * b ∉ Subgroup.closure {a ^ 3, b ^ 3})
    (h4 : ∀ d ∈ Subgroup.closure {a ^ 3, b ^ 3}, a⁻¹ * d * b ∉ Subgroup.closure {a ^ 3, b ^ 3})
    (h6 : 3 ≤ orderOf (a ^ 3 * b ^ 3)) :
    ∃ v, ∃ w : (mulCayley ({a, b} : Set G)).Walk v v, w.IsHamiltonianCycle := by
  let g : Bool → G := fun s => cond s b a
  have hg : ∀ s, orderOf (g s) = 6 := fun s => by cases s; exacts [ha, hb]
  choose col hc using fun s => exists_col (g s) (by rw [hg]; decide)
  have one := (Subgroup.closure {a ^ 3, b ^ 3}).one_mem
  have hab : a ≠ b := fun h => h4 1 one (by rw [mul_one, inv_mul_eq_one.2 h]; exact one)
  have hab' : a * b ≠ 1 := fun h => h3 1 one (by rw [mul_one, h]; exact one)
  have H := ps66 (g := g) hg hc rfl hgen (fun s => by cases s; exacts [h1, h1'])
    (fun s => by cases s; exacts [h2, h2']) h3 h4
  have S := symm66 (g := g) hg hc _ (card66 hg)
  by_cases hv : Odd (Fintype.card (G ⧸ Subgroup.closure {a ^ 3, b ^ 3}))
  · refine hamilton_cycle_six_six_odd a b ha hb hab hab' hgen
      (fun h => h2 _ h (Subgroup.mul_mem _ (Subgroup.mul_mem _ h h) h))
      (fun h => h2' _ h (Subgroup.mul_mem _ (Subgroup.mul_mem _ h h) h)) ?_
    rwa [← Nat.card_eq_fintype_card] at hv
  · obtain ⟨st, k1, k2, k3⟩ := H.oc_even S (by change 6 ≤ 2 * orderOf (a ^ 3 * b ^ 3); omega)
      (even_two_mul _) (Nat.not_odd_iff_even.1 hv) ((1 : G) : G ⧸ _)
    exact finish66 (g := g) hg hc hab hab'
      (P₁ := fun x => (x : G ⧸ Subgroup.closure {a ^ 3, b ^ 3}) = ((1 : G) : G ⧸ _))
      (cr := fun x => x.2 = false) (H.good S.crα S.crβ _) (fun x _ => Iff.rfl) k1 k2 k3

end Straight
