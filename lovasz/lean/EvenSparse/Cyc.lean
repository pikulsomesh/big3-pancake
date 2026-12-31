import EvenSparse.Special

/-! Two untouched hexagons at each special vertex, and a 2-factor with one cycle. -/

namespace EvenSparse

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open OddOverlap (Ker pull pull_up pull_same map_hexagon reach_mul)
open Dense (ColCommon)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq

universe u

variable {G Q Q₀ : Type u} [Group G] [Group Q] [Group Q₀] [Fintype G] [Fintype Q] [Fintype Q₀] {a b c : G}
  {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ}
  {neg : ZMod 2 → Prop} {m : ℕ} {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ}

/-- **Two hexagons at each special vertex.** All their other vertices are different. -/
theorem slots (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L : ℕ} (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) (hM : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b))
    {X : Finset (G ⧸ D)} (hX : ∀ z : G, (z : G ⧸ D) ∈ X ↔ ¬ Nice a b c D m A.col z)
    (hm : 100 * (X.card + L + 1) + J < orderOf (π₀ c * π₀ b)) :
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

/-- **One cycle.** If the 2-factor over the closed curve has an odd number of cycles, there is a
2-factor with one cycle. -/
theorem one_of_odd (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L : ℕ} (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hJ2 : 2 * J ≤ orderOf (π₀ c * π₀ b))
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) (hM : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b))
    (hm : 10 ^ 10 * (L + 1) ≤ orderOf (π₀ c * π₀ b))
    (hodd : Odd (Nat.card (fac a b c A.col).ConnectedComponent)) :
    ∃ col', Valid a b c col' ∧ ∀ x, (fac a b c col').Reachable 1 x := by
  obtain ⟨l, X, cX, -, Li⟩ := lin_mk A B P hle hL (by omega)
  obtain ⟨f, f1, f2⟩ := slots A B P hle hL hJ hn hM Li.hX (by omega)
  let ι := {v // ¬ A.ctx.Outv v}
  have : Fintype ι := Fintype.ofFinite _
  have cι : Fintype.card ι ≤ 2 * X.card := by
    have := card_spec A Li.hX
    rwa [Nat.card_eq_fintype_card] at this
  have out : ∀ {z : G}, Nice a b c D m A.col z → A.ctx.Outv (Quotient.mk A.ctx.setd z) := fun {z} h => ⟨z, h, rfl⟩
  have keq : ∀ κ ∈ Ker b c (2 * m), ∀ x, Quotient.mk A.ctx.setd (κ * x) = Quotient.mk A.ctx.setd x := fun κ hκ x =>
    (A.ctx.rel_iff.2 ⟨κ, hκ, .refl _⟩).symm
  have req : ∀ x y, (fac a b c A.col).Reachable x y → Quotient.mk A.ctx.setd x = Quotient.mk A.ctx.setd y :=
    fun x y h => A.ctx.rel_iff.2 ⟨1, one_mem _, by rwa [one_mul]⟩
  -- a point with a nice element
  have hne : ∃ v, A.ctx.Outv v := by
    have h1 := B.big hL
    have h2 : X.card < Fintype.card (G ⧸ D) := by omega
    obtain ⟨p, hp⟩ : ∃ p, p ∉ X := by
      by_contra h
      push Not at h
      rw [eq_univ_iff_forall.2 h, card_univ] at h2
      omega
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective p
    exact ⟨_, z, not_not.1 fun h => hp ((Li.hX z).2 h), rfl⟩
  let S : Finset G := univ.image fun o : ι => f (o, false)
  have hSi : ∀ e, ∃ o : ι ⊕ Unit, e ∈ S → ∃ o' : ι, o = Sum.inl o' ∧ f (o', false) = e := fun e => by
    by_cases h : e ∈ S
    · obtain ⟨o, -, h⟩ := mem_image.1 h; exact ⟨Sum.inl o, fun _ => ⟨o, rfl, h⟩⟩
    · exact ⟨Sum.inr (), fun h' => absurd h' h⟩
  choose ix hix using hSi
  let F : Bool → G → G := fun σ e => if σ then (ix e).elim (fun o => f (o, true)) fun _ => e else e
  have hF0 : ∀ e, F false e = e := fun e => by simp [F]
  have hF : ∀ e ∈ S, ∃ o : ι, (∀ σ, F σ e = f (o, σ)) ∧ f (o, false) = e := fun e he => by
    obtain ⟨o, h1, h2⟩ := hix e he
    refine ⟨o, fun σ => ?_, h2⟩
    cases σ
    · rw [hF0, h2]
    · simp only [F, ite_true, h1, Sum.elim_inl]
  have hsep : ∀ e ∈ S, ∀ e' ∈ S, ∀ σ σ' s s', Quotient.mk A.ctx.setd (nb a b (F σ e) s) =
      Quotient.mk A.ctx.setd (nb a b (F σ' e') s') → e = e' ∧ σ = σ' ∧ s = s' := by
    intro e he e' he' σ σ' s s' h
    obtain ⟨o, h1, h2⟩ := hF e he
    obtain ⟨o', h1', h2'⟩ := hF e' he'
    rw [h1, h1'] at h
    obtain ⟨h3, h4⟩ := f2 _ _ _ _ h
    obtain ⟨h5, h6⟩ := Prod.mk.inj h3
    exact ⟨by rw [← h2, ← h2', h5], h6, h4⟩
  have hnice : ∀ e ∈ S, ∀ σ s, Nice a b c D m A.col (nb a b (F σ e) s) := fun e he σ s => by
    obtain ⟨o, h1, -⟩ := hF e he
    rw [h1]; exact (f1 (o, σ)).2.2 s
  have hfree : ∀ e ∈ S, ∀ σ, ∀ x ∈ hexagon a b (F σ e), A.col x = a := fun e he σ => by
    obtain ⟨o, h1, -⟩ := hF e he
    rw [h1]; exact (f1 (o, σ)).2.1
  have hmS : ∀ o : ι, f (o, false) ∈ S := fun o => mem_image_of_mem _ (mem_univ _)
  have cS : S.card ≤ 2 * X.card := card_image_le.trans (by rw [card_univ]; exact cι)
  refine one_cycle A.ctx.O2 A.ctx.H A.ctx.I A.ctx.h0 A.ctx.xb A.ctx.xc A.ctx.inv2 (pt := Quotient.mk A.ctx.setd) Quotient.mk_surjective
    (Out := A.ctx.Outv) keq req ?_ hne (T := S) (f := F) hF0 hfree ?_ (fun e he σ s => out (hnice e he σ s))
    ?_ ?_ ?_ ?_ hsep hodd ?_
  · rintro x y ⟨z, hz, h1⟩ h2
    obtain ⟨κ, hκ, h3⟩ := A.ctx.rel_iff.1 h1
    obtain ⟨κ', hκ', h4⟩ := A.ctx.rel_iff.1 (h1.trans h2)
    exact ((A.ctx.nice_K hz hκ).trans h3).symm.trans ((A.ctx.nice_K hz hκ').trans h4)
  · intro e he
    obtain ⟨o, -, h2⟩ := hF e he
    rw [← h2, (f1 (o, false)).1]; exact o.2
  · intro e he s
    have h1 := hnice e he false s
    rw [hF0] at h1
    refine A.ctx.nice_round h1 ?_
    have := hfree e he false
    rw [hF0] at this
    refine this _ ?_
    cases s <;> exact mem_hexagon.2 (by simp [nb])
  · intro e he
    obtain ⟨o, h1, h2⟩ := hF e he
    exact A.ctx.rel_iff.1 (by rw [h1, (f1 (o, true)).1, ← h2, (f1 (o, false)).1])
  · intro x hx
    refine ⟨_, hmS ⟨_, hx⟩, A.ctx.rel_iff.1 (f1 (⟨_, hx⟩, false)).1⟩
  · intro e he e' he' κ hκ h
    obtain ⟨o, -, h2⟩ := hF e he
    obtain ⟨o', -, h2'⟩ := hF e' he'
    have h3 := A.ctx.rel_iff.2 ⟨κ, hκ, h⟩
    rw [← h2, ← h2', (f1 (o, false)).1, (f1 (o', false)).1] at h3
    have h4 : o = o' := Subtype.ext h3
    rw [← h2, ← h2', h4]
  · intro R hR hodd'
    have hRS : ∀ t ∈ R, t.1 ∈ S := fun t ht => (mem_product.1 (hR ht)).1
    have cR : R.card ≤ 4 * X.card := by
      have := card_le_card hR
      rw [card_product, card_univ, Fintype.card_bool] at this
      omega
    obtain ⟨S', s1, s2, s3⟩ := Li.tree A.ctx (by omega) R (fun t s => nb a b (F t.2 t.1) s)
      (fun t ht s => hnice _ (hRS t ht) _ _) (fun t ht t' ht' s s' h => by
        obtain ⟨h1, h2, h3⟩ := hsep _ (hRS t ht) _ (hRS t' ht') _ _ _ _ h
        exact ⟨Prod.ext h1 h2, h3⟩) (by omega) (by omega) hodd'
    refine ⟨S', fun e he => ?_, s2, s3⟩
    obtain ⟨t, ht, σ, rfl⟩ := s1 e he
    have np : ∀ u, Leg a b (l t) u → ((u : G) : G ⧸ D) ∈ ptl a b D π₀ t := fun u hu =>
      (Li.legs t _).2 ⟨u, hu, rfl⟩
    have nn : ∀ z : G, ((z : G) : G ⧸ D) ∈ ptl a b D π₀ t → Nice a b c D m A.col z := fun z hz =>
      Li.nice A.ctx ht hz rfl
    have em : ∀ v : G, ((lif b c m σ (l t) * v : G) : G ⧸ D) = (l t * v : G) := fun v => by
      rw [← lif_pt A.ctx σ (l t * v)]
      congr 1; unfold lif; split_ifs
      · rw [mul_assoc]
      · rfl
    have n0 : ((lif b c m σ (l t) : G) : G ⧸ D) ∈ ptl a b D π₀ t := by
      rw [lif_pt A.ctx]; exact np _ (Or.inl rfl)
    have n1 : ((lif b c m σ (l t) * a : G) : G ⧸ D) ∈ ptl a b D π₀ t := by
      rw [em]; exact np _ (Or.inr (Or.inl rfl))
    have n2 : ((lif b c m σ (l t) * b * a : G) : G ⧸ D) ∈ ptl a b D π₀ t := by
      rw [mul_assoc, em, ← mul_assoc]; exact np _ (Or.inr (Or.inr rfl))
    refine ⟨fun x hx => ?_, out (nn _ n0), out (nn _ n1), out (nn _ n2)⟩
    rw [A.pc (by simp)]
    refine untouched_of A.Hq A.R (fun k h => ?_) _ (map_hexagon hx)
    obtain ⟨y, h1, h2⟩ := h
    have h3 := hx_pts A.Hq h1
    have key : ∀ z : G, Nice a b c D m A.col z → (y : Q ⧸ D.map π) ≠ π z := fun z hz h =>
      A.not_nice_P (z := z) (h.symm.trans h2) hz
    rcases h3 with (h3 | h3) | ⟨s, h3⟩
    · exact key _ (nn _ n0) (by rw [h3])
    · exact key _ (nn _ n0) (by rw [h3, A.Hq.pb])
    · cases s
      · exact key _ (nn _ n1) (by rw [h3]; simp [nb])
      · exact key _ (nn _ n2) (by rw [h3]; simp [nb])

end EvenSparse
