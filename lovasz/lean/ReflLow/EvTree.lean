import EvenSparse.Cyc
import ReflLow.EvFlat

/-! The tree on the vertices and the 2-factor with one cycle, as in `EvenSparse`, with smaller constants. -/

namespace ReflLow

universe u

section dbl
open EvenSparse hiding flat_tree
open Finset Classical

attribute [-instance] Subtype.instDecidableEq


section
variable {Pt Ln V : Type u} [Fintype Pt] [Fintype Ln] [Fintype V] {tr₀ : Ln → Finset Pt} {X : Finset Pt}
  {β : Pt → Pt} {pts : V → Finset Pt} {vt : Ln → Bool → Pt → V} {M B : ℕ}
  (N : Dbl tr₀ X β pts vt M B)
include N

/-- **The tree on the vertices.** -/
theorem dbl_tree (hM : 10 ^ 9 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → V)
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', z i s = z j s' → i = j ∧ s = s')
    (hX : 10 ^ 4 * (X.card + R.card + 1) ≤ M) (hB : 10 ^ 5 * B ≤ M)
    (hodd : Odd (Fintype.card V - R.card)) :
    ∃ S : Finset ({t : Ln // Disjoint (tr₀ t) X} × Bool), 2 * S.card + 1 = Fintype.card V - R.card ∧
      ∀ Q : Setoid V, (∀ t ∈ S, ∀ p ∈ dtr tr₀ X vt t, ∀ q ∈ dtr tr₀ X vt t, Q p q) →
        (∀ i ∈ R, Q (z i false) (z i true)) → ∀ p q, Q p q := by
  have hX' : 2 * X.card < M := by omega
  refine flat_tree (m := 2 * M) (n := 4 * X.card + 4) N.dcard3 (by omega) (fun p => ?_) (fun p => ?_)
    (fun p q h => ?_) R z hdis (by omega) ?_ (fun A h1 h2 => ?_) hodd
  · exact (N.degs p).1
  · exact (N.degs p).2
  · exact N.cod h
  · -- each point has a vertex
    have h1 := card_mul_le_card_mul (s := Xᶜ) (t := (univ : Finset V)) (fun p v => p ∈ pts v) (m := 1) (n := 2)
      (fun p hp => by
        have h2 := N.good p (mem_compl.1 hp)
        obtain ⟨t, ht⟩ := card_pos.1 (by omega :
          0 < (univ.filter fun t => p ∈ tr₀ t ∧ Disjoint (tr₀ t) X).card)
        obtain ⟨-, h3, h4⟩ := mem_filter.1 ht
        exact card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, N.mem t h4 true p h3⟩⟩)
      (fun v _ => (card_le_card fun p hp => (mem_filter.1 hp).2).trans (N.pc v))
    have h2 := N.big
    rw [card_compl, card_univ] at h1
    omega
  · have h3 := Dbl.cut N hM (by omega) hB A h1 h2
    have h4 : 10 ^ 9 * M ≤ M * M := Nat.mul_le_mul_right _ hM
    have h5 : (10 ^ 4 * R.card) * (10 ^ 4 * R.card) ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
    rw [show (10 ^ 4 * R.card) * (10 ^ 4 * R.card) = 10 ^ 8 * (R.card * R.card) by ring] at h5
    rw [show 32 * R.card * R.card = 32 * (R.card * R.card) by ring]
    generalize M * M = y at *
    generalize R.card * R.card = y' at *
    omega

end

end dbl

section lin
open EvenSparse
open HardCase PathTheorem CoreLoop OddOverlap OddOrders Finset
open TheoremD hiding Good Good.const Good.connected
open EvenRefl (RotN)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq


variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {m : ℕ} {col : G → G}

section
variable [Fintype G] (T : Ctx a b c D χ m col) {Ln : Type u} [Fintype Ln] {tr₀ : Ln → Finset (G ⧸ D)}
  {l : Ln → G} {X : Finset (G ⧸ D)} {M B : ℕ} (L : Lin T tr₀ l X M B)

include L

/-- **The tree** on the vertices at nice points; `R` are pairs of vertices that are joined. -/
theorem lin_tree (hM : 10 ^ 9 ≤ M) {ι : Type*} (R : Finset ι) (z : ι → Bool → G)
    (hz : ∀ i ∈ R, ∀ s, Nice a b c D m col (z i s))
    (hdis : ∀ i ∈ R, ∀ j ∈ R, ∀ s s', Quotient.mk T.setd (z i s) = Quotient.mk T.setd (z j s') → i = j ∧ s = s')
    (hX : 10 ^ 4 * (X.card + R.card + 1) ≤ M) (hB : 10 ^ 5 * B ≤ M)
    (hodd : Odd (Nat.card {v // T.Outv v} - R.card)) :
    ∃ S : Finset G, (∀ e ∈ S, ∃ t, Disjoint (tr₀ t) X ∧ ∃ σ, e = lif b c m σ (l t)) ∧
      2 * S.card + 1 = Nat.card {v // T.Outv v} - R.card ∧
      ∀ Q : Setoid (Quotient T.setd), (∀ e ∈ S, Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * a)) ∧
          Q (Quotient.mk T.setd e) (Quotient.mk T.setd (e * b * a))) →
        (∀ i ∈ R, Q (Quotient.mk T.setd (z i false)) (Quotient.mk T.setd (z i true))) →
        ∀ p q, T.Outv p → T.Outv q → Q p q := by
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  have hne : Nonempty {v // T.Outv v} := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Fintype.card_eq_zero] at hodd
    exact absurd hodd (by simp)
  obtain ⟨v₀⟩ := hne
  have N := L.dbl T v₀
  obtain ⟨S, s1, s2⟩ := dbl_tree N hM R (fun i s => vz T v₀ (z i s)) (fun i hi j hj s s' h => by
    have h := congrArg Subtype.val h
    rw [vz_val T v₀ (hz i hi s), vz_val T v₀ (hz j hj s')] at h
    exact hdis i hi j hj s s' h) hX hB hodd
  let f : {t : Ln // Disjoint (tr₀ t) X} × Bool → G := fun t => lif b c m t.2 (l t.1.1)
  have hf : Function.Injective f := by
    rintro ⟨⟨t, ht⟩, σ⟩ ⟨⟨t', ht'⟩, σ'⟩ h
    have z1 := T.zeta_mem
    have key : t = t' := by
      cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact h)
      · exact L.inj t t' _ z1 h
      · exact (L.inj t' t _ z1 h.symm).symm
      · exact L.inj t t' 1 (one_mem _) (by rw [one_mul]; exact mul_left_cancel h)
    subst key
    have n1 := T.zeta_ne
    congr 1
    cases σ <;> cases σ' <;> simp only [f, lif, ite_true, ite_false, Bool.false_eq_true] at h
    · rfl
    · exact absurd (mul_eq_right.1 h.symm) n1
    · exact absurd (mul_eq_right.1 h) n1
    · rfl
  refine ⟨S.image f, fun e he => ?_, by rw [card_image_of_injective _ hf]; exact s1, fun Q h1 h2 p q hp hq => ?_⟩
  · obtain ⟨t, -, rfl⟩ := mem_image.1 he
    exact ⟨t.1.1, t.1.2, t.2, rfl⟩
  · refine s2 (Q.comap Subtype.val) (fun t ht x hx y hy => ?_) (fun i hi => ?_) ⟨p, hp⟩ ⟨q, hq⟩
    · have h3 := h1 (f t) (mem_image_of_mem _ ht)
      have key : ∀ x ∈ dtr tr₀ X (fun t σ p => vz T v₀ (lif b c m σ (leg a b D l t p))) t,
          Q (Quotient.mk T.setd (f t)) x.1 := by
        intro x hx
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
        have h4 := L.leg_spec T hp
        rw [vz_val T v₀ (L.nice T t.1.2 hp ((lif_pt T _ _).trans h4.2))]
        have e : ∀ u v : G, lif b c m t.2 (u * v) = lif b c m t.2 u * v := fun u v => by
          unfold lif; split_ifs
          · rw [mul_assoc]
          · rfl
        rcases h4.1 with h5 | h5 | h5 <;> rw [h5]
        · rw [e]; exact h3.1
        · rw [e, e]; exact h3.2
      exact Q.trans (Q.symm (key x hx)) (key y hy)
    · change Q (vz T v₀ (z i false)).1 (vz T v₀ (z i true)).1
      rw [vz_val T v₀ (hz i hi _), vz_val T v₀ (hz i hi _)]
      exact h2 i hi

end

end lin

section cyc
set_option linter.unusedSectionVars false
open EvenSparse
open HardCase PathTheorem CoreLoop OddOrders ShortChains ReflEvenCore Finset
open OddOverlap (Ker pull pull_up pull_same map_hexagon reach_mul)
open Dense (ColCommon)
open EvenRefl (RotN exists_points)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem
attribute [-instance] Subtype.instDecidableEq


variable {G Q Q₀ : Type u} [Group G] [Group Q] [Group Q₀] [Fintype G] [Fintype Q] [Fintype Q₀] {a b c : G}
  {D : Subgroup G} {χ : G →* ℤˣ} {π : G →* Q} {χq : Q →* ℤˣ} {g : ZMod 2 → Q} {i : ZMod 2 → ℕ}
  {neg : ZMod 2 → Prop} {m : ℕ} {π₀ : G →* Q₀} {χ₀ : Q₀ →* ℤˣ} {ρ : G} {n : ℕ}

/-- **One cycle.** If the 2-factor over the closed curve has an odd number of cycles, there is a
2-factor with one cycle. -/
theorem one_cycle_of_odd (A : Dat a b c D χ π χq g i neg m) (B : Quo a b c D π₀ χ₀ ρ n) (P : Rho a b c m ρ)
    (hle : π.ker ≤ π₀.ker) {L : ℕ} (hL : ColCommon a D L) {J : ℕ} (hJ : ∀ k, i k ≤ J)
    (hJ2 : 2 * J ≤ orderOf (π₀ c * π₀ b))
    (hn : Num a b c D (orderOf (π₀ c * π₀ b))) (hM : orderOf (π₀ c * π₀ b) ≤ orderOf (π c * π b))
    (hm9 : 10 ^ 9 ≤ orderOf (π₀ c * π₀ b)) (hm : 120 * 10 ^ 4 * (L + 1) ≤ orderOf (π₀ c * π₀ b))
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
    obtain ⟨S', s1, s2, s3⟩ := lin_tree A.ctx Li (by omega) R (fun t s => nb a b (F t.2 t.1) s)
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

end cyc

end ReflLow
