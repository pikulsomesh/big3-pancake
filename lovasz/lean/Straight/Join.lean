import Straight.Vertex
import Graphic.Main
import NormalLift.Tree

/-! One circle from a tree of free hexagons (`STRAIGHT.md`, sections 2 and 3). -/

namespace Straight

universe u

open Finset HardCase
open Classical

set_option linter.unusedSectionVars false

/-! ### Independent vectors and independent hexagons -/

/-- Independent pairs of vectors whose coordinates are given by test functions. -/
lemma indep_of_matching {E : Type*} [Fintype E] {Y : Sys E} {χ : E → ZMod 2} {F : Type*} [Field F]
    (i : ZMod 2 →+* F) {U : Type*} [AddCommGroup U] [Module F U] {ι : Type*} {S : Finset ι}
    {a b : ι → U} (hm : Parity.IsMatching F a b S) {fl : ι → E} (hinj : Set.InjOn fl S)
    {K : Type*} (φ : K → U →ₗ[F] F) (hsep : ∀ u, (∀ k, φ k u = 0) → u = 0) (test : K → E → ZMod 2)
    (c : K → ZMod 2) (htest : ∀ k, Y.Test χ (c k) (test k))
    (ha : ∀ t ∈ S, ∀ k, φ k (a t) = i (test k (fl t) + test k (Y.α (fl t))))
    (hb : ∀ t ∈ S, ∀ k, φ k (b t) = i (test k (fl t) + test k (Y.β (fl t))))
    {R : Finset E} (hR : R ⊆ S.image fl) : Y.Indep χ R := by
  intro J J' hJ
  have hlin := Fintype.linearIndependent_iff.1 hm
    (Sum.elim (fun s => if fl s ∈ R then i (J (fl s)) else 0)
      (fun s => if fl s ∈ R then i (J' (fl s)) else 0)) ?_
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (hR ht)
    have h1 := hlin (Sum.inl ⟨s, hs⟩)
    have h2 := hlin (Sum.inr ⟨s, hs⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, ht, ite_true] at h1 h2
    exact ⟨(map_eq_zero i).1 h1, (map_eq_zero i).1 h2⟩
  · refine hsep _ fun k => ?_
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_coe_sort S (fun s => (if fl s ∈ R then i (J (fl s)) else 0) • a s),
      Finset.sum_coe_sort S (fun s => (if fl s ∈ R then i (J' (fl s)) else 0) • b s),
      ← sum_add_distrib, map_sum]
    have h1 : ∀ s ∈ S, φ k ((if fl s ∈ R then i (J (fl s)) else 0) • a s +
        (if fl s ∈ R then i (J' (fl s)) else 0) • b s) =
        if fl s ∈ R then i (J (fl s) * (test k (fl s) + test k (Y.α (fl s))) +
          J' (fl s) * (test k (fl s) + test k (Y.β (fl s)))) else 0 := by
      intro s hs
      rw [map_add, map_smul, map_smul, ha s hs k, hb s hs k]
      split_ifs <;> simp
    rw [sum_congr rfl h1, ← sum_filter]
    have h2 : R = (S.filter fun s => fl s ∈ R).image fl := by
      ext t
      rw [mem_image]
      constructor
      · intro ht
        obtain ⟨s, hs, rfl⟩ := mem_image.1 (hR ht)
        exact ⟨s, mem_filter.2 ⟨hs, ht⟩, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact (mem_filter.1 hs).2
    rw [← map_sum, ← map_zero i]
    congr 1
    rw [← hJ (c k) (test k) (htest k)]
    conv_rhs => rw [h2]
    rw [sum_image fun s hs t ht h => hinj (mem_filter.1 hs).1 (mem_filter.1 ht).1 h]

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ} {cr : E → Prop}

/-! ### The circles of the two pairings -/

section Circles
variable (H : PS Z pt n) {P₀ : Q} (W : Z.Good (fun x => pt x = P₀) cr)
include H

/-- The links of one point are left out. -/
lemma PS.good (crα : ∀ x, cr (Z.α x) ↔ cr x) (crβ : ∀ x, cr (Z.β x) ↔ cr x) (P₀ : Q) :
    Z.Good (fun x => pt x = P₀) cr where
  Pτ x h := (H.pτ x).trans h
  Po x h := (H.po x).trans h
  Pα x h h' := H.pα x (h'.trans h.symm)
  Pβ x h h' := H.pβ x (h'.trans h.symm)
  crα x := (crα x).2
  crβ x := (crβ x).2

/-- A function that is constant on links and on the pairs of `b` is constant on every point other
than `P₀`. -/
lemma PS.const_point {f : E → ZMod 2} (hτ : ∀ x, f (Z.τ x) = f x)
    (hb : ∀ x, f (Z.base (fun x => pt x = P₀) cr x) = f x) {x y : E} (hx : pt x ≠ P₀)
    (hxy : pt y = pt x) : f y = f x := by
  generalize hq : pt x = q at hx hxy
  have hout : ∀ z, pt z = q → pt (Z.α z) ≠ P₀ → pt (Z.β z) ≠ P₀ → f (Z.o z) = f z := by
    intro z hz h1 h2
    have := hb z
    rwa [Hexes.base_free (by rw [hz]; exact hx) h1 h2] at this
  by_cases h : ∃ x₀, pt x₀ = q ∧ pt (Z.α x₀) = P₀
  · obtain ⟨x₀, h1, h2⟩ := h
    have hz : ∀ z, pt z = q → z ≠ x₀ → z ≠ Z.o x₀ → f (Z.o z) = f z := by
      intro z hz n1 n2
      refine hout z hz (fun h => n1 (H.one _ _ (hz.trans h1.symm) (h.trans h2.symm))) fun h => n2 ?_
      rw [← H.one (Z.o z) x₀ ((H.po z).trans (hz.trans h1.symm)) ((H.pαo z).trans (h.trans h2.symm)),
        Z.oo]
    -- the two ends of the pair that is left out have the same value
    have key : f (Z.o x₀) = f x₀ := by
      by_contra hne
      let L := univ.filter fun z => pt z = q ∧ f z = f x₀
      have hL : ∀ z, z ∈ L ↔ pt z = q ∧ f z = f x₀ := fun z => by simp [L]
      have hx₀ : x₀ ∈ L := (hL _).2 ⟨h1, rfl⟩
      have e1 : ∑ x ∈ L, (1 : ZMod 2) = 0 := by
        rw [half (σ := Z.τ) (c := 0) (g := fun _ => 1) (fun z hz => ?_) (fun z _ => Z.ττ z)
          (fun z _ => Z.τ_ne z) fun z _ => by rw [add_zero], zero_mul]
        rw [hL] at hz ⊢; exact ⟨(H.pτ z).trans hz.1, (hτ z).trans hz.2⟩
      have e2 : ∑ x ∈ L.erase x₀, (1 : ZMod 2) = 0 := by
        rw [half (σ := Z.o) (c := 0) (g := fun _ => 1) (fun z hz' => ?_) (fun z _ => Z.oo z)
          (fun z _ => Z.o_ne z) fun z _ => by rw [add_zero], zero_mul]
        obtain ⟨n1, h3⟩ := mem_erase.1 hz'
        obtain ⟨h4, h5⟩ := (hL _).1 h3
        have n2 : z ≠ Z.o x₀ := fun h => hne (h ▸ h5)
        refine mem_erase.2 ⟨fun h => n2 (by rw [← h, Z.oo]), (hL _).2 ⟨(H.po z).trans h4, ?_⟩⟩
        rw [hz z h4 n1 n2, h5]
      rw [← add_sum_erase _ _ hx₀, e2, add_zero] at e1
      exact one_ne_zero e1
    refine (H.circ f q (fun z _ => hτ z) (fun z hz' => ?_) x y hq hxy).symm
    by_cases n1 : z = x₀
    · rw [n1]; exact key
    by_cases n2 : z = Z.o x₀
    · rw [n2, Z.oo]; exact key.symm
    exact hz z hz' n1 n2
  · push Not at h
    refine (H.circ f q (fun z _ => hτ z) (fun z hz => hout z hz (h z hz) fun h' => ?_) x y hq hxy).symm
    exact h (Z.o z) ((H.po z).trans hz) ((H.pαo z).trans h')

include W in
/-- At a neighbour of `P₀`, the pairing `b` leads to the other point of the hexagon. -/
lemma PS.base_pr {x : E} (h : pt (Z.α x) = P₀ ∨ pt (Z.β x) = P₀) :
    Pr Z pt P₀ (pt x) (pt (Z.base (fun x => pt x = P₀) cr x)) := by
  rcases h with h | h
  · refine ⟨Z.α x, h, by rw [Z.αα], ?_⟩
    by_cases hc : cr x
    · rw [W.base_α h hc]
    · rw [W.base_α' h hc, H.pβα]
  · refine Pr.symm H ⟨Z.β x, h, ?_, by rw [Z.ββ]⟩
    by_cases hc : cr x
    · rw [W.base_β h hc]
    · rw [W.base_β' h hc, H.pαβ']

include W in
/-- ... and it is constant on the two points of a pair. -/
lemma PS.const_pair {f : E → ZMod 2} (hτ : ∀ x, f (Z.τ x) = f x)
    (hb : ∀ x, f (Z.base (fun x => pt x = P₀) cr x) = f x) {x y : E}
    (hxy : Pr Z pt P₀ (pt x) (pt y)) : f y = f x := by
  obtain ⟨e, he, h1, h2⟩ := hxy
  have hα : pt (Z.α e) ≠ P₀ := fun h => H.pα e (h.trans he.symm)
  have h3 := H.base_pr W (x := Z.α e) (Or.inl (by rw [Z.αα]; exact he))
  have h4 : pt y = pt (Z.base (fun x => pt x = P₀) cr (Z.α e)) := by
    rw [h2]; exact Pr.unique H ⟨e, he, rfl, rfl⟩ h3
  rw [H.const_point hτ hb (x := Z.base (fun x => pt x = P₀) cr (Z.α e)) (y := y) (Pr.ne H (Pr.symm H h3)).2 h4,
    hb, H.const_point hτ hb (x := x) (y := Z.α e) (by rw [h1]; exact hα) h1.symm]

/-- The vertex of a vertex `x` off `P₀` does not change along links and the pairing `b`. -/
lemma PS.base_mem {A : VV Z pt P₀} (x : E) (W : Z.Good (fun x => pt x = P₀) cr) :
    pt (Z.base (fun x => pt x = P₀) cr x) ∈ A.1 ↔ pt x ∈ A.1 := by
  by_cases h1 : pt x = P₀
  · rw [Hexes.base_P (P := fun x => pt x = P₀) h1, H.po]
  by_cases h2 : pt (Z.α x) = P₀ ∨ pt (Z.β x) = P₀
  · have h3 := H.base_pr W h2
    constructor
    · intro h; rw [(mem_V H h).2, mem_cls]; exact Or.inr (h3.symm H)
    · intro h; rw [(mem_V H h).2, mem_cls]; exact Or.inr h3
  · rw [not_or] at h2
    rw [Hexes.base_free (P := fun x => pt x = P₀) h1 h2.1 h2.2, H.po]

/-- The vertices of a free hexagon, in order. -/
lemma PS.tv_eq (t : TT Z pt P₀) : ∃ h0 h1 h2, tv t = {vt (Z := Z) (pt := pt) (P₀ := P₀) (p := pt t.fl) h0,
    vt (p := pt (Z.α t.fl)) h1, vt (p := pt (Z.β t.fl)) h2} := by
  have h : ∀ p ∈ tri Z pt t.fl, p ≠ P₀ := fun p hp h' => t.out (h' ▸ hp)
  refine ⟨h _ (by simp [tri]), h _ (by simp [tri]), h _ (by simp [tri]), ?_⟩
  ext A
  simp only [tv, tri, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, exists_eq_or_imp,
    exists_eq_left]
  have key : ∀ (p : Q) (hp : p ≠ P₀), p ∈ A.1 ↔ A = vt (Z := Z) (pt := pt) hp := fun p hp =>
    ⟨fun h' => V_eq H h' (mem_vt hp), fun h' => h' ▸ mem_vt hp⟩
  rw [key _ (h _ (by simp [tri])), key _ (h (pt (Z.α t.fl)) (by simp [tri])),
    key _ (h (pt (Z.β t.fl)) (by simp [tri]))]

/-- **From independent hexagons to one circle.** If free hexagons are independent and connect all
vertices, some matchings of all free hexagons leave one circle off `P₀`. -/
theorem PS.oc_of_indep (W : Z.Good (fun x => pt x = P₀) cr) {χ : E → ZMod 2}
    {S : Finset (TT Z pt P₀)} (hcl : classes (joinS tv (S : Set (TT Z pt P₀))) = 1)
    (hind : ∀ R : Finset E, R ⊆ S.image TT.fl → W.sys.Indep χ R) :
    ∃ st, W.sys.Inv st ∧ W.sys.OC (fun x => pt x = P₀) st ∧
      ∀ x, Z.Free (fun x => pt x = P₀) x → st x ≠ 2 := by
  choose h0 h1 h2 htv using fun t => H.tv_eq (P₀ := P₀) t
  have hFr : ∀ t ∈ S.image TT.fl, W.sys.Fr t := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := mem_image.1 ht
    exact ⟨h0 s, h1 s, h2 s⟩
  obtain ⟨R, hR1, hR2, hR3⟩ := W.sys.exists_reps (S.image TT.fl) hFr
  have hRF : ∀ t ∈ R, W.sys.Fr t := fun t ht => hFr t (hR1 ht)
  have hP : ∀ x, W.sys.Fr x → ¬ pt x = P₀ := fun x h => h.1
  have hone := Sys.oc_on hRF hR3 (hind R hR1) (P := fun x => pt x = P₀) fun f hτ hb hf x y hx hy => ?_
  · obtain ⟨st, h3, h4, h5⟩ := Sys.exists_state hP (Sys.inv_on hRF) hone
    exact ⟨st, h3, h4, h5⟩
  · -- the hexagons connect all vertices
    have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
    let Rl : Setoid (VV Z pt P₀) :=
      { r := fun A B => ∀ x y, pt x ∈ A.1 → pt y ∈ B.1 → f x = f y
        iseqv := by
          have hself : ∀ (A : VV Z pt P₀) x y, pt x ∈ A.1 → pt y ∈ A.1 → f x = f y := by
            intro A x y hx hy
            have h3 := mem_V H hx
            rw [h3.2, mem_cls] at hy
            rcases hy with h4 | h4
            · exact (H.const_point hτ hb h3.1 h4).symm
            · exact (H.const_pair W hτ hb h4).symm
          refine ⟨hself, fun h x y hx hy => (h y x hy hx).symm, fun {A B C} h h' x y hx hy => ?_⟩
          obtain ⟨p, hp⟩ := V_nonempty B
          obtain ⟨z, rfl⟩ : ∃ z, pt z = p := by
            have h3 := H.fib p
            have h4 := H.fib (pt x)
            have h5 : 0 < (univ.filter fun z => pt z = pt x).card :=
              card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
            obtain ⟨z, hz⟩ := card_pos.1 (by rw [h3, ← h4]; exact h5 :
              0 < (univ.filter fun z => pt z = p).card)
            exact ⟨z, (mem_filter.1 hz).2⟩
          exact (h x z hx hp).trans (h' z y hp hy) }
    have hle : joinS tv (S : Set (TT Z pt P₀)) ≤ Rl := by
      refine Setoid.eqvGen_le ?_
      rintro A B ⟨t, ht, hA, hB⟩
      -- `f` is constant on the hexagon of `t`
      obtain ⟨r, hr, htr⟩ := hR2 t.fl (mem_image_of_mem _ ht)
      have hr' := hRF r hr
      have hc : ∀ z ∈ W.sys.hex r, f z = f r := by
        obtain ⟨k1, k2⟩ := hf r hr
        intro z hz
        have hbα := hb (W.sys.α r)
        have hbβ := hb (W.sys.β r)
        change f (W.sys.b (W.sys.α r)) = _ at hbα
        change f (W.sys.b (W.sys.β r)) = _ at hbβ
        rw [Sys.bα hr'] at hbα
        rw [Sys.bβ hr'] at hbβ
        rcases W.sys.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact k1
        · exact k2
        · rw [hbα, k1]
        · rw [hbβ, k2]
        · exact hb r
      have hval : ∀ C ∈ tv t, ∃ z, pt z ∈ C.1 ∧ f z = f r := by
        intro C hC
        rw [htv t] at hC
        have m1 : t.fl ∈ W.sys.hex r := htr
        simp only [mem_insert, mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact ⟨t.fl, mem_vt _, hc _ m1⟩
        · exact ⟨Z.α t.fl, mem_vt _, hc _ (Sys.hex_α hr' m1)⟩
        · exact ⟨Z.β t.fl, mem_vt _, hc _ (Sys.hex_β hr' m1)⟩
      obtain ⟨z, hz, hz'⟩ := hval A hA
      obtain ⟨w, hw, hw'⟩ := hval B hB
      intro x y hx hy
      have hself := Rl.refl A x z hx hz
      have hself' := Rl.refl B y w hy hw
      rw [hself, hself', hz', hw']
    exact hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ (vt (Z := Z) (pt := pt) hx))
      (Quotient.mk _ (vt (Z := Z) (pt := pt) hy)))) x y (mem_vt hx) (mem_vt hy)

omit H in
/-- The coordinates of a unit vector, by points. -/
lemma single_vt (H : PS Z pt n) {F : Type*} [Field F] (A : VV Z pt P₀) (p : Q) (hp : p ≠ P₀) :
    (Pi.single (vt (Z := Z) (pt := pt) hp) 1 : VV Z pt P₀ → F) A = if p ∈ A.1 then 1 else 0 := by
  rw [Pi.single_apply]
  have : A = vt (Z := Z) (pt := pt) hp ↔ p ∈ A.1 :=
    ⟨fun h' => h' ▸ mem_vt hp, fun h' => V_eq H h' (mem_vt hp)⟩
  simp only [this]

/-- The points of a vertex give a test function. -/
lemma PS.test_V (W : Z.Good (fun x => pt x = P₀) cr) (χ : E → ZMod 2) (A : VV Z pt P₀) :
    W.sys.Test χ 0 fun x => if pt x ∈ A.1 then 1 else 0 := by
  refine ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩
  · change (if pt (Z.τ x) ∈ A.1 then (1 : ZMod 2) else 0) + _ = _
    rw [H.pτ]; simp
  · change (if pt (Z.base (fun x => pt x = P₀) cr x) ∈ A.1 then (1 : ZMod 2) else 0) + _ = _
    simp only [H.base_mem x W]; simp

/-- **From a tree to one circle.** A spanning tree of free hexagons gives matchings of all free
hexagons with one circle off `P₀`. -/
theorem PS.oc_of_tree (W : Z.Good (fun x => pt x = P₀) cr) {S : Finset (TT Z pt P₀)}
    (hS : IsForest tv S) (hcard : 2 * S.card + 1 = Fintype.card (VV Z pt P₀)) :
    ∃ st, W.sys.Inv st ∧ W.sys.OC (fun x => pt x = P₀) st ∧
      ∀ x, Z.Free (fun x => pt x = P₀) x → st x ≠ 2 := by
  choose h0 h1 h2 htv using fun t => H.tv_eq (P₀ := P₀) t
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) htv S).2 hS
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  refine H.oc_of_indep W (χ := fun _ => 0) (S := S) ?_ fun R hR => ?_
  · rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
  · refine indep_of_matching (RingHom.id (ZMod 2)) hm (fun _ _ _ _ h => TT.ext h)
      (fun A : VV Z pt P₀ => LinearMap.proj A) (fun u hu => funext hu)
      (fun A x => if pt x ∈ A.1 then 1 else 0) (fun _ => 0) (H.test_V W _) (fun t _ A => ?_)
      (fun t _ A => ?_) hR
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, single_vt H, hsub, RingHom.id_apply]
      rfl
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, single_vt H, hsub, RingHom.id_apply]
      rfl

end Circles

end Straight
