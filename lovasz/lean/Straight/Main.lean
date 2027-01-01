import Straight.Join

/-! Hamilton cycles for a symmetric system of points (`STRAIGHT.md`, section 4): an odd number of
points, and an even number `n ≥ 6` of hexagons on a point. -/

namespace Straight

universe u

open Finset HardCase
open Classical

set_option linter.unusedSectionVars false

variable {E Q : Type u} [Fintype E] [Fintype Q] {Z : Hexes E} {pt : E → Q} {n : ℕ} {cr : E → Prop}
  {Γ : Type*} [Group Γ] [MulAction Γ Q]

namespace Circles
variable (H : Circles Z pt n) (S : Symm Z pt cr n Γ)
include H

/-- Every point has a vertex. -/
lemma exists_pt [Nonempty E] (q : Q) : ∃ x, pt x = q := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have h1 : 0 < (univ.filter fun x => pt x = pt x₀).card :=
    card_pos.2 ⟨x₀, mem_filter.2 ⟨mem_univ _, rfl⟩⟩
  rw [H.fib, ← H.fib q] at h1
  obtain ⟨x, hx⟩ := card_pos.1 h1
  exact ⟨x, (mem_filter.1 hx).2⟩

include S in
/-- Symmetries are transitive on points. -/
lemma pretransitive : MulAction.IsPretransitive Γ Q := by
  refine ⟨fun p q => ?_⟩
  by_cases hE : Nonempty E
  · obtain ⟨x, hx, hcx⟩ : ∃ x, pt x = p ∧ cr x := by
      rcases S.kind with h | h
      · obtain ⟨x, hx⟩ := H.exists_pt p
        exact ⟨x, hx, h x⟩
      · obtain ⟨x, hx⟩ := H.exists_pt p
        have h1 : 0 < (univ.filter fun x => pt x = p).card :=
          card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
        rw [H.fib] at h1
        obtain ⟨y, hy⟩ := card_pos.1 (by rw [h p]; omega :
          0 < (univ.filter fun x => pt x = p ∧ cr x).card)
        exact ⟨y, (mem_filter.1 hy).2⟩
    obtain ⟨y, hy, hcy⟩ : ∃ x, pt x = q ∧ cr x := by
      rcases S.kind with h | h
      · obtain ⟨x, hx⟩ := H.exists_pt q
        exact ⟨x, hx, h x⟩
      · obtain ⟨x, hx⟩ := H.exists_pt q
        have h1 : 0 < (univ.filter fun x => pt x = q).card :=
          card_pos.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
        rw [H.fib] at h1
        obtain ⟨y, hy⟩ := card_pos.1 (by rw [h q]; omega :
          0 < (univ.filter fun x => pt x = q ∧ cr x).card)
        exact ⟨y, (mem_filter.1 hy).2⟩
    obtain ⟨γ, h1, -⟩ := S.trans x y (iff_of_true hcx hcy)
    exact ⟨γ, by rw [← hx, ← hy, h1]⟩
  · refine ⟨1, ?_⟩
    rw [one_smul]
    exact (H.con (fun r => r = p) (fun x => (hE ⟨x⟩).elim) p q rfl).symm

include S in
/-- **An odd number of points.** Some matchings of the hexagons leave one circle. -/
theorem oc_odd (hv : Odd (Fintype.card Q)) :
    ∃ st, Z.full.Inv st ∧ Z.full.OC (fun _ => False) st ∧ ∀ x, st x ≠ 2 := by
  have := H.pretransitive S
  by_cases hE : Nonempty E
  swap
  · exact ⟨fun _ => 0, fun x => (hE ⟨x⟩).elim, fun _ _ _ x => (hE ⟨x⟩).elim, fun x => (hE ⟨x⟩).elim⟩
  -- a spanning tree
  obtain ⟨S₀, hS₀, hcard, hcon⟩ := NormalLift.spanning_tree (Γ := Γ) hv (univ.image (tri Z pt))
    (fun t ht => by obtain ⟨x, -, rfl⟩ := mem_image.1 ht; exact H.tri_card x)
    (fun γ t ht => by
      obtain ⟨x, -, rfl⟩ := mem_image.1 ht
      obtain ⟨σ, hσ⟩ := S.act γ
      exact mem_image.2 ⟨σ x, mem_univ _, by rw [hσ]⟩)
    (fun R hR p q => H.con (fun r => R p r) (fun x hx => R.trans hx
      (hR _ (mem_image_of_mem _ (mem_univ x)) _ (by simp [tri]) _ (by simp [tri]))) p q (R.refl p))
  -- one vertex for every hexagon of the tree
  have hfl : ∀ t ∈ S₀, ∃ x, tri Z pt x = t := fun t ht => by
    obtain ⟨x, -, hx⟩ := mem_image.1 (hS₀ ht); exact ⟨x, hx⟩
  choose! fl hfl using hfl
  let T := S₀.image fl
  have hT : T.card = S₀.card := card_image_of_injOn fun s hs t ht h => by
    rw [← hfl s hs, ← hfl t ht, h]
  have hforest : IsForest (tri Z pt) T := by
    have h1 : classes (joinS (tri Z pt) (T : Set E)) = 1 := by
      have hne : Nonempty Q := Fintype.card_pos_iff.1 hv.pos
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, hne.map (Quotient.mk _)⟩
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      refine Quotient.sound (hcon _ (fun t ht p hp q hq => ?_) _ _)
      refine Relation.EqvGen.rel _ _ ⟨fl t, mem_coe.2 (mem_image_of_mem _ ht), ?_, ?_⟩ <;>
        rw [hfl t ht] <;> assumption
    rw [IsForest, h1, hT, Nat.card_eq_fintype_card, ← hcard]; ring
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) (x := pt) (y := fun x => pt (Z.α x))
    (z := fun x => pt (Z.β x)) (fun _ => rfl) T).2 hforest
  obtain ⟨R, hR1, hR2, hR3⟩ := Z.full.exists_reps T fun t _ => Z.full_Fr t
  have hRF : ∀ t ∈ R, Z.full.Fr t := fun t _ => Z.full_Fr t
  have htest : ∀ q : Q, Z.full.Test (fun _ => 0) 0 fun x => if pt x = q then 1 else 0 := by
    refine fun q => ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩
    · change (if pt (Z.τ x) = q then (1 : ZMod 2) else 0) + _ = _
      rw [H.pτ]; simp
    · simp only [Z.full_b, H.po]; simp
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  have hind : Z.full.Indep (fun _ => 0) R := by
    refine indep_of_matching (RingHom.id (ZMod 2)) hm (fl := id) (fun _ _ _ _ h => h)
      (fun q : Q => LinearMap.proj q) (fun u hu => funext hu)
      (fun q x => if pt x = q then 1 else 0) (fun _ => 0) htest (fun t _ q => ?_)
      (fun t _ q => ?_) (by rwa [image_id])
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub,
        RingHom.id_apply, id_eq, eq_comm (a := q)]
      rfl
    · simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub,
        RingHom.id_apply, id_eq, eq_comm (a := q)]
      rfl
  have hone := Sys.oc_on hRF hR3 hind (P := fun _ => False) fun f hτ hb hf x y _ _ => ?_
  · obtain ⟨st, h3, h4, h5⟩ := Sys.exists_state (fun _ _ h => h) (Sys.inv_on hRF) hone
    exact ⟨st, h3, h4, fun x => h5 x (Z.full_Fr x)⟩
  · have hb' : ∀ x, f (Z.o x) = f x := fun x => by rw [← Z.full_b]; exact hb x
    have hfib : ∀ x y, pt x = pt y → f x = f y := fun x y h =>
      H.circ f (pt y) (fun z _ => hτ z) (fun z _ => hb' z) x y h rfl
    let Rl : Setoid Q :=
      { r := fun p q => ∀ x y, pt x = p → pt y = q → f x = f y
        iseqv := by
          refine ⟨fun p x y hx hy => hfib x y (hx.trans hy.symm), fun h x y hx hy => (h y x hy hx).symm,
            fun {p q r} h h' x y hx hy => ?_⟩
          have : Nonempty E := ⟨x⟩
          obtain ⟨z, hz⟩ := H.exists_pt q
          exact (h x z hx hz).trans (h' z y hz hy) }
    refine hcon Rl (fun t ht p hp q hq => ?_) _ _ x y rfl rfl
    obtain ⟨r, hr, htr⟩ := hR2 (fl t) (mem_image_of_mem _ ht)
    have hc : ∀ z ∈ Z.full.hex r, f z = f r := by
      obtain ⟨k1, k2⟩ := hf r hr
      intro z hz
      have hbα := hb (Z.full.α r)
      have hbβ := hb (Z.full.β r)
      rw [Sys.bα (Z.full_Fr r)] at hbα
      rw [Sys.bβ (Z.full_Fr r)] at hbβ
      rcases Z.full.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact k1
      · exact k2
      · rw [hbα, k1]
      · rw [hbβ, k2]
      · exact hb r
    have hval : ∀ p ∈ t, ∃ z, pt z = p ∧ f z = f r := by
      intro p hp
      rw [← hfl t ht] at hp
      simp only [tri, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨_, rfl, hc _ htr⟩
      · exact ⟨_, rfl, hc _ (Sys.hex_α (Y := Z.full) (Z.full_Fr r) htr)⟩
      · exact ⟨_, rfl, hc _ (Sys.hex_β (Y := Z.full) (Z.full_Fr r) htr)⟩
    obtain ⟨z, hz, hz'⟩ := hval p hp
    obtain ⟨w, hw, hw'⟩ := hval q hq
    intro x y hx hy
    rw [hfib x z (hx.trans hz.symm), hfib y w (hy.trans hw.symm), hz', hw']

end Circles

namespace PS
variable (H : PS Z pt n) (S : Symm Z pt cr n Γ)
include H S

/-- **An even number of points, each on an even number `n ≥ 6` of hexagons.** The links of one point
are left out; some matchings of the free hexagons leave one circle. -/
theorem oc_even (hn : 6 ≤ n) (hne : Even n) (hv : Even (Fintype.card Q)) (P₀ : Q) :
    ∃ st, (H.good S.crα S.crβ P₀).sys.Inv st ∧
      (H.good S.crα S.crβ P₀).sys.OC (fun x => pt x = P₀) st ∧
      ∀ x, Z.Free (fun x => pt x = P₀) x → st x ≠ 2 := by
  obtain ⟨T, h1, h2⟩ := exists_treeS H S (P₀ := P₀) hn hne hv
  exact H.oc_of_tree _ h1 h2

end PS

/-- **Hamilton cycles in a cubic graph with a symmetric system of points**, if the number of points is
odd. Two points may have several common hexagons. -/
theorem Circles.cycle (H : Circles Z pt n) (S : Symm Z pt (fun _ => True) n Γ)
    (hv : Odd (Fintype.card Q)) (X : SimpleGraph E)
    (hτ : ∀ x, X.Adj x (Z.τ x)) (hα : ∀ x, X.Adj x (Z.α x)) (hβ : ∀ x, X.Adj x (Z.β x)) (v : E) :
    ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  obtain ⟨st, h1, h2, h3⟩ := H.oc_odd S hv
  exact Hexes.Good.ham (P := fun _ => False) _ h1 (fun x _ => h3 x) h2 X hτ hα hβ v

/-- **Hamilton cycles in a cubic graph with a symmetric system of points**, if every point is on an
even number `n ≥ 6` of hexagons, and two points are on at most one hexagon. -/
theorem PS.cycle (H : PS Z pt n) (S : Symm Z pt (fun _ => True) n Γ) (h6 : 6 ≤ n) (hne : Even n)
    (X : SimpleGraph E) (hτ : ∀ x, X.Adj x (Z.τ x)) (hα : ∀ x, X.Adj x (Z.α x))
    (hβ : ∀ x, X.Adj x (Z.β x)) (v : E) : ∃ p : X.Walk v v, p.IsHamiltonianCycle := by
  by_cases hv : Odd (Fintype.card Q)
  · exact H.toCircles.cycle S hv X hτ hα hβ v
  · obtain ⟨st, h1, h2, h3⟩ := H.oc_even S h6 hne (Nat.not_odd_iff_even.1 hv) (pt v)
    exact Hexes.Good.ham _ h1 h3 h2 X hτ hα hβ v

end Straight
