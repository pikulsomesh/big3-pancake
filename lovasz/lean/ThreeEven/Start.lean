import ThreeEven.Tree
import ThreeEven.Const
import Graphic.Main
import Straight.Join

/-! One circle if `D ∩ aDa = {1, r}` for a reflection `r` that commutes with `a` and `b`
(`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open Finset HardCase Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Straight (hexes3 hexes3_o)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- **One circle**, if the links of `D` are left out. -/
theorem circle_ref [Fintype G] (H : Pts a b c D) (I : Invs a b c) (I' : Invs a (a * b * a) c)
    (h' : a * (a * b * a) * a = a * b * a * a * (a * b * a)) {n : ℤ} (R : Ref a b c D n) {χ : G →* ℤˣ}
    (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1) (hz : (c * b) ^ (2 * n) = 1) (hn : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ st : G → Fin 3, (pat H I' h').sys.Inv st ∧ (pat H I' h').sys.OC (fun x => x ∈ D) st ∧
      ∀ x, (hexes3 I' h').Free (fun x => x ∈ D) x → st x ≠ 2 := by
  have W := pat H I' h'
  obtain ⟨S, hS, hcard⟩ := exists_tree H R I xa xb xc hz hn hv
  have hL : ∀ {g : G}, g ∉ D → lab a b c D n g ≠ ((1 : G) : G ⧸ D) := fun hg => lab_ne H R hg
  let fl : TT a b D → G := TT.fl
  have hfree : ∀ t, (hexes3 I' h').Free (fun x => x ∈ D) (fl t) := fun t => (free_iff H I' h').2 t.2
  have htv : ∀ t : TT a b D, tl c n t = {(⟨lab a b c D n t.1, hL (free_ne H).1⟩ : Ci D),
      ⟨lab a b c D n (t.1 * a), hL (free_ne H).2.1⟩, ⟨lab a b c D n (t.1 * b * a), hL (free_ne H).2.2⟩} := fun t => by
    ext A
    simp only [tl, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Subtype.ext_iff]
  have hm := (Graphic.isMatching_iff_isForest (𝕜 := ZMod 2) htv S).2 hS
  have hinj : Set.InjOn fl S := fun t _ t' _ h => TT.ext h
  have hFr : ∀ x ∈ S.image fl, W.sys.Fr x := fun x hx' => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hx'
    exact hfree t
  obtain ⟨T, hT1, hT2, hT3⟩ := W.sys.exists_reps (S.image fl) hFr
  have hTF : ∀ t ∈ T, W.sys.Fr t := fun t ht => hFr t (hT1 ht)
  have hsub : ∀ x y : ZMod 2, x - y = x + y := fun x y => CharTwo.sub_eq_add x y
  have eβ : ∀ x : G, lab a b c D n (x * (a * b * a)) = lab a b c D n (x * b * a) ∨
      ¬ W.sys.Fr x := fun x => by
    by_cases hF : W.sys.Fr x
    · left
      have h1 : ((1 : G) : G ⧸ D) ∉ tri a b D (x * b * a) := by
        rw [H.tri_a, H.tri_b]; exact (free_iff H I' h').1 hF
      rw [← lab_b H R h1, H.braid]; simp only [mul_assoc]
    · exact Or.inr hF
  -- the hexagons of the tree are independent
  have htest : ∀ k : Ci D, W.sys.Test (fun _ => 0) 0 (fun x => if lab a b c D n x = k.1 then 1 else 0) := fun k => by
    refine ⟨fun x => ?_, fun x => ?_, fun x _ => by simp⟩
    · change (if lab a b c D n (x * c) = k.1 then (1 : ZMod 2) else 0) + _ = _
      rw [lab_c H]; simp
    · change (if lab a b c D n ((hexes3 I' h').base (fun x => x ∈ D) (fun _ => True) x) = k.1 then
        (1 : ZMod 2) else 0) + _ = _
      rw [lab_base H I' h' R xb xc]; simp
  have hind : W.sys.Indep (fun _ => 0) T := by
    refine Straight.indep_of_matching (RingHom.id (ZMod 2)) hm hinj
      (fun k : Ci D => LinearMap.proj k) (fun u hu => funext hu)
      (fun k x => if lab a b c D n x = k.1 then 1 else 0) (fun _ => 0) htest
      (fun t _ k => ?_) (fun t _ k => ?_) hT1
    · have e1 : W.sys.α (fl t) = t.1 * a := rfl
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, Subtype.ext_iff, fl, eq_comm]
    · have e1 : W.sys.β (fl t) = t.1 * (a * b * a) := rfl
      have e2 := (eβ (fl t)).resolve_right (not_not.2 (hfree t))
      simp only [LinearMap.proj_apply, Graphic.edF, Pi.sub_apply, Pi.single_apply, hsub, RingHom.id_apply,
        e1, Subtype.ext_iff, fl, eq_comm] at e2 ⊢
      rw [e2]
  -- they connect all circles
  have hcl : classes (joinS (tl (a := a) (b := b) (D := D) c n) (S : Set (TT a b D))) = 1 := by
    rw [IsForest, Nat.card_eq_fintype_card] at hS; omega
  have hone := Straight.Sys.oc_on hTF hT3 hind (P := fun x => x ∈ D) fun f hτ hb hf x y hx' hy' => ?_
  · exact Straight.Sys.exists_state (Y := W.sys)
      (fun x (h : (hexes3 I' h').Free (fun x => x ∈ D) x) => h.1) (Straight.Sys.inv_on hTF) hone
  · have hsubs := (Nat.card_eq_one_iff_unique.1 hcl).1
    have hbag : ∀ x y, x ∉ D → lab a b c D n x = lab a b c D n y → f x = f y :=
      fun x y h1 h2 => const_lab H I' h' R hτ hb xb xc hz h2 h1
    let Rl : Setoid (Ci D) :=
      { r := fun A B => ∀ x y, x ∉ D → y ∉ D → lab a b c D n x = A.1 → lab a b c D n y = B.1 → f x = f y
        iseqv := by
          refine ⟨fun A x y h1 _ h3 h4 => hbag x y h1 (h3.trans h4.symm),
            fun h x y h1 h2 h3 h4 => (h y x h2 h1 h4 h3).symm, fun {A B C} h h1 x y h2 h3 h4 h5 => ?_⟩
          obtain ⟨z, hz, hz'⟩ : ∃ z, z ∉ D ∧ lab a b c D n z = B.1 := by
            by_cases h6 : ∃ q, Pr a b D B.1 q
            · obtain ⟨q, x, hx, h7, -⟩ := h6
              refine ⟨x * a, ?_, ?_⟩
              · have := xa_notMem H hx D.one_mem; rwa [mul_one] at this
              · rw [h7]; exact (lab_at H R xb xc hx).1
            · obtain ⟨z, hz⟩ := QuotientGroup.mk_surjective B.1
              have hz : ((z : G) : G ⧸ D) = B.1 := hz
              refine ⟨z, fun h8 => B.2 ?_, ?_⟩
              · rw [← hz]; exact mk_one H h8
              · rw [lab_out (by rw [hz]; exact h6), hz]
          exact (h x z h2 hz h4 hz').trans (h1 z y hz h3 hz' h5) }
    have hle : joinS (tl (a := a) (b := b) (D := D) c n) (S : Set (TT a b D)) ≤ Rl := by
      refine Setoid.eqvGen_le ?_
      rintro A B ⟨t, ht, hA, hB⟩
      -- `f` is constant on the hexagon of `t`
      obtain ⟨s, hs, hts⟩ := hT2 (fl t) (Finset.mem_image_of_mem _ ht)
      have hs' := hTF s hs
      have hc : ∀ z ∈ W.sys.hex s, f z = f s := by
        obtain ⟨k1, k2⟩ := hf s hs
        intro z hz
        have hbα := hb (W.sys.α s)
        have hbβ := hb (W.sys.β s)
        rw [Straight.Sys.bα hs'] at hbα
        rw [Straight.Sys.bβ hs'] at hbβ
        rcases W.sys.mem_hex.1 hz with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact k1
        · exact k2
        · rw [hbα, k1]
        · rw [hbβ, k2]
        · exact hb s
      have hF := hfree t
      have hval : ∀ C ∈ tl c n t, ∃ z, z ∉ D ∧ lab a b c D n z = C.1 ∧ f z = f s := by
        intro C hC
        rw [tl, mem_filter] at hC
        rcases hC.2 with h | h | h
        · exact ⟨fl t, hF.1, h.symm, hc _ hts⟩
        · exact ⟨fl t * a, hF.2.1, h.symm, hc _ (Straight.Sys.hex_α hs' hts)⟩
        · exact ⟨(hexes3 I' h').β (fl t), hF.2.2, ((eβ (fl t)).resolve_right (not_not.2 hF)).trans h.symm,
            hc _ (Straight.Sys.hex_β hs' hts)⟩
      obtain ⟨z, hz, hz1, hz2⟩ := hval A hA
      obtain ⟨w, hw, hw1, hw2⟩ := hval B hB
      intro x y h1 h2 h3 h4
      rw [hbag x z h1 (h3.trans hz1.symm), hbag y w h2 (h4.trans hw1.symm), hz2, hw2]
    exact hle (Quotient.exact (Subsingleton.elim (Quotient.mk _ (⟨_, hL hx'⟩ : Ci D))
      (Quotient.mk _ (⟨_, hL hy'⟩ : Ci D)))) x y hx' hy' rfl rfl

end ThreeEven
