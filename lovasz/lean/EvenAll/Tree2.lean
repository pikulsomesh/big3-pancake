import EvenAll.Tree

/-! The tree when `D ∩ aDa` has even order, if `|bc|/|D ∩ aDa|` is even or if at least 210 points
are not neighbours of `D`. -/

namespace EvenAll

universe u

open Finset HardCase TheoremD Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

section
variable (H : Pts a b c D) (I : Invs a b c)
include H I

/-- left multiplication by an element of `D` on cycles -/
noncomputable def lcy {x : G} (hx : x ∈ D) (C : Cy a b c D) : Cy a b c D :=
  C.lift (fun g => cy a b c D (x * g)) fun _ _ p _ => cy_eq.2 (D_reach H I hx ⟨p⟩)

lemma lcy_cy {x : G} (hx : x ∈ D) (g : G) : lcy H I hx (cy a b c D g) = cy a b c D (x * g) := rfl

omit I in
/-- left multiplication by an element of `D` on hexagons -/
def lfl {x : G} (hx : x ∈ D) (t : TT a b D) : TT a b D :=
  ⟨x * t.1, by rw [one_mem_tri_mul H hx]; exact t.2⟩

lemma lcy_inv {x : G} (hx : x ∈ D) (C : Cy a b c D) : lcy H I (D.inv_mem hx) (lcy H I hx C) = C := by
  induction C using SimpleGraph.ConnectedComponent.ind with | _ g
  change cy a b c D (x⁻¹ * (x * g)) = cy a b c D g
  rw [inv_mul_cancel_left]

omit I [Fintype G] in
lemma lfl_inv {x : G} (hx : x ∈ D) (t : TT a b D) : lfl H hx (lfl H (D.inv_mem hx) t) = t :=
  TT.ext (mul_inv_cancel_left x t.1)

end

section
variable (H : Pts a b c D) (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) {k : ℕ}
  (R : Rots a b c D k) (he : Even (orderOf ((c * b) ^ k)))
include H I R

/-- For `k` even, the left multiplication by `(cb)^(k/2)` is a square root of the exchange. -/
lemma root (hk : Even k) :
    Root (pcy H R) (tcy (c := c)) (kcy H I R)
      (lcy H I (D.pow_mem (D.mul_mem H.c_mem H.b_mem) (k / 2)))
      (lfl H (D.pow_mem (D.mul_mem H.c_mem H.b_mem) (k / 2))) := by
  have hx := D.pow_mem (D.mul_mem H.c_mem H.b_mem) (k / 2)
  have hK := bnorm H R
  refine ⟨fun C C' h => ?_, fun t => ⟨lfl H (D.inv_mem hx) t, lfl_inv H hx t⟩, fun t => ?_,
    fun C => ?_, fun C C' => ?_⟩
  · rw [← lcy_inv H I hx C, h, lcy_inv]
  · simp only [tcy, lfl, image_insert, image_singleton, lcy_cy, mul_assoc]
  · induction C using SimpleGraph.ConnectedComponent.ind with | _ g
    change cy a b c D ((c * b) ^ (k / 2) * ((c * b) ^ (k / 2) * g)) = cy a b c D ((c * b) ^ k * g)
    rw [← mul_assoc, ← pow_add]
    congr 3
    obtain ⟨j, rfl⟩ := hk
    omega
  · induction C using SimpleGraph.ConnectedComponent.ind with | _ g
    induction C' using SimpleGraph.ConnectedComponent.ind with | _ g'
    exact vv_mul H hK hx g g'

include xb xc he

/-- **The tree**, for `D ∩ aDa` of even order, if `k` is even or there are at least `d + 211`
points. -/
theorem exists_tree_all {n : ℕ} (hd : (nbrs a D).ncard = 2 * n) (hn : 84000 ≤ n)
    (hv : Even (Nat.card (G ⧸ D))) (hcase : Even k ∨ 2 * n + 211 ≤ Nat.card (G ⧸ D)) :
    ∃ S : Finset (TT a b D), IsForest (tcy (c := c)) S ∧ 2 * S.card + 1 = Fintype.card (Cy a b c D) := by
  have hK := bnorm H R
  have E := dbl H I xb xc R he
  have S := toSysX H hK hd (by omega)
  have h1 := sum_ww H hK
  have hw := S.w12
  have hsheet : ∀ A : Finset (Cy a b c D), 100 * (out (pcy H R) A).card < n →
      100 * (out (pcy H R) Aᶜ).card < n → FaceSmall.unit a D * (100 * n) ≤ cutc tcy A := by
    intro A h2 h3
    rcases hcase with hk | hk
    · refine sheet_root E hw (root H I R hk) ?_ (fun B h4 h5 => cut₄ H hK hd hn B h4 h5) A h2 h3
      rw [E.card hw]; exact S.tot
    · refine sheet_outer E S A h2 h3 ?_
      have h4 := card_V H hK hd
      have h5 := sum_two H hK hd
      have h6 := card_filter_add_card_filter_not (s := (univ : Finset (VV a b D)))
        (fun A => ww A = 1)
      have h7 : (univ.filter fun A : VV a b D => ¬ ww A = 1) =
          univ.filter fun A : VV a b D => ww A = 2 := by
        ext A; simp only [mem_filter, mem_univ, true_and]
        rcases hw A with h | h <;> simp [h]
      rw [h7, card_univ] at h6
      omega
  refine SysY.exists_forest (toSysY' E S (cut₂ H hK hd (by omega)) hsheet) ?_
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

end

end EvenAll
