import ReflSmall.Main
import ThreeEven.Lab

/-! The tree of free hexagons on the circles of `Lab.lean`. The two circles over a pair of neighbours of `D` are
exchanged by right multiplication by the reflection, so the tree theorem of `EvenSmall` applies. -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open Finset HardCase Explode EvenOverlap
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- The names of the circles: all points except `D`. -/
abbrev Ci (D : Subgroup G) : Type u := {p : G ⧸ D // p ≠ ((1 : G) : G ⧸ D)}

section
variable (H : Pts a b c D) {n : ℤ} (R : Ref a b c D n) [Fintype G]

/-- The circles of a free hexagon. -/
noncomputable def tl (c : G) (n : ℤ) (t : TT a b D) : Finset (Ci D) :=
  univ.filter fun p => p.1 = lab a b c D n t.1 ∨ p.1 = lab a b c D n (t.1 * a) ∨
    p.1 = lab a b c D n (t.1 * b * a)

include H

lemma mem_prt (hK : BNorm a b D) {p : G ⧸ D} (W : VV a b D) : prt a b D p ∈ W.1 ↔ p ∈ W.1 := by
  by_cases h : ∃ q, Pr a b D p q
  · obtain ⟨q, h⟩ := h
    rw [prt_pr H hK h]
    exact ⟨fun h1 => Pr.mem_V H hK (h.symm H) h1, fun h1 => Pr.mem_V H hK h h1⟩
  · rw [prt_no h]

lemma mem_lab (hK : BNorm a b D) {g : G} (W : VV a b D) : lab a b c D n g ∈ W.1 ↔ (g : G ⧸ D) ∈ W.1 := by
  unfold lab
  split_ifs
  exacts [mem_prt H hK W, Iff.rfl]

lemma vt_iff (hK : BNorm a b D) {p : G ⧸ D} (hp : p ≠ ((1 : G) : G ⧸ D)) (W : VV a b D) :
    vt (a := a) (b := b) hp = W ↔ p ∈ W.1 :=
  ⟨fun h => h ▸ mem_vt hp, fun h => V_eq H hK (mem_vt hp) h⟩

lemma free_ne {t : TT a b D} : t.1 ∉ D ∧ t.1 * a ∉ D ∧ t.1 * b * a ∉ D := by
  have h := t.2
  rw [one_mem_tri H] at h
  push Not at h
  exact h

include R

/-- **The circles are a double cover of the vertices.** -/
lemma dbl {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1) (hz : (c * b) ^ (2 * n) = 1) :
    Dbl (tv (a := a) (b := b) (D := D)) ww (tl c n) (fun p => vt p.2)
      (fun p => ⟨prt a b D p.1, prt_ne H (R.bnorm H) p.2⟩) (par H R) := by
  have hK := R.bnorm H
  have hL : ∀ {g : G}, g ∉ D → lab a b c D n g ≠ ((1 : G) : G ⧸ D) := fun hg => lab_ne H R hg
  refine ⟨fun t => ?_, fun t => ?_, fun W => ?_, fun x y h1 h => ?_, fun x y h1 h => ?_, fun x => ?_, ?_, fun t => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := free_ne H (t := t)
    ext W
    simp only [tv, tl, mem_filter, mem_univ, true_and, mem_image, tri, mem_insert, mem_singleton,
      exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h | h | h)
      · exact ⟨⟨_, hL h1⟩, Or.inl rfl, (vt_iff H hK _ _).2 ((mem_lab H hK W).2 h)⟩
      · exact ⟨⟨_, hL h2⟩, Or.inr (Or.inl rfl), (vt_iff H hK _ _).2 ((mem_lab H hK W).2 h)⟩
      · exact ⟨⟨_, hL h3⟩, Or.inr (Or.inr rfl), (vt_iff H hK _ _).2 ((mem_lab H hK W).2 h)⟩
    · rintro ⟨p, hp, h⟩
      rw [vt_iff H hK] at h
      rcases hp with hp | hp | hp <;> rw [hp, mem_lab H hK] at h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  · have h1 : (tl (a := a) (b := b) c n t).image Subtype.val ⊆ {lab a b c D n t.1, lab a b c D n (t.1 * a),
        lab a b c D n (t.1 * b * a)} := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      simpa only [mem_insert, mem_singleton] using (mem_filter.1 hq).2
    rw [← card_image_of_injective _ Subtype.val_injective]
    exact (card_le_card h1).trans card_le_three
  · obtain ⟨p, hp⟩ := V_nonempty H hK W
    exact ⟨⟨p, (mem_V H hK hp).1⟩, (vt_iff H hK _ _).2 hp⟩
  · have h2 : x.1 ∈ (vt (a := a) (b := b) x.2).1 := mem_vt _
    have h3 : y.1 ∈ (vt (a := a) (b := b) x.2).1 := by
      have h : vt (a := a) (b := b) x.2 = vt y.2 := h
      rw [h]; exact mem_vt _
    exact Subtype.ext (card_le_one.1 (le_of_eq h1) _ h3 _ h2)
  · have h1 : ww (vt (a := a) (b := b) x.2) = 2 := h1
    have h2 : x.1 ∈ (vt (a := a) (b := b) x.2).1 := mem_vt _
    have h3 : y.1 ∈ (vt (a := a) (b := b) x.2).1 := by
      have h : vt (a := a) (b := b) x.2 = vt y.2 := h
      rw [h]; exact mem_vt _
    obtain ⟨q, hq⟩ : ∃ q, Pr a b D x.1 q := by
      rcases V_cases H hK (vt (a := a) (b := b) x.2) with h4 | h4
      · omega
      · exact h4.2 _ h2
    have h4 := prt_pr H hK hq
    refine ⟨fun h5 => (hq.ne H).1 ?_, ?_⟩
    · exact (congrArg Subtype.val h5).symm.trans h4
    · rcases mem_cls.1 h3 with h5 | h5
      · exact Or.inl (Subtype.ext h5)
      · exact Or.inr (Subtype.ext (prt_pr H hK h5).symm)
  · exact (vt_iff H hK _ _).2 ((mem_prt H hK _).2 (mem_vt x.2))
  · intro t t' h
    exact TT.ext (mul_right_cancel (congrArg TT.fl h))
  · have t1 := t.2
    have t2 : ((1 : G) : G ⧸ D) ∉ tri a b D (t.1 * a) := by rw [H.tri_a]; exact t1
    have t3 : ((1 : G) : G ⧸ D) ∉ tri a b D (t.1 * b * a) := by rw [H.tri_a, H.tri_b]; exact t1
    have e1 : t.1 * ((c * b) ^ n * b) * a = t.1 * a * ((c * b) ^ n * b) := by
      have h1 : (c * b) ^ n * b * a = a * (b * (c * b) ^ n) := by
        rw [← R.cen]; simp only [← mul_assoc, H.a2, one_mul]
      have h2 : b * (c * b) ^ n = (c * b) ^ n * b := by
        rw [bs H]
        congr 1
        rw [two_mul, zpow_add] at hz
        rw [zpow_neg]; exact inv_eq_of_mul_eq_one_left hz
      rw [mul_assoc t.1, h1, h2, ← mul_assoc]
    have e2 : t.1 * ((c * b) ^ n * b) * b * a = t.1 * b * a * ((c * b) ^ n * b) := by
      have := r_ba H R
      calc _ = t.1 * ((c * b) ^ n * b * b * a) := by simp only [mul_assoc]
        _ = _ := by rw [this]; simp only [mul_assoc]
    have r1 := lab_r H R xb xc t1
    have r2 := lab_r H R xb xc t2
    have r3 := lab_r H R xb xc t3
    ext p
    simp only [tl, par, mem_filter, mem_univ, true_and, mem_image, e1, e2, r1, r2, r3]
    constructor
    · intro h
      refine ⟨⟨prt a b D p.1, prt_ne H hK p.2⟩, ?_, Subtype.ext (prt_prt H hK _)⟩
      rcases h with h | h | h <;> simp only [h, prt_prt H hK, true_or, or_true]
    · rintro ⟨q, hq, rfl⟩
      rcases hq with h | h | h <;> simp only [h, true_or, or_true]

/-- **The tree**, for `n ≥ 5`. -/
theorem exists_tree_five (I : Invs a b c) {χ : G →* ℤˣ} (xb : χ b = -1) (xc : χ c = -1)
    (hz : (c * b) ^ (2 * n) = 1) (hn : 5 ≤ n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest (tl c n) S ∧ 2 * S.card + 1 = Fintype.card (Ci D) := by
  have hK := R.bnorm H
  have hd := R.degree H
  have hv' := EvenSmall.far_ge H I R hv
  have S := EvenSmall.toSysD H hK hd (by omega) (by omega)
  have E := dbl H R xb xc hz
  refine EvenSmall.exists_forest E S ?_
  have h1 := sum_ww H hK
  rw [E.card S.w12]
  obtain ⟨j, hj⟩ := hv
  exact ⟨j - 1, by omega⟩

/-- **The tree**, for `n ≥ 2`. -/
theorem exists_tree (I : Invs a b c) {χ : G →* ℤˣ} (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
    (hz : (c * b) ^ (2 * n) = 1) (hn : 2 ≤ n) (hv : Even (Nat.card (G ⧸ D))) :
    ∃ S : Finset (TT a b D), IsForest (tl c n) S ∧ 2 * S.card + 1 = Fintype.card (Ci D) := by
  rcases lt_or_ge n 5 with h5 | h5
  swap
  · exact exists_tree_five H R I xb xc hz h5 hv
  have hK := R.bnorm H
  have hd := R.degree H
  have hv' := EvenSmall.far_ge H I R hv
  have E := dbl H R xb xc hz
  have hkt : ∀ t, tri a b D (par H R t).1 = tri a b D t.1 := fun t => by
    refine EvenFour.tri_K H hK ?_ ((R.ref n).2 (by simp)) t.1
    exact D.mul_mem (D.zpow_mem (D.mul_mem H.c_mem H.b_mem) _) H.b_mem
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · -- four neighbours
    have F : EvenFour.Four a b c D := by
      refine ⟨H, hK, fun g => ?_, by rw [hd]; rfl⟩
      have e : (c * b) ^ (2 : ℤ) * b = c * b * c := by
        rw [zpow_ofNat, pow_two]; simp only [mul_assoc, H.b2, mul_one]
      have h1 : a * (c * b * c) * a ∈ D := by
        have := (R.ref 2).2 (by norm_num); rwa [e] at this
      have h2 := EvenFour.tri_K H hK (D.mul_mem (D.mul_mem H.c_mem H.b_mem) H.c_mem) h1 (g * c)
      rw [← h2, show g * c * (c * b * c) = g * b * c by
        simp only [mul_assoc]; rw [← mul_assoc c c, H.c2, one_mul]]
    exact EvenFour.tree_even F E hkt hv
  · -- six neighbours
    have h1 : EvenSix.One a b D := ReflSmall.one_of_adj H fun p q hpq =>
      EvenEight.one_of_ref H I xa xb xc (n := 3) (by norm_num) R ReflSmall.rs6_ok ReflSmall.ks6_ok
        (by rw [hd] at hv'; omega) p q hpq
    exact EvenSix.tree_six H hK (by rw [hd]; rfl) h1 E hkt hv
  · -- eight neighbours
    have h8 : (nbrs a D).ncard = 2 * 4 := by rw [hd]; rfl
    have hT : EvenEight.Two a b D := fun p q hpq =>
      (EvenEight.one_of_ref H I xa xb xc (n := 4) (by norm_num) R EvenEight.rs8_ok EvenEight.ks8_ok
        (by rw [hd] at hv'; omega) p q hpq).trans (by norm_num)
    have S := EvenEight.toSysE H hK h8 ⟨EvenEight.cr_points H hK h8 hT, Or.inl hT⟩ (by omega)
    refine EvenEight.exists_forest E S ?_
    have h1 := sum_ww H hK
    rw [E.card S.w12]
    obtain ⟨j, hj⟩ := hv
    exact ⟨j - 1, by omega⟩

end

end ThreeEven
