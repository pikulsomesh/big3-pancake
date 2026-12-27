import EvenChain.Cyc
import EvenChain.Parity
import Dense.RingClean

/-! After some joins of three cycles each, every point but a few is alone in its class, and every
class contains such a point. -/

namespace EvenChain

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains SmallTurns
open Dense (Pure Od Uc Rx Ord Fat Cy cy fre cy_iff us us_cases Mg choose_long)
open TheoremD hiding Good Good.const Good.connected
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c r : G} {D : Subgroup G} {χ : G →* ℤˣ} {g : ZMod 3 → G} {y n : ℕ}

/-- The points of the curve and of the bands. -/
noncomputable def T0 (a b c : G) (D : Subgroup G) (g : ZMod 3 → G) (y : ℕ) : Finset (G ⧸ D) :=
  Finset.univ.image (fun k : ZMod 3 => (g k : G ⧸ D)) ∪
    (Finset.univ : Finset (ZMod 3 × Fin y × Bool)).image
      (fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D))

lemma T0_card : (T0 a b c D g y).card ≤ 6 * y + 3 := by
  unfold T0
  refine (Finset.card_union_le _ _).trans ?_
  have h2 := Finset.card_image_le (s := Finset.univ) (f := fun k : ZMod 3 => (g k : G ⧸ D))
  have h3 := Finset.card_image_le (s := (Finset.univ : Finset (ZMod 3 × Fin y × Bool)))
    (f := fun w => ((Uc a b c g w.1 w.2.1 w.2.2 : G) : G ⧸ D))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    at h2 h3
  omega

lemma T0_g (k : ZMod 3) : (g k : G ⧸ D) ∈ T0 a b c D g y :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))

lemma T0_ord {p : G ⧸ D} (h : p ∉ T0 a b c D g y) : Ord a b c D g y p :=
  ⟨fun k e => h (e ▸ T0_g k), fun k j s _ hj e => h (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(k, ⟨j, hj⟩, s), Finset.mem_univ _, e.symm⟩))⟩

section
variable (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1) (xc : χ c = -1)
  (R : Rg a b c D χ r n g y) [Finite G]
include H xa xb xc R

/-- A hexagon without a point of the curve is not used. -/
lemma fre_of {e : G} (h1 : ∀ k, ¬ On a b D (g k : G ⧸ D) (hx a b e)) : fre a b c g y e := by
  refine untouched3 H R.B (fun k h => h1 k ?_) (fun k j _ _ h => h1 k ?_)
  · rw [h]; exact on3 H xb xc R.B k
  · rw [h]; exact onP3 H xb xc R.B k j

/-- Different hexagons at a point with close numbers have different other points. -/
lemma far_inj {u : G} {l l' : ℕ} (hl : l + y ≤ n) (hl' : l' + y ≤ n)
    (ml : l + n + y ≤ orderOf (c * b)) (ml' : l' + n + y ≤ orderOf (c * b)) {t t' : Bool}
    (h : ((nb a b (u * (c * b) ^ l) t : G) : G ⧸ D) = nb a b (u * (c * b) ^ l') t') : l = l' := by
  have t1' := R.y2
  cases t <;> cases t'
  · exact R.E.num H xb xc (by omega) (by omega) _ h
  · have := R.E.flip H xb xc (by omega) (by omega) h; omega
  · have := R.E.flip H xb xc (by omega) (by omega) h.symm; omega
  · exact R.E.num H xb xc (by omega) (by omega) _ h

include I

lemma us_run (i : Option (ZMod 3 × Fin y × Bool)) {l : ℕ} (h1 : y < l) (h2 : l + y ≤ n)
    (h3 : l + n + y ≤ orderOf (c * b)) :
    Rx a b c g y (us a b c g y i) (us a b c g y i * (c * b) ^ l) := by
  rcases us_cases (a := a) (b := b) (c := c) (g := g) i with h | ⟨k, j, s, h0, hj, hf, h⟩ <;> rw [h]
  · exact curve_run H I xa xb xc R h1 (by omega)
  · exact run_fat H I xa xb xc R h0 hj hf h2 h3

lemma us_fre (i : Option (ZMod 3 × Fin y × Bool)) {l : ℕ} (h1 : y < l)
    (h2 : l + y < orderOf (c * b))
    (h3 : ∀ t, ((nb a b (us a b c g y i * (c * b) ^ l) t : G) : G ⧸ D) ∉ T0 a b c D g y) :
    fre a b c g y (us a b c g y i * (c * b) ^ l) := by
  have key : ∀ k, (g k : G ⧸ D) ≠ us a b c g y i →
      ¬ On a b D (g k : G ⧸ D) (hx a b (us a b c g y i * (c * b) ^ l)) := by
    rintro k hk ⟨x, e1, e2⟩
    rcases hx_pts H e1 with e | ⟨s, e⟩
    · refine hk ?_
      rw [← e2]
      rcases e with rfl | rfl
      exacts [p_pow H _ _, by rw [H.pb, p_pow H]]
    · refine h3 s ?_
      rw [← e, e2]; exact T0_g k
  rcases us_cases (a := a) (b := b) (c := c) (g := g) i with h | ⟨k, j, s, h0, hj, hf, h⟩
  · rw [h] at key ⊢
    have hP : ∀ k j, j ≤ y → hx a b (g 0 * (c * b) ^ l) ≠ hx a b (g k * (c * b) ^ j) := by
      intro k j hj e
      by_cases hk : k = 0
      · subst hk
        have := hx_num H xb xc (by omega) (by omega) e
        omega
      · refine key k (fun e' => hk (R.B.inj _ _ e')) ?_
        rw [e]; exact onP3 H xb xc R.B k j
    refine untouched3 H R.B (fun k e => ?_) (fun k j _ hj e => ?_)
    · rw [hk_eq H] at e
      exact hP k _ (by have := R.y2; omega) e
    · have hj : j ≤ y - 1 := hj
      exact hP k j (by omega) e
  · refine fre_of H xa xb xc R fun k' => key k' ?_
    rw [h]
    exact (Uc_notP H xa xb xc R s h0 hj k').symm

/-- **The joins.** -/
theorem exists_clean :
    ∃ (S : Finset G) (Q : Setoid (Cy a b c g y)) (Z : Finset (G ⧸ D)),
      Mg a b (cy a b c g y) (fre a b c g y) S Q ∧ Z.card ≤ 18 * y + 5 ∧
      (∀ x : G, (x : G ⧸ D) ∉ Z → Ord a b c D g y (x : G ⧸ D) ∧
        ∀ z, Q (cy a b c g y x) z → z = cy a b c g y x) ∧
      ∀ z, ∃ x : G, Ord a b c D g y (x : G ⧸ D) ∧ Q z (cy a b c g y x) := by
  have t1' := R.nl
  have t2' := R.nh
  have hc := T0_card (a := a) (b := b) (c := c) (D := D) (g := g) (y := y)
  have hι : Fintype.card (Option (ZMod 3 × Fin y × Bool)) = 6 * y + 1 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ZMod.card]
    ring
  obtain ⟨S', Q', Z, M', -, r2, r3, r4⟩ := choose_long (D := D) (S := ∅) (R := ⊥)
    (v := cy a b c g y) (fr := fre a b c g y)
    (ok := fun x => Ord a b c D g y (x : G ⧸ D)) (u := us a b c g y)
    (N := fun _ => Finset.Ico (y + 1) (20 * y + 10 - y + 1))
    (Y := fun i l => us a b c g y i * (c * b) ^ l) (T₀ := T0 a b c D g y)
    (fun x x' h _ e => (ord_eq H xa xb xc R h (cy_iff.1 e)).symm)
    (fun i l hl => by
      rw [Finset.mem_Ico] at hl
      exact (cy_iff.2 (us_run H I xa xb xc R i (by omega) (by omega) (by omega))).symm)
    (fun i l hl h => by
      rw [Finset.mem_Ico] at hl
      exact us_fre H I xa xb xc R i (by omega) (by omega) h)
    (fun i l hl l' hl' t t' h => by
      rw [Finset.mem_Ico] at hl hl'
      exact far_inj H xa xb xc R (by omega) (by omega) (by omega) (by omega) h)
    (fun i l hl => nb_ne' H _ _)
    (fun i => by rw [hι, Nat.card_Ico]; omega) Mg.zero
    (fun x hx => ⟨T0_ord hx, fun z hz => (hz : _ = _).symm⟩)
  refine ⟨S', Q', Z, M', by omega, r3, fun z => ?_⟩
  induction z using SimpleGraph.ConnectedComponent.ind with | _ x => ?_
  change ∃ x', _ ∧ Q' (cy a b c g y x) _
  rcases cyc_cases H I xa xb xc R x with h | ⟨k, j, s, h0, hj, hf, h⟩ | ⟨x', h1, h⟩
  · obtain ⟨x', h1, h2⟩ := r4 none
    refine ⟨x', h1, ?_⟩
    rw [cy_iff.2 h]; exact h2
  · obtain ⟨x', h1, h2⟩ := r4 (some (k, ⟨j, hj⟩, s))
    refine ⟨x', h1, ?_⟩
    rw [cy_iff.2 h]
    have e : us a b c g y (some (k, ⟨j, hj⟩, s)) = Uc a b c g k j s := ite_eq_left ⟨h0, hf⟩
    rw [← e]; exact h2
  · exact ⟨x', h1, by rw [cy_iff.2 h]⟩

end

end EvenChain
