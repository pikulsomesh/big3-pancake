import FaceAny.Count

/-! 3.2 of `lovasz/FACE_CYCLES.md`: one more than a failure is also impossible, if the special part lies in an odd
block that contains all single points on an unblocked triple with a point of `Z`. -/

namespace FaceCycles

universe u

open Finset HardCase FaceAny
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n : ℚ} {Z : Finset V}

/-- the points outside `Z` on a triple with exactly one point in `Z` -/
noncomputable def good (τ : T → Finset V) (Z : Finset V) : Finset V := univ.filter fun x => x ∉ Z ∧ ∃ t, nZ τ Z t = 1 ∧ x ∈ τ t

/-- a set without good points has two neighbours in `Z` for each blocked triple -/
lemma zeta_bad (H : Sys τ s w n Z) {A : Finset V} (hA : Disjoint A Z) (h : ∀ x ∈ A, x ∉ good τ Z) :
    ζ τ w Z A ≤ 2 * pp τ w Z := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_bl_le H hA) (by norm_num))
  rw [sum_bl H, ζ, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  rcases Nat.eq_zero_or_pos (np τ A t) with h0 | h0
  · simp [h0]
  obtain ⟨x, hx, hxA⟩ := (np_pos).1 h0
  have h1 : nZ τ Z t ≠ 1 := fun e => h x hxA (mem_filter.2 ⟨mem_univ _, disjoint_left.1 hA hxA, t, e, hx⟩)
  have h2 := np_add (τ := τ) hA t
  have h3 := np_le H (A ∪ Z) t
  have h2' := np_Z (τ := τ) (Z := Z) t
  split_ifs with h4
  · exact Nat.mul_le_mul_right _ (by omega)
  · rw [show nZ τ Z t = 0 by omega]; simp

/-- each point outside `Z` has weight at most `n` with `Z` -/
lemma zeta_le (H : Sys τ s w n Z) {A : Finset V} (hA : Disjoint A Z) : ζ τ w Z A ≤ A.card * n := by
  have : ζ τ w Z A = ∑ x ∈ A, μ w (fun t => if x ∈ τ t then nZ τ Z t else 0) := by
    rw [ζ, ← μ_sum]
    refine μ_congr fun t => ?_
    rw [np_sum, mul_sum]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp
  rw [this, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x hx => zeta_pt H (disjoint_left.1 hA hx)

/-- **3.2.** `d ≥ 18`, `J < 8(n - 1)/15`, at most `nJ/2` units of blocked triples, at least `2(n - J)` good points. -/
theorem no_half (H : Sys τ s w n Z) {N : Normal τ 3 Z.card} (hZ : ∀ z ∈ Z, N.π z = N.π s) (hn : 9 ≤ n) {J : ℚ}
    (hJ : 15 * J < 8 * (n - 1)) (hp : 2 * pp τ w Z ≤ n * J) (hg : 2 * n - 2 * J ≤ (good τ Z).card)
    {Q : Finset N.P} (hQs : N.π s ∈ Q) (hQo : Q.card % 2 = 1) (hQ : Q ∈ N.𝓑 ∨ Q = {N.π s})
    (hgQ : ∀ x ∈ good τ Z, sz N (N.π x) = 1 → N.π x ∈ Q) : False := by
  have e1 := eta_mul H
  have e2 := eta_pos H
  have e3 := eta_le H
  have hS : Slack N w n Z s n := slack_one H N (by
    have h2 : 0 ≤ gg N w Z (N.π s) := μ_nonneg H.wpos
    have h3 : 0 ≤ iS N w Z s := μ_nonneg H.wpos
    linarith)
  have hJ0 : 0 ≤ J := by
    have := pp_nonneg H
    nlinarith
  -- a block other than `Q` has few good singles
  have hsh : ∀ B ∈ big N, B ≠ Q → ∀ x ∈ AA N s B, x ∈ good τ Z → N.π x ∈ B ∩ Q := fun B _ _ x hx hxg => by
    have := mem_filter.1 ((mem_UP N).1 hx)
    exact mem_inter.2 ⟨this.1, hgQ x hxg this.2.1⟩
  have hcap : ∀ B ∈ big N, B ≠ Q → (B ∩ Q).card ≤ 1 := fun B hB hne => by
    rcases hQ with h | h
    · exact N.inter B (mem_filter.1 hB).1 Q h hne
    · exact (card_le_card inter_subset_right).trans (by rw [h, card_singleton])
  have M := main_out H N hZ hS ∅ (empty_subset _) fun B hB _ => by
    by_contra hv
    push Not at hv
    by_cases hsB : N.π s ∈ B
    · by_cases hBQ : B = Q
      · -- an odd block with the special part
        have v1 := val_ge H (N := N) (Z := Z) (B := B) (s := s)
        have hta := ta_nonneg H N (s := s) (Z := Z) B
        have hC := CC_nonneg H (N := N) (s := s) (B := B)
        have hbe := mul_nonneg e2.le (be_nonneg H (N := N) (s := s) (B := B) (Z := Z))
        rw [be'] at hbe
        have hNB : B.card = (sg N s B).card + (od N s B).card + 1 := by
          rw [← card_union_of_disjoint sg_od_disj, sg_od, card_erase_add_one hsB]
        have hNq : (B.card : ℚ) = (sg N s B).card + (od N s B).card + 1 := by exact_mod_cast hNB
        rw [wt_odd (hBQ ▸ hQo)] at v1
        have := mul_nonneg (Nat.cast_nonneg _ : (0 : ℚ) ≤ (od N s B).card) (by linarith : 0 ≤ n - 2)
        rw [hNq, show ∀ x y : ℚ, x + y + 1 - 1 - x = y from fun x y => by ring] at v1
        rw [mul_sub, mul_comm _ n] at this
        change _ + eta n * ∑ Y ∈ sg N s B, bP N w Z Y < 0 at hv
        linarith
      · obtain ⟨h2, hL, E, hE, hc⟩ := rowS_od H hZ hsB hB hv
        have hbad : ∀ x ∈ AA N s B, x ∉ good τ Z := fun x hx hxg => by
          have h1 := hsh B hB hBQ x hx hxg
          have h2 := hcap B hB hBQ
          have h3 := card_le_one.1 h2 _ h1 _ (mem_inter.2 ⟨hsB, hQs⟩)
          exact sg_sp (h3 ▸ (mem_UP N).1 hx)
        have hEn : E ≤ n + 2 - eta n := by rcases hE with ⟨-, -, h, -⟩ | ⟨h, -⟩ <;> linarith
        have hodZ : Disjoint (UP N (od N s B)) Z := UP_Z N hZ od_sp
        have hz1 := zeta_bad H (AA_Z hZ) hbad
        have hz2 := zeta_le H hodZ
        have h2 : ((UP N (od N s B)).card : ℚ) ≤ 2 := by exact_mod_cast h2
        have hdj : Disjoint (AA N s B) (UP N (od N s B)) := disjoint_left.2 fun x hx hx' =>
          disjoint_left.1 sg_od_disj ((mem_UP N).1 hx) ((mem_UP N).1 hx')
        rcases le_or_gt (2 * n) (3 * ((Bp N s B)ᶜ.card : ℚ)) with h3 | h3
        · have h4 := hc h3
          rw [Bp_eq, zeta_union hdj] at h4
          have t1 : 15 / 16 - 15 / 256 * (n - 1) ≤ eta n := by
            by_contra hlt
            push Not at hlt
            have := mul_lt_mul_of_pos_right hlt (by linarith : 0 < n - 1)
            nlinarith [sq_nonneg (n - 9)]
          have t2 : (UP N (od N s B)).card * n ≤ 2 * n := mul_le_mul_of_nonneg_right h2 (by linarith)
          have t3 : n * (15 * J) ≤ n * (8 * (n - 1)) := mul_le_mul_of_nonneg_left hJ.le (by linarith)
          nlinarith
        · have h4 : good τ Z ⊆ (Bp N s B)ᶜ ∪ UP N (od N s B) := fun x hx => by
            by_cases h : x ∈ UP N (od N s B)
            · exact mem_union_right _ h
            · refine mem_union_left _ (mem_compl.2 fun h' => ?_)
              rw [Bp_eq] at h'
              exact (mem_union.1 h').elim (fun h' => hbad x h' hx) h
          have h5 : ((good τ Z).card : ℚ) ≤ (Bp N s B)ᶜ.card + (UP N (od N s B)).card := by
            exact_mod_cast (card_le_card h4).trans (card_union_le _ _)
          linarith
    · refine absurd (row H hZ hsB hB (Or.inr ?_)) (not_le.2 hv)
      have hBQ : B ≠ Q := fun h => hsB (h ▸ hQs)
      have h1 : good τ Z ⊆ RR N Z s B ∪ (AA N s B ∩ good τ Z) := fun x hx => by
        by_cases h : x ∈ AA N s B
        · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
        · refine mem_union_left _ (mem_compl.2 fun h' => (mem_union.1 h').elim h (mem_filter.1 hx).2.1)
      have h2 : (AA N s B ∩ good τ Z).card ≤ 1 := by
        rw [card_le_one]
        intro x hx y hy
        obtain ⟨hx, hx'⟩ := mem_inter.1 hx
        obtain ⟨hy, hy'⟩ := mem_inter.1 hy
        have h3 := card_le_one.1 (hcap B hB hBQ) _ (hsh B hB hBQ x hx hx') _ (hsh B hB hBQ y hy hy')
        have h4 := (mem_filter.1 ((mem_UP N).1 hx)).2.1
        exact card_le_one.1 (le_of_eq h4) x (by simp) y (by simp [h3])
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      have h3 : ((good τ Z).card : ℚ) ≤ (RR N Z s B).card + 1 := by exact_mod_cast h3.trans (Nat.add_le_add_left h2 _)
      linarith
  rw [sum_empty, add_zero] at M
  have h1 : ∑ Y ∈ out N s ∅, bP N w Z Y ≤ pp τ w Z := by
    rw [sum_bP_UP N H]
    exact sum_bl_le H (UP_Z N hZ fun h => (mem_filter.1 h).2.2.1 rfl)
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : pp τ w Z ≤ n * J / 2)) e2.le
  have h3 : eta n * J < 2 := by nlinarith
  nlinarith

end FaceCycles
