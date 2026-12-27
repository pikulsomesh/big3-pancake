import LargeOdd.Group

/-! Balls in the graph of points: disjoint balls along a shortest path. -/

namespace LargeOdd

universe u

open Finset HardCase PathTheorem FaceAny
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

/-- the points at distance at most `r` from `p` -/
noncomputable def ball [Fintype G] (a : G) (D : Subgroup G) (p : G ⧸ D) (r : ℕ) : Finset (G ⧸ D) :=
  univ.filter fun q => (pointGraph a D).dist p q ≤ r

/-- left multiplication as a map of the graph -/
def leftHom (a : G) (D : Subgroup G) (g : G) : pointGraph a D →g pointGraph a D where
  toFun p := g • p
  map_rel' := by
    intro p q h
    rw [pointGraph, SimpleGraph.fromRel_adj] at h ⊢
    refine ⟨fun e => h.1 (smul_left_cancel g e), h.2.imp ?_ ?_⟩ <;>
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨g * x, rfl, by rw [mul_assoc]; rfl⟩

section
variable [Fintype G] (H : Pts a b c D)
include H

lemma dist_smul_le (g : G) (p q : G ⧸ D) :
    (pointGraph a D).dist (g • p) (g • q) ≤ (pointGraph a D).dist p q := by
  obtain ⟨w, hw⟩ := (connected H).exists_walk_length_eq_dist p q
  rw [← hw, ← SimpleGraph.Walk.length_map (leftHom a D g) w]
  exact SimpleGraph.dist_le _

lemma dist_smul (g : G) (p q : G ⧸ D) :
    (pointGraph a D).dist (g • p) (g • q) = (pointGraph a D).dist p q := by
  refine le_antisymm (dist_smul_le H g p q) ?_
  have := dist_smul_le H g⁻¹ (g • p) (g • q)
  rwa [inv_smul_smul, inv_smul_smul] at this

lemma card_ball (p : G ⧸ D) (r : ℕ) : (ball a D p r).card = (ball a D ((1 : G) : G ⧸ D) r).card := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
  have e : ((g : G) : G ⧸ D) = g • ((1 : G) : G ⧸ D) := by
    change _ = ((g * 1 : G) : G ⧸ D); rw [mul_one]
  change (ball a D ((g : G) : G ⧸ D) r).card = _
  rw [e]
  symm
  refine card_bij (fun q _ => g • q) (fun q hq => ?_) (fun _ _ _ _ h => smul_left_cancel g h) fun q hq => ?_
  · exact mem_filter.2 ⟨mem_univ _, by rw [dist_smul H]; exact (mem_filter.1 hq).2⟩
  · refine ⟨g⁻¹ • q, mem_filter.2 ⟨mem_univ _, ?_⟩, smul_inv_smul _ _⟩
    have := (mem_filter.1 hq).2
    rw [← dist_smul H g, smul_inv_smul]; exact this

lemma ball_pos (r : ℕ) : 0 < (ball a D ((1 : G) : G ⧸ D) r).card :=
  card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, by rw [SimpleGraph.dist_self]; exact Nat.zero_le _⟩⟩

/-- a shortest path as a function -/
lemma path (p q : G ⧸ D) : ∃ f : ℕ → G ⧸ D, f 0 = p ∧
    ∀ i j, i ≤ j → j ≤ (pointGraph a D).dist p q → (pointGraph a D).dist (f i) (f j) = j - i := by
  obtain ⟨w, hw⟩ := (connected H).exists_walk_length_eq_dist p q
  have con := connected H
  have up : ∀ i d, i + d ≤ w.length → (pointGraph a D).dist (w.getVert i) (w.getVert (i + d)) ≤ d := by
    intro i d
    induction d with
    | zero => intro _; rw [add_zero, SimpleGraph.dist_self]
    | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := con.dist_triangle (u := w.getVert i) (v := w.getVert (i + d)) (w := w.getVert (i + d + 1))
      have h3 := SimpleGraph.dist_eq_one_iff_adj.2 (w.adj_getVert_succ (i := i + d) (by omega))
      rw [← add_assoc]; omega
  refine ⟨w.getVert, w.getVert_zero, fun i j hij hj => ?_⟩
  rw [← hw] at hj
  have h1 := up i (j - i) (by omega)
  rw [Nat.add_sub_cancel' hij] at h1
  have h2 := up 0 i (by omega)
  have h3 := up j (w.length - j) (by omega)
  rw [zero_add, w.getVert_zero] at h2
  rw [Nat.add_sub_cancel' hj, w.getVert_length] at h3
  have h4 := con.dist_triangle (u := p) (v := w.getVert i) (w := q)
  have h5 := con.dist_triangle (u := w.getVert i) (v := w.getVert j) (w := q)
  omega

/-- Disjoint balls of radius `r` along a shortest path of length `R`. -/
lemma pack (p q : G ⧸ D) (r : ℕ) {f : ℕ → G ⧸ D}
    (hf : ∀ i j, i ≤ j → j ≤ (pointGraph a D).dist p q → (pointGraph a D).dist (f i) (f j) = j - i)
    {S : Finset (G ⧸ D)} (hS : ∀ i ≤ (pointGraph a D).dist p q / (2 * r + 1), ball a D (f (i * (2 * r + 1))) r ⊆ S) :
    ((pointGraph a D).dist p q / (2 * r + 1) + 1) * (ball a D ((1 : G) : G ⧸ D) r).card ≤ S.card := by
  set R := (pointGraph a D).dist p q with hR
  have key : ∀ i j, i < j → j ≤ R / (2 * r + 1) →
      Disjoint (ball a D (f (i * (2 * r + 1))) r) (ball a D (f (j * (2 * r + 1))) r) := by
    intro i j hij hj
    rw [disjoint_left]
    intro x h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    have h3 : j * (2 * r + 1) ≤ R := (Nat.mul_le_mul_right _ hj).trans (Nat.div_mul_le_self _ _)
    have h6 : (i + 1) * (2 * r + 1) ≤ j * (2 * r + 1) := Nat.mul_le_mul_right _ hij
    rw [add_mul, one_mul] at h6
    have h4 := hf (i * (2 * r + 1)) (j * (2 * r + 1)) (by omega) h3
    have h5 := (connected H).dist_triangle (u := f (i * (2 * r + 1))) (v := x) (w := f (j * (2 * r + 1)))
    rw [SimpleGraph.dist_comm (u := x)] at h5
    omega
  have h1 : ((range (R / (2 * r + 1) + 1)).biUnion fun i => ball a D (f (i * (2 * r + 1))) r).card =
      (R / (2 * r + 1) + 1) * (ball a D ((1 : G) : G ⧸ D) r).card := by
    rw [card_biUnion, sum_congr rfl fun i _ => card_ball H _ r, sum_const, card_range, smul_eq_mul]
    intro i hi j hj hij
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact key i j h (by omega)
    · exact (key j i h (by omega)).symm
  rw [← h1]
  exact card_le_card (biUnion_subset.2 fun i hi => hS i (by have := mem_range.1 hi; omega))

/-- Two points have distance at most `(2r+1) v / b(r) - 1`. -/
lemma dist_mul_ball (p q : G ⧸ D) (r : ℕ) :
    ((pointGraph a D).dist p q + 1) * (ball a D ((1 : G) : G ⧸ D) r).card ≤ (2 * r + 1) * Nat.card (G ⧸ D) := by
  obtain ⟨f, -, hf⟩ := path H p q
  have h1 := pack H p q r hf (S := univ) fun i _ => subset_univ _
  rw [card_univ, ← Nat.card_eq_fintype_card] at h1
  have h2 := Nat.lt_div_mul_add (a := (pointGraph a D).dist p q) (b := 2 * r + 1) (by omega)
  calc _ ≤ ((2 * r + 1) * ((pointGraph a D).dist p q / (2 * r + 1) + 1)) * (ball a D ((1 : G) : G ⧸ D) r).card :=
        Nat.mul_le_mul_right _ (by rw [mul_add, mul_one, mul_comm]; omega)
    _ = (2 * r + 1) * (((pointGraph a D).dist p q / (2 * r + 1) + 1) * (ball a D ((1 : G) : G ⧸ D) r).card) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h1

/-- The average distance is small if the ball of radius 2 is large. -/
lemma sum_dist_le {m : ℕ} (h : 60 * Nat.card (G ⧸ D) ≤ (ball a D ((1 : G) : G ⧸ D) 2).card * (m + 12)) :
    12 * ∑ p, (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ m * Nat.card (G ⧸ D) := by
  have h1 : ∀ p, 12 * (pointGraph a D).dist ((1 : G) : G ⧸ D) p ≤ m := by
    intro p
    have h2 := dist_mul_ball H ((1 : G) : G ⧸ D) p 2
    have h3 := ball_pos H 2
    set β := (ball a D ((1 : G) : G ⧸ D) 2).card
    set R := (pointGraph a D).dist ((1 : G) : G ⧸ D) p
    have h4 : (12 * (R + 1)) * β ≤ (m + 12) * β := by nlinarith
    have := Nat.le_of_mul_le_mul_right h4 h3
    omega
  rw [mul_sum]
  refine (sum_le_sum fun p _ => h1 p).trans ?_
  rw [sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, mul_comm]
end

end LargeOdd
