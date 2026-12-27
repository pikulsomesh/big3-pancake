import LargeOdd.Growth

/-! **Isoperimetry with a window** (`SMALL_M.md`, section 7 (a)). A set of points `B` with at most half of the points and with
few leaving edges is small: first by disjoint balls along a longest path from the point `D`, then by one ball. -/

namespace SmallM

open Finset HardCase LargeOdd
open Tiling (esc esc_mul card_pts)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} [Fintype G]

/-- A set of points `W` around the point `D`: pairs with one point in `B` and one outside. -/
lemma window (H : Pts a b c D) (B W : Finset (G ⧸ D)) :
    Nat.card D * (B.card * (W.card - B.card)) ≤ esc D B a * ∑ p ∈ W, (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
  have hD : 0 < Nat.card D := Nat.card_pos
  let S : Finset G := univ.filter fun h => (h : G ⧸ D) ∈ W
  have hS : S.card = Nat.card D * W.card := card_pts' W
  have h1 : ∑ h ∈ S, esc D B h ≤ ∑ h ∈ S, (pointGraph a D).dist ((1 : G) : G ⧸ D) (h : G ⧸ D) * esc D B a := by
    refine sum_le_sum fun h _ => ?_
    obtain ⟨w, hw⟩ := (connected H).exists_walk_length_eq_dist ((1 : G) : G ⧸ D) (h : G ⧸ D)
    rw [← hw]
    simpa using esc_walk H.a2 B w 1 h rfl rfl
  have h3 : ∑ h ∈ S, (pointGraph a D).dist ((1 : G) : G ⧸ D) (h : G ⧸ D) =
      Nat.card D * ∑ p ∈ W, (pointGraph a D).dist ((1 : G) : G ⧸ D) p := by
    rw [← sum_fiberwise_of_maps_to (g := fun h : G => (h : G ⧸ D)) (t := W) fun h hh => (mem_filter.1 hh).2, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_congr rfl fun h hh => by rw [(mem_filter.1 hh).2], sum_const, smul_eq_mul]
    congr 1
    have := Pts.card_fibre (D := D) (1 : G) p
    simp only [mul_one] at this
    rw [← this]; congr 1; ext h
    simp only [S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    rintro rfl; exact hp
  have h2 : (Nat.card D * B.card) * (Nat.card D * (W.card - B.card)) ≤ ∑ h ∈ S, esc D B h := by
    simp only [esc_eq]
    rw [sum_comm, ← card_pts' B, card_filter, sum_mul]
    refine sum_le_sum fun g _ => ?_
    by_cases hg : (g : G ⧸ D) ∈ B
    · simp only [hg, true_and, ite_true, one_mul]
      rw [← card_filter]
      have h3 : (S.filter fun h => ((g * h : G) : G ⧸ D) ∈ B).card ≤ Nat.card D * B.card := by
        rw [← card_pts' B]
        exact card_le_card_of_injOn (fun h => g * h) (fun h hh => mem_coe.2 (mem_filter.2 ⟨mem_univ _,
          (mem_filter.1 (mem_coe.1 hh)).2⟩)) fun _ _ _ _ h => mul_left_cancel h
      have h4 := card_filter_add_card_filter_not (s := S) (fun h => ((g * h : G) : G ⧸ D) ∈ B)
      rw [hS] at h4
      rw [Nat.mul_sub]
      omega
    · simp [hg]
  rw [← sum_mul, h3] at h1
  refine Nat.le_of_mul_le_mul_left ?_ hD
  calc _ = Nat.card D * B.card * (Nat.card D * (W.card - B.card)) := by ring
    _ ≤ _ := h2.trans h1
    _ = _ := by ring

/-- `t` disjoint balls of radius `r` along a path from the point `D`. -/
lemma row (H : Pts a b c D) (p : G ⧸ D) (r : ℕ) {t : ℕ}
    (ht : t ≤ (pointGraph a D).dist ((1 : G) : G ⧸ D) p / (2 * r + 1) + 1) :
    ∃ W : Finset (G ⧸ D), W.card = t * (ball a D ((1 : G) : G ⧸ D) r).card ∧
      2 * ∑ q ∈ W, (pointGraph a D).dist ((1 : G) : G ⧸ D) q + t * (ball a D ((1 : G) : G ⧸ D) r).card ≤
        (ball a D ((1 : G) : G ⧸ D) r).card * (t * t * (2 * r + 1)) := by
  have con := connected H
  obtain ⟨f, f0, hf⟩ := path H ((1 : G) : G ⧸ D) p
  set β := (ball a D ((1 : G) : G ⧸ D) r).card with hβ
  have hle : ∀ i < t, i * (2 * r + 1) ≤ (pointGraph a D).dist ((1 : G) : G ⧸ D) p := fun i hi =>
    (Nat.mul_le_mul_right _ (show i ≤ _ from by omega)).trans (Nat.div_mul_le_self _ _)
  have hd : ∀ i < t, ∀ j < t, i < j → Disjoint (ball a D (f (i * (2 * r + 1))) r) (ball a D (f (j * (2 * r + 1))) r) := by
    intro i hi j hj hij
    rw [disjoint_left]
    intro q h1 h2
    have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    have h3 := hf _ _ (Nat.mul_le_mul_right (2 * r + 1) hij.le) (hle j hj)
    have h4 := con.dist_triangle (u := f (i * (2 * r + 1))) (v := q) (w := f (j * (2 * r + 1)))
    rw [SimpleGraph.dist_comm (u := q)] at h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    have : (i + k + 1) * (2 * r + 1) = i * (2 * r + 1) + (k * (2 * r + 1) + (2 * r + 1)) := by ring
    have := Nat.zero_le (k * (2 * r + 1))
    omega
  have hd' : ∀ n ≤ t, ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint fun i => ball a D (f (i * (2 * r + 1))) r := by
    intro n hn i hi j hj hij
    have hi := mem_range.1 (mem_coe.1 hi)
    have hj := mem_range.1 (mem_coe.1 hj)
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact hd i (by omega) j (by omega) h
    · exact (hd j (by omega) i (by omega) h).symm
  refine ⟨(range t).biUnion fun i => ball a D (f (i * (2 * r + 1))) r, ?_, ?_⟩
  · rw [card_biUnion (hd' t le_rfl), sum_congr rfl fun i _ => card_ball H _ r, sum_const, card_range, smul_eq_mul]
  · rw [sum_biUnion (hd' t le_rfl)]
    have h1 : ∀ i ∈ range t, ∑ q ∈ ball a D (f (i * (2 * r + 1))) r, (pointGraph a D).dist ((1 : G) : G ⧸ D) q ≤
        β * (i * (2 * r + 1) + r) := by
      intro i hi
      rw [hβ, ← card_ball H (f (i * (2 * r + 1))) r, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun q hq => ?_
      have h2 := (mem_filter.1 hq).2
      have h3 := hf 0 _ (Nat.zero_le _) (hle i (mem_range.1 hi))
      have h4 := con.dist_triangle (u := ((1 : G) : G ⧸ D)) (v := f (i * (2 * r + 1))) (w := q)
      rw [f0, Nat.sub_zero] at h3
      rw [h3] at h4
      exact h4.trans (Nat.add_le_add_left h2 _)
    have h2 : ∀ n, 2 * ∑ i ∈ range n, β * (i * (2 * r + 1) + r) + n * β = β * (n * n * (2 * r + 1)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add]
        calc _ = 2 * ∑ i ∈ range n, β * (i * (2 * r + 1) + r) + n * β + 2 * (β * (n * (2 * r + 1) + r)) + β := by ring
          _ = _ := by rw [ih]; ring
    rw [← h2 t]
    have := sum_le_sum h1
    omega

/-- **Stage 1.** -/
theorem stage (H : Pts a b c D) {m M r : ℕ} (hm : 0 < m) (hD : Nat.card D = 2 * m) {B : Finset (G ⧸ D)}
    (hB : 2 * B.card ≤ Nat.card (G ⧸ D)) (hM : esc D B a ≤ M)
    (h : 4 * (2 * r + 1) * M ≤ 3 * m * (ball a D ((1 : G) : G ⧸ D) r).card) :
    3 * m * B.card ≤ 2 * r * M := by
  have hb := ball_pos H r
  set β := (ball a D ((1 : G) : G ⧸ D) r).card with hβ
  set s := B.card with hs
  -- one ball
  have one : 4 * s < β → 3 * m * s ≤ 2 * r * M := by
    intro h1
    have h2 := window H B (ball a D ((1 : G) : G ⧸ D) r)
    have h3 : ∑ q ∈ ball a D ((1 : G) : G ⧸ D) r, (pointGraph a D).dist ((1 : G) : G ⧸ D) q ≤ β * r := by
      rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun q hq => (mem_filter.1 hq).2
    rw [hD, ← hβ, ← hs] at h2
    have h4 := h2.trans (Nat.mul_le_mul hM h3)
    refine Nat.le_of_mul_le_mul_left ?_ hb
    calc β * (3 * m * s) = m * s * (3 * β) := by ring
      _ ≤ m * s * (4 * (β - s)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 * m * (s * (β - s))) := by ring
      _ ≤ 2 * (M * (β * r)) := Nat.mul_le_mul_left _ h4
      _ = _ := by ring
  refine one ?_
  by_contra hc
  have hc : β ≤ 4 * s := not_lt.1 hc
  obtain ⟨p, -, hp⟩ := exists_max_image univ (fun p => (pointGraph a D).dist ((1 : G) : G ⧸ D) p)
    ⟨((1 : G) : G ⧸ D), mem_univ _⟩
  set Δ := (pointGraph a D).dist ((1 : G) : G ⧸ D) p with hΔ
  -- a row of `t` balls
  have rows : ∀ t, 0 < t → t ≤ Δ / (2 * r + 1) + 1 → t * β ≤ 4 * s → 4 * s ≤ 3 * (t * β) → False := by
    intro t h0 ht h1 h2
    obtain ⟨W, hW, h3⟩ := row H p r ht
    have h4 := window H B W
    rw [hD, hW, ← hs, ← hβ] at h4
    rw [← hβ] at h3
    have h5 := h4.trans (Nat.mul_le_mul_right _ hM)
    set σ := ∑ q ∈ W, (pointGraph a D).dist ((1 : G) : G ⧸ D) q
    have hsp : 0 < s := by omega
    have hst : s < t * β := by omega
    have hMp : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h6 | h6
      · rw [h6, zero_mul] at h5
        have : 0 < 2 * m * (s * (t * β - s)) := by have : 0 < t * β - s := by omega
                                                   positivity
        omega
      · exact h6
    have h6 : 16 * (2 * m * (s * (t * β - s))) + 8 * (M * (t * β)) ≤ 2 * (3 * m * (t * β) * (t * β)) := by
      calc _ ≤ 16 * (M * σ) + 8 * (M * (t * β)) := by omega
        _ = 8 * M * (2 * σ + t * β) := by ring
        _ ≤ 8 * M * (β * (t * t * (2 * r + 1))) := Nat.mul_le_mul_left _ h3
        _ = 2 * (β * t * t) * (4 * (2 * r + 1) * M) := by ring
        _ ≤ 2 * (β * t * t) * (3 * m * β) := Nat.mul_le_mul_left _ h
        _ = _ := by ring
    have h7 : 0 < 8 * (M * (t * β)) := by positivity
    have h8 : m * (3 * (t * β) * (t * β)) ≤ m * (16 * (s * (t * β - s))) := by
      refine Nat.mul_le_mul_left _ ?_
      obtain ⟨x, hx⟩ : ∃ x, t * β = s + x := ⟨t * β - s, by omega⟩
      rw [hx] at h1 h2 ⊢
      rw [Nat.add_sub_cancel_left]
      obtain ⟨y, hy⟩ : ∃ y, 3 * s = x + y := ⟨3 * s - x, by omega⟩
      obtain ⟨z, hz⟩ : ∃ z, 3 * x = s + z := ⟨3 * x - s, by omega⟩
      nlinarith [Nat.zero_le (y * z)]
    have h9 : 2 * (3 * m * (t * β) * (t * β)) = 2 * (m * (3 * (t * β) * (t * β))) := by ring
    have h10 : 16 * (2 * m * (s * (t * β - s))) = 2 * (m * (16 * (s * (t * β - s)))) := by ring
    omega
  have hdiv := Nat.div_add_mod (4 * s) β
  have hmod := Nat.mod_lt (4 * s) hb
  have hdp : 1 ≤ 4 * s / β := (Nat.one_le_div_iff hb).2 hc
  rcases le_or_gt (4 * s / β) (Δ / (2 * r + 1) + 1) with h1 | h1
  · refine rows _ hdp h1 (Nat.div_mul_le_self _ _) ?_
    have := Nat.mul_le_mul_right β hdp
    rw [mul_comm β] at hdiv
    omega
  · refine rows (Δ / (2 * r + 1) + 1) (Nat.succ_pos _) le_rfl
      ((Nat.mul_le_mul_right _ h1.le).trans (Nat.div_mul_le_self _ _)) ?_
    have h2 := window H B univ
    have h3 : ∑ q : G ⧸ D, (pointGraph a D).dist ((1 : G) : G ⧸ D) q ≤ Nat.card (G ⧸ D) * Δ := by
      rw [← smul_eq_mul, Nat.card_eq_fintype_card, ← card_univ]
      exact sum_le_card_nsmul _ _ _ fun q hq => hp q hq
    rw [hD, card_univ, ← Nat.card_eq_fintype_card, ← hs] at h2
    have h4 := h2.trans (Nat.mul_le_mul hM h3)
    set v := Nat.card (G ⧸ D)
    have hv : 0 < v := Nat.card_pos
    have h5 : m * s ≤ M * Δ := by
      refine Nat.le_of_mul_le_mul_left ?_ hv
      calc v * (m * s) = m * s * v := by ring
        _ ≤ m * s * (2 * (v - s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * m * (s * (v - s)) := by ring
        _ ≤ _ := h4
        _ = _ := by ring
    have h6 : Δ ≤ (Δ / (2 * r + 1) + 1) * (2 * r + 1) := by
      have := Nat.lt_div_mul_add (a := Δ) (b := 2 * r + 1) (by omega)
      rw [add_mul, one_mul]; omega
    refine Nat.le_of_mul_le_mul_left ?_ hm
    calc m * (4 * s) = 4 * (m * s) := by ring
      _ ≤ 4 * (M * ((Δ / (2 * r + 1) + 1) * (2 * r + 1))) := Nat.mul_le_mul_left _ (h5.trans (Nat.mul_le_mul_left _ h6))
      _ = (Δ / (2 * r + 1) + 1) * (4 * (2 * r + 1) * M) := by ring
      _ ≤ (Δ / (2 * r + 1) + 1) * (3 * m * β) := Nat.mul_le_mul_left _ h
      _ = _ := by ring

end SmallM
