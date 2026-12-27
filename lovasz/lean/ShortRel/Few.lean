import ShortRel.Main
import FaceSmall.Group

/-! Few points: `l` points have at most `l(l-1)/2` pairs, so Theorem 1 of `lovasz/FACE_SMALL.md` applies
as soon as a point has `l(l-1)/2 + 2` neighbours. -/

namespace ShortRel

open Finset HardCase
open HardCase.Pts (cod)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] [Fintype G] {a b c : G} {D : Subgroup G}

/-- Each flag whose triple has exactly two points in `Z` is counted at one pair of points of `Z`. -/
lemma blocked_le (H : Pts a b c D) (Z : Finset (G ⧸ D)) :
    2 * FaceSmall.blocked a b D Z ≤ Z.card * (Z.card - 1) * FaceSmall.unit a D := by
  have hd : 0 < (nbrs a D).ncard := FaceSmall.pos_nbrs
  have h1 : 2 * FaceSmall.blocked a b D Z ≤ ∑ pq ∈ Z.offDiag, cod a b D pq.1 pq.2 := by
    simp only [FaceSmall.blocked, cod, card_filter _ (univ : Finset G)]
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun g _ => ?_
    split_ifs with h
    · obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h
      have hx := (Finset.ext_iff.1 he x).2 (by simp)
      have hy := (Finset.ext_iff.1 he y).2 (by simp)
      rw [mem_filter] at hx hy
      have hs : ({(x, y), (y, x)} : Finset _) ⊆ Z.offDiag := by
        intro pq hpq
        rw [mem_insert, mem_singleton] at hpq
        rcases hpq with rfl | rfl
        · exact mem_offDiag.2 ⟨hx.2, hy.2, hxy⟩
        · exact mem_offDiag.2 ⟨hy.2, hx.2, hxy.symm⟩
      refine le_trans ?_ (sum_le_sum_of_subset hs)
      rw [sum_pair (by simp [Prod.ext_iff, hxy])]
      simp [hx.1, hy.1]
    · simp
  have h2 : ∑ pq ∈ Z.offDiag, cod a b D pq.1 pq.2 ≤ Z.offDiag.card • FaceSmall.unit a D := by
    refine sum_le_card_nsmul _ _ _ fun pq hpq => ?_
    have h := H.codeg_le pq.1 pq.2 (mem_offDiag.1 hpq).2.2
    have h3 := FaceSmall.unit_mul (a := a) (D := D)
    exact Nat.le_of_mul_le_mul_left (by rw [← h3]; exact h) hd
  rw [offDiag_card, smul_eq_mul, ← Nat.mul_sub_one] at h2
  exact h1.trans h2

/-- **A forest for few points.** An even set `Z` of `l ≥ 4` points, where every point has at least `2l`
and at least `l(l-1)/2 + 2` neighbours. -/
theorem forest_few (H : Pts a b c D) {Z : Finset (G ⧸ D)} (hv : Even (Nat.card (G ⧸ D)))
    (hZe : Even Z.card) (h4 : 4 ≤ Z.card) (hZ : 2 * Z.card ≤ (nbrs a D).ncard)
    (hp : Z.card * (Z.card - 1) + 4 ≤ 2 * (nbrs a D).ncard) :
    ∃ S : Finset G, JoinsAll a b (Z : Set (G ⧸ D)) S ∧ 2 * S.card + Z.card = Nat.card (G ⧸ D) := by
  refine FaceSmall.forest H (by omega) hv hZe h4 hZ ?_
  have hu : 0 < FaceSmall.unit a D := by
    have := FaceSmall.unit_mul (a := a) (D := D)
    have h1 : 0 < Nat.card D := Nat.card_pos
    by_contra h
    rw [Nat.eq_zero_of_not_pos h] at this; omega
  have h1 := blocked_le H Z
  have h2 := Nat.mul_le_mul_right (FaceSmall.unit a D) hp
  nlinarith

/-- The loop `(abac)^q` in the quotient has `2q` points, few enough for `forest_few`. -/
theorem hamilton_few {H : Type u} [Group H] [DecidableEq G] {χ : G →* ℤˣ} {q : ℕ} {φ : G →* H}
    (L : Loop a b c χ) (hq2 : 2 ≤ q)
    (hq : Commute (turn a b c ^ q) (a * b)) (F : Q a b c q H φ) {χ' : H →* ℤˣ}
    (P' : Par (φ a) (φ b) (φ c) χ') (hd : 4 * q ≤ degree a b c q)
    (hd' : q * (2 * q - 1) + 2 ≤ degree a b c q)
    (hv : Even (Nat.card (H ⧸ (Subgroup.closure {b, c}).map φ)))
    (hA : ∀ i : ℕ, turn (φ a) (φ b) (φ c) ^ i ∈ Subgroup.closure {φ b, φ c} → q ∣ i)
    (hB : ∀ i : ℕ, φ a * turn (φ a) (φ b) (φ c) ^ i * φ a ∈ Subgroup.closure {φ b, φ c} → q ∣ i) :
    ∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle := by
  have : Finite H := Finite.of_surjective φ F.surj
  have : Fintype H := Fintype.ofFinite H
  have hn := ncard_points P' (by rwa [map_D] at hv) (by omega) (turn_pow F) hA hB
  rw [← map_D] at hn
  let Z := (Set.toFinite (loopPoints (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ))).toFinset
  have hZ : (Z : Set _) = loopPoints (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) := by
    simp [Z]
  have hZc : Z.card = 2 * q := by rw [← hn, ← Set.ncard_coe_finset, hZ]
  have hH : Pts (φ a) (φ b) (φ c) ((Subgroup.closure {b, c}).map φ) :=
    ⟨⟨P'.I.a2, P'.I.b2, P'.braid, Subgroup.mem_map_of_mem φ (Subgroup.subset_closure (by simp))⟩,
      P'.I.c2, map_D φ, P'.gen, fun h => by
        have := P'.lemma1 (by rwa [map_D] at hv) (e := 1) (Subgroup.one_mem _)
        rw [one_mul, ← map_D] at this
        exact this h⟩
  obtain ⟨S, hS, hSc⟩ := forest_few hH hv (Z := Z) (by rw [hZc]; exact even_two_mul q)
    (by omega) (by rw [degree_eq F, hZc]; omega) (by
      rw [degree_eq F, hZc, mul_assoc]; omega)
  rw [hZ] at hS
  exact hamilton_of_quotient L hq φ F.surj F.ker hB hS (by rw [← hSc, hZc, hn])

end ShortRel
