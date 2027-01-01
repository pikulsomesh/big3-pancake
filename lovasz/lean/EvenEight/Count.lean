import EvenEight.Arith

/-! The count for the tree on the double cover, for degree 8. Every vertex over a pair has a credit of
one, and no block is allowed a loss. -/

namespace EvenEight

universe u

open Finset HardCase Explode EvenAll ExplodeSharp EvenSmall
open Classical

set_option linter.unusedSectionVars false

variable {V V' T : Type u} [Fintype V] [Fintype V'] [Fintype T] {σ : T → Finset V} {w : V → ℕ}
  {τ : T → Finset V'} {π : V' → V} {κ : V' → V'} {kT : T → T} {u : ℕ}

section
variable (E : Dbl σ w τ π κ kT) (S : SysE σ w u) (N : Normal τ)
include E S

/-- The cut around some parts of a block. -/
lemma cuts {B Q R : Finset N.P} (h : Q ∪ R = B) : ∃ c o : ℕ, o + ∑ Y ∈ Q, ap N π w Y = ∑ Y ∈ Q, sz N Y ∧
    T4 (∑ Y ∈ Q, ap N π w Y) o ≤ c ∧
    (c : ℚ) ≤ 2 * (∑ Y ∈ Q, ((4 : ℕ) * sz N Y - ap N π w Y - cT N B Y / u : ℚ) + ∑ Y ∈ R, (cT N B Y / u : ℚ)) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  obtain ⟨c, h1, h2⟩ := cut_cover4 E S (univ.filter fun x => N.π x ∈ Q)
  refine ⟨c, _, by rw [← av_parts E S.toSysB N]; exact av_ov E S.toSysB N Q, av_parts E S.toSysB N Q ▸ h1, ?_⟩
  have h3 := cutZ N h
  have h4 : cC N B Q + ∑ Y ∈ Q, cT N B Y = ∑ Y ∈ Q, ∑ t, ct N Y t := by
    simp only [cC, cT]
    rw [sum_comm (s := Q), sum_comm (s := Q), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  have h5 : (cC N B Q : ℚ) = ∑ Y ∈ Q, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
    rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h4
  have h6 : ∑ Y ∈ Q, ((4 : ℕ) * sz N Y - ap N π w Y - cT N B Y / u : ℚ) = cC N B Q / u := by
    rw [h5, sum_div]
    refine sum_congr rfl fun Y _ => ?_
    rw [← (part_D E S.toSysB N Y).2.1, sub_div]
  rw [h6, ← sum_div, ← add_div, ← mul_div_assoc, le_div_iff₀ hu]
  have h7 : u * c ≤ 2 * (cC N B Q + ∑ Y ∈ R, cT N B Y) := h2.trans (Nat.mul_le_mul_left 2 h3)
  have h8 : (u * c : ℚ) ≤ 2 * (cC N B Q + ∑ Y ∈ R, (cT N B Y : ℚ)) := by exact_mod_cast h7
  linarith

/-- What a part gives to a block. -/
structure ShE (π : V' → V) (w : V → ℕ) (u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → (ap N π w Y : ℚ) + 2 / 3 * ((4 : ℕ) * sz N Y - ap N π w Y - cT N B Y / u) ≤ x
  more : 2 ≤ sz N Y → ShF (sz N Y) (ap N π w Y) (cT N B Y / u) x

/-- Every part pays the blocks that contain it. -/
lemma exists_shareE (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gD N π w 4 u Y + 3 * ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShE N π w u B Y (x B) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  obtain ⟨h1, h2, h3⟩ := part_D E S.toSysB N Y
  have hTB : ∀ B, (0 : ℚ) ≤ cT N B Y / u := fun B => by positivity
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hT0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hsz := sz_pos N Y
  have hap := ap_le (π := π) (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hq := cQ_small E S N Y
  rw [gD]
  push_cast at h1 h2 h3 ⊢
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  have hk : 𝓢.card = 0 ∧ (tt N Y / u : ℚ) = 0 ∨ (1 : ℚ) ≤ 𝓢.card := by
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · left; rw [hT, h6]; simp
    · right; exact_mod_cast card_pos.2 h6
  -- a share of the block triples
  have share : ∀ ρ : ℚ, ρ * (tt N Y / u) ≤ (4 - 1) * ((sz N Y : ℚ) - 2) + ap N π w Y + cL N Y / u -
      cQ N Y / u → ∑ B ∈ 𝓢, ((3 : ℚ) + ρ * (cT N B Y / u)) ≤ (4 - 1) * ((sz N Y : ℚ) - 2) +
      ap N π w Y + cL N Y / u - cQ N Y / u + 3 * 𝓢.card := by
    intro ρ h
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
    linarith
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ sz N Y = 5 ∨ 6 ≤ sz N Y) with
    h | h | h | h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => ap N π w Y + 2 / 3 * ((4 : ℕ) * sz N Y - ap N π w Y - cT N B Y / u), ?_,
      fun B => ⟨fun _ => le_rfl, by omega⟩⟩
    rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hT, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, mul_one] at h1 ⊢
    rw [h] at hap
    push_cast
    rcases hk with ⟨h5, h6⟩ | h5
    · rw [h5, h6]; rw [h6] at h1; push_cast
      rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
        push_cast at h1 ⊢ <;> linarith
    · rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢ <;>
        push_cast at h1 ⊢ <;> linarith
  · have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [h] at hap
    by_cases h7 : ap N π w Y = 0
    · simp only [h, h7, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
      have hTle : ∀ B, (cT N B Y / u : ℚ) ≤ tt N Y / u ∨ B ∉ big N ∨ Y ∉ B := by
        intro B
        by_cases hB : B ∈ big N ∧ Y ∈ B
        · left
          rw [hT]
          exact single_le_sum (f := fun B => (cT N B Y / u : ℚ)) (fun B _ => hTB B) (mem_filter.2 hB)
        · right; tauto
      have q1 : (cQ N Y / u : ℚ) ≤ 1 := by linarith
      by_cases hz : (tt N Y / u : ℚ) = 0
      · refine ⟨fun B => 3, ?_, fun B => ⟨by omega, fun _ => ⟨fun _ _ => ⟨by have := hTB B; linarith,
          by norm_num⟩, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega⟩⟩⟩
        rw [sum_const, nsmul_eq_mul]
        rw [hz] at h1
        linarith
      have hpos : (0 : ℚ) < tt N Y / u := lt_of_le_of_ne hT0 (Ne.symm hz)
      -- the loss `q` is shared in proportion to the block triples
      refine ⟨fun B => if B ∈ big N ∧ Y ∈ B then
        3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) else 3, ?_,
        fun B => ⟨by omega, fun _ => ⟨fun _ _ => ?_, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega⟩⟩⟩
      · have e : ∀ B ∈ 𝓢, (if B ∈ big N ∧ Y ∈ B then
            3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) else 3) =
            3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) :=
          fun B hB => ite_eq_left (mem_filter.1 hB)
        rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← hT, div_mul_cancel₀ _ hz, sum_const,
          nsmul_eq_mul]
        have := le_max_right (0 : ℚ) (cQ N Y / u - cL N Y / u)
        linarith
      · beta_reduce
        split_ifs with hB
        · have hB' := (hTle B).resolve_right (by tauto)
          set m : ℚ := max 0 (cQ N Y / u - cL N Y / u : ℚ) with hm
          have m0 : 0 ≤ m := le_max_left _ _
          have m1 : m ≤ 1 := max_le zero_le_one (by linarith)
          have m2 : 6 * m ≤ tt N Y / u := by
            rcases max_cases (0 : ℚ) (cQ N Y / u - cL N Y / u) with ⟨e, -⟩ | ⟨e, -⟩ <;>
              rw [hm, e] <;> linarith
          have k1 : m / (tt N Y / u) ≤ 1 / 6 := by rw [div_le_iff₀ hpos]; linarith
          have k2 : m / (tt N Y / u) * (cT N B Y / u) ≤ m := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
            exact mul_le_mul_of_nonneg_left hB' m0
          have k3 := mul_le_mul_of_nonneg_right k1 (hTB B)
          exact ⟨by linarith, by linarith⟩
        · exact ⟨by have := hTB B; linarith, by norm_num⟩
    · refine ⟨fun B => 3 + 0 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        fun _ _ => by linarith, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rcases (by omega : ap N π w Y = 1 ∨ ap N π w Y = 2) with h8 | h8 <;> rw [h, h8] at h3 ⊢ <;>
        push_cast at h3 ⊢ <;> linarith
  · rw [h] at hap
    rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1 ∨ 2 ≤ ap N π w Y) with h7 | h7 | h7
    · refine ⟨fun B => 3 + 0 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, fun _ _ => by linarith, by omega, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
    · refine ⟨fun B => 3 + 1 / 5 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, fun _ _ => by linarith, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
    · refine ⟨fun B => 3 + 1 / 2 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, fun _ _ => by linarith, by omega, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rcases (by omega : ap N π w Y = 2 ∨ ap N π w Y = 3) with h8 | h8 <;>
        rw [h, h8] at h1 h3 ⊢ <;> push_cast at h1 h3 ⊢ <;> linarith
  · rw [h] at hap
    rcases (by omega : ap N π w Y = 0 ∨ ap N π w Y = 1 ∨ 2 ≤ ap N π w Y) with h7 | h7 | h7
    · have q1 : (cQ N Y / u : ℚ) ≤ 4 := by
        rw [div_le_iff₀ hu, mul_comm]; exact_mod_cast (hq h7).1 h
      refine ⟨fun B => 3 + 1 / 4 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, by omega, fun _ _ => by linarith, by omega, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
    · refine ⟨fun B => 3 + 1 / 3 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, by omega, by omega, fun _ _ => by linarith, by omega, by omega,
        by omega, by omega⟩⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
    · refine ⟨fun B => 3 + 1 / 2 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, fun _ _ => by linarith, by omega,
        by omega, by omega⟩⟩⟩
      have h8 : (2 : ℚ) ≤ ap N π w Y := by exact_mod_cast h7
      rw [h] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
  · rw [h] at hap
    rcases (by omega : ap N π w Y = 0 ∨ 1 ≤ ap N π w Y) with h7 | h7
    · have q1 : (cQ N Y / u : ℚ) ≤ 7 := by
        rw [div_le_iff₀ hu, mul_comm]; exact_mod_cast (hq h7).2 h
      refine ⟨fun B => 3 + 1 / 3 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ _ => by linarith,
        by omega, by omega⟩⟩⟩
      rw [h, h7] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
    · refine ⟨fun B => 3 + 1 / 2 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        fun _ _ => by linarith, by omega⟩⟩⟩
      have h8 : (1 : ℚ) ≤ ap N π w Y := by exact_mod_cast h7
      rw [h] at h1 h3 ⊢; push_cast at h1 h3 ⊢; linarith
  · refine ⟨fun B => 3 + 1 / 2 * (cT N B Y / u), share _ ?_, fun B => ⟨by omega, fun _ => ⟨by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun _ => by linarith⟩⟩⟩
    have h6 : (6 : ℚ) ≤ sz N Y := by exact_mod_cast h
    have h7 : (0 : ℚ) ≤ ap N π w Y := by positivity
    linarith

/-- **The blocks are paid.** -/
lemma pay_D {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShE N π w u B Y (x Y)) :
    (3 : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨P, O, hPO, hdis, hP, hO⟩ := split_parts' N B
  have hPB : P ⊆ B := hPO ▸ subset_union_left
  have hOB : O ⊆ B := hPO ▸ subset_union_right
  have hcard : P.card + O.card = B.card := by rw [← hPO, card_union_of_disjoint hdis]
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ P, x Y + ∑ Y ∈ O, x Y := by rw [← hPO, sum_union hdis]
  have hδ : (B.card : ℚ) - wt B.card = 1 ∧ B.card % 2 = 1 ∨
      (B.card : ℚ) - wt B.card = 2 ∧ B.card % 2 = 0 := by
    have hwt : wt B.card + 1 = B.card ∧ B.card % 2 = 1 ∨ wt B.card + 2 = B.card ∧ B.card % 2 = 0 := by
      unfold wt; omega
    refine hwt.imp (fun h => ⟨?_, h.2⟩) fun h => ⟨?_, h.2⟩
    · have : (wt B.card : ℚ) + 1 = B.card := by exact_mod_cast h.1
      linarith
    · have : (wt B.card : ℚ) + 2 = B.card := by exact_mod_cast h.1
      linarith
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hz : ∀ Y ∈ O, 2 ≤ sz N Y := fun Y hY => by have := hO Y hY; have := sz_pos N Y; omega
  have hsh : ∀ Y ∈ O, ShF (sz N Y) (ap N π w Y) (cT N B Y / u) (x Y) := fun Y hY =>
    (hx Y (hOB hY)).more (hz Y hY)
  have hge : ∀ Y ∈ O, 2 ≤ x Y := fun Y hY => by
    have := hT0 Y
    rcases (hsh Y hY).cases (hz Y hY) with ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h <;> linarith
  have hfull : ∀ Y ∈ O, ¬ (sz N Y = 2 ∧ ap N π w Y = 0) → 3 ≤ x Y := fun Y hY hl => by
    have := hT0 Y
    rcases (hsh Y hY).cases (hz Y hY) with ⟨h1, h2, -⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ |
      ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | h
    · exact absurd ⟨h1, h2⟩ hl
    all_goals linarith
  -- the single vertices
  have hs : ∑ Y ∈ P, sz N Y = P.card := by rw [card_eq_sum_ones]; exact sum_congr rfl hP
  set D : ℚ := ∑ Y ∈ P, ((4 : ℕ) * sz N Y - ap N π w Y - cT N B Y / u : ℚ) with hD
  have hD0 : 0 ≤ D := sum_nonneg fun Y _ => sub_nonneg.2 (cT_le E S.toSysB N B Y)
  have hX : ((∑ Y ∈ P, ap N π w Y : ℕ) : ℚ) + 2 / 3 * D ≤ ∑ Y ∈ P, x Y := by
    rw [hD, mul_sum, Nat.cast_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y hY => (hx Y (hPB hY)).one (hP Y hY)
  have hX0 : 0 ≤ ∑ Y ∈ P, x Y := le_trans (by positivity) hX
  rw [hsum]
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ 3 ≤ O.card) with h0 | h0 | h0 | h0
  · -- only single vertices
    obtain rfl := card_eq_zero.1 h0
    obtain ⟨c, o, h1, F, h2⟩ := cuts E S N hPO
    rw [sum_empty, add_zero] at h2 ⊢
    rw [hs] at h1
    rw [← hD] at h2
    obtain ⟨k1, k2⟩ := pay0 hX F h2 hD0 (by omega)
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have := k2 (by omega); linarith
  · -- one other part
    obtain ⟨Y, rfl⟩ := card_eq_one.1 h0
    have hYP : Y ∉ P := fun h => disjoint_left.1 hdis h (mem_singleton_self _)
    have hY := mem_singleton_self Y
    obtain ⟨c1, o1, h1, F1, h2⟩ := cuts E S N hPO
    obtain ⟨c2, o2, h3, F2, h4⟩ := cuts E S N (B := B) (Q := insert Y P) (R := ∅) (by
      rw [union_empty, ← hPO, union_comm, insert_eq])
    rw [sum_insert hYP, sum_insert hYP, hs] at h3
    rw [sum_insert hYP, add_comm] at F2
    rw [sum_insert hYP, ← hD, sum_empty, add_zero] at h4
    rw [hs] at h1
    rw [← hD, sum_singleton] at h2
    rw [sum_singleton]
    push_cast at h4
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · by_cases hl : sz N Y = 2 ∧ ap N π w Y = 0
      · rw [hl.1, hl.2] at h4 h3
        rw [hl.2, add_zero] at F2
        push_cast at h4
        have := pay1_light (o := o1) hX hD0 (hT0 Y) F2 (by omega) (by linarith) (hge Y hY) (by omega)
        linarith
      · have := hfull Y hY hl
        linarith
    · have := pay1 (hT0 Y) hD0 hX F1 F2 (by omega) (ap_le N Y) (hz Y hY) h2 (by linarith)
        (hsh Y hY) (by omega)
      linarith
  · -- two other parts
    obtain ⟨Y, Z, hne, rfl⟩ := card_eq_two.1 h0
    have key : ∀ Y Z, Y ≠ Z → P ∪ {Y, Z} = B → Y ∉ P → Z ∉ P →
        2 ≤ sz N Z → ShF (sz N Y) (ap N π w Y) (cT N B Y / u) (x Y) →
        ShF (sz N Z) (ap N π w Z) (cT N B Z / u) (x Z) → 2 ≤ P.card →
        sz N Y = 2 → ap N π w Y = 0 → 6 ≤ ∑ Y ∈ P, x Y + (x Y + x Z) := by
      intro Y Z hne hPO hYP hZP hzZ shY shZ hP2 k1 k2
      have e1 : insert Y P ∪ {Z} = B := by rw [← hPO]; ext W; simp
      have e2 : insert Z P ∪ {Y} = B := by rw [← hPO]; ext W; simp; tauto
      obtain ⟨c1, o1, h1, F1, h2⟩ := cuts E S N e1
      obtain ⟨c2, o2, h3, F2, h4⟩ := cuts E S N e2
      rw [sum_insert hYP, sum_insert hYP, hs, k1, k2, zero_add] at h1
      rw [sum_insert hYP, k2, zero_add] at F1
      rw [sum_insert hYP, ← hD, sum_singleton, k1, k2] at h2
      rw [sum_insert hZP, sum_insert hZP, hs] at h3
      rw [sum_insert hZP, add_comm] at F2
      rw [sum_insert hZP, ← hD, sum_singleton] at h4
      push_cast at h2 h4
      have h5 : ∑ Y ∈ P, ap N π w Y ≤ P.card := hs ▸ sum_le_sum fun Y _ => ap_le N Y
      obtain ⟨o, ho⟩ := Nat.exists_eq_add_of_le h5
      exact pay2 (o := o) (hT0 Y) (hT0 Z) hD0 hX F1 F2 (by omega) (by omega) (ap_le N Z) hzZ
        (by linarith) (by linarith) (shY.light k1 k2).1 (shY.light k1 k2).2 shZ (by omega)
    have hY : Y ∈ ({Y, Z} : Finset N.P) := by simp
    have hZ : Z ∈ ({Y, Z} : Finset N.P) := by simp
    have g1 := hge Y hY
    have g2 := hge Z hZ
    have hYP : Y ∉ P := fun h => disjoint_left.1 hdis h hY
    have hZP : Z ∉ P := fun h => disjoint_left.1 hdis h hZ
    rw [sum_pair hne]
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    by_cases hl : sz N Y = 2 ∧ ap N π w Y = 0
    · have := key Y Z hne hPO hYP hZP (hz Z hZ) (hsh Y hY) (hsh Z hZ) (by omega) hl.1 hl.2
      linarith
    by_cases hl' : sz N Z = 2 ∧ ap N π w Z = 0
    · have := key Z Y hne.symm (by rw [pair_comm]; exact hPO) hZP hYP (hz Y hY)
        (hsh Z hZ) (hsh Y hY) (by omega) hl'.1 hl'.2
      linarith
    have := hfull Y hY hl
    have := hfull Z hZ hl'
    linarith
  · have h1 : (2 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
      rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun Y hY => hge Y hY
    have h2 : (3 : ℚ) ≤ O.card := by exact_mod_cast h0
    rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

include N in
lemma no_normalD : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  
  choose x hx using fun Y => exists_shareE E S N Y
  have h1 : ∑ Y : N.P, gD N π w 4 u Y ≤
      3 * Fintype.card V' - 2 * 3 * Fintype.card N.P + 2 * 4 := by
    have e1 : ∑ Y : N.P, gD N π w 4 u Y = 3 * ∑ Y : N.P, (sz N Y : ℚ) -
        2 * 3 * Fintype.card N.P + ∑ Y : N.P, (ap N π w Y : ℚ) +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gD, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le (E.card3 S.card3) N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V' := by exact_mod_cast sum_sz N
    have e4 : (∑ Y : N.P, (ap N π w Y : ℚ)) = 2 * 4 := by
      have : ∑ Y : N.P, ap N π w Y = 2 * 4 := by
        rw [← card_ge E S.toSysB, ← av_parts E S.toSysB N, av]
        congr 1; ext x; simp
      exact_mod_cast this
    rw [e1, e3, e4]; linarith
  have h2 : (Fintype.card V' : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V' + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gD N π w 4 u Y + 3 * ∑ B ∈ big N, (B.card : ℚ) := by
    have e1 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B =
        ∑ Y, ∑ B ∈ (big N).filter (fun B => Y ∈ B), x Y B := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (((big N).filter fun B => Y ∈ B).card : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, ((big N).filter fun B => Y ∈ B).card := by
        simp only [card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    rw [e1, e2, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have h4 : 3 * ∑ B ∈ big N, (B.card : ℚ) - 3 * ∑ B ∈ big N, (wt B.card : ℚ) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => pay_D E S N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib]; ring
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ 3 by norm_num)
  linarith

omit S in
/-- **The tree on the double cover.** -/
theorem exists_forest (S : SysE σ w u) (hodd : Odd (Fintype.card V')) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V' :=
  (forest_or_normal Graphic.graphicParity τ (E.card3 S.card3) hodd).resolve_right
    fun ⟨N⟩ => no_normalD E S N

end

end EvenEight
