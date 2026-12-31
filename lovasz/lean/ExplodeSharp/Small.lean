import ExplodeSharp.Count

/-! The tree after a point is exploded, for degree `2n` with `14 ≤ n ≤ 25` (`EXPLODE_SHARP.md`,
section 5). A part with three or more vertices pays the share `9 / (4n - 9)` of its triples, a part
with two vertices pays only for its own double triples, and the cut around a block is used twice. -/

namespace ExplodeSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

section
variable (H : SysS τ w n u) (N : Normal τ)

/-- The share of its triples that a large part pays. -/
noncomputable def th (n : ℕ) : ℚ := 9 / (4 * n - 9)

/-- What a large part pays more than it has. -/
noncomputable def lo (n u : ℕ) (Y : N.P) : ℚ :=
  if 3 ≤ sz N Y then max 0 (th n * (tt N Y / u : ℚ) - gX N n u Y) else 0

/-- Triples that meet `Y` and are not in the block `B`. -/
noncomputable def rr (B : Finset N.P) (Y : N.P) : ℕ :=
  ∑ t, if ¬ In3 N B t ∧ Y ∈ im N t then 1 else 0

include H

/-- The cut around a small set of vertices. -/
lemma cut_small (R : Finset V) : u * (2 * n * ∑ x ∈ R, w x) ≤
    2 * (univ.filter fun t => (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R).card +
      u * ((∑ x ∈ R, w x) * ∑ x ∈ R, w x) := by
  set C := univ.filter fun t => (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R with hC
  -- pairs of vertices in `R`
  have h1 : ∑ x ∈ R, ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card =
      ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) := by
    have e1 : ∀ t, (R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card =
        ∑ x ∈ R, ∑ y ∈ R.erase x, if x ∈ τ t ∧ y ∈ τ t then 1 else 0 := by
      intro t
      rw [← offDiag_card, sum_sigma', ← card_filter]
      refine card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [mem_offDiag, mem_inter] at hp
        simp only [mem_filter, mem_sigma, mem_erase]
        exact ⟨⟨hp.1.1, fun h => hp.2.2 h.symm, hp.2.1.1⟩, hp.1.2, hp.2.1.2⟩
      · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
        simpa using h
      · rintro ⟨x, y⟩ hp
        simp only [mem_filter, mem_sigma, mem_erase] at hp
        exact ⟨(x, y), by
          simp only [mem_offDiag, mem_inter]
          exact ⟨⟨hp.1.1, hp.2.1⟩, ⟨hp.1.2.2, hp.2.2⟩, fun h => hp.1.2.1 h.symm⟩, rfl⟩
    simp only [e1, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have h2 : ∑ x ∈ R, (univ.filter fun t => x ∈ τ t).card = ∑ t, (R ∩ τ t).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, filter_mem_eq_inter]
  have h3 : 2 * ∑ t, (R ∩ τ t).card ≤
      2 * C.card + ∑ t, ((R ∩ τ t).card * (R ∩ τ t).card - (R ∩ τ t).card) := by
    rw [hC, card_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have h4 : (R ∩ τ t).card ≤ 3 := H.card3 t ▸ card_le_card inter_subset_right
    by_cases h5 : (R ∩ τ t).card = 3
    · rw [h5]; omega
    by_cases h6 : (R ∩ τ t).card = 0
    · rw [h6]; omega
    have h7 : (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R := by
      constructor
      · obtain ⟨x, hx⟩ := card_pos.1 (Nat.pos_of_ne_zero h6)
        exact ⟨x, (mem_inter.1 hx).2, (mem_inter.1 hx).1⟩
      · by_contra hcon
        push Not at hcon
        refine h5 ?_
        rw [inter_eq_right.2 hcon, H.card3]
    rw [ite_eq_left h7]
    interval_cases h8 : (R ∩ τ t).card <;> omega
  have h4 : ∑ x ∈ R, (∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card +
      u * (2 * n * w x)) ≤ ∑ x ∈ R, (2 * (univ.filter fun t => x ∈ τ t).card +
      u * (w x * ∑ y ∈ R, w y)) := by
    refine sum_le_sum fun x hx => ?_
    have k1 : ∑ y ∈ R.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
        u * (w x * ∑ y ∈ R.erase x, w y) := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    have k2 := H.deg x
    have k3 : u * (w x * ∑ y ∈ R, w y) = u * (w x * w x) + u * (w x * ∑ y ∈ R.erase x, w y) := by
      rw [← add_sum_erase R w hx]; ring
    have k4 : u * (2 * n * w x) = 2 * (u * (n * w x)) := by ring
    rw [k3, k4, ← k2]
    rcases H.w12 x with h | h <;> rw [h] at k1 ⊢ <;> omega
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h4
  rw [h1, h2] at h4
  omega

/-- The triples that meet a block and leave it. -/
lemma cut_all {B S O : Finset N.P} (hSO : S ∪ O = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∉ B) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∉ B).card ≤ cC N B S + ∑ Y ∈ O, rr N B Y := by
  have h1 : ∑ Y ∈ O, rr N B Y =
      ∑ t, ∑ Y ∈ O, if ¬ In3 N B t ∧ Y ∈ im N t then 1 else 0 := sum_comm
  rw [h1, cC, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h h2
  · obtain ⟨⟨x, hx, hxB⟩, -⟩ := h
    exact absurd (h2.2 ((mem_im N).2 ⟨x, hx, rfl⟩)) (mem_filter.1 hxB).2
  · obtain ⟨-, y, hy, hyB⟩ := h
    simp only [mem_filter, mem_univ, true_and, not_not] at hyB
    have hyi : N.π y ∈ im N t := (mem_im N).2 ⟨y, hy, rfl⟩
    rw [← hSO, mem_union] at hyB
    rcases hyB with h3 | h3
    · have := single_le_sum (f := fun Y => ct N Y t) (fun _ _ => Nat.zero_le _) h3
      have := (ct_pos N).2 hyi
      exact le_trans (by omega) (Nat.le_add_right _ _)
    · have := single_le_sum (f := fun Y => if ¬ In3 N B t ∧ Y ∈ im N t then 1 else 0)
        (fun _ _ => Nat.zero_le _) h3
      rw [ite_eq_left ⟨h2, hyi⟩] at this
      exact le_trans this (Nat.le_add_left _ _)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The triples at a part with two vertices. -/
lemma rr_two {B : Finset N.P} {Z : N.P} (h : sz N Z = 2) :
    (rr N B Z / u + cT N B Z / u + cQ N Z / u : ℚ) ≤ 4 * n - 4 ∧ (cQ N Z / u : ℚ) ≤ 4 := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (12 : ℚ) ≤ n := by exact_mod_cast (show 12 ≤ n by have := H.hn; omega)
  obtain ⟨-, h5, h9⟩ := part_X H N Z
  have h6 : rr N B Z + cT N B Z + cQ N Z ≤ ∑ t, ct N Z t := by
    rw [rr, cT, cQ, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h1 : Z ∈ im N t
    · have h2 := (ct_pos N).2 h1
      by_cases h3 : In3 N B t
      · have := ct_one H.card3 N h1 h3.1
        simp [h3, this]
      · simp only [h3, h1, not_false_eq_true, and_self, ite_true, ite_false]
        split_ifs <;> omega
    · simp [h1, ct_zero N h1]
  have h6' : (rr N B Z + cT N B Z + cQ N Z : ℚ) ≤ (∑ t, ct N Z t : ℕ) := by exact_mod_cast h6
  have h7 := div_le_div_of_nonneg_right h6' hu.le
  have h8 : (pp N w Z : ℚ) ≤ 2 := by exact_mod_cast h ▸ pp_le (w := w) N Z
  have h0 : (0 : ℚ) ≤ pp N w Z := by positivity
  rw [h5, h, add_div, add_div] at h7
  rw [h] at h9
  push_cast at h7 h9
  constructor <;> nlinarith

lemma th_pos (h14 : 14 ≤ n) : 0 < th n ∧ th n * (4 * n - 9) = 9 ∧ th n ≤ 1 / 5 := by
  have hn : (14 : ℚ) ≤ n := by exact_mod_cast h14
  have h : (0 : ℚ) < 4 * n - 9 := by linarith
  refine ⟨div_pos (by norm_num) h, div_mul_cancel₀ _ h.ne', ?_⟩
  rw [th, div_le_iff₀ h]; linarith

/-- What a part gives to a block. -/
structure ShS (w : V → ℕ) (n u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → Sh N w n u B Y x
  two : sz N Y = 2 → (n : ℚ) - cQ N Y / u ≤ x
  three : 3 ≤ sz N Y → (n : ℚ) + th n * (cT N B Y / u : ℚ) ≤ x

/-- Every part pays the blocks that contain it. -/
lemma exists_shareS (h14 : 14 ≤ n) (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + lo N n u Y ∧
    ∀ B, ShS N w n u B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (14 : ℚ) ≤ n := by exact_mod_cast h14
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · obtain ⟨x, hx, hx'⟩ := exists_share H N Y
    have hh : hX N n u Y = 0 := by rw [hX, ite_eq_right]; intro h'; have := h'.1; omega
    have hh' : lo N n u Y = 0 := by rw [lo, ite_eq_right (by omega)]
    exact ⟨x, by rw [hh', ← hh]; exact hx, fun B => ⟨fun _ => hx' B, by omega, by omega⟩⟩
  · have hh : lo N n u Y = 0 := by rw [lo, ite_eq_right (by omega)]
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => n - cQ N Y / u, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
    rw [hh, gX]
    set 𝓢 := (big N).filter (fun B => Y ∈ B)
    rw [h] at hp
    have hp' : (pp N w Y : ℚ) ≤ 2 := by exact_mod_cast hp
    have hp0 : (0 : ℚ) ≤ pp N w Y := by positivity
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
    have hq : (cQ N Y / u : ℚ) ≤ 4 := by nlinarith
    have hq0 : (0 : ℚ) ≤ cQ N Y / u := by positivity
    rw [sum_const, nsmul_eq_mul]
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]; push_cast
      nlinarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      nlinarith
  · refine ⟨fun B => n + th n * (cT N B Y / u : ℚ), ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul, lo, ite_eq_left h]
    have := le_max_right 0 (th n * (tt N Y / u : ℚ) - gX N n u Y)
    linarith

omit H in
/-- The inequality behind `lo_lt`, for the finitely many small values. -/
lemma table : ∀ n ∈ Finset.Icc 14 25, ∀ s ∈ Finset.range 4, ∀ p ∈ Finset.range 13, 3 ≤ s + p →
    2 * p ≤ n → 18 * ((n : ℤ) * (s + 2 * p) - 2 * p) - 2 * (4 * n - 9) * n * (s + p - 2) +
      (4 * n - 27) * ((s + 2 * p) * (s + 2 * p) - s - 4 * p) ≤ 6 * p * (4 * n - 9) - (if p = 0 then 0 else 1) := by
  decide +kernel

/-- **The loss of a part** is less than three times the number of its vertices of two points. -/
lemma lo_lt (h14 : 14 ≤ n) (h25 : n ≤ 25) (Y : N.P) : lo N n u Y = 0 ∨
    3 ≤ sz N Y ∧ 0 < pp N w Y ∧ lo N n u Y < 3 * pp N w Y := by
  obtain ⟨t1, t2, t3⟩ := th_pos H h14
  obtain ⟨h1, -, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (14 : ℚ) ≤ n := by exact_mod_cast h14
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
  rw [lo]
  split_ifs with h4
  swap
  · exact Or.inl rfl
  rcases le_or_gt (th n * (tt N Y / u : ℚ) - gX N n u Y) 0 with h5 | h5
  · exact Or.inl (max_eq_left h5)
  right
  rw [max_eq_right h5.le]
  refine ⟨h4, ?_⟩
  rw [gX] at h5 ⊢
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (pp_le (w := w) N Y)
  generalize pp N w Y = p at *
  rw [hs] at h1 h3 h4 h5 ⊢
  push_cast at h1 h3 h5 ⊢
  generalize (cL N Y / u : ℚ) = L at *
  generalize (cE N Y / u : ℚ) = E at *
  generalize (tt N Y / u : ℚ) = T at *
  generalize (cQ N Y / u : ℚ) = q at *
  have hp0 : (0 : ℚ) ≤ p := by positivity
  have hs0 : (0 : ℚ) ≤ s := by positivity
  have hns : (0 : ℚ) ≤ n * s := by positivity
  have hTT : th n * T ≤ 1 / 5 * T := mul_le_mul_of_nonneg_right t3 hT
  set h := th n * T - (n * (p + s - 2) + L - q) with hh
  have a1 : h ≤ 2 * n - n * s / 2 - p := by rw [hh]; nlinarith
  have hs3 : s ≤ 3 := by
    by_contra hc
    have : (4 : ℚ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
    nlinarith
  rcases Nat.lt_or_ge n (2 * p) with h6 | h6
  · have : (n : ℚ) < 2 * p := by exact_mod_cast h6
    exact ⟨by omega, by linarith⟩
  have h7 := table n (mem_Icc.2 ⟨h14, h25⟩) s (mem_range.2 (by omega)) p (mem_range.2 (by omega))
    (by omega) h6
  have h7' : (18 * ((n : ℚ) * (s + 2 * p) - 2 * p) - 2 * (4 * n - 9) * n * (s + p - 2) +
      (4 * n - 27) * ((s + 2 * p) * (s + 2 * p) - s - 4 * p)) ≤
      6 * p * (4 * n - 9) - (if p = 0 then 0 else 1) := by exact_mod_cast h7
  have hD : (0 : ℚ) < 4 * n - 9 := by linarith
  -- the triples in blocks are at most those that are not double
  have b1 : T ≤ n * (s + 2 * p) - 2 * p - 2 * q := by linarith
  have b2 : h * (4 * n - 9) ≤ 9 * (n * (s + 2 * p) - 2 * p - 2 * q) -
      (4 * n - 9) * (n * (p + s - 2) - q) := by
    have : h * (4 * n - 9) = 9 * T - (4 * n - 9) * (n * (p + s - 2) + L - q) := by
      rw [hh]; linear_combination T * t2
    rw [this]
    have := mul_nonneg hD.le hL
    linarith
  have b3 : (4 * n - 27) * (2 * q) ≤
      (4 * n - 27 : ℚ) * ((s + 2 * p) * (s + 2 * p) - s - 4 * p) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have b4 : 2 * (h * (4 * n - 9)) ≤ 6 * p * (4 * n - 9) - (if p = 0 then 0 else 1) := by linarith
  have b5 : 0 < h * (4 * n - 9) := mul_pos h5 hD
  split_ifs at b4 with h8
  · rw [h8] at b4; push_cast at b4; linarith
  · refine ⟨Nat.pos_of_ne_zero h8, ?_⟩
    refine lt_of_mul_lt_mul_right ?_ hD.le
    linarith

/-- The exceptional blocks. -/
def ExcS (w : V → ℕ) (n : ℕ) (B : Finset N.P) : Prop :=
  3 * ∑ x ∈ (sing N B)ᶜ, w x < 2 * n ∨
    (∀ Y ∈ B, sz N Y ≤ 2) ∧ ∑ x ∈ (sing N B)ᶜ, w x ≤ 12 ∧
      ∑ x ∈ univ.filter (fun x => N.π x ∉ B), w x ≤ 4

/-- **The blocks are paid**, up to one exceptional block. -/
lemma payS (h14 : 14 ≤ n) {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShS N w n u B Y (x Y)) :
    (n : ℚ) * (B.card - wt B.card) - (if ExcS N w n B then 2 * n else 0 : ℚ) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (14 : ℚ) ≤ n := by exact_mod_cast h14
  obtain ⟨t1, t2, t3⟩ := th_pos H h14
  have hδ2 : (n : ℚ) * (B.card - wt B.card) ≤ 2 * n := by
    have h1 : B.card ≤ wt B.card + 2 := by unfold wt; omega
    have h2 : (B.card : ℚ) ≤ wt B.card + 2 := by exact_mod_cast h1
    nlinarith
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hq0 : ∀ Y : N.P, (0 : ℚ) ≤ cQ N Y / u := fun Y => by positivity
  have hO6 : ∀ Y ∈ O, (n : ℚ) - 4 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · have := (hx Y (hOB hY)).two h
      have := (rr_two H N (B := B) h).2
      linarith
    · have := (hx Y (hOB hY)).three h
      have := mul_nonneg t1.le (hT0 Y)
      linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y ∧
      ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) / 2 ≤ x Y := fun Y hY => by
    have h1 := (((hx Y (hSB hY)).one (hS Y hY)).one (hS Y hY)).2
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    constructor <;> linarith
  have hOs : (n - 4 : ℚ) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => (hS0 Y hY).1
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  by_cases hexc : ExcS N w n B
  · rw [ite_eq_left hexc, hsum]; nlinarith
  rw [ite_eq_right hexc, sub_zero, hsum]
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    nlinarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sing N B := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : 3 * ∑ x ∈ A, w x < 2 * n
  · exact pay_small H N hB3 hSO hdis hS (fun Y hY => by have := hO Y hY; omega) hj x
      (fun Y hY => (hx Y (hSB hY)).one (hS Y hY)) hO6 (fun Y hY h => by
        have := (hx Y (hOB hY)).three h
        have := mul_nonneg t1.le (hT0 Y)
        linarith) hbig
  rw [not_lt] at hbig
  have hexc1 : 2 * n ≤ 3 * ∑ x ∈ Aᶜ, w x := by
    rw [hAs]; exact not_lt.1 fun h => hexc (Or.inl h)
  -- the triples outside the block at single vertices
  set c : ℚ := cC N B S / u with hc
  have hc0 : 0 ≤ c := by positivity
  have h2 : c ≤ 2 * ∑ Y ∈ S, x Y := by
    have h2 : cC N B S + ∑ Y ∈ S, cT N B Y = ∑ Y ∈ S, ∑ t, ct N Y t := by
      simp only [cC, cT]
      rw [sum_comm (s := S), sum_comm (s := S), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      split_ifs
      · rw [zero_add]
      · rw [sum_const_zero, add_zero]
    have h2' : (cC N B S : ℚ) = ∑ Y ∈ S, (((∑ t, ct N Y t : ℕ) : ℚ) - cT N B Y) := by
      rw [sum_sub_distrib, eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [hc, h2', sum_div, mul_sum]
    refine sum_le_sum fun Y hY => ?_
    have := (hS0 Y hY).2
    rw [sub_div]; linarith
  -- the cut around the single vertices
  have h4 : (4 * n * n : ℚ) ≤ 9 * (c + ∑ Y ∈ O, (cT N B Y / u : ℚ)) + 9 * n := by
    have h3 : u * (4 * n * n) ≤ 9 * (cC N B S + ∑ Y ∈ O, cT N B Y) + 9 * (u * n) :=
      (H.cut A hbig hexc1).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cutZ N hSO)) _)
    have h3' : (u * (4 * n * n) : ℚ) ≤ 9 * (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) + 9 * (u * n) := by
      exact_mod_cast h3
    rw [hc, ← sum_div, ← add_div]
    have h5 : (cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) = u * ((cC N B S + ∑ Y ∈ O, (cT N B Y : ℚ)) / u) := by
      field_simp
    rw [h5] at h3'
    refine le_of_mul_le_mul_left (a := (u : ℚ)) ?_ hu
    linarith
  -- the cut around the whole block
  have h7 : 5 ≤ ∑ x ∈ univ.filter (fun x => N.π x ∉ B), w x →
      5 * n - 25 / 2 ≤ c + ∑ Y ∈ O, (rr N B Y / u : ℚ) := by
    intro hR
    set R := univ.filter fun x => N.π x ∉ B with hRd
    have k1 := cut_all H N hSO
    rw [← hRd] at k1
    set F := (univ.filter fun t => (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R).card with hF
    have k2 : (F / u : ℚ) ≤ c + ∑ Y ∈ O, (rr N B Y / u : ℚ) := by
      rw [hc, ← sum_div, ← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast k1) hu.le
    refine le_trans ?_ k2
    rw [le_div_iff₀ hu]
    by_cases hR2 : 2 * n ≤ 3 * ∑ x ∈ R, w x
    · have k3 := H.cut R hR2 (hbig.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset fun x hx => by
        rw [mem_compl, hRd, mem_filter]
        exact fun h => h.2 (hSB (mem_filter.1 hx).2))))
      have k4 : (u * (4 * n * n) : ℚ) ≤ 9 * F + 9 * (u * n) := by exact_mod_cast k3
      have k5 : (0 : ℚ) ≤ u * (4 * n * n - 54 * n + 225 / 2) := mul_nonneg hu.le (by nlinarith)
      nlinarith
    · have k3 := cut_small H R
      rw [← hF] at k3
      set r := ∑ x ∈ R, w x
      have k4 : (u * (2 * n * r) : ℚ) ≤ 2 * F + u * (r * r) := by exact_mod_cast k3
      have k5 : (5 : ℚ) ≤ r := by exact_mod_cast hR
      have k6 : (3 * r : ℚ) ≤ 2 * n := by exact_mod_cast (not_le.1 hR2).le
      have k7 : (0 : ℚ) ≤ u * ((r - 5) * (2 * n - r - 5)) :=
        mul_nonneg hu.le (mul_nonneg (by linarith) (by linarith))
      nlinarith
  have hnn : (14 * n : ℚ) ≤ n * n := by nlinarith
  -- the weight outside the block, when all parts of `O` have two vertices
  have h8 : (∀ Y ∈ O, sz N Y = 2) → 5 ≤ ∑ x ∈ univ.filter (fun x => N.π x ∉ B), w x := by
    intro h
    by_contra hcon
    push Not at hcon
    have k1 : ∑ x ∈ Aᶜ, w x ≤ ∑ x ∈ univ.filter (fun x => N.π x ∉ B), w x +
        ∑ Y ∈ O, ∑ x ∈ univ.filter (fun x => N.π x = Y), w x := by
      rw [← sum_biUnion (fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))]
      refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (le_trans (Nat.le_add_right _ _)
        (le_of_eq (sum_union_inter (f := w))))
      rw [mem_union, mem_filter, mem_biUnion]
      by_cases h' : N.π x ∈ B
      · right
        rw [← hSO, mem_union] at h'
        exact ⟨_, h'.resolve_left fun h' => mem_compl.1 hx (mem_filter.2 ⟨mem_univ _, h'⟩),
          mem_filter.2 ⟨mem_univ _, rfl⟩⟩
      · exact Or.inl ⟨mem_univ _, h'⟩
    have k2 : ∑ Y ∈ O, ∑ x ∈ univ.filter (fun x => N.π x = Y), w x ≤ O.card • 4 := by
      refine sum_le_card_nsmul _ _ _ fun Y hY => ?_
      have k3 := h Y hY
      have : ∑ x ∈ univ.filter (fun x => N.π x = Y), w x ≤
          (univ.filter fun x => N.π x = Y).card • 2 := sum_le_card_nsmul _ _ _ fun x _ => by
        rcases H.w12 x with h | h <;> omega
      rw [sz] at k3
      rw [k3] at this
      simpa using this
    rw [smul_eq_mul] at k2
    refine hexc (Or.inr ⟨fun Y hY => ?_, ?_, by omega⟩)
    · rw [← hSO, mem_union] at hY
      rcases hY with hY | hY
      · rw [hS Y hY]; omega
      · rw [h Y hY]
    · rw [← hAs]; omega
  refine hδ2.trans ?_
  have hTn : ∀ Y ∈ O, 3 ≤ sz N Y → (n : ℚ) + th n * (cT N B Y / u : ℚ) ≤ x Y := fun Y hY h =>
    (hx Y (hOB hY)).three h
  have hcut : (4 * n - 9 : ℚ) * n ≤ 9 * (c + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := by linarith
  have hcut' : (n : ℚ) ≤ th n * (c + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := by
    refine le_of_mul_le_mul_left (a := (4 * n - 9 : ℚ)) ?_ (by linarith)
    refine hcut.trans (le_of_eq ?_)
    linear_combination -(c + ∑ Y ∈ O, (cT N B Y / u : ℚ)) * t2
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty] at h4 ⊢
    linarith
  · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    rw [sum_singleton] at h4 hcut' h7 ⊢
    rcases h23 Z (by simp) with h | h
    · have k1 := (hx Z (hOB (by simp))).two h
      obtain ⟨k2, k3⟩ := rr_two H N (B := B) h
      have k4 := h7 (h8 (by simpa using h))
      linarith
    · have k1 := hTn Z (by simp) h
      have k2 : th n * c ≤ 1 / 5 * c := mul_le_mul_of_nonneg_right t3 hc0
      linarith
  · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
    rw [sum_pair hne] at h4 hcut' h7 ⊢
    -- one part with two vertices, one with more
    have mix : ∀ Z Z' : N.P, Z ∈ ({Z₁, Z₂} : Finset N.P) → Z' ∈ ({Z₁, Z₂} : Finset N.P) →
        sz N Z = 2 → 3 ≤ sz N Z' →
        (4 * n * n : ℚ) ≤ 9 * (c + (cT N B Z / u + cT N B Z' / u : ℚ)) + 9 * n →
        (2 * n : ℚ) ≤ ∑ Y ∈ S, x Y + (x Z + x Z') := by
      intro Z Z' hZ hZ' h h' h4
      have k1 := (hx Z (hOB hZ)).two h
      obtain ⟨k2, k3⟩ := rr_two H N (B := B) h
      have k4 := hTn Z' hZ' h'
      have k5 : (0 : ℚ) ≤ rr N B Z / u := by positivity
      have k6 := hT0 Z'
      have k7 := hq0 Z
      suffices k8 : (cQ N Z / u : ℚ) ≤ c / 2 + th n * (cT N B Z' / u : ℚ) by linarith
      have k9 : th n * c ≤ 1 / 5 * c := mul_le_mul_of_nonneg_right t3 hc0
      refine le_trans ?_ (show th n * (c + cT N B Z' / u) ≤ _ by linarith)
      refine le_of_mul_le_mul_left (a := (4 * n - 9 : ℚ)) ?_ (by linarith)
      have : (4 * n - 9 : ℚ) * (th n * (c + cT N B Z' / u)) = 9 * (c + cT N B Z' / u) := by
        linear_combination (c + cT N B Z' / u : ℚ) * t2
      rw [this]
      have k10 : (0 : ℚ) ≤ (4 * n - 56) * (4 - cQ N Z / u) := mul_nonneg (by linarith) (by linarith)
      generalize (cQ N Z / u : ℚ) = q at *
      generalize (cT N B Z / u : ℚ) = T₁ at *
      generalize (cT N B Z' / u : ℚ) = T₂ at *
      clear * - k10 k2 k3 k5 k6 k7 h4 hnn hn hc0
      nlinarith
    rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
    · have k1 := (hx Z₁ (hOB (by simp))).two h
      have k2 := (hx Z₂ (hOB (by simp))).two h'
      obtain ⟨l1, l2⟩ := rr_two H N (B := B) h
      obtain ⟨l3, l4⟩ := rr_two H N (B := B) h'
      have k4 := h7 (h8 (by simpa using ⟨h, h'⟩))
      linarith
    · exact mix Z₁ Z₂ (by simp) (by simp) h h' h4
    · have := mix Z₂ Z₁ (by simp) (by simp) h' h (by linarith)
      linarith
    · have k1 := hTn Z₁ (by simp) h
      have k2 := hTn Z₂ (by simp) h'
      have := mul_nonneg t1.le (hT0 Z₁)
      have := mul_nonneg t1.le (hT0 Z₂)
      linarith

include N in
lemma no_normalS (h14 : 14 ≤ n) (h25 : n ≤ 25) : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (14 : ℚ) ≤ n := by exact_mod_cast h14
  choose x hx using fun Y => exists_shareS H N h14 Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gX N n u Y ≤ n * Fintype.card V - 2 * n * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gX N n u Y = n * ∑ Y : N.P, (sz N Y : ℚ) - 2 * n * Fintype.card N.P +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gX, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le H.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gX N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, lo N n u Y := by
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
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  let E := (big N).filter fun B => ExcS N w n B
  have h4 : n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) - E.card * (2 * n) ≤
      ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => payS H N h14 hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_sub]
  -- at most one exceptional block
  have hE1 : E.card ≤ 1 := by
    rw [card_le_one]
    intro B hB C hC
    by_contra hne
    obtain ⟨hBb, hB⟩ := mem_filter.1 hB
    obtain ⟨hCb, hC⟩ := mem_filter.1 hC
    have h5 := N.inter B (mem_filter.1 hBb).1 C (mem_filter.1 hCb).1 hne
    have h6 : ∑ y ∈ sing N B ∩ sing N C, w y ≤ 2 := by
      have h7 : (sing N B ∩ sing N C).card ≤ 1 := by
        refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
        · obtain ⟨h7, h8⟩ := mem_inter.1 hy
          exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
        · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
      calc _ ≤ (sing N B ∩ sing N C).card • 2 := sum_le_card_nsmul _ _ _ fun y _ => by
            rcases H.w12 y with h | h <;> omega
        _ ≤ 2 := by rw [smul_eq_mul]; omega
    have h7 : ∑ y, w y ≤ ∑ y ∈ (sing N B)ᶜ, w y + ∑ y ∈ (sing N C)ᶜ, w y +
        ∑ y ∈ sing N B ∩ sing N C, w y := by
      have k1 := sum_add_sum_compl (sing N B ∩ sing N C) w
      rw [compl_inter] at k1
      have k2 := sum_union_inter (s₁ := (sing N B)ᶜ) (s₂ := (sing N C)ᶜ) (f := w)
      omega
    have h8 := H.tot
    have h9 := h14
    unfold ExcS at hB hC
    omega
  have main : (3 * n : ℚ) ≤ E.card * (2 * n) + ∑ Y, lo N n u Y := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by linarith)
    linarith
  -- the parts with a loss
  let 𝓗 := univ.filter fun Y : N.P => lo N n u Y ≠ 0
  have hH : ∑ Y, lo N n u Y = ∑ Y ∈ 𝓗, lo N n u Y := by
    rw [sum_filter]
    exact sum_congr rfl fun Y _ => by by_cases h : lo N n u Y = 0 <;> simp [h]
  have hhu : ∀ Y ∈ 𝓗, 3 ≤ sz N Y ∧ 0 < pp N w Y ∧ lo N n u Y < 3 * pp N w Y := fun Y hY =>
    (lo_lt H N h14 h25 Y).resolve_left (mem_filter.1 hY).2
  have hpp : ∑ Y ∈ 𝓗, pp N w Y ≤ n := by
    refine le_trans ?_ H.two
    rw [show ∑ Y ∈ 𝓗, pp N w Y = (𝓗.biUnion fun Y => univ.filter fun x => N.π x = Y ∧ w x = 2).card from
      (card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)).symm]
    refine card_le_card fun x hx => ?_
    obtain ⟨Y, -, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  have hle : ∑ Y ∈ 𝓗, lo N n u Y ≤ 3 * (∑ Y ∈ 𝓗, pp N w Y : ℕ) := by
    push_cast
    rw [mul_sum]
    exact sum_le_sum fun Y hY => (hhu Y hY).2.2.le
  rw [hH] at main
  have hEQ : (E.card : ℚ) ≤ 1 := by exact_mod_cast hE1
  rcases E.eq_empty_or_nonempty with h0 | ⟨B, hB⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_add] at main
    rcases 𝓗.eq_empty_or_nonempty with h5 | h5
    · rw [h5, sum_empty] at main; linarith
    · have h6 : ∑ Y ∈ 𝓗, lo N n u Y < 3 * (∑ Y ∈ 𝓗, pp N w Y : ℕ) := by
        push_cast
        rw [mul_sum]
        exact sum_lt_sum_of_nonempty h5 fun Y hY => (hhu Y hY).2.2
      have h7 : ((∑ Y ∈ 𝓗, pp N w Y : ℕ) : ℚ) ≤ n := by exact_mod_cast hpp
      linarith
  -- parts with a loss lie outside an exceptional block
  have h5 : 2 * ∑ Y ∈ 𝓗, pp N w Y ≤ ∑ Y ∈ 𝓗, kk N w Y := by
    rw [mul_sum]
    refine sum_le_sum fun Y _ => ?_
    have := kk_eq H N Y
    have := pp_le (w := w) N Y
    omega
  have h6 : ∀ R : Finset V, (∀ x, 3 ≤ sz N (N.π x) → x ∈ R) → ∑ Y ∈ 𝓗, kk N w Y ≤ ∑ x ∈ R, w x := by
    intro R hR
    simp only [kk]
    rw [← sum_biUnion (fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))]
    refine sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨Y, hY, hx⟩ := mem_biUnion.1 hx
    exact hR x (by rw [(mem_filter.1 hx).2]; exact (hhu Y hY).1)
  have h7 : 3 * ∑ Y ∈ 𝓗, pp N w Y < n := by
    have hn' := h14
    rcases (mem_filter.1 hB).2 with h8 | ⟨h8, -, h9⟩
    · have := h6 (sing N B)ᶜ fun x hx => mem_compl.2 fun h => by
        have := (mem_filter.1 h).2.2
        omega
      omega
    · have := h6 (univ.filter fun x => N.π x ∉ B) fun x hx =>
        mem_filter.2 ⟨mem_univ _, fun h => by have := h8 _ h; omega⟩
      omega
  have h7' : (3 * (∑ Y ∈ 𝓗, pp N w Y : ℕ) : ℚ) < n := by exact_mod_cast h7
  nlinarith

omit H in
/-- **The tree**, for every `n ≥ 14`. -/
theorem SysS.exists_forest_all (H : SysS τ w n u) (h14 : 14 ≤ n) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V := by
  rcases Nat.lt_or_ge n 26 with h | h
  · exact (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right
      fun ⟨N⟩ => no_normalS H N h14 (by omega)
  · exact H.exists_forest h hodd

end

end ExplodeSharp
