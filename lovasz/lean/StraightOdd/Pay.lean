import StraightOdd.Parts

/-! The Payment Lemma and the sum of all payments (`SHORT_ABAC.md`, section 4). -/

namespace StraightOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Straight.Count (two_q_le ct_le_sz' split_parts' kk pp tt gX pp_le cT_zero tt_eq sing sz_one_inj
  pair_sum erase_sum)
open ExplodeSharp (pw)
open Classical

/-- The least loss of a part with `s` light and `p` heavy vertices is `min (lowA n s p) (capA n s p)`. -/
def lowA (n s p : ℕ) : ℚ := (s + 2 * p) * (s + 2 * p - 1) / 2 - p - n * (s + p - 2)
/-- The other term. -/
def capA (n s p : ℕ) : ℚ := 2 * n - n * s / 2 - p

/-- The losses: `γ` for a single heavy vertex, `pr p` for two vertices, `ls s p` for three or more
vertices that are not big. A big part pays `θ` for each of its triples in blocks. -/
structure Scheme (n : ℕ) where
  /-- loss of a single heavy vertex -/
  γ : ℚ
  /-- slope of a single heavy vertex -/
  μ : ℚ
  /-- slope of a big part -/
  θ : ℚ
  /-- loss of two vertices -/
  pr : ℕ → ℚ
  /-- loss of other parts -/
  ls : ℕ → ℕ → ℚ
  γ0 : 0 ≤ γ
  γn : γ ≤ n
  hμ : μ * (2 * n - 2) = n - γ
  θ0 : 0 ≤ θ
  θ1 : θ ≤ 1 / 2
  pr0 : ∀ p, 0 ≤ pr p
  ls0 : ∀ s p, 0 ≤ ls s p
  lsA : ∀ s p, 3 ≤ s + p → 2 * p ≤ n → lowA n s p ≤ ls s p ∨ capA n s p ≤ ls s p

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {n u : ℕ}

lemma sum_cut {ι : Type*} (S : Finset ι) (f : ι → ℚ) (a : ℚ) (ha : 0 ≤ a) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, max 0 (f i / 2 - a) ≤ max 0 ((∑ i ∈ S, f i) / 2 - a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h1 := ih fun j hj => hf j (mem_insert_of_mem hj)
    have h2 := hf i (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ j ∈ S, f j := sum_nonneg fun j hj => hf j (mem_insert_of_mem hj)
    refine (add_le_add_right h1 _).trans ?_
    rcases le_total 0 (f i / 2 - a) with h4 | h4 <;>
      rcases le_total 0 ((∑ j ∈ S, f j) / 2 - a) with h5 | h5 <;>
      simp only [max_eq_right h4, max_eq_left h4, max_eq_right h5, max_eq_left h5]
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_right (by linarith)
    · exact le_max_of_le_right (by linarith)
    · simp

section
variable (H : SysO τ w n u) {e : ℕ} (N : Normal τ e) (σ : Scheme n)

/-- number of vertices with one point in a part -/
noncomputable def ss (w : V → ℕ) (Y : N.P) : ℕ := sz N Y - pp N w Y

/-- The loss of a part. -/
noncomputable def lo (w : V → ℕ) (Y : N.P) : ℚ :=
  if sz N Y = 1 then (if pp N w Y = 0 then 0 else σ.γ) else if sz N Y = 2 then σ.pr (pp N w Y) else
    if 2 * pp N w Y ≤ n then σ.ls (ss N w Y) (pp N w Y) else max 0 (capA n (ss N w Y) (pp N w Y))

/-- What a part certainly does not use. -/
noncomputable def un (w : V → ℕ) (u : ℕ) (Y : N.P) : ℚ :=
  if sz N Y ≤ 1 then 0 else if sz N Y = 2 then max 0 (cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y)))
  else if 2 * pp N w Y ≤ n then
    min (3 / 2 * (cL N Y / u + cE N Y / u)) (gX N n u Y + lo N σ w Y)
  else (1 / 2 - σ.θ) * (tt N Y / u) + 3 / 2 * (cL N Y / u + cE N Y / u)

/-- All triples at a part, in units. -/
noncomputable def dg (u : ℕ) (Y : N.P) : ℚ := (∑ t, ct N Y t : ℕ) / u

/-- What a part gives to a block. -/
structure Sh (w : V → ℕ) (u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  light : sz N Y = 1 → pp N w Y = 0 → (n : ℚ) - cT N B Y / u ≤ x
  heavy : sz N Y = 1 → pp N w Y = 1 → σ.γ + σ.μ * (2 * n - 2 - cT N B Y / u) ≤ x
  two : sz N Y = 2 → (n : ℚ) - max 0 (cQ N Y / u - σ.pr (pp N w Y)) +
    max 0 (σ.pr (pp N w Y) - cQ N Y / u) * (cT N B Y / u / (dg N u Y - 2 * (cQ N Y / u))) ≤ x
  many : 3 ≤ sz N Y → 2 * pp N w Y ≤ n → (n : ℚ) ≤ x ∧
    n + cT N B Y / u / 2 - max 0 (capA n (ss N w Y) (pp N w Y) - σ.ls (ss N w Y) (pp N w Y)) ≤ x
  big : 3 ≤ sz N Y → n < 2 * pp N w Y → (n : ℚ) + σ.θ * (cT N B Y / u) ≤ x

include H

lemma ss_eq (Y : N.P) : (sz N Y : ℚ) = ss N w Y + pp N w Y := by
  have := pp_le (w := w) N Y
  exact_mod_cast (by unfold ss; omega : sz N Y = ss N w Y + pp N w Y)

lemma lo_nonneg (Y : N.P) : 0 ≤ lo N σ w Y := by
  unfold lo; split_ifs
  exacts [le_rfl, σ.γ0, σ.pr0 _, σ.ls0 _ _, le_max_left _ _]

/-- The pairs in a part, triples inside the part included. -/
lemma q_sharp (Y : N.P) : (2 * (cQ N Y / u) + 6 * (cE N Y / u) : ℚ) ≤
    (sz N Y + pp N w Y) * (sz N Y + pp N w Y) - sz N Y - 3 * pp N w Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 := (counts H (univ.filter fun x => N.π x = Y)).2
  have h2 : ∑ t, (((univ.filter fun x => N.π x = Y) ∩ τ t).card * ((univ.filter fun x => N.π x = Y) ∩ τ t).card -
      ((univ.filter fun x => N.π x = Y) ∩ τ t).card) = 2 * cQ N Y + 6 * cE N Y := by
    rw [cQ, cE, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    have e1 : ((univ.filter fun x => N.π x = Y) ∩ τ t).card = ct N Y t := by
      rw [ct]; congr 1; ext x; simp [and_comm]
    have e2 := ct_le H.card3 N Y t
    rw [e1]
    generalize ct N Y t = k at *
    interval_cases k <;> rfl
  have h3 : Wt w (univ.filter fun x => N.π x = Y) = sz N Y + pp N w Y := kk_eq H N Y
  have h4 : pw w (univ.filter fun x => N.π x = Y) = pp N w Y := by
    rw [pw, pp, filter_filter]
  rw [h2, h3, h4] at h1
  have h1' : (2 * cQ N Y + 6 * cE N Y + u * (sz N Y + pp N w Y + 2 * pp N w Y) : ℚ) ≤
      u * ((sz N Y + pp N w Y) * (sz N Y + pp N w Y)) := by exact_mod_cast h1
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_iff₀ hu]
  linarith

/-- For a part with three or more vertices: equation (4) and the other bound. -/
lemma many_X (Y : N.P) : gX N n u Y = tt N Y / u / 2 - capA n (ss N w Y) (pp N w Y) +
      3 / 2 * (cL N Y / u + cE N Y / u) ∧
    cL N Y / u + 3 * (cE N Y / u) - lowA n (ss N w Y) (pp N w Y) ≤ gX N n u Y := by
  obtain ⟨h1, h2, h3⟩ := part_X H N Y
  have h4 := ss_eq H N Y
  have h5 := q_sharp H N Y
  rw [h4] at h1 h5
  rw [gX, capA, lowA, h4]
  constructor <;> linarith

/-- **Payment Lemma.** Every part pays the blocks that contain it. -/
lemma exists_share (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B + un N σ w u Y ≤
      gX N n u Y + n * ((big N).filter fun B => Y ∈ B).card + lo N σ w Y ∧
    ∀ B, Sh N σ w u B Y (x B) := by
  obtain ⟨h1, h2, h3⟩ := part_X H N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hn : (5 : ℚ) ≤ n := by exact_mod_cast H.hn
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have ht0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hun : un N σ w u Y = 0 := by rw [un, ite_eq_left (by omega)]
    have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [hun, gX, lo, ite_eq_left h]
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add] at h1 h2 ⊢
    rw [h] at hp
    rcases (by omega : pp N w Y = 0 ∨ pp N w Y = 1) with h5 | h5
    · rw [ite_eq_left h5]
      simp only [h5, Nat.cast_zero, add_zero, mul_zero, mul_one, sub_zero] at h1 h2 ⊢
      refine ⟨fun B => n - (cT N B Y / u : ℚ), ?_, fun B => ⟨fun _ _ => le_rfl, by omega, by omega,
        by omega, by omega⟩⟩
      rw [sum_sub_distrib, ← hT, sum_const, nsmul_eq_mul]; linarith
    · rw [ite_eq_right (by omega)]
      simp only [h5, Nat.cast_one] at h1 h2 ⊢
      refine ⟨fun B => σ.γ + σ.μ * (2 * n - 2 - cT N B Y / u), ?_, fun B => ⟨by omega, fun _ _ => le_rfl,
        by omega, by omega, by omega⟩⟩
      have hμ0 : 0 ≤ σ.μ := by
        have := σ.hμ; have := σ.γn
        by_contra h; push Not at h; nlinarith
      have hμ1 := σ.hμ
      have hγ := σ.γ0
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, ← hT, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      rcases 𝓢.eq_empty_or_nonempty with h6 | h6
      · rw [h6, sum_empty] at hT
        rw [h6, card_empty, hT]; push_cast; linarith
      · have h7 : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
        have h8 : (tt N Y / u : ℚ) ≤ 2 * n - 2 := by linarith
        have h9 : σ.μ ≤ 1 := by
          by_contra h; push Not at h; have := σ.γ0; nlinarith
        have h10 := mul_le_mul_of_nonneg_left h8 (sub_nonneg.2 h9)
        have h11 : (𝓢.card : ℚ) * σ.γ + σ.μ * (𝓢.card * (2 * n - 2) - tt N Y / u) =
          𝓢.card * (σ.γ + σ.μ * (2 * n - 2)) - σ.μ * (tt N Y / u) := by ring
        rw [h11, hμ1]
        have h12 : (1 - σ.μ) * (2 * n - 2) = n - 2 + σ.γ := by linear_combination -hμ1
        rw [h12] at h10
        linarith
  · have hun : un N σ w u Y = max 0 (cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y))) := by
      rw [un, ite_eq_right (by omega), ite_eq_left h]
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    rw [hun, gX, lo, ite_eq_right (by omega), ite_eq_left h]
    refine ⟨fun B => n - max 0 (cQ N Y / u - σ.pr (pp N w Y)) +
      max 0 (σ.pr (pp N w Y) - cQ N Y / u) * (cT N B Y / u / (dg N u Y - 2 * (cQ N Y / u))), ?_,
      fun B => ⟨by omega, by omega, fun _ => le_rfl, by omega, by omega⟩⟩
    rw [h] at hp
    have hh := σ.pr0 (pp N w Y)
    simp only [h, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div, ← hT]
    have hd : dg N u Y = n * (2 + pp N w Y) - 2 * pp N w Y := by rw [dg, h2, h]; norm_num
    have hl : (tt N Y / u : ℚ) + cL N Y / u = dg N u Y - 2 * (cQ N Y / u) := by rw [hd]; linarith
    have hpos : 0 < dg N u Y - 2 * (cQ N Y / u) := by
      rw [hd]
      clear hl
      interval_cases pp N w Y <;> norm_num at h1 h3 ⊢ <;> linarith
    have h10 : (tt N Y / u : ℚ) / (dg N u Y - 2 * (cQ N Y / u)) ≤ 1 := by
      rw [div_le_one hpos]; linarith
    have h11 := le_max_left 0 (σ.pr (pp N w Y) - (cQ N Y / u : ℚ))
    have h12 := mul_le_mul_of_nonneg_left h10 h11
    rw [mul_one] at h12
    have h13 : max 0 (σ.pr (pp N w Y) - (cQ N Y / u : ℚ)) - max 0 ((cQ N Y / u : ℚ) - σ.pr (pp N w Y)) =
        σ.pr (pp N w Y) - cQ N Y / u := by
      rcases le_total (σ.pr (pp N w Y)) (cQ N Y / u : ℚ) with h' | h'
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty, hT]
      rw [hT] at h1
      have : (cL N Y / u : ℚ) ≥ cQ N Y / u := by
        interval_cases pp N w Y <;> norm_num at h1 h3 ⊢ <;> linarith
      have h14 := le_max_left 0 ((cQ N Y / u : ℚ) - σ.pr (pp N w Y))
      have h15 := le_max_right 0 ((cQ N Y / u : ℚ) - σ.pr (pp N w Y))
      have h16 : max 0 (cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y)) : ℚ) ≤ cL N Y / u - cQ N Y / u + σ.pr (pp N w Y) :=
        max_le (by linarith) (by linarith)
      generalize max 0 (cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y)) : ℚ) = m at h16 ⊢
      norm_num; linarith
    · have h7 : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      have h8 := le_max_left 0 ((cQ N Y / u : ℚ) - σ.pr (pp N w Y))
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      have h16 : max 0 (cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y)) : ℚ) ≤
          cL N Y / u - max 0 (cQ N Y / u - σ.pr (pp N w Y)) + 𝓢.card * max 0 (cQ N Y / u - σ.pr (pp N w Y)) :=
        max_le (by linarith) (by linarith)
      linarith
  · obtain ⟨k1, k2⟩ := many_X H N Y
    by_cases hb : 2 * pp N w Y ≤ n
    · have hl : lo N σ w Y = σ.ls (ss N w Y) (pp N w Y) := by
        rw [lo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb]
      have h0 := σ.ls0 (ss N w Y) (pp N w Y)
      have hA := σ.lsA (ss N w Y) (pp N w Y) (by unfold ss; omega) hb
      rw [un, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hb, hl]
      set a := max 0 (capA n (ss N w Y) (pp N w Y) - σ.ls (ss N w Y) (pp N w Y)) with ha
      have ha0 : 0 ≤ a := le_max_left _ _
      have ha1 : capA n (ss N w Y) (pp N w Y) - σ.ls (ss N w Y) (pp N w Y) ≤ a := le_max_right _ _
      refine ⟨fun B => n + max 0 (cT N B Y / u / 2 - a), ?_,
        fun B => ⟨by omega, by omega, by omega, fun _ _ => ⟨?_, ?_⟩, by omega⟩⟩
      · have h6 := sum_cut 𝓢 (fun B => (cT N B Y / u : ℚ)) a ha0 fun B _ => by positivity
        rw [← hT] at h6
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
        have hg : 0 ≤ gX N n u Y + σ.ls (ss N w Y) (pp N w Y) := by
          rcases hA with h7 | h7 <;> linarith
        rcases le_total 0 (tt N Y / u / 2 - a) with h7 | h7
        · rw [max_eq_right h7] at h6
          have := min_le_left (3 / 2 * (cL N Y / u + cE N Y / u) : ℚ)
            (gX N n u Y + σ.ls (ss N w Y) (pp N w Y))
          rcases max_choice 0 (capA n (ss N w Y) (pp N w Y) - σ.ls (ss N w Y) (pp N w Y)) with h8 | h8
          · rw [← ha] at h8; linarith
          · rw [← ha] at h8; linarith
        · rw [max_eq_left h7] at h6
          have := min_le_right (3 / 2 * (cL N Y / u + cE N Y / u) : ℚ)
            (gX N n u Y + σ.ls (ss N w Y) (pp N w Y))
          linarith
      · have := le_max_left 0 (cT N B Y / u / 2 - a); linarith
      · have := le_max_right 0 (cT N B Y / u / 2 - a); linarith
    · have hl : lo N σ w Y = max 0 (capA n (ss N w Y) (pp N w Y)) := by
        rw [lo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb]
      rw [un, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hb, hl]
      refine ⟨fun B => n + σ.θ * (cT N B Y / u), ?_,
        fun B => ⟨by omega, by omega, by omega, by omega, fun _ _ => le_rfl⟩⟩
      rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
      have := le_max_right 0 (capA n (ss N w Y) (pp N w Y))
      linarith

lemma un_nonneg (Y : N.P) : 0 ≤ un N σ w u Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have h1 : (0 : ℚ) ≤ 3 / 2 * (cL N Y / u + cE N Y / u) := by positivity
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  unfold un
  split_ifs with h2 h3 h4
  · exact le_rfl
  · exact le_max_left _ _
  · refine le_min h1 ?_
    obtain ⟨k1, k2⟩ := many_X H N Y
    have hl : lo N σ w Y = σ.ls (ss N w Y) (pp N w Y) := by
      rw [lo, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h4]
    have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
    have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
    have ht0 : (0 : ℚ) ≤ tt N Y / u := by positivity
    rw [hl]
    rcases σ.lsA (ss N w Y) (pp N w Y) (by unfold ss; omega) h4 with h7 | h7 <;> linarith
  · have := mul_nonneg (sub_nonneg.2 σ.θ1) (show (0 : ℚ) ≤ tt N Y / u by positivity)
    linarith

/-- **The sum of all payments.** -/
lemma paid : ∃ x : N.P → Finset N.P → ℚ, (∀ Y B, Sh N σ w u B Y (x Y B)) ∧
    ∑ B ∈ big N, ∑ Y ∈ B, x Y B + ∑ Y, un N σ w u Y ≤
      n * ∑ B ∈ big N, (B.card : ℚ) - n * ∑ B ∈ big N, (wt B.card : ℚ) - n * e + ∑ Y, lo N σ w Y := by
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  choose x hx using fun Y => exists_share H N σ Y
  refine ⟨x, fun Y => (hx Y).2, ?_⟩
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
  have h2 : (Fintype.card V : ℚ) + e + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + e + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B + ∑ Y, un N σ w u Y ≤
      ∑ Y, gX N n u Y + n * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, lo N σ w Y := by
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
    rw [e1, e2, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun Y _ => (hx Y).1
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ n by positivity)
  linarith

end

end StraightOdd
