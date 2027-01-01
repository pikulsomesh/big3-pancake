import EvenEight.OddArith
import EvenEight.Cover

/-! The count for the tree for degree 8 when there is one cycle over every pair of neighbours, that is when
`D ∩ aDa` has odd order. Every pair has a credit of two. -/

namespace EvenEight

universe u

open Finset HardCase Explode EvenAll ExplodeSharp EvenSmall
open Classical

set_option linter.unusedSectionVars false

variable {V T : Type u} [Fintype V] [Fintype T] {σ : T → Finset V} {w : V → ℕ} {u : ℕ}

section
variable (S : SysE σ w u) (N : Normal σ)

/-- the vertices of some parts -/
noncomputable def fb (Q : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ Q

/-- the number of pairs in a part -/
noncomputable def aq (w : V → ℕ) (Y : N.P) : ℕ := pw w (fb N {Y})

omit [Fintype T] in
lemma sum_fb (f : V → ℕ) (Q : Finset N.P) : ∑ x ∈ fb N Q, f x = ∑ Y ∈ Q, ∑ x ∈ fb N {Y}, f x := by
  rw [← sum_fiberwise_of_maps_to (s := fb N Q) (t := Q) (g := N.π) fun x hx => (mem_filter.1 hx).2]
  refine sum_congr rfl fun Y hY => sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [fb, mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hY, h⟩⟩

omit [Fintype T] in
lemma pw_fb (Q : Finset N.P) : pw w (fb N Q) = ∑ Y ∈ Q, aq N w Y := by
  have h : ∀ A : Finset V, pw w A = ∑ x ∈ A, if w x = 2 then 1 else 0 := fun A => by
    rw [pw, card_filter]
  rw [h, sum_fb]
  exact sum_congr rfl fun Y _ => (h _).symm

omit [Fintype T] in
lemma card_fb (Q : Finset N.P) : (fb N Q).card = ∑ Y ∈ Q, sz N Y := by
  rw [card_eq_sum_ones, sum_fb]
  refine sum_congr rfl fun Y _ => ?_
  rw [← card_eq_sum_ones, sz]; congr 1; ext x; simp [fb]

omit [Fintype T] in
lemma aq_le (Y : N.P) : aq N w Y ≤ sz N Y := by
  have := card_fb N {Y}
  rw [sum_singleton] at this
  rw [← this]; exact card_le_card (filter_subset _ _)

include S

lemma pw_add_ow (A : Finset V) : pw w A + ow w A = A.card := by
  rw [pw, ow, ← card_filter_add_card_filter_not (s := A) fun x => w x = 2]
  congr 2
  refine filter_congr fun x _ => ?_
  rcases S.w12 x with h | h <;> simp [h]

/-- Σ over the triples at a part. -/
lemma sum_ctO (Y : N.P) : ∑ t, ct N Y t = u * (4 * sz N Y + 2 * aq N w Y) := by
  have h1 : ∀ x, (univ.filter fun t => x ∈ σ t).card = u * (4 + 2 * if w x = 2 then 1 else 0) := by
    intro x
    have h := S.deg x
    rcases S.w12 x with h' | h' <;> rw [h'] at h ⊢
    · simpa using h
    · simp only [ite_true]; have : u * (4 * 2) = u * (4 + 2 * 1) + 2 * u * (2 - 1) := by ring_nf
      omega
  have hf : fb N {Y} = univ.filter fun x => N.π x = Y := by ext x; simp [fb]
  have e1 : aq N w Y = ∑ x ∈ univ.filter (fun x => N.π x = Y), if w x = 2 then 1 else 0 := by
    rw [aq, pw, card_filter, hf]
  rw [← sum_deg N Y, sum_congr rfl fun x _ => h1 x, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, e1, sz]
  ring

omit S in
/-- Triples with two vertices in a part count twice. -/
lemma cut_q (h3 : ∀ t, (σ t).card = 3) (Y : N.P) : cutc σ (fb N {Y}) + cQ N Y ≤ ∑ t, ct N Y t := by
  rw [cutc, card_filter, cQ, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ σ t, x ∈ fb N {Y}) ∧ ∃ x ∈ σ t, x ∉ fb N {Y}
  · rw [ite_eq_left h]
    obtain ⟨⟨x, hx, hxY⟩, -⟩ := h
    have : 0 < ct N Y t := card_pos.2 ⟨x, mem_filter.2 ⟨hx, by simpa [fb] using hxY⟩⟩
    split_ifs <;> omega
  · rw [ite_eq_right h]
    split_ifs <;> omega

/-- The lower bound for a cut with at most two pairs. -/
lemma C5_le (A : Finset V) (h : pw w A ≤ 2) : u * C5 (A.card + pw w A) ≤ cutc σ A + u * pw w A := by
  have h1 := cut_half4 S A h
  have h2 := pw_add_ow S A
  have e : C5 (A.card + pw w A) ≤ G4 (pw w A) (ow w A) + pw w A := by
    rw [← h2, show pw w A + ow w A + pw w A = 2 * pw w A + ow w A by ring, C5, G4]
    omega
  have := Nat.mul_le_mul_left u e
  rw [mul_add] at this
  omega

/-- `3(z-2) + 2a + l - q` -/
noncomputable def gO (w : V → ℕ) (u : ℕ) (Y : N.P) : ℚ :=
  3 * ((sz N Y : ℚ) - 2) + 2 * aq N w Y + cL N Y / u - cQ N Y / u

/-- The numbers of a part, in units. -/
lemma part_O (Y : N.P) :
    (2 * (cQ N Y / u) + 3 * (cE N Y / u) + cL N Y / u + tt N Y / u : ℚ) = 4 * sz N Y + 2 * aq N w Y ∧
    ((∑ t, ct N Y t : ℕ) / u : ℚ) = 4 * sz N Y + 2 * aq N w Y ∧
    (aq N w Y ≤ 2 → (C5 (sz N Y + aq N w Y) : ℚ) + cQ N Y / u ≤ 4 * sz N Y + 3 * aq N w Y) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have h2 := split_deg S.card3 N Y
  have h1 := sum_ctO S N Y
  have e2 : ((∑ t, ct N Y t : ℕ) / u : ℚ) = 4 * sz N Y + 2 * aq N w Y := by
    rw [div_eq_iff hu.ne', h1]; push_cast; ring
  refine ⟨?_, e2, fun h => ?_⟩
  · rw [← e2, h2]
    simp only [tt]
    push_cast
    ring
  · have h3 := cut_q N S.card3 Y
    have h4 := C5_le S (fb N {Y}) h
    rw [card_fb, sum_singleton] at h4
    have h5 : u * C5 (sz N Y + aq N w Y) + cQ N Y ≤ (∑ t, ct N Y t) + u * aq N w Y := by
      change u * C5 (sz N Y + aq N w Y) ≤ _ + u * aq N w Y at h4; omega
    have h6 : (u * C5 (sz N Y + aq N w Y) + cQ N Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) + u * aq N w Y := by
      exact_mod_cast h5
    have h7 := div_le_div_of_nonneg_right h6 hu.le
    rw [add_div, add_div, e2, mul_div_cancel_left₀ _ hu.ne', mul_div_cancel_left₀ _ hu.ne'] at h7
    linarith

lemma cT_leO (B : Finset N.P) (Y : N.P) : (cT N B Y / u : ℚ) ≤ 4 * sz N Y + 2 * aq N w Y := by
  rw [← (part_O S N Y).2.1]
  have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
    exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
  exact div_le_div_of_nonneg_right h6 (by positivity)

/-- The cut around some parts of a block. -/
lemma cutsO {B Q : Finset N.P} (h : Q ⊆ B) (hp : ∑ Y ∈ Q, aq N w Y ≤ 2) :
    (C5 (∑ Y ∈ Q, sz N Y + ∑ Y ∈ Q, aq N w Y) : ℚ) ≤ ∑ Y ∈ Q, (aq N w Y : ℚ) +
      ∑ Y ∈ Q, (4 * sz N Y + 2 * aq N w Y - 2 * (cT N B Y / u) : ℚ) + ∑ Y ∈ B, (cT N B Y / u : ℚ) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  have h1 := C5_le S (fb N Q) (by rwa [pw_fb])
  rw [pw_fb, card_fb] at h1
  have h3 : cutc σ (fb N Q) ≤ _ := cutZ N (union_sdiff_of_subset h)
  have h4 : cC N B Q + ∑ Y ∈ Q, cT N B Y = ∑ Y ∈ Q, ∑ t, ct N Y t := by
    simp only [cC, cT]
    rw [sum_comm (s := Q), sum_comm (s := Q), ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · rw [zero_add]
    · rw [sum_const_zero, add_zero]
  have h5 : ∑ Y ∈ B \ Q, cT N B Y + ∑ Y ∈ Q, cT N B Y = ∑ Y ∈ B, cT N B Y := sum_sdiff h
  have h6 : u * C5 (∑ Y ∈ Q, sz N Y + ∑ Y ∈ Q, aq N w Y) + 2 * ∑ Y ∈ Q, cT N B Y ≤
      ∑ Y ∈ Q, ∑ t, ct N Y t + ∑ Y ∈ B, cT N B Y + u * ∑ Y ∈ Q, aq N w Y := by omega
  rw [sum_congr rfl fun Y _ => sum_ctO S N Y, ← mul_sum] at h6
  have h7 : (u * C5 (∑ Y ∈ Q, sz N Y + ∑ Y ∈ Q, aq N w Y) + 2 * ∑ Y ∈ Q, cT N B Y : ℚ) ≤
      u * ∑ Y ∈ Q, (4 * sz N Y + 2 * aq N w Y) + ∑ Y ∈ B, cT N B Y + u * ∑ Y ∈ Q, aq N w Y := by
    exact_mod_cast h6
  rw [sum_sub_distrib, ← mul_sum, ← sum_div, ← sum_div]
  have e : ∀ x : ℚ, x = u * (x / u) := fun x => by field_simp
  push_cast at h7
  rw [e (∑ Y ∈ Q, (cT N B Y : ℚ)), e (∑ Y ∈ B, (cT N B Y : ℚ))] at h7
  refine le_of_mul_le_mul_left ?_ hu
  linarith

/-- What a part gives to a block. -/
structure ShO (w : V → ℕ) (u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 2 / 3 * (4 - cT N B Y / u) * (1 - aq N w Y) + (3 - cT N B Y / u / 6) * aq N w Y ≤ x
  more : 2 ≤ sz N Y → Gift (sz N Y) (aq N w Y) (cT N B Y / u) x

omit S in
/-- The larger of two linear shares can be distributed. -/
lemma sum_max {ι : Type*} (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, 0 ≤ f i) {ρ c : ℚ} (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1 / 2) (hc : 0 ≤ c) :
    ∑ i ∈ s, max (ρ * f i) (f i / 2 - c) ≤ max (ρ * ∑ i ∈ s, f i) ((∑ i ∈ s, f i) / 2 - c) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [sum_insert his, sum_insert his]
    have h2 := ih fun j hj => hf j (mem_insert_of_mem hj)
    have h3 := hf i (mem_insert_self _ _)
    have h4 : 0 ≤ ∑ j ∈ s, f j := sum_nonneg fun j hj => hf j (mem_insert_of_mem hj)
    have h5 := mul_le_mul_of_nonneg_right h1 h3
    have h6 := mul_le_mul_of_nonneg_right h1 h4
    rcases max_cases (ρ * f i) (f i / 2 - c) with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ <;>
      rcases max_cases (ρ * ∑ j ∈ s, f j) ((∑ j ∈ s, f j) / 2 - c) with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ <;>
      rw [e1] <;> rw [e2] at h2
    · exact le_max_of_le_left (by rw [mul_add]; linarith)
    all_goals exact le_max_of_le_right (by linarith)

/-- Every part pays the blocks that contain it. -/
lemma exists_shareO (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gO N w u Y + 3 * ((big N).filter fun B => Y ∈ B).card ∧
    ∀ B, ShO N w u B Y (x B) := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  obtain ⟨h1, h2, h3⟩ := part_O S N Y
  have hTB : ∀ B, (0 : ℚ) ≤ cT N B Y / u := fun B => by positivity
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hT0 : (0 : ℚ) ≤ tt N Y / u := by positivity
  have hsz := sz_pos N Y
  have hap := aq_le N (w := w) Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hQ : (0 : ℚ) ≤ cQ N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  rw [gO]
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  have hk : 𝓢.card = 0 ∧ (tt N Y / u : ℚ) = 0 ∨ (1 : ℚ) ≤ 𝓢.card := by
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · left; rw [hT, h6]; simp
    · right; exact_mod_cast card_pos.2 h6
  -- a share of the block triples
  have share : ∀ ρ c : ℚ, 0 ≤ ρ → ρ ≤ 1 / 2 → 0 ≤ c → ρ * (tt N Y / u) ≤ 3 * ((sz N Y : ℚ) - 2) +
      2 * aq N w Y + cL N Y / u - cQ N Y / u → (tt N Y / u : ℚ) / 2 - c ≤ 3 * ((sz N Y : ℚ) - 2) +
      2 * aq N w Y + cL N Y / u - cQ N Y / u →
      ∑ B ∈ 𝓢, ((3 : ℚ) + max (ρ * (cT N B Y / u)) (cT N B Y / u / 2 - c)) ≤ 3 * ((sz N Y : ℚ) - 2) +
        2 * aq N w Y + cL N Y / u - cQ N Y / u + 3 * 𝓢.card := by
    intro ρ c h0 h1 hc h h'
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    have := sum_max 𝓢 (fun B => (cT N B Y / u : ℚ)) (fun B _ => hTB B) h0 h1 hc
    rw [← hT] at this
    have := this.trans (max_le h h')
    linarith
  rcases (by omega : sz N Y = 1 ∨ 2 ≤ sz N Y) with h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => 2 / 3 * (4 - cT N B Y / u) * (1 - aq N w Y) + (3 - cT N B Y / u / 6) * aq N w Y, ?_,
      fun B => ⟨fun _ => le_rfl, by omega⟩⟩
    rw [h] at hap
    simp only [h, hq, he, Nat.cast_one, Nat.cast_zero, zero_div, mul_zero, zero_add, mul_one] at h1 ⊢
    rcases (by omega : aq N w Y = 0 ∨ aq N w Y = 1) with h7 | h7 <;> rw [h7] at h1 ⊢
    · have e : ∑ B ∈ 𝓢, (2 / 3 * (4 - (cT N B Y : ℚ) / u) * (1 - (0 : ℕ)) +
          (3 - (cT N B Y : ℚ) / u / 6) * (0 : ℕ)) = 2 / 3 * (4 * 𝓢.card - tt N Y / u) := by
        rw [hT, mul_sub, mul_sum, sum_congr rfl fun B _ => (by push_cast; ring :
          (2 / 3 * (4 - (cT N B Y : ℚ) / u) * (1 - (0 : ℕ)) + (3 - (cT N B Y : ℚ) / u / 6) * (0 : ℕ)) =
            8 / 3 - 2 / 3 * (cT N B Y / u)), sum_sub_distrib, sum_const, nsmul_eq_mul]
        ring
      rw [e]; push_cast at h1 ⊢
      rcases hk with ⟨h5, h6⟩ | h5
      · rw [h5, h6]; rw [h6] at h1; push_cast; linarith
      · linarith
    · have e : ∑ B ∈ 𝓢, (2 / 3 * (4 - (cT N B Y : ℚ) / u) * (1 - (1 : ℕ)) +
          (3 - (cT N B Y : ℚ) / u / 6) * (1 : ℕ)) = 3 * 𝓢.card - tt N Y / u / 6 := by
        rw [hT, sum_div, sum_congr rfl fun B _ => (by push_cast; ring :
          (2 / 3 * (4 - (cT N B Y : ℚ) / u) * (1 - (1 : ℕ)) + (3 - (cT N B Y : ℚ) / u / 6) * (1 : ℕ)) =
            3 - cT N B Y / u / 6), sum_sub_distrib, sum_const, nsmul_eq_mul]
        ring
      rw [e]; push_cast at h1 ⊢
      linarith
  by_cases h20 : sz N Y = 2 ∧ aq N w Y = 0
  · obtain ⟨h, h7⟩ := h20
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have h3 := h3 (by omega)
    simp only [h, h7, he, Nat.cast_ofNat, Nat.cast_zero, zero_div, mul_zero, add_zero] at h1 h3 ⊢
    norm_num [C5] at h3
    have hTle : ∀ B, (cT N B Y / u : ℚ) ≤ tt N Y / u ∨ B ∉ big N ∨ Y ∉ B := by
      intro B
      by_cases hB : B ∈ big N ∧ Y ∈ B
      · left
        rw [hT]
        exact single_le_sum (f := fun B => (cT N B Y / u : ℚ)) (fun B _ => hTB B) (mem_filter.2 hB)
      · right; tauto
    have q1 : (cQ N Y / u : ℚ) ≤ 1 := by linarith
    have mk : ∀ {B x}, 3 - (cT N B Y / u : ℚ) / 6 ≤ x ∧ 2 ≤ x → ShO N w u B Y x := fun h' =>
      ⟨by omega, fun _ => Or.inl ⟨h, h7, h'⟩⟩
    by_cases hz : (tt N Y / u : ℚ) = 0
    · refine ⟨fun B => 3, ?_, fun B => mk ⟨by have := hTB B; linarith, by norm_num⟩⟩
      rw [sum_const, nsmul_eq_mul]
      rw [hz] at h1
      linarith
    have hpos : (0 : ℚ) < tt N Y / u := lt_of_le_of_ne hT0 (Ne.symm hz)
    -- the loss `q` is shared in proportion to the block triples
    refine ⟨fun B => if B ∈ big N ∧ Y ∈ B then
      3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) else 3, ?_,
      fun B => mk ?_⟩
    · have e : ∀ B ∈ 𝓢, (if B ∈ big N ∧ Y ∈ B then
          3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) else 3) =
          3 - (max 0 (cQ N Y / u - cL N Y / u : ℚ)) / (tt N Y / u) * (cT N B Y / u) :=
        fun B hB => ite_eq_left (mem_filter.1 hB)
      rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, ← hT, div_mul_cancel₀ _ hz, sum_const,
        nsmul_eq_mul]
      have : max (0 : ℚ) (cQ N Y / u - cL N Y / u) ≤ max (0 : ℚ) (cQ N Y / u - cL N Y / u) := le_rfl
      have h8 : max (0 : ℚ) (cQ N Y / u - cL N Y / u) ≥ cQ N Y / u - cL N Y / u := le_max_right _ _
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
  have mk : ∀ (ρ c : ℚ) {B : Finset N.P}, 3 + ρ * (cT N B Y / u : ℚ) ≤
      3 + max (ρ * (cT N B Y / u : ℚ)) (cT N B Y / u / 2 - c) ∧ 3 - c + (cT N B Y / u : ℚ) / 2 ≤
      3 + max (ρ * (cT N B Y / u : ℚ)) (cT N B Y / u / 2 - c) := fun ρ c B =>
    ⟨by linarith [le_max_left (ρ * (cT N B Y / u : ℚ)) (cT N B Y / u / 2 - c)],
      by linarith [le_max_right (ρ * (cT N B Y / u : ℚ)) (cT N B Y / u / 2 - c)]⟩
  rcases (by omega : sz N Y + aq N w Y = 3 ∨ sz N Y = 4 ∧ aq N w Y = 0 ∨
    sz N Y + aq N w Y = 4 ∧ 1 ≤ aq N w Y ∨ sz N Y + aq N w Y = 5 ∨ 6 ≤ sz N Y + aq N w Y) with
    h4 | ⟨h4, h5⟩ | ⟨h4, h5⟩ | h4 | h4
  · have h3 := h3 (by omega)
    rw [h4] at h3; norm_num [C5] at h3
    have e : (sz N Y : ℚ) + aq N w Y = 3 := by exact_mod_cast h4
    have e' : (2 : ℚ) ≤ sz N Y := by exact_mod_cast h
    refine ⟨_, share 0 3 le_rfl (by norm_num) (by norm_num) (by linarith) (by linarith), fun B =>
      ⟨by omega, fun _ => Or.inr (Or.inl ⟨h, h4, ?_, ?_⟩)⟩⟩
    · linarith [(mk 0 3 (B := B)).1]
    · linarith [(mk 0 3 (B := B)).2]
  · have hq : (cQ N Y / u : ℚ) ≤ 4 := by
      rw [div_le_iff₀ hu]
      have h6 : cQ N Y = (univ.filter fun t => (σ t ∩ fb N {Y}).card = 2).card := by
        rw [cQ, card_filter]
        refine sum_congr rfl fun t _ => ?_
        have : σ t ∩ fb N {Y} = (σ t).filter fun x => N.π x = Y := by ext x; simp [fb]
        rw [this, ct]
      have h7 : ∀ x ∈ fb N {Y}, w x = 1 := by
        intro x hx
        refine (S.w12 x).resolve_right fun h => ?_
        rw [aq, pw, card_eq_zero] at h5
        exact notMem_empty x (h5 ▸ mem_filter.2 ⟨hx, h⟩)
      have h8 := S.two4 _ h7 (by rw [card_fb, sum_singleton, h4])
      rw [← h6] at h8
      have : (cQ N Y : ℚ) ≤ u * 4 := by exact_mod_cast h8
      linarith
    rw [h4, h5] at h1
    have share := share (1 / 4) 2
    rw [h4, h5] at share ⊢
    push_cast at h1 share ⊢
    refine ⟨_, share (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith), fun B =>
      ⟨by omega, fun _ => Or.inr (Or.inr (Or.inl ⟨h4, h5, ?_, ?_⟩))⟩⟩
    · linarith [(mk (1 / 4) 2 (B := B)).1]
    · linarith [(mk (1 / 4) 2 (B := B)).2]
  · have h3 := h3 (by omega)
    rw [h4] at h3; norm_num [C5] at h3
    have e : (sz N Y : ℚ) + aq N w Y = 4 := by exact_mod_cast h4
    have e' : (1 : ℚ) ≤ aq N w Y := by exact_mod_cast h5
    have e'' : (aq N w Y : ℚ) ≤ 2 := by exact_mod_cast (by omega : aq N w Y ≤ 2)
    refine ⟨_, share (1 / 6) 2 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith), fun B =>
      ⟨by omega, fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h4, h5, ?_, ?_⟩)))⟩⟩
    · linarith [(mk (1 / 6) 2 (B := B)).1]
    · linarith [(mk (1 / 6) 2 (B := B)).2]
  · have h3 := h3 (by omega)
    rw [h4] at h3; norm_num [C5] at h3
    have e : (sz N Y : ℚ) + aq N w Y = 5 := by exact_mod_cast h4
    have e'' : (aq N w Y : ℚ) ≤ 2 := by exact_mod_cast (by omega : aq N w Y ≤ 2)
    refine ⟨_, share (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith), fun B =>
      ⟨by omega, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, h4, ?_, ?_⟩))))⟩⟩
    · linarith [(mk (1 / 4) 1 (B := B)).1]
    · linarith [(mk (1 / 4) 1 (B := B)).2]
  · have e : (6 : ℚ) ≤ (sz N Y : ℚ) + aq N w Y := by exact_mod_cast h4
    refine ⟨_, share (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith), fun B =>
      ⟨by omega, fun _ => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h4, ?_⟩))))⟩⟩
    linarith [(mk (1 / 2) 0 (B := B)).1]

/-- **The blocks are paid.** -/
lemma pay_O {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShO N w u B Y (x Y)) :
    (3 : ℚ) * (B.card - wt B.card) ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨P, O, hPO, hdis, hP, hO⟩ := split_parts' N B
  have hPB : P ⊆ B := hPO ▸ subset_union_left
  have hOB : O ⊆ B := hPO ▸ subset_union_right
  have hcard : P.card + O.card = B.card := by rw [← hPO, card_union_of_disjoint hdis]
  have hsumB : ∀ f : N.P → ℚ, ∑ Y ∈ B, f Y = ∑ Y ∈ P, f Y + ∑ Y ∈ O, f Y := fun f => by
    rw [← hPO, sum_union hdis]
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
  have hg : ∀ Y ∈ O, Gift (sz N Y) (aq N w Y) (cT N B Y / u) (x Y) := fun Y hY =>
    (hx Y (hOB hY)).more (hO Y hY)
  have hge : ∀ Y ∈ O, 2 ≤ x Y := fun Y hY => ((hg Y hY).two (hT0 Y)).1
  have hfull : ∀ Y ∈ O, ¬ (sz N Y = 2 ∧ aq N w Y = 0) → 3 ≤ x Y := fun Y hY =>
    ((hg Y hY).two (hT0 Y)).2
  -- the single vertices
  have hap : ∀ Y ∈ P, aq N w Y ≤ 1 := fun Y hY => hP Y hY ▸ aq_le N Y
  obtain ⟨Q1, h1def⟩ : ∃ Q1, Q1 = P.filter fun Y => aq N w Y = 0 := ⟨_, rfl⟩
  obtain ⟨Q2, h2def⟩ : ∃ Q2, Q2 = P.filter fun Y => ¬ aq N w Y = 0 := ⟨_, rfl⟩
  have hQ : Q1 ∪ Q2 = P := by rw [h1def, h2def]; exact filter_union_filter_not_eq _ _
  have hQd : Disjoint Q1 Q2 := by rw [h1def, h2def]; exact disjoint_filter_filter_not _ _ _
  have hQ1 : ∀ Y ∈ Q1, sz N Y = 1 ∧ aq N w Y = 0 := fun Y hY => by
    rw [h1def, mem_filter] at hY; exact ⟨hP Y hY.1, hY.2⟩
  have hQ2 : ∀ Y ∈ Q2, sz N Y = 1 ∧ aq N w Y = 1 := fun Y hY => by
    rw [h2def, mem_filter] at hY; have := hap Y hY.1; exact ⟨hP Y hY.1, by omega⟩
  have hQ1P : Q1 ⊆ P := hQ ▸ subset_union_left
  have hQ2P : Q2 ⊆ P := hQ ▸ subset_union_right
  have hcP : Q2.card + Q1.card = P.card := by rw [← hQ, card_union_of_disjoint hQd, add_comm]
  have hsumP : ∀ f : N.P → ℚ, ∑ Y ∈ P, f Y = ∑ Y ∈ Q1, f Y + ∑ Y ∈ Q2, f Y := fun f => by
    rw [← hQ, sum_union hQd]
  have hnatP : ∀ f : N.P → ℕ, ∑ Y ∈ P, f Y = ∑ Y ∈ Q1, f Y + ∑ Y ∈ Q2, f Y := fun f => by
    rw [← hQ, sum_union hQd]
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℚ, T1 = ∑ Y ∈ Q1, (cT N B Y / u : ℚ) := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℚ, T2 = ∑ Y ∈ Q2, (cT N B Y / u : ℚ) := ⟨_, rfl⟩
  have p1 : 0 ≤ T1 := hT1 ▸ sum_nonneg fun Y _ => hT0 Y
  have p2 : 0 ≤ T2 := hT2 ▸ sum_nonneg fun Y _ => hT0 Y
  have p1' : T1 ≤ 4 * Q1.card := by
    rw [hT1, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun Y hY => (cT_leO S N B Y).trans (le_of_eq ?_)
    rw [(hQ1 Y hY).1, (hQ1 Y hY).2]; norm_num
  have p2' : T2 ≤ 6 * Q2.card := by
    rw [hT2, mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun Y hY => (cT_leO S N B Y).trans (le_of_eq ?_)
    rw [(hQ2 Y hY).1, (hQ2 Y hY).2]; norm_num
  have hX : sg Q2.card Q1.card T1 T2 ≤ ∑ Y ∈ P, x Y := by
    have e1 : 2 / 3 * (4 * Q1.card - T1) ≤ ∑ Y ∈ Q1, x Y := by
      have : 2 / 3 * (4 * Q1.card - T1) = ∑ Y ∈ Q1, 2 / 3 * (4 - (cT N B Y / u : ℚ)) := by
        rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hT1, mul_comm (4 : ℚ)]
      rw [this]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hPB (hQ1P hY))).one (hQ1 Y hY).1
      rw [(hQ1 Y hY).2] at this; push_cast at this; linarith
    have e2 : 3 * Q2.card - T2 / 6 ≤ ∑ Y ∈ Q2, x Y := by
      have : 3 * Q2.card - T2 / 6 = ∑ Y ∈ Q2, (3 - (cT N B Y / u : ℚ) / 6) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hT2, sum_div, mul_comm (3 : ℚ)]
      rw [this]
      refine sum_le_sum fun Y hY => ?_
      have := (hx Y (hPB (hQ2P hY))).one (hQ2 Y hY).1
      rw [(hQ2 Y hY).2] at this; push_cast at this; linarith
    rw [hsumP, sg]; linarith
  have hX0 : 0 ≤ ∑ Y ∈ P, x Y := by
    have : (0 : ℚ) ≤ Q2.card := by positivity
    unfold sg at hX; linarith
  have hBT : ∑ Y ∈ B, (cT N B Y / u : ℚ) = T1 + T2 + ∑ Y ∈ O, (cT N B Y / u : ℚ) := by
    rw [hsumB, hsumP, hT1, hT2]
  -- sums over the single vertices
  have n1 : ∑ Y ∈ Q1, sz N Y = Q1.card := by
    rw [card_eq_sum_ones]; exact sum_congr rfl fun Y hY => (hQ1 Y hY).1
  have n1' : ∑ Y ∈ Q1, aq N w Y = 0 := sum_eq_zero fun Y hY => (hQ1 Y hY).2
  have n2 : ∑ Y ∈ P, sz N Y = Q1.card + Q2.card := by
    rw [sum_congr rfl hP, ← card_eq_sum_ones]; omega
  have n2' : ∑ Y ∈ P, aq N w Y = Q2.card := by
    rw [hnatP, n1', zero_add, card_eq_sum_ones]; exact sum_congr rfl fun Y hY => (hQ2 Y hY).2
  have r1 : ∑ Y ∈ Q1, (4 * sz N Y + 2 * aq N w Y - 2 * (cT N B Y / u) : ℚ) = 4 * Q1.card - 2 * T1 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← hT1, ← Nat.cast_sum,
      ← Nat.cast_sum, n1, n1']; push_cast; ring
  have r2 : ∑ Y ∈ P, (4 * sz N Y + 2 * aq N w Y - 2 * (cT N B Y / u) : ℚ) =
      4 * Q1.card + 6 * Q2.card - 2 * T1 - 2 * T2 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
      hsumP fun Y => (cT N B Y / u : ℚ), ← hT1, ← hT2,
      ← Nat.cast_sum, ← Nat.cast_sum, n2, n2']; push_cast; ring
  have cP : Q2.card ≤ 2 → (C5 (Q1.card + 2 * Q2.card) : ℚ) ≤ Q2.card +
      (4 * Q1.card + 6 * Q2.card - 2 * T1 - 2 * T2) + (T1 + T2 + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := fun h => by
    have := cutsO S N hPB (by rw [n2']; exact h)
    rw [r2, hBT, ← Nat.cast_sum, n2, n2'] at this
    rwa [show Q1.card + 2 * Q2.card = Q1.card + Q2.card + Q2.card by ring]
  have c1 : (C5 Q1.card : ℚ) ≤ 4 * Q1.card - 2 * T1 + (T1 + T2 + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := by
    have := cutsO S N (hQ1P.trans hPB) (by rw [n1']; omega)
    rw [r1, hBT, ← Nat.cast_sum, n1, n1'] at this
    simpa using this
  have cPY : ∀ Y ∈ O, Q2.card + aq N w Y ≤ 2 → (C5 (Q1.card + 2 * Q2.card + (sz N Y + aq N w Y)) : ℚ) ≤
      Q2.card + aq N w Y + (4 * Q1.card + 6 * Q2.card - 2 * T1 - 2 * T2 +
        (4 * sz N Y + 2 * aq N w Y - 2 * (cT N B Y / u))) +
        (T1 + T2 + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := fun Y hY h => by
    have hYP : Y ∉ P := fun h => disjoint_left.1 hdis h hY
    have := cutsO S N (insert_subset (hOB hY) hPB) (by rw [sum_insert hYP, n2']; omega)
    rw [sum_insert hYP, sum_insert hYP, sum_insert hYP, sum_insert hYP, r2, hBT, ← Nat.cast_sum, n2,
      n2'] at this
    rw [show Q1.card + 2 * Q2.card + (sz N Y + aq N w Y) =
      sz N Y + (Q1.card + Q2.card) + (aq N w Y + Q2.card) by ring]
    linarith
  have c1Y : ∀ Y ∈ O, aq N w Y ≤ 2 → (C5 (Q1.card + (sz N Y + aq N w Y)) : ℚ) ≤
      aq N w Y + (4 * Q1.card - 2 * T1 + (4 * sz N Y + 2 * aq N w Y - 2 * (cT N B Y / u))) +
        (T1 + T2 + ∑ Y ∈ O, (cT N B Y / u : ℚ)) := fun Y hY h => by
    have hYP : Y ∉ Q1 := fun h => disjoint_left.1 hdis (hQ1P h) hY
    have := cutsO S N (insert_subset (hOB hY) (hQ1P.trans hPB)) (by rw [sum_insert hYP, n1']; omega)
    rw [sum_insert hYP, sum_insert hYP, sum_insert hYP, sum_insert hYP, r1, hBT, ← Nat.cast_sum, n1,
      n1'] at this
    rw [show Q1.card + (sz N Y + aq N w Y) = sz N Y + Q1.card + (aq N w Y + 0) by ring]
    push_cast at this ⊢
    linarith
  rw [hsumB]
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2 ∨ 3 ≤ O.card) with h0 | h0 | h0 | h0
  · -- only single vertices
    obtain rfl := card_eq_zero.1 h0
    rw [sum_empty, add_zero] at cP c1 ⊢
    obtain ⟨k1, k2⟩ := payO0 p1 p2 p1' p2' hX (by omega) cP c1
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    · have := k2 (by omega); linarith
  · -- one other part
    obtain ⟨Y, rfl⟩ := card_eq_one.1 h0
    have hY := mem_singleton_self Y
    have cPY := cPY Y hY
    have c1Y := c1Y Y hY
    rw [sum_singleton] at cP c1 cPY c1Y ⊢
    obtain ⟨k1, k2⟩ := payO1 p1 p2 p1' p2' hX (hT0 Y) (cT_leO S N B Y) (aq_le N Y) (hg Y hY) cP c1 cPY c1Y
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · have := k1 (by omega); linarith
    · have := k2 (by omega); linarith
  · -- two other parts
    obtain ⟨Y, Z, hne, rfl⟩ := card_eq_two.1 h0
    have hY : Y ∈ ({Y, Z} : Finset N.P) := by simp
    have hZ : Z ∈ ({Y, Z} : Finset N.P) := by simp
    have key : ∀ Y' Z', Y' ∈ ({Y, Z} : Finset N.P) → Z' ∈ ({Y, Z} : Finset N.P) →
        ∑ Y ∈ ({Y, Z} : Finset N.P), (cT N B Y / u : ℚ) = cT N B Y' / u + cT N B Z' / u →
        2 ≤ P.card → sz N Y' = 2 → aq N w Y' = 0 → 6 ≤ ∑ Y ∈ P, x Y + (x Y' + x Z') := by
      intro Y' Z' hY' hZ' e hP2 k1 k2
      have t := cT_leO S N B Y'
      have g1 := hg Y' hY'
      have c2 := cPY Y' hY'
      have c3 := cPY Z' hZ'
      rw [e] at c2 c3
      rw [k1, k2] at t g1 c2
      push_cast at t c2
      refine payO2 p1 p2 p1' p2' hX (hT0 Y') (by linarith) (hT0 Z') g1 (hg Z' hZ') (fun h => ?_)
        (fun h => ?_) (by omega)
      · have := c2 (by omega); simp only [add_zero, mul_zero] at this; linarith
      · have := c3 h; linarith
    have g1 := hge Y hY
    have g2 := hge Z hZ
    have e := sum_pair hne (f := fun Y => (cT N B Y / u : ℚ))
    rw [sum_pair hne]
    rcases hδ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h]
    · linarith
    by_cases hl : sz N Y = 2 ∧ aq N w Y = 0
    · have := key Y Z hY hZ e (by omega) hl.1 hl.2
      linarith
    by_cases hl' : sz N Z = 2 ∧ aq N w Z = 0
    · have := key Z Y hZ hY (by rw [e, add_comm]) (by omega) hl'.1 hl'.2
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
lemma no_normalO : False := by
  have hu : (0 : ℚ) < u := by exact_mod_cast S.upos
  choose x hx using fun Y => exists_shareO S N Y
  have h1 : ∑ Y : N.P, gO N w u Y ≤ 3 * Fintype.card V - 2 * 3 * Fintype.card N.P + 2 * 4 := by
    have e1 : ∑ Y : N.P, gO N w u Y = 3 * ∑ Y : N.P, (sz N Y : ℚ) -
        2 * 3 * Fintype.card N.P + 2 * ∑ Y : N.P, (aq N w Y : ℚ) +
        ((∑ Y : N.P, (cL N Y : ℚ)) / u - (∑ Y : N.P, (cQ N Y : ℚ)) / u) := by
      simp only [gO, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, sum_div]
      ring
    have e2 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by
      exact_mod_cast sum_l_le S.card3 N
    have e2' := div_le_div_of_nonneg_right e2 hu.le
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    have e4 : (∑ Y : N.P, (aq N w Y : ℚ)) ≤ 4 := by
      have : ∑ Y : N.P, aq N w Y ≤ 4 := by
        rw [← pw_fb]; exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans S.two
      exact_mod_cast this
    rw [e1, e3]; linarith
  have h2 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
    have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h3 := N.count
    exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
  have h3 : ∑ B ∈ big N, ∑ Y ∈ B, x Y B ≤
      ∑ Y, gO N w u Y + 3 * ∑ B ∈ big N, (B.card : ℚ) := by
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
    have := sum_le_sum fun B hB => pay_O S N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [← mul_sum, sum_sub_distrib]; ring
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ 3 by norm_num)
  linarith

omit N in
/-- **The tree.** -/
theorem exists_forestO (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest σ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity σ S.card3 hodd).resolve_right fun ⟨N⟩ => no_normalO S N

end

end EvenEight
