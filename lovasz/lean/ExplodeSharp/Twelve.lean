import ExplodeSharp.Small

/-! The tree after a point is exploded, for degree `24` (`EXPLODE_SHARP.md`, section 6). The cut
bound is the exact minimum, and a part with three or more vertices pays for its triples in a block
only when it has at least 28 of them. -/

namespace ExplodeSharp

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {u : ℕ}

/-- The two conditions used for degree 24 only: the exact cut bound, and one vertex more. -/
structure Sys12 (τ : T → Finset V) (w : V → ℕ) (u : ℕ) : Prop extends SysS τ w 12 u where
  tot' : 25 ≤ ∑ x, w x
  cut' : ∀ A : Finset V, 8 ≤ ∑ x ∈ A, w x → 8 ≤ ∑ x ∈ Aᶜ, w x →
    56 * u ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

section
variable (H : Sys12 τ w u) (N : Normal τ)

/-- What a large part pays for its triples in a block. -/
def fp (T : ℚ) : ℚ := max 0 (T / 2 - 14)

/-- What a large part pays more than it has. -/
noncomputable def lt (u : ℕ) (Y : N.P) : ℚ :=
  if 3 ≤ sz N Y then max 0 (fp (tt N Y / u : ℚ) - gX N 12 u Y) else 0

/-- What a part gives to a block. -/
structure ShT (w : V → ℕ) (u : ℕ) (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → Sh N w 12 u B Y x
  two : sz N Y = 2 → (12 : ℚ) - cQ N Y / u ≤ x
  three : 3 ≤ sz N Y → (12 : ℚ) + fp (cT N B Y / u : ℚ) ≤ x

lemma sum_fp {ι : Type*} (S : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ S, 0 ≤ f i) :
    ∑ i ∈ S, fp (f i) ≤ fp (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp [fp]
  | insert i S hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h1 := ih fun j hj => hf j (mem_insert_of_mem hj)
    have h2 := hf i (mem_insert_self _ _)
    have h3 : 0 ≤ ∑ j ∈ S, f j := sum_nonneg fun j hj => hf j (mem_insert_of_mem hj)
    refine (add_le_add_right h1 _).trans ?_
    unfold fp
    rcases max_cases (0 : ℚ) (f i / 2 - 14) with ⟨e1, e1'⟩ | ⟨e1, e1'⟩ <;>
    rcases max_cases (0 : ℚ) ((∑ j ∈ S, f j) / 2 - 14) with ⟨e2, e2'⟩ | ⟨e2, e2'⟩ <;>
    rcases max_cases (0 : ℚ) ((f i + ∑ j ∈ S, f j) / 2 - 14) with ⟨e3, e3'⟩ | ⟨e3, e3'⟩ <;>
    rw [e1, e2, e3] <;> linarith

include H

/-- Every part pays the blocks that contain it. -/
lemma exists_shareT (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤
      gX N 12 u Y + (12 : ℕ) * ((big N).filter fun B => Y ∈ B).card + lt N u Y ∧
    ∀ B, ShT N w u B Y (x B) := by
  have HS := H.toSysS
  obtain ⟨h1, h2, h3⟩ := part_X HS N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hT : (tt N Y / u : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ) := by
    rw [tt_eq, ← sum_div]; push_cast; rfl
  have hsz := sz_pos N Y
  have hp := pp_le (w := w) N Y
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · obtain ⟨x, hx, hx'⟩ := exists_share HS N Y
    have hh : hX N 12 u Y = 0 := by rw [hX, ite_eq_right]; intro h'; have := h'.1; omega
    have hh' : lt N u Y = 0 := by rw [lt, ite_eq_right (by omega)]
    exact ⟨x, by rw [hh', ← hh]; exact hx, fun B => ⟨fun _ => hx' B, by omega, by omega⟩⟩
  · have hh : lt N u Y = 0 := by rw [lt, ite_eq_right (by omega)]
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    refine ⟨fun B => 12 - cQ N Y / u, ?_, fun B => ⟨by omega, fun _ => le_rfl, by omega⟩⟩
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
      linarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      nlinarith
  · refine ⟨fun B => 12 + fp (cT N B Y / u : ℚ), ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl⟩⟩
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, lt, ite_eq_left h, hT]
    have h4 := sum_fp ((big N).filter fun B => Y ∈ B) (fun B => (cT N B Y / u : ℚ))
      fun B _ => by positivity
    have := le_max_right 0 (fp (∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y / u : ℚ)) - gX N 12 u Y)
    push_cast
    linarith

/-- **The loss of a part.** -/
lemma lt_le (Y : N.P) : lt N u Y = 0 ∨ 3 ≤ sz N Y ∧ 0 < pp N w Y ∧
    (3 * lt N u Y ≤ 7 * pp N w Y ∨ 7 ≤ pp N w Y ∧ lt N u Y ≤ 24 - pp N w Y) := by
  obtain ⟨h1, -, h3⟩ := part_X H.toSysS N Y
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have hL : (0 : ℚ) ≤ cL N Y / u := by positivity
  have hE : (0 : ℚ) ≤ cE N Y / u := by positivity
  have hT : (0 : ℚ) ≤ tt N Y / u := by positivity
  rw [lt]
  split_ifs with h4
  swap
  · exact Or.inl rfl
  rcases le_or_gt (fp (tt N Y / u : ℚ) - gX N 12 u Y) 0 with h5 | h5
  · exact Or.inl (max_eq_left h5)
  right
  rw [max_eq_right h5.le]
  refine ⟨h4, ?_⟩
  rw [gX, fp] at h5 ⊢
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
  generalize hh : max 0 (T / 2 - 14) - _ = h at *
  -- two bounds, for a part that pays for triples and for one that does not
  have key : h ≤ 10 - 6 * s - p ∨ h ≤ 24 - 6 * s - p ∧
      2 * h ≤ (s + 2 * p) * (s + 2 * p) - s - 4 * p - 24 * (s + p - 2) := by
    rcases max_cases (0 : ℚ) (T / 2 - 14) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hh
    · right; constructor <;> linarith
    · left; linarith
  have hs3 : s ≤ 3 := by
    by_contra hc
    have : (4 : ℚ) ≤ s := by exact_mod_cast (by omega : 4 ≤ s)
    rcases key with k | ⟨k, -⟩ <;> linarith
  rcases Nat.lt_or_ge p 7 with h7 | h7
  · clear hh h1 h3
    interval_cases s <;> interval_cases p <;> first
      | omega
      | (exfalso; rcases key with k | ⟨k, k'⟩ <;> push_cast at * <;> linarith)
      | (refine ⟨by norm_num, Or.inl ?_⟩
         rcases key with k | ⟨k, k'⟩ <;> push_cast at * <;> linarith)
  · refine ⟨by omega, Or.inr ⟨h7, ?_⟩⟩
    rcases key with k | ⟨k, -⟩ <;> linarith

omit H in
lemma fp_nn (T : ℚ) : 0 ≤ fp T := le_max_left _ _

omit H in
/-- The triples that leave the single vertices of a block together with one more part. -/
lemma cut_part {B S : Finset N.P} {Z Z' : N.P} (hSO : S ∪ {Z, Z'} = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Z S) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ insert Z S).card ≤
      cC N B S + rr N B Z + cT N B Z' := by
  rw [cC, rr, cT, ← sum_add_distrib, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Z S) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ insert Z S
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := h
  simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hxS hyS
  have hxi : N.π x ∈ im N t := (mem_im N).2 ⟨x, hx, rfl⟩
  have hyi : N.π y ∈ im N t := (mem_im N).2 ⟨y, hy, rfl⟩
  by_cases h2 : In3 N B t
  · have h3 := h2.2 hyi
    rw [← hSO, mem_union, mem_insert, mem_singleton] at h3
    have h4 : N.π y = Z' := by tauto
    have := (ct_pos N).2 hyi
    rw [h4] at this
    simp only [h2, ite_true]
    omega
  · rcases hxS with h3 | h3
    · rw [h3] at hxi
      simp only [h2, hxi, not_false_eq_true, and_self, ite_true, ite_false]
      omega
    · have := single_le_sum (f := fun Y => ct N Y t) (fun _ _ => Nat.zero_le _) h3
      have := (ct_pos N).2 hxi
      simp only [h2, ite_false]
      omega

/-- What a block may lack. -/
noncomputable def ls (w : V → ℕ) (B : Finset N.P) : ℚ :=
  if ∑ x ∈ (sing N B)ᶜ, w x ≤ 11 then 24 else if ∑ x ∈ (sing N B)ᶜ, w x ≤ 14 then 4 else 0

set_option maxHeartbeats 1000000 in
/-- **The blocks are paid**, up to blocks with few points outside their single vertices. -/
lemma payT {B : Finset N.P} (hB : B ∈ big N) (x : N.P → ℚ) (hx : ∀ Y ∈ B, ShT N w u B Y (x Y)) :
    ((12 : ℕ) : ℚ) * (B.card - wt B.card) - ls N w B ≤ ∑ Y ∈ B, x Y := by
  obtain ⟨hB', hB3⟩ := mem_filter.1 hB
  obtain ⟨S, O, hSO, hdis, hS, hO⟩ := split_parts' N B
  have hSB : S ⊆ B := hSO ▸ subset_union_left
  have hOB : O ⊆ B := hSO ▸ subset_union_right
  have hsum : ∑ Y ∈ B, x Y = ∑ Y ∈ S, x Y + ∑ Y ∈ O, x Y := by rw [← hSO, sum_union hdis]
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  have HS := H.toSysS
  have hδ2 : ((12 : ℕ) : ℚ) * (B.card - wt B.card) ≤ 24 := by
    have h1 : B.card ≤ wt B.card + 2 := by unfold wt; omega
    have h2 : (B.card : ℚ) ≤ wt B.card + 2 := by exact_mod_cast h1
    push_cast; linarith
  have h23 : ∀ Y ∈ O, sz N Y = 2 ∨ 3 ≤ sz N Y := fun Y hY => by have := hO Y hY; omega
  have hT0 : ∀ Y, (0 : ℚ) ≤ cT N B Y / u := fun Y => by positivity
  have hq0 : ∀ Y : N.P, (0 : ℚ) ≤ cQ N Y / u := fun Y => by positivity
  have hO6 : ∀ Y ∈ O, ((12 : ℕ) : ℚ) - 4 ≤ x Y := fun Y hY => by
    rcases h23 Y hY with h | h
    · have := (hx Y (hOB hY)).two h
      have := (rr_two HS N (B := B) h).2
      push_cast; linarith
    · have := (hx Y (hOB hY)).three h
      have := fp_nn (cT N B Y / u : ℚ)
      push_cast; linarith
  have hS0 : ∀ Y ∈ S, 0 ≤ x Y ∧
      ((∑ t, ct N Y t : ℕ) / u - cT N B Y / u : ℚ) / 2 ≤ x Y := fun Y hY => by
    have h1 := (((hx Y (hSB hY)).one (hS Y hY)).one (hS Y hY)).2
    have h6 : (cT N B Y : ℚ) ≤ (∑ t, ct N Y t : ℕ) := by
      exact_mod_cast sum_le_sum fun t _ => by split_ifs <;> simp
    have := div_le_div_of_nonneg_right h6 hu.le
    constructor <;> linarith
  have hOs : (((12 : ℕ) : ℚ) - 4) * O.card ≤ ∑ Y ∈ O, x Y := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hO6
  have hSs : 0 ≤ ∑ Y ∈ S, x Y := sum_nonneg fun Y hY => (hS0 Y hY).1
  have hO0 : (0 : ℚ) ≤ O.card := by positivity
  push_cast at hOs
  have hls : 0 ≤ ls N w B := by unfold ls; split_ifs <;> norm_num
  rw [hsum]
  by_cases hexc : ∑ x ∈ (sing N B)ᶜ, w x ≤ 11
  · rw [ls, ite_eq_left hexc]; linarith
  rcases (by omega : 3 ≤ O.card ∨ O.card ≤ 2) with hj | hj
  · have : (3 : ℚ) ≤ O.card := by exact_mod_cast hj
    linarith
  set A := univ.filter fun x => N.π x ∈ S with hA
  have hAs : A = sing N B := by
    ext x
    simp only [hA, sing, mem_filter, mem_univ, true_and]
    refine ⟨fun h => ⟨hSB h, hS _ h⟩, fun ⟨h, h'⟩ => ?_⟩
    rw [← hSO, mem_union] at h
    exact h.resolve_right fun h => by have := hO _ h; omega
  by_cases hbig : 3 * ∑ x ∈ A, w x < 2 * 12
  · refine (sub_le_self _ hls).trans ?_
    exact pay_small HS N (Or.inl rfl) hB3 hSO hdis hS (fun Y hY => by have := hO Y hY; omega) hj x
      (fun Y hY => (hx Y (hSB hY)).one (hS Y hY)) hO6 (fun Y hY h => by
        have := (hx Y (hOB hY)).three h
        have := fp_nn (cT N B Y / u : ℚ)
        push_cast; linarith) hbig
  rw [not_lt] at hbig
  have hA8 : 8 ≤ ∑ x ∈ A, w x := by omega
  have hout : 12 ≤ ∑ x ∈ Aᶜ, w x := by rw [hAs]; omega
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
  have todiv : ∀ {k F M : ℕ}, k * u ≤ F → F ≤ M → (k : ℚ) ≤ (M : ℚ) / u := fun h h' => by
    rw [le_div_iff₀ hu]; exact_mod_cast h.trans h'
  -- the cut around the single vertices
  have h4 : 56 ≤ c + ∑ Y ∈ O, (cT N B Y / u : ℚ) := by
    have := todiv (H.cut' A hA8 (by omega)) (cutZ N hSO)
    rw [hc, ← sum_div, ← add_div]
    push_cast at this; linarith
  -- the cut around the whole block
  set R := univ.filter fun x => N.π x ∉ B with hRd
  have hAR : A ⊆ Rᶜ := fun x hx => by
    rw [mem_compl, hRd, mem_filter]
    exact fun h => h.2 (hSB (mem_filter.1 hx).2)
  have hRR := cut_all HS N hSO
  rw [← hRd] at hRR
  have h7 : 7 ≤ ∑ x ∈ R, w x → 56 ≤ c + ∑ Y ∈ O, (rr N B Y / u : ℚ) := by
    intro hR
    have key : 56 * u ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R).card := by
      rcases Nat.eq_or_lt_of_le hR with h | h
      · have k3 := cut_small HS R
        rw [← h] at k3
        omega
      · exact H.cut' R h (hA8.trans (sum_le_sum_of_subset hAR))
    have := todiv key hRR
    rw [hc, ← sum_div, ← add_div]
    push_cast at this; linarith
  have h7' : 4 ≤ ∑ x ∈ R, w x → 40 ≤ c + ∑ Y ∈ O, (rr N B Y / u : ℚ) := by
    intro hR
    by_cases h : 7 ≤ ∑ x ∈ R, w x
    · have := h7 h; linarith
    have k3 := cut_small HS R
    have key : 40 * u ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ R) ∧ ∃ x ∈ τ t, x ∉ R).card := by
      push Not at h
      interval_cases ∑ x ∈ R, w x <;> omega
    have := todiv key hRR
    rw [hc, ← sum_div, ← add_div]
    push_cast at this; linarith
  -- weights of parts
  have hsz2 : ∀ Y, sz N Y = 2 → ∑ x ∈ univ.filter (fun x => N.π x = Y), w x ≤ 4 := by
    intro Y k3
    have : ∑ x ∈ univ.filter (fun x => N.π x = Y), w x ≤
        (univ.filter fun x => N.π x = Y).card • 2 := sum_le_card_nsmul _ _ _ fun x _ => by
      rcases H.w12 x with h | h <;> omega
    rw [sz] at k3
    rw [k3] at this
    simpa using this
  have k1 : ∑ x ∈ Aᶜ, w x ≤ ∑ x ∈ R, w x +
      ∑ Y ∈ O, ∑ x ∈ univ.filter (fun x => N.π x = Y), w x := by
    rw [← sum_biUnion (fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
      hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))]
    refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (le_trans (Nat.le_add_right _ _)
      (le_of_eq (sum_union_inter (f := w))))
    rw [mem_union, hRd, mem_filter, mem_biUnion]
    by_cases h' : N.π x ∈ B
    · right
      rw [← hSO, mem_union] at h'
      exact ⟨_, h'.resolve_left fun h' => mem_compl.1 hx (mem_filter.2 ⟨mem_univ _, h'⟩),
        mem_filter.2 ⟨mem_univ _, rfl⟩⟩
    · exact Or.inl ⟨mem_univ _, h'⟩
  refine (sub_le_sub_right hδ2 _).trans ?_
  have hf : ∀ T : ℚ, T / 2 - 14 ≤ fp T := fun T => le_max_right _ _
  rcases (by omega : O.card = 0 ∨ O.card = 1 ∨ O.card = 2) with h0 | h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty] at h4 ⊢
    linarith
  · obtain ⟨Z, rfl⟩ := card_eq_one.1 h0
    rw [sum_singleton] at h4 h7 k1 ⊢
    rcases h23 Z (by simp) with h | h
    · have l1 := (hx Z (hOB (by simp))).two h
      obtain ⟨l2, l3⟩ := rr_two HS N (B := B) h
      have l4 := h7 (by have := hsz2 Z h; omega)
      push_cast at l2
      linarith
    · have l1 := (hx Z (hOB (by simp))).three h
      have := hf (cT N B Z / u)
      linarith
  · obtain ⟨Z₁, Z₂, hne, rfl⟩ := card_eq_two.1 h0
    rw [sum_pair hne] at h4 h7 h7' k1 ⊢
    -- one part with two vertices, one with more
    have mix : ∀ Z Z' : N.P, S ∪ {Z, Z'} = B → sz N Z = 2 → 3 ≤ sz N Z' →
        56 ≤ c + (cT N B Z / u + cT N B Z' / u : ℚ) → 24 ≤ ∑ Y ∈ S, x Y + (x Z + x Z') := by
      intro Z Z' hB2 h h' h4
      have hZ : Z ∈ B := hB2 ▸ mem_union_right _ (by simp)
      have hZ' : Z' ∈ B := hB2 ▸ mem_union_right _ (by simp)
      have l1 := (hx Z hZ).two h
      obtain ⟨l2, l3⟩ := rr_two HS N (B := B) h
      have l4 := (hx Z' hZ').three h'
      have l5 := hf (cT N B Z' / u)
      have l6 : 56 ≤ c + (rr N B Z / u + cT N B Z' / u : ℚ) := by
        set E := univ.filter fun x => N.π x ∈ insert Z S with hE
        have m1 : 8 ≤ ∑ x ∈ E, w x := hA8.trans (sum_le_sum_of_subset fun x hx =>
          mem_filter.2 ⟨mem_univ _, mem_insert_of_mem (mem_filter.1 hx).2⟩)
        have m2 : ∑ x ∈ Aᶜ, w x ≤ ∑ x ∈ Eᶜ, w x + ∑ x ∈ univ.filter (fun x => N.π x = Z), w x := by
          refine le_trans (sum_le_sum_of_subset fun x hx => ?_) (le_trans (Nat.le_add_right _ _)
            (le_of_eq (sum_union_inter (f := w))))
          rw [mem_union, mem_compl, hE, mem_filter, mem_filter, mem_insert]
          by_cases e : N.π x = Z
          · exact Or.inr ⟨mem_univ _, e⟩
          · refine Or.inl fun ⟨_, e'⟩ => mem_compl.1 hx (mem_filter.2 ⟨mem_univ _, e'.resolve_left e⟩)
        have m3 := hsz2 Z h
        have := todiv (H.cut' E m1 (by omega)) (cut_part N hB2)
        rw [hc, ← add_div, ← add_div]
        push_cast at this
        rw [add_assoc] at this
        linarith
      have l7 := fp_nn (cT N B Z' / u : ℚ)
      push_cast at l2
      linarith
    rcases h23 Z₁ (by simp) with h | h <;> rcases h23 Z₂ (by simp) with h' | h'
    · have l1 := (hx Z₁ (hOB (by simp))).two h
      have l2 := (hx Z₂ (hOB (by simp))).two h'
      obtain ⟨l3, l4⟩ := rr_two HS N (B := B) h
      obtain ⟨l5, l6⟩ := rr_two HS N (B := B) h'
      have l7 := hsz2 Z₁ h
      have l8 := hsz2 Z₂ h'
      have l9 := h7' (by omega)
      push_cast at l3 l5
      rw [ls, ite_eq_right hexc]
      split_ifs with h14
      · linarith
      · have l10 := h7 (by rw [← hAs] at h14; omega)
        linarith
    · have := mix Z₁ Z₂ hSO h h' h4
      linarith
    · have := mix Z₂ Z₁ (by rw [pair_comm]; exact hSO) h' h (by linarith)
      linarith
    · have l1 := (hx Z₁ (hOB (by simp))).three h
      have l2 := (hx Z₂ (hOB (by simp))).three h'
      have := fp_nn (cT N B Z₁ / u : ℚ)
      have := fp_nn (cT N B Z₂ / u : ℚ)
      linarith

include N in
lemma no_normalT : False := by
  have HS := H.toSysS
  have hu : (0 : ℚ) < u := by exact_mod_cast H.upos
  choose x hx using fun Y => exists_shareT H N Y
  -- the sum of all parts
  have h1 : ∑ Y : N.P, gX N 12 u Y ≤ ((12 : ℕ) : ℚ) * Fintype.card V - 2 * ((12 : ℕ) : ℚ) * Fintype.card N.P := by
    have e1 : ∑ Y : N.P, gX N 12 u Y = ((12 : ℕ) : ℚ) * ∑ Y : N.P, (sz N Y : ℚ) - 2 * ((12 : ℕ) : ℚ) * Fintype.card N.P +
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
      ∑ Y, gX N 12 u Y + ((12 : ℕ) : ℚ) * ∑ B ∈ big N, (B.card : ℚ) + ∑ Y, lt N u Y := by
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
  have h4 : ((12 : ℕ) : ℚ) * ∑ B ∈ big N, (B.card : ℚ) - ((12 : ℕ) : ℚ) * ∑ B ∈ big N, (wt B.card : ℚ) -
      ∑ B ∈ big N, ls N w B ≤ ∑ B ∈ big N, ∑ Y ∈ B, x Y B := by
    have := sum_le_sum fun B hB => payT H N hB (fun Y => x Y B) fun Y _ => (hx Y).2 B
    refine le_trans (le_of_eq ?_) this
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, mul_sub]
  have main : (36 : ℚ) ≤ ∑ B ∈ big N, ls N w B + ∑ Y, lt N u Y := by
    push_cast at h1 h3 h4; linarith
  -- the blocks that may lack something
  let o : Finset N.P → ℕ := fun B => ∑ x ∈ (sing N B)ᶜ, w x
  let E := (big N).filter fun B => o B ≤ 14
  have hE : ∑ B ∈ big N, ls N w B = ∑ B ∈ E, ls N w B := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rfl
    · have h' : ¬ ∑ x ∈ (sing N B)ᶜ, w x ≤ 14 := h
      rw [ls, ite_eq_right (by omega), ite_eq_right h']
  have hw : ∀ S : Finset V, S.card ≤ 1 → ∑ y ∈ S, w y ≤ 2 := fun S hS =>
    calc _ ≤ S.card • 2 := sum_le_card_nsmul _ _ _ fun y _ => by
          rcases H.w12 y with h | h <;> omega
      _ ≤ 2 := by rw [smul_eq_mul]; omega
  have hint : ∀ B ∈ E, ∀ C ∈ E, B ≠ C → ∑ y ∈ sing N B ∩ sing N C, w y ≤ 2 := by
    intro B hB C hC hne
    refine hw _ ?_
    have h5 := N.inter B (mem_filter.1 (mem_filter.1 hB).1).1 C
      (mem_filter.1 (mem_filter.1 hC).1).1 hne
    refine le_trans (card_le_card_of_injOn N.π (fun y hy => ?_) fun y hy z hz h => ?_) h5
    · obtain ⟨h7, h8⟩ := mem_inter.1 hy
      exact mem_inter.2 ⟨(mem_filter.1 h7).2.1, (mem_filter.1 h8).2.1⟩
    · exact sz_one_inj N (mem_filter.1 (mem_inter.1 hz).1).2.2 h
  have htot := H.tot'
  -- the weight outside two blocks
  have hz : ∀ B ∈ E, ∀ C ∈ E, B ≠ C →
      ∑ y ∈ (sing N B ∪ sing N C)ᶜ, w y + ∑ y, w y ≤ o B + o C + 2 := by
    intro B hB C hC hne
    have h5 := hint B hB C hC hne
    have k1 := sum_add_sum_compl (sing N B) w
    have k2 := sum_add_sum_compl (sing N C) w
    have k3 := sum_add_sum_compl (sing N B ∪ sing N C) w
    have k4 := sum_union_inter (s₁ := sing N B) (s₂ := sing N C) (f := w)
    simp only [o]
    omega
  have hE2 : E.card ≤ 2 := by
    by_contra h
    obtain ⟨B, hB, C, hC, F, hF, n1, n2, n3⟩ := two_lt_card.1 (not_le.1 h)
    have k1 := sum_add_sum_compl (sing N B) w
    have k2 := sum_add_sum_compl (sing N C) w
    have k3 := sum_add_sum_compl (sing N F) w
    have b1 : o B ≤ 14 := (mem_filter.1 hB).2
    have b2 : o C ≤ 14 := (mem_filter.1 hC).2
    have b3 : o F ≤ 14 := (mem_filter.1 hF).2
    have c1 := hint B hB C hC n1
    have c2 := hint B hB F hF n2
    have c3 := hint C hC F hF n3
    have k4 := sum_union_inter (s₁ := sing N B) (s₂ := sing N C) (f := w)
    have k5 := sum_union_inter (s₁ := sing N B ∪ sing N C) (s₂ := sing N F) (f := w)
    have k6 : ∑ y ∈ (sing N B ∪ sing N C) ∩ sing N F, w y ≤
        ∑ y ∈ sing N B ∩ sing N F, w y + ∑ y ∈ sing N C ∩ sing N F, w y := by
      rw [union_inter_distrib_right, ← sum_union_inter]
      exact Nat.le_add_right _ _
    have k7 : ∑ y ∈ sing N B ∪ sing N C ∪ sing N F, w y ≤ ∑ y, w y :=
      sum_le_sum_of_subset (subset_univ _)
    simp only [o] at b1 b2 b3
    omega
  -- the parts with a loss
  let 𝓗 := univ.filter fun Y : N.P => lt N u Y ≠ 0
  have hH : ∑ Y, lt N u Y = ∑ Y ∈ 𝓗, lt N u Y := by
    rw [sum_filter]
    exact sum_congr rfl fun Y _ => by by_cases h : lt N u Y = 0 <;> simp [h]
  have hhu : ∀ Y ∈ 𝓗, 3 ≤ sz N Y ∧ 0 < pp N w Y ∧ (3 * lt N u Y ≤ 7 * pp N w Y ∨
      7 ≤ pp N w Y ∧ lt N u Y ≤ 24 - pp N w Y) := fun Y hY =>
    (lt_le H N Y).resolve_left (mem_filter.1 hY).2
  have hpp : ∑ Y ∈ 𝓗, pp N w Y ≤ 12 := by
    refine le_trans ?_ H.two
    rw [show ∑ Y ∈ 𝓗, pp N w Y = (𝓗.biUnion fun Y => univ.filter fun x => N.π x = Y ∧ w x = 2).card from
      (card_biUnion fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.1.symm.trans (mem_filter.1 h2).2.1)).symm]
    refine card_le_card fun x hx => ?_
    obtain ⟨Y, -, hx⟩ := mem_biUnion.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩
  -- the loss of the parts, when no part has seven vertices of weight two
  have hle : ∀ 𝓢 ⊆ 𝓗, (∀ Y ∈ 𝓢, pp N w Y ≤ 6) →
      3 * ∑ Y ∈ 𝓢, lt N u Y ≤ 7 * (∑ Y ∈ 𝓢, pp N w Y : ℕ) := by
    intro 𝓢 hs h6
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun Y hY => (hhu Y (hs hY)).2.2.resolve_right fun h => ?_
    have := h6 Y hY
    omega
  have hle' : 3 * ∑ Y ∈ 𝓗, lt N u Y ≤ 7 * (∑ Y ∈ 𝓗, pp N w Y : ℕ) ∨
      ∑ Y ∈ 𝓗, lt N u Y ≤ 30 ∧ 7 ≤ ∑ Y ∈ 𝓗, pp N w Y := by
    by_cases h7 : ∃ Y ∈ 𝓗, 7 ≤ pp N w Y
    · right
      obtain ⟨Y, hY, h7⟩ := h7
      have k1 := add_sum_erase 𝓗 (fun Y => lt N u Y) hY
      have k2 := add_sum_erase 𝓗 (fun Y => pp N w Y) hY
      have k3 := hle (𝓗.erase Y) (erase_subset _ _) fun Z hZ => by
        have := single_le_sum (f := fun Y => pp N w Y) (fun _ _ => Nat.zero_le _) hZ
        omega
      have k4 : (pp N w Y : ℚ) + (∑ Y ∈ 𝓗.erase Y, pp N w Y : ℕ) ≤ 12 := by exact_mod_cast k2.le.trans hpp
      have h7' : (7 : ℚ) ≤ pp N w Y := by exact_mod_cast h7
      refine ⟨?_, by omega⟩
      rw [← k1]
      rcases (hhu Y hY).2.2 with h | ⟨-, h⟩ <;> linarith
    · left
      push Not at h7
      exact hle 𝓗 (Subset.refl _) fun Y hY => by have := h7 Y hY; omega
  -- parts with a loss lie outside the single vertices
  have h5 : 2 * ∑ Y ∈ 𝓗, pp N w Y ≤ ∑ Y ∈ 𝓗, kk N w Y := by
    rw [mul_sum]
    refine sum_le_sum fun Y _ => ?_
    have := kk_eq HS N Y
    have := pp_le (w := w) N Y
    omega
  have h6 : ∀ R : Finset V, (∀ x, 3 ≤ sz N (N.π x) → x ∈ R) →
      2 * ∑ Y ∈ 𝓗, pp N w Y ≤ ∑ x ∈ R, w x := by
    intro R hR
    refine h5.trans ?_
    simp only [kk]
    rw [← sum_biUnion (fun Y _ Z _ hYZ => disjoint_left.2 fun x h1 h2 =>
        hYZ ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))]
    refine sum_le_sum_of_subset fun x hx => ?_
    obtain ⟨Y, hY, hx⟩ := mem_biUnion.1 hx
    exact hR x (by rw [(mem_filter.1 hx).2]; exact (hhu Y hY).1)
  have hns : ∀ B, ∀ x, 3 ≤ sz N (N.π x) → x ∉ sing N B := fun B x hx h => by
    have := (mem_filter.1 h).2.2
    omega
  rw [hE, hH] at main
  have hl24 : ∀ B, ls N w B ≤ 24 := fun B => by unfold ls; split_ifs <;> norm_num
  have hl4 : ∀ B, 12 ≤ o B → ls N w B ≤ 4 := fun B h => by
    have h' : 12 ≤ ∑ x ∈ (sing N B)ᶜ, w x := h
    unfold ls; rw [ite_eq_right (by omega)]; split_ifs <;> norm_num
  set P := ∑ Y ∈ 𝓗, pp N w Y with hP
  have hP12 : (P : ℚ) ≤ 12 := by exact_mod_cast hpp
  have hP30 : ∑ Y ∈ 𝓗, lt N u Y ≤ 30 := by
    rcases hle' with h | ⟨h, -⟩ <;> linarith
  rcases (by omega : E.card = 0 ∨ E.card = 1 ∨ E.card = 2) with h0 | h0 | h0
  · rw [card_eq_zero.1 h0, sum_empty] at main
    linarith
  · obtain ⟨B, hB⟩ := card_eq_one.1 h0
    rw [hB, sum_singleton] at main
    by_cases h : 12 ≤ o B
    · have := hl4 B h
      linarith
    · have k1 := h6 (sing N B)ᶜ fun x hx => mem_compl.2 (hns B x hx)
      have k2 : P ≤ 5 := by simp only [o] at h; omega
      have k3 : (P : ℚ) ≤ 5 := by exact_mod_cast k2
      have := hl24 B
      rcases hle' with h | ⟨-, h⟩
      · linarith
      · omega
  · obtain ⟨B, C, hne, hBC⟩ := card_eq_two.1 h0
    rw [hBC, sum_pair hne] at main
    have hB : B ∈ E := by rw [hBC]; simp
    have hC : C ∈ E := by rw [hBC]; simp
    have b1 : o B ≤ 14 := (mem_filter.1 hB).2
    have b2 : o C ≤ 14 := (mem_filter.1 hC).2
    have k0 := hz B hB C hC hne
    have k1 := h6 (sing N B ∪ sing N C)ᶜ fun x hx => mem_compl.2 fun h => by
      rcases mem_union.1 h with h | h
      · exact hns B x hx h
      · exact hns C x hx h
    have k2 : P ≤ 2 := by omega
    have k3 : (P : ℚ) ≤ 2 := by exact_mod_cast k2
    have k4 : ls N w B + ls N w C ≤ 28 := by
      by_cases h : 12 ≤ o B
      · have := hl4 B h; have := hl24 C; linarith
      · have := hl4 C (by omega); have := hl24 B; linarith
    rcases hle' with h | ⟨-, h⟩
    · linarith
    · omega

omit H in
/-- **The tree**, for degree 24. -/
theorem Sys12.exists_forest (H : Sys12 τ w u) (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right
    fun ⟨N⟩ => no_normalT H N

end

end ExplodeSharp
