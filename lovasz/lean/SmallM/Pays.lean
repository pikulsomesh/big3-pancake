import SmallM.Numbers

/-! Section 5 of `SMALL_M.md`: what a part pays to its blocks. All numbers are multiplied by `m - 1`. -/

namespace SmallM

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Sparse
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v N₀ : ℕ}

/-- The numbers of a part: `q` triples with exactly two bags in it. -/
structure PartN (m s d q : ℕ) (sp : Prop) : Prop where
  small : ¬ sp → 3 ≤ s + d → q + 1 + 2 * (m - 1) ≤ (s + d) * (m - 1)
  spec : 7 * q ≤ s * (7 * m - 8) + 6 * (m - 1) * d
  two : ¬ sp → s + d ≤ 2 → q ≤ s + d - 1

lemma num_partN {m s d q a11 a12 a22 b1 b2 : ℕ} {sp : Prop} (h7 : 5 ≤ m) (h20 : m ≤ 20)
    (hq : q ≤ a11 + a12 + a22 + b1 + b2) (h1 : 2 * a11 + a12 + b1 ≤ m * s) (h2 : a12 + 2 * b1 ≤ lc m * s)
    (h3 : a12 ≤ 2 * (m - 1) * d) (h4 : b1 ≤ 2 * s) (h5 : 2 * a22 + b2 ≤ pc m * d) (h6 : 2 * a22 ≤ d * (d - 1))
    (h7' : a11 ≤ Xs m s) (h8 : a12 ≤ s * d) (h9 : ¬ sp → b1 = 0 ∧ b2 = 0 ∧ q ≤ Xs m (s + 2 * d)) :
    PartN m s d q sp := by
  have hlp : (m ≤ 6 ∧ lc m = 4 ∧ pc m = 2) ∨ (7 ≤ m ∧ lc m = 5 ∧ pc m = 4) := by
    unfold lc pc; split_ifs <;> omega
  refine ⟨fun hs hk => ?_, ?_, fun hs hk => ?_⟩
  · obtain ⟨rfl, rfl, h0⟩ := h9 hs
    by_cases hb : s < 40 ∧ d < 40
    · have h := P1_small m (mem_range.2 (by omega)) s (mem_range.2 hb.1) d (mem_range.2 hb.2) h7 hk
      rcases h with h | h
      · refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_min h0 ?_) _) _) h
        have : a12 ≤ min (lc m * s) (s * d) := le_min (by omega) h8
        have : a22 ≤ min (pc m * d / 2) (d * (d - 1) / 2) := le_min (by omega) (by omega)
        omega
      · refine le_trans ?_ h
        have : a12 ≤ min (lc m * s) (2 * (m - 1) * d) := le_min (by omega) h3
        omega
    · clear h7'
      rcases hlp with ⟨h6, e1, e2⟩ | ⟨h7, e1, e2⟩ <;> rw [e1] at h2 <;> rw [e2] at h5
      · interval_cases m <;> omega
      · interval_cases m <;> omega
  · clear h7'
    rcases hlp with ⟨h6, e1, e2⟩ | ⟨h7, e1, e2⟩ <;> rw [e1] at h2 <;> rw [e2] at h5
    · interval_cases m <;> omega
    · interval_cases m <;> omega
  · obtain ⟨rfl, rfl, -⟩ := h9 hs
    have x0 : X 0 = 0 := by decide +kernel
    have x1 : X 1 = 0 := by decide +kernel
    have x2 : X 2 = 1 := by decide +kernel
    have h7' := h7'.trans (Xs_le m s)
    rcases (by omega : (s = 0 ∧ d = 0) ∨ (s = 0 ∧ d = 1) ∨ (s = 1 ∧ d = 0) ∨ (s = 0 ∧ d = 2) ∨ (s = 1 ∧ d = 1) ∨ (s = 2 ∧ d = 0)) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [x0, x1, x2] at h7' <;> omega

section
variable (H : SysM τ w Z m v N₀) (N : Normal τ)
include H

lemma ct_eq (Y : N.P) (t : T) : ct N Y t = sg τ w (Fw N Z Y) t + pg τ w (Fw N Z Y) t +
    (if ∃ z ∈ τ t, z ∈ Z ∧ N.π z = Y then 1 else 0) := by
  rw [← sg_pg H, ct, ← card_filter_add_card_filter_not (s := (τ t).filter fun x => N.π x = Y) fun x => x ∉ Z]
  congr 1
  · congr 1; ext x; simp only [Fw, mem_filter, mem_univ, true_and]; tauto
  · split_ifs with h
    · obtain ⟨z, h1, h2, h3⟩ := h
      refine card_eq_one.2 ⟨z, ?_⟩
      ext y
      simp only [mem_filter, mem_singleton, not_not]
      exact ⟨fun h => H.Z1 t y h.1.1 z h1 h.2 h2, fun h => h ▸ ⟨⟨h1, h3⟩, h2⟩⟩
    · rw [filter_eq_empty_iff.2 fun x hx hh => h ⟨x, (mem_filter.1 hx).1, not_not.1 hh, (mem_filter.1 hx).2⟩]; rfl

/-- (Q1) -/
lemma q1 (Y : N.P) : 2 * cQ N Y + ∑ B ∈ big N, tw N Z B Y ≤ ∑ x ∈ Fw N Z Y, dg τ x + qz N Z Y := by
  rw [sum_dg', qz, cQ, mul_sum]
  simp only [tw, card_filter _ univ]
  rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  refine (Nat.add_le_add_left (blocks_one N t _) _).trans ?_
  have h2 := ct_eq H N Y t
  rw [← sg_pg H] at h2
  by_cases h : ct N Y t = 2
  · have h3 := ct_two H.card3 N h
    rw [h] at h2
    simp only [h, h3, true_and, ite_true, Nat.reduceEqDiff, false_and, ite_false]
    omega
  · simp only [h, false_and, ite_false, mul_zero, zero_add, add_zero]
    split_ifs with h4
    · obtain ⟨-, x, hx, h5, h6⟩ := h4
      exact card_pos.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h5, h6⟩, hx⟩⟩
    · exact Nat.zero_le _

lemma qz_le (Y : N.P) : qz N Z Y ≤ cQ N Y := by
  rw [qz, cQ, card_filter]
  exact sum_le_sum fun t _ => by split_ifs with h1 h2 h2 <;> first | omega | exact absurd h1.1 h2

lemma qz_zero {Y : N.P} (h : ¬ ∃ z ∈ Z, N.π z = Y) : qz N Z Y = 0 := by
  rw [qz, card_eq_zero, filter_eq_empty_iff]
  rintro t - ⟨-, z, -, h1, h2⟩
  exact h ⟨z, h1, h2⟩

/-- **The numbers of a part**: `s` bags with one point, `d` with two, `T` incidences with triples of blocks. -/
lemma nums (h7 : 5 ≤ m) (h20 : m ≤ 20) (Y : N.P) : ∃ s d : ℕ, Facts τ w Z m (Fw N Z Y) s d ∧
    PartN m s d (cQ N Y) (∃ z ∈ Z, N.π z = Y) ∧
    2 * cQ N Y + ∑ B ∈ big N, tw N Z B Y ≤ m * s + 2 * (m - 1) * d + qz N Z Y := by
  have hA : ∀ x ∈ Fw N Z Y, x ∉ Z := fun x hx => (mem_filter.1 hx).2.2
  obtain ⟨s, d, F⟩ := facts H (Fw N Z Y) hA
  refine ⟨s, d, F, ?_, ?_⟩
  swap
  · have := q1 H N Y; rw [F.dg, F.f1'] at this; have := F.f1; omega
  set σ := sg τ w (Fw N Z Y) with hσ
  set π := pg τ w (Fw N Z Y) with hπ
  -- the kinds of triples with exactly two bags in the part
  have key : ∀ (f : T → ℕ) (n : ℕ), ∑ t, f t ≤ n → ∀ g : T → ℕ, (∀ t, g t ≤ f t) → ∑ t, g t ≤ n :=
    fun f n h g hg => (sum_le_sum fun t _ => hg t).trans h
  set ζ : T → ℕ := fun t => if ∃ z ∈ τ t, z ∈ Z ∧ N.π z = Y then 1 else 0 with hζ
  have ct' : ∀ t, ct N Y t = σ t + π t + ζ t := ct_eq H N Y
  have hζz : ∀ t, ζ t ≤ zt τ Z t := fun t => by
    simp only [hζ, zt]; split_ifs with h1 h2 h2 <;> first | omega | exact absurd (h1.imp fun z h => ⟨h.1, h.2.1⟩) h2
  have hz1 : ∀ t, zt τ Z t ≤ 1 := fun t => by unfold zt; split_ifs <;> omega
  have three : ∀ t, σ t + π t + zt τ Z t ≤ 3 := F.three
  have f1 : ∑ t, σ t ≤ m * s := F.f1
  have f1' : ∑ t, π t = 2 * (m - 1) * d := F.f1'
  have f2 : ∑ t, σ t * zt τ Z t ≤ 2 * s := F.f2
  have f3 : ∑ t, (2 * (σ t * zt τ Z t) + σ t * π t) ≤ lc m * s := by rw [sum_add_distrib, ← mul_sum]; exact F.f3
  have f4 : ∑ t, (π t * zt τ Z t + π t * (π t - 1)) ≤ pc m * d := by rw [sum_add_distrib]; exact F.f4'
  have f5 : ∑ t, σ t * π t ≤ s * d := F.f5
  have f6 : ∑ t, π t * (π t - 1) ≤ d * (d - 1) := F.f6
  have f7 : ∑ t, (σ t - 1) ≤ Xs m s := F.f7
  have f8 : ∑ t, (σ t + π t - 1) ≤ Xs m (s + 2 * d) := F.f8
  refine num_partN (m := m) (s := s) (d := d) h7 h20
    (a11 := ∑ t, if σ t = 2 ∧ ζ t = 0 then 1 else 0) (a12 := ∑ t, if σ t = 1 ∧ π t = 1 ∧ ζ t = 0 then 1 else 0)
    (a22 := ∑ t, if π t = 2 ∧ ζ t = 0 ∧ σ t = 0 then 1 else 0) (b1 := ∑ t, if σ t = 1 ∧ π t = 0 ∧ ζ t = 1 then 1 else 0)
    (b2 := ∑ t, if π t = 1 ∧ σ t = 0 ∧ ζ t = 1 then 1 else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [cQ, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    rw [ct' t]
    have := hζz t; have := hz1 t
    by_cases h : σ t + π t + ζ t = 2
    swap
    · rw [ite_eq_right h]; omega
    rw [ite_eq_left h]
    rcases (by omega : (σ t = 2 ∧ π t = 0 ∧ ζ t = 0) ∨ (σ t = 1 ∧ π t = 1 ∧ ζ t = 0) ∨ (σ t = 0 ∧ π t = 2 ∧ ζ t = 0) ∨
      (σ t = 1 ∧ π t = 0 ∧ ζ t = 1) ∨ (σ t = 0 ∧ π t = 1 ∧ ζ t = 1)) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
    simp [a, b, c]
  · rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine key _ _ f1 _ fun t => ?_
    split_ifs <;> omega
  · rw [mul_sum, ← sum_add_distrib]
    refine key _ _ f3 _ fun t => ?_
    have := hζz t
    split_ifs with h1 h2 h2
    · omega
    · rw [h1.1, h1.2.1]; omega
    · rw [h2.1]; omega
    · omega
  · rw [← f1']; exact sum_le_sum fun t _ => by split_ifs <;> omega
  · refine key _ _ f2 _ fun t => ?_
    have := hζz t
    split_ifs with h
    · rw [h.1]; omega
    · omega
  · rw [mul_sum, ← sum_add_distrib]
    refine key _ _ f4 _ fun t => ?_
    have := hζz t
    split_ifs with h1 h2 h2
    · omega
    · rw [h1.1]; omega
    · rw [h2.1]; omega
    · omega
  · rw [mul_sum]
    refine key _ _ f6 _ fun t => ?_
    split_ifs with h
    · rw [h.1]
    · omega
  · exact key _ _ f7 _ fun t => by split_ifs <;> omega
  · refine key _ _ f5 _ fun t => ?_
    split_ifs with h
    · rw [h.1, h.2.1]
    · omega
  · intro hs
    have h0 : ∀ t, ζ t = 0 := fun t => ite_eq_right fun ⟨z, _, h1, h2⟩ => hs ⟨z, h1, h2⟩
    refine ⟨sum_eq_zero fun t _ => by simp [h0 t], sum_eq_zero fun t _ => by simp [h0 t], ?_⟩
    rw [cQ]
    refine key _ _ f8 _ fun t => ?_
    rw [ct' t, h0 t]
    change _ ≤ σ t + π t - 1
    split_ifs <;> omega

lemma Fz_le (Y : N.P) : (Fz N Z Y).card ≤ 2 :=
  (card_le_card fun _ hx => (mem_filter.1 hx).2.2).trans H.Z2

end

section Pay
variable (N : Normal τ) (Z : Finset V) (m : ℕ)

/-- special bags in the part -/
def Spc (Y : N.P) : Prop := ∃ z ∈ Z, N.π z = Y

/-- incidences with triples of blocks -/
noncomputable def TT (Y : N.P) : ℕ := ∑ B ∈ big N, tw N Z B Y

/-- what is left of a large part when each block has got `m - 1` -/
noncomputable def rem (Y : N.P) : ℚ :=
  (if Spc N Z Y then ((m : ℚ) - 1) * (Fw N Z Y).card else ((m : ℚ) - 1) * (sz N Y - 2)) - cQ N Y

/-- The payment of the part `Y` to a block, times `m - 1`. -/
noncomputable def pay (B : Finset N.P) (Y : N.P) : ℚ :=
  if Spc N Z Y ∨ 3 ≤ sz N Y then (m : ℚ) - 1 + rem N Z m Y * (tw N Z B Y / TT N Z Y)
  else if sz N Y = 1 then ((m : ℚ) - 1) * (1 - tw N Z B Y / (∑ x ∈ Fw N Z Y, dg τ x : ℕ))
  else (m : ℚ) - 1 - cQ N Y

/-- 1 if exactly one special bag is in the part -/
noncomputable def dl (Y : N.P) : ℚ := if (Fz N Z Y).card = 1 then 1 else 0

lemma tw_zero {B : Finset N.P} {Y : N.P} (h : Y ∉ B) : tw N Z B Y = 0 := by
  rw [tw, card_eq_zero, filter_eq_empty_iff]
  rintro t - ⟨h1, x, hx, h2, -⟩
  exact h (h1.2 ((mem_im N).2 ⟨x, hx, h2⟩))

lemma tw_sum (Y : N.P) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), tw N Z B Y = TT N Z Y := by
  rw [sum_filter, TT]
  refine sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · rw [tw_zero N Z h]

lemma tw_le {B : Finset N.P} (hB : B ∈ big N) (Y : N.P) : tw N Z B Y ≤ TT N Z Y :=
  single_le_sum (f := fun B => tw N Z B Y) (fun _ _ => Nat.zero_le _) hB

end Pay

section
variable (H : SysM τ w Z m v N₀) (N : Normal τ) (h7 : 5 ≤ m) (h20 : m ≤ 20)
include H h7 h20

/-- What a large part has left. -/
lemma rem_facts (Y : N.P) : (Spc N Z Y → 0 ≤ rem N Z m Y ∧ (TT N Z Y : ℚ) ≤ 8 * rem N Z m Y) ∧
    (¬ Spc N Z Y → 3 ≤ sz N Y → 1 ≤ rem N Z m Y ∧ (TT N Z Y : ℚ) ≤ 4 * (m - 1) + 2 * rem N Z m Y) := by
  obtain ⟨s, d, F, P, hT⟩ := nums H N h7 h20 Y
  have hm : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsz := sz_split N (Z := Z) Y
  have hc := F.card
  have hz := qz_le H N Y
  change _ + TT N Z Y ≤ _ at hT
  refine ⟨fun hs => ?_, fun hs h3 => ?_⟩
  · have h1 := P.spec
    have hr : rem N Z m Y = ((m - 1) * (s + d) : ℕ) - (cQ N Y : ℚ) := by
      rw [rem, ite_eq_left hs, hc]; push_cast; rw [hm]
    rw [hr]
    have h2 : cQ N Y ≤ (m - 1) * (s + d) := by interval_cases m <;> omega
    have h3 : TT N Z Y + 8 * cQ N Y ≤ 8 * ((m - 1) * (s + d)) := by interval_cases m <;> omega
    have h2' : (cQ N Y : ℚ) ≤ ((m - 1) * (s + d) : ℕ) := by exact_mod_cast h2
    have h3' : (TT N Z Y : ℚ) + 8 * cQ N Y ≤ 8 * ((m - 1) * (s + d) : ℕ) := by exact_mod_cast h3
    constructor <;> linarith
  · have hz0 : Fz N Z Y = ∅ := Fz_empty N hs
    rw [hz0, card_empty, hc] at hsz
    have h1 := P.small hs (by omega)
    rw [qz_zero H N hs] at hT
    have hr : rem N Z m Y = ((m - 1) * (s + d) : ℕ) - 2 * (m - 1 : ℕ) - (cQ N Y : ℚ) := by
      rw [rem, ite_eq_right hs, hsz]; push_cast; rw [hm]; ring
    rw [hr]
    have h1' : (cQ N Y : ℚ) + 1 + 2 * (m - 1 : ℕ) ≤ ((m - 1) * (s + d) : ℕ) := by
      exact_mod_cast (by rw [mul_comm (m - 1) (s + d)]; exact h1 : cQ N Y + 1 + 2 * (m - 1) ≤ (m - 1) * (s + d))
    have h2 : 2 * cQ N Y + TT N Z Y ≤ 2 * ((m - 1) * (s + d)) := by interval_cases m <;> omega
    have h2' : 2 * (cQ N Y : ℚ) + TT N Z Y ≤ 2 * ((m - 1) * (s + d) : ℕ) := by exact_mod_cast h2
    rw [← hm]
    constructor <;> linarith

omit h7 h20 in
lemma cT_le {Y : N.P} (hs : ¬ Spc N Z Y) (B : Finset N.P) : cT N B Y ≤ tw N Z B Y := by
  rw [cT, tw, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : In3 N B t
  swap
  · simp [h]
  rw [ite_eq_left h]
  by_cases hY : Y ∈ im N t
  swap
  · rw [ct_zero N hY]; exact Nat.zero_le _
  rw [ct_one H.card3 N hY h.1]
  obtain ⟨x, hx, hx'⟩ := (mem_im N).1 hY
  rw [ite_eq_left ⟨h, x, hx, hx', fun hz => hs ⟨x, hz, hx'⟩⟩]

omit h7 h20 in
lemma dg_pos {x : V} (h7 : 5 ≤ m) (hx : x ∉ Z) : m - 1 ≤ dg τ x ∧ dg τ x ≤ 2 * (m - 1) := by
  rcases H.w12 x with h | h
  · rcases H.deg1 x hx h with h | h <;> omega
  · rw [H.deg2 x hx h]; omega

/-- The part with one bag. -/
lemma one_bag {Y : N.P} (hs : ¬ Spc N Z Y) (h1 : sz N Y = 1) : ∃ x, x ∉ Z ∧ Fw N Z Y = {x} ∧ N.π x = Y := by
  have hsz := sz_split N (Z := Z) Y
  rw [Fz_empty N hs, card_empty, h1] at hsz
  obtain ⟨x, hx⟩ := card_eq_one.1 hsz.symm
  have := mem_filter.1 (show x ∈ Fw N Z Y by rw [hx]; exact mem_singleton_self x)
  exact ⟨x, this.2.2, hx, this.2.1⟩

/-- **What the parts pay in total.** -/
lemma part_pay (Y : N.P) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), pay N Z m B Y ≤
    (m - 1) * ((sz N Y : ℚ) - 2 + rr N Y) + cL N Y - cQ N Y + (m - 1) * dl N Z Y := by
  have hm : (5 : ℚ) ≤ m := by exact_mod_cast h7
  have hm1 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hsz := sz_split N (Z := Z) Y
  have hpos := sz_pos N Y
  have hL : (0 : ℚ) ≤ cL N Y := Nat.cast_nonneg _
  set 𝓢 := (big N).filter fun B => Y ∈ B with h𝓢
  have hr : (rr N Y : ℚ) = 𝓢.card := rfl
  have hT : ∑ B ∈ 𝓢, (tw N Z B Y : ℚ) = TT N Z Y := by rw [← tw_sum N Z Y]; push_cast; rfl
  by_cases hbig : Spc N Z Y ∨ 3 ≤ sz N Y
  · have e : ∀ B ∈ 𝓢, pay N Z m B Y = m - 1 + rem N Z m Y * (tw N Z B Y / TT N Z Y) := fun B _ => by
      rw [pay, ite_eq_left hbig]
    rw [sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_div, hT, ← hr]
    obtain ⟨r1, r2⟩ := rem_facts H N h7 h20 Y
    have hr0 : 0 ≤ rem N Z m Y := by
      by_cases hs : Spc N Z Y
      · exact (r1 hs).1
      · linarith [(r2 hs (hbig.resolve_left hs)).1]
    have h1 : rem N Z m Y * ((TT N Z Y : ℚ) / TT N Z Y) ≤ rem N Z m Y :=
      mul_le_of_le_one_right hr0 (div_self_le_one _)
    have h2 : rem N Z m Y = (m - 1) * ((sz N Y : ℚ) - 2) - cQ N Y + (m - 1) * dl N Z Y := by
      by_cases hs : Spc N Z Y
      · rw [rem, ite_eq_left hs, dl]
        have h3 := Fz_le H N Y
        have h4 : 0 < (Fz N Z Y).card := by
          obtain ⟨z, hz, hz'⟩ := hs
          exact card_pos.2 ⟨z, mem_filter.2 ⟨mem_univ _, hz', hz⟩⟩
        have h5 : (sz N Y : ℚ) = (Fw N Z Y).card + (Fz N Z Y).card := by exact_mod_cast hsz
        rw [h5]
        split_ifs with h
        · rw [h]; push_cast; ring
        · rw [show (Fz N Z Y).card = 2 by omega]; push_cast; ring
      · rw [rem, ite_eq_right hs, dl, Fz_empty N hs]; simp
    linarith
  obtain ⟨hs, h3⟩ := not_or.1 hbig
  have hdl : dl N Z Y = 0 := by rw [dl, Fz_empty N hs]; simp
  have hdeg := split_deg H.card3 N Y
  have hcT : ∑ B ∈ big N, cT N B Y ≤ TT N Z Y := sum_le_sum fun B _ => cT_le H N hs B
  have hdg : ∑ t, ct N Y t = ∑ x ∈ Fw N Z Y, dg τ x := by
    rw [← sum_deg N Y]
    refine sum_congr (filter_congr fun x _ => ?_) fun x _ => rfl
    exact ⟨fun h => ⟨h, fun hz => hs ⟨x, hz, h⟩⟩, fun h => h.1⟩
  have hFw : (Fw N Z Y).card = sz N Y := by rw [hsz, Fz_empty N hs, card_empty, add_zero]
  have hdg1 : (m - 1) * sz N Y ≤ ∑ x ∈ Fw N Z Y, dg τ x := by
    rw [← hFw, mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => (dg_pos H h7 (mem_filter.1 hx).2.2).1
  have he : cE N Y = 0 := sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
  obtain ⟨s, d, F, P, -⟩ := nums H N h7 h20 Y
  have hq := P.two hs (by rw [← F.card, hFw]; omega)
  rw [← F.card, hFw] at hq
  rw [he, hdg] at hdeg
  rw [hdl, mul_zero, add_zero]
  by_cases h1 : sz N Y = 1
  · have e : ∀ B ∈ 𝓢, pay N Z m B Y = (m - 1) * (1 - tw N Z B Y / (∑ x ∈ Fw N Z Y, dg τ x : ℕ)) := fun B _ => by
      rw [pay, ite_eq_right hbig, ite_eq_left h1]
    rw [sum_congr rfl e, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, hT, ← hr]
    have hq0 : cQ N Y = 0 := by omega
    rw [h1] at hdg1 ⊢
    rw [hq0] at hdeg ⊢
    generalize ∑ x ∈ Fw N Z Y, dg τ x = g at *
    have g1 : ((m : ℚ) - 1) ≤ g := by rw [← hm1]; exact_mod_cast (by omega : m - 1 ≤ g)
    have g2 : (g : ℚ) ≤ cL N Y + TT N Z Y := by exact_mod_cast (by omega : g ≤ cL N Y + TT N Z Y)
    have g0 : (0 : ℚ) < g := by linarith
    have g3 : ((m : ℚ) - 1) * (1 - TT N Z Y / g) ≤ cL N Y := by
      by_cases h : (TT N Z Y : ℚ) ≤ g
      · have h4 : (0 : ℚ) ≤ 1 - TT N Z Y / g := by rw [sub_nonneg, div_le_one g0]; exact h
        have h5 := mul_le_mul_of_nonneg_right g1 h4
        have h6 : (g : ℚ) * (1 - TT N Z Y / g) = g - TT N Z Y := by field_simp
        linarith
      · have h4 : 1 - (TT N Z Y : ℚ) / g ≤ 0 := by rw [sub_nonpos, one_le_div g0]; linarith
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℚ) ≤ m - 1) h4
        linarith
    push_cast
    linarith
  · have h2 : sz N Y = 2 := by omega
    have e : ∀ B ∈ 𝓢, pay N Z m B Y = m - 1 - cQ N Y := fun B _ => by
      rw [pay, ite_eq_right hbig, ite_eq_right h1]
    rw [sum_congr rfl e, sum_const, nsmul_eq_mul, ← hr, h2]
    have hQ : (0 : ℚ) ≤ cQ N Y := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos (rr N Y) with h | h
    · have hT0 : TT N Z Y = 0 := by
        rw [← tw_sum N Z Y, ← h𝓢, card_eq_zero.1 (show 𝓢.card = 0 from h), sum_empty]
      rw [h2] at hdg1
      have : (cQ N Y : ℚ) ≤ cL N Y := by exact_mod_cast (by omega)
      rw [h]; push_cast; linarith
    · have : (1 : ℚ) ≤ rr N Y := by exact_mod_cast h
      push_cast; nlinarith

end

end SmallM
