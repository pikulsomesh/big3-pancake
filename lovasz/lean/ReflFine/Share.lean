import ReflFine.Parts

/-! What each part gives to its blocks. -/

namespace ReflFine

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Explode ReflMap
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T]
variable {tr : T → Finset P} {bag : P → V} {C M₀ M₁ : Finset P} {P₀ P₁ : P} {m L : ℕ}

/-- the lines over one bag at the points of a part that are not in `C` -/
noncomputable def oY (C : Finset P) (N : Normal (ta tr bag)) (Y : N.P) : ℚ :=
  ∑ p ∈ pts N Y, if p ∈ C then 0 else (ovr tr bag p : ℚ)

/-- what a part gives to a block -/
structure Sh (tr : T → Finset P) (bag : P → V) (m : ℕ) (C : Finset P) (N : Normal (ta tr bag))
    (B : Finset N.P) (Y : N.P) (x : ℚ) : Prop where
  one : sz N Y = 1 → 0 ≤ x ∧ (m - cT N B Y : ℚ) ≤ x ∧ ((∑ t, ct N Y t : ℕ) - cT N B Y : ℚ) ≤ 4 * x
  one' : sz N Y = 1 → (∀ p ∈ pts N Y, p ∉ C) → 2 ≤ (pts N Y).card → (m - m / (2 * m - 4) * cT N B Y : ℚ) ≤ x
  two : sz N Y = 2 → (m - 8 : ℚ) ≤ x
  three : 3 ≤ sz N Y → m + 9 / m * cT N B Y ≤ x

section
variable (H : Sy tr bag C M₀ M₁ P₀ P₁ m L) (N : Normal (ta tr bag))
include H

lemma un_le (p : P) : un tr bag p ≤ m := by
  have h3 := card_Lu (tr := tr) (bag := bag) p
  rw [H.deg] at h3; omega

lemma ct_sum (Y : N.P) : ((∑ t, ct N Y t : ℕ) : ℚ) = ∑ p ∈ pts N Y, (m - un tr bag p : ℚ) := by
  have h1 := dc N Y fun _ => 1
  simp only [mul_one] at h1
  push_cast
  rw [h1]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_one, eq_sub_iff_add_eq]
  have h3 := card_Lu (tr := tr) (bag := bag) p
  rw [H.deg] at h3
  exact_mod_cast h3

lemma fb_ne {v : V} (h : kd tr bag L M₀ M₁ P₀ v ≠ 0) : ∀ p ∈ fb bag v, p ∉ C := by
  intro p hp hC
  rw [← H.fC] at hC
  refine h ?_
  rw [kd, ite_eq_left]
  rw [← mem_fb.1 hp, ← mem_fb.1 hC]

/-- the degree of a bag, with the lines over one bag given back -/
lemma bag_deg (v : V) (h : kd tr bag L M₀ M₁ P₀ v ≠ 0) :
    ((fb bag v).card : ℚ) * (m - 2 * ((fb bag v).card - 1)) ≤
      ∑ p ∈ fb bag v, ((m - un tr bag p : ℚ) + if p ∈ C then 0 else (ovr tr bag p : ℚ)) := by
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun p hp => ?_
  rw [ite_eq_right (fb_ne H h p hp), un_eq p H.card3]
  have h1 := mates_le H p
  rw [mem_fb.1 hp] at h1
  have h2 : 1 ≤ (fb bag v).card := card_pos.2 ⟨p, hp⟩
  have h3 : (mates tr bag p : ℚ) ≤ 2 * ((fb bag v).card - 1) := by
    have : (((fb bag v).card - 1 : ℕ) : ℚ) = (fb bag v).card - 1 := by rw [Nat.cast_sub h2]; simp
    rw [← this]; exact_mod_cast h1
  push_cast; linarith

lemma C_deg : (m : ℚ) ≤ ∑ p ∈ C, (m - un tr bag p : ℚ) + (4 * L + 9) := by
  have h1 : ({P₀, P₁} : Finset P) ⊆ C := by
    intro q hq; rw [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl; exacts [H.h0, H.h1]
  have h2 := sum_le_sum_of_subset_of_nonneg (f := fun p => (m - un tr bag p : ℚ)) h1
    fun p _ _ => sub_nonneg.2 (by exact_mod_cast un_le H p)
  rw [sum_pair H.h01] at h2
  have h3 : (4 * un tr bag P₀ : ℚ) ≤ M₀.card + M₁.card + 8 * L + 24 := by exact_mod_cast H.pole₀
  have h4 : (4 * un tr bag P₁ : ℚ) ≤ M₀.card + M₁.card + 8 * L + 24 := by exact_mod_cast H.pole₁
  have h5 : (M₀.card + M₁.card + 6 : ℚ) ≤ 2 * m := by exact_mod_cast H.cM
  linarith

omit H in
lemma kd_zero {v : V} (h : kd tr bag L M₀ M₁ P₀ v = 0) : v = bag P₀ := by
  by_contra h'
  unfold kd at h
  rw [ite_eq_right h'] at h
  split_ifs at h <;> exact absurd h (by decide)

lemma fb_card (v : V) : (fb bag v).card ≤ 4 ∧ 1 ≤ (fb bag v).card := by
  rcases H.kind v with ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · rw [h]; exact ⟨H.C4, card_pos.2 ⟨_, H.h0⟩⟩
  · rw [h.card.1]; omega
  · rw [h.card.1]; omega
  · rw [h.card.1]; omega
  · rw [h.card]; omega

lemma fb_card' {v : V} (h : kd tr bag L M₀ M₁ P₀ v ≠ 0) : (fb bag v).card ≤ 3 := by
  rcases H.kind v with ⟨e, h'⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
  · exact absurd e h
  · rw [h.card.1]
  · rw [h.card.1]; omega
  · rw [h.card.1]; omega
  · rw [h.card]; omega

/-- The usable lines at a part. -/
lemma deg_part (Y : N.P) : (m : ℚ) * sz N Y ≤ (∑ t, ct N Y t : ℕ) + oY C N Y +
    cn N L M₀ M₁ P₀ Y 0 * (4 * L + 9) := by
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast H.hm
  rw [ct_sum H, oY, ← sum_add_distrib, sum_pts N Y]
  have h1 := sum_ki_ge (L := L) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
    (fun v => ∑ p ∈ fb bag v, ((m - un tr bag p : ℚ) + if p ∈ C then 0 else (ovr tr bag p : ℚ)))
    ![m - (4 * L + 9), m, m, m, m] (by
    intro v _
    by_cases h : kd tr bag L M₀ M₁ P₀ v = 0
    · rw [h]
      simp only [Matrix.cons_val]
      have e : fb bag v = C := by rw [kd_zero h, H.fC]
      rw [e, sum_congr rfl fun p hp => by rw [ite_eq_left hp, add_zero]]
      have := C_deg H
      linarith
    · have h2 := bag_deg H v h
      have h3 : (m : ℚ) ≤ (fb bag v).card * (m - 2 * ((fb bag v).card - 1)) := by
        have h4 := fb_card' H h
        have h5 := (fb_card H v).2
        interval_cases (fb bag v).card <;> push_cast <;> linarith
      have h6 : (![m - (4 * L + 9), m, m, m, m] : Fin 5 → ℚ) (kd tr bag L M₀ M₁ P₀ v) = m := by
        generalize kd tr bag L M₀ M₁ P₀ v = i at h
        fin_cases i
        · exact absurd rfl h
        all_goals rfl
      rw [h6]; exact h3.trans h2)
  have h2 := sz_eq H N Y
  have h3 : (sz N Y : ℚ) = ∑ i, (cn N L M₀ M₁ P₀ Y i : ℚ) := by exact_mod_cast h2
  rw [h3]
  rw [Fin.sum_univ_five] at h1 ⊢
  simp only [Matrix.cons_val] at h1
  linarith

lemma oY_nonneg (Y : N.P) : 0 ≤ oY C N Y :=
  sum_nonneg fun p _ => by split_ifs <;> positivity

omit H in
lemma al_nonneg (Y : N.P) : 0 ≤ al L m M₀ M₁ P₀ N Y := by
  unfold al; split_ifs <;> positivity

omit H in
lemma cT_le (B : Finset N.P) (Y : N.P) : cT N B Y ≤ ∑ t, ct N Y t :=
  sum_le_sum fun t _ => by split_ifs <;> simp

lemma ct_le (Y : N.P) : ((∑ t, ct N Y t : ℕ) : ℚ) ≤ m * (pts N Y).card := by
  rw [ct_sum H, mul_comm, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p _ => ?_
  have : (0 : ℚ) ≤ un tr bag p := by positivity
  linarith

/-- A part with one bag. -/
lemma single {Y : N.P} (h : sz N Y = 1) : ∃ v, N.π v = Y ∧ pts N Y = fb bag v := by
  obtain ⟨v, hv⟩ := N.surj Y
  refine ⟨v, hv, ?_⟩
  ext p
  rw [mem_pts, mem_fb, pa]
  refine ⟨fun hp => ?_, fun hp => by rw [hp, hv]⟩
  exact sz_one_inj N (by rw [hv, h]) (hp.trans hv.symm)

/-- The reduced degree of a single bag. -/
lemma one_loss {Y : N.P} (h : sz N Y = 1) : ∃ δ : ℚ, ((∑ t, ct N Y t : ℕ) : ℚ) ≤ δ ∧ (m : ℚ) ≤ δ ∧
    δ ≤ 4 * m ∧ δ ≤ (∑ t, ct N Y t : ℕ) + (oY C N Y + al L m M₀ M₁ P₀ N Y) ∧
    ((∀ p ∈ pts N Y, p ∉ C) → 2 ≤ (pts N Y).card → (2 * m - 4 : ℚ) ≤ δ) := by
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast H.hm
  obtain ⟨v, hv, e⟩ := single H N h
  have h1 := deg_part H N Y
  have ho := oY_nonneg H N Y
  have ha := al_nonneg (L := L) (m := m) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
  have h4 := ct_le H N Y
  have h5 : ((pts N Y).card : ℚ) ≤ 4 := by rw [e]; exact_mod_cast (fb_card H v).1
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℚ) ≤ m by linarith)
  rw [h] at h1
  by_cases h0 : kd tr bag L M₀ M₁ P₀ v = 0
  · refine ⟨max (∑ t, ct N Y t : ℕ) m, le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith),
      max_le (by linarith) ?_, fun h' _ => absurd H.h0 (h' _ ?_)⟩
    · have h7 : cn N L M₀ M₁ P₀ Y 0 = 1 := by
        refine le_antisymm (cn0 H N Y) (card_pos.2 ⟨v, ?_⟩)
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, h0⟩
      have h8 : (7 * L + 20 : ℚ) ≤ al L m M₀ M₁ P₀ N Y := by
        rw [al, h7]
        have : (0 : ℚ) ≤ cn N L M₀ M₁ P₀ Y 1 * (2 * L + 5) := by positivity
        have : (0 : ℚ) ≤ if m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) then
          6 * (L : ℚ) + 44 else 0 := by split_ifs <;> positivity
        push_cast; linarith
      rw [h7] at h1
      have : (0 : ℚ) ≤ L := by positivity
      push_cast at h1 ⊢; linarith
    · rw [e, kd_zero h0, H.fC]; exact H.h0
  · have hs : ((∑ t, ct N Y t : ℕ) : ℚ) + oY C N Y =
        ∑ p ∈ fb bag v, ((m - un tr bag p : ℚ) + if p ∈ C then 0 else (ovr tr bag p : ℚ)) := by
      rw [ct_sum H, oY, ← sum_add_distrib, e]
    have h2 := bag_deg H v h0
    have h3 : ((∑ t, ct N Y t : ℕ) : ℚ) + oY C N Y ≤ (fb bag v).card * m := by
      rw [hs, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      rw [ite_eq_right (fb_ne H h0 p hp), un_eq p H.card3]
      have : (0 : ℚ) ≤ mates tr bag p := by positivity
      push_cast; linarith
    rw [← hs] at h2
    have c1 := fb_card' H h0
    have c2 := (fb_card H v).2
    refine ⟨(∑ t, ct N Y t : ℕ) + oY C N Y, by linarith, ?_, ?_, by linarith, fun _ h' => ?_⟩
    · refine le_trans ?_ h2
      interval_cases (fb bag v).card <;> push_cast <;> linarith
    · refine h3.trans ?_
      interval_cases (fb bag v).card <;> push_cast <;> linarith
    · rw [e] at h'
      refine le_trans ?_ h2
      interval_cases (fb bag v).card <;> push_cast <;> linarith

/-- the numbers of bags of a part with two bags -/
lemma two_pts (Y : N.P) (h : sz N Y = 2) :
    (pts N Y).card ≤ 4 + 2 * cn N L M₀ M₁ P₀ Y 0 + cn N L M₀ M₁ P₀ Y 1 := by
  have h1 := (sizes H N Y).1
  have h2 := sz_eq H N Y
  rw [Fin.sum_univ_five, h] at h2
  have h3 : (pts N Y).card ≤ 2 * cn N L M₀ M₁ P₀ Y 2 + 2 * cn N L M₀ M₁ P₀ Y 3 +
      3 * cn N L M₀ M₁ P₀ Y 1 + cn N L M₀ M₁ P₀ Y 4 + 4 * cn N L M₀ M₁ P₀ Y 0 := by exact_mod_cast h1
  omega

/-- The lines with two points in a part with two bags. -/
lemma two_q (hJ : ∀ Y, cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L) {Y : N.P} (h : sz N Y = 2) :
    (cQ N Y : ℚ) ≤ 8 + (cn N L M₀ M₁ P₀ Y 0 * 16 + cn N L M₀ M₁ P₀ Y 1 * 5) ∧ cQ N Y ≤ 24 := by
  obtain ⟨-, h2⟩ := lr_sum N H.card3 Y
  obtain ⟨v, w, hvw, e⟩ := card_eq_two.1 h
  have hv : N.π v = Y := (mem_filter.1 (show v ∈ univ.filter fun v => N.π v = Y by rw [e]; simp)).2
  have hw : N.π w = Y := (mem_filter.1 (show w ∈ univ.filter fun v => N.π v = Y by rw [e]; simp)).2
  have hk := card_pts N Y univ
  simp only [inter_univ] at hk
  rw [e, sum_pair hvw] at hk
  have hk' : (pts N Y).card = (fb bag v).card + (fb bag w).card := by exact_mod_cast hk
  have key : ∀ v w : V, N.π v = Y → (pts N Y).card = (fb bag v).card + (fb bag w).card →
      ∑ p ∈ fb bag v, lq N p ≤ (fb bag v).card * (2 * (fb bag w).card) := by
    intro v w hv hk
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    have := lq_k H N hp
    rw [hv] at this; omega
  have k1 := key v w hv hk'
  have k2 := key w v hw (hk'.trans (add_comm _ _))
  have hs : ∑ p ∈ pts N Y, lq N p = ∑ p ∈ fb bag v, lq N p + ∑ p ∈ fb bag w, lq N p := by
    have := sum_pts N Y fun p => (lq N p : ℚ)
    rw [e, sum_pair hvw] at this
    exact_mod_cast this
  have h2' : ∑ p ∈ pts N Y, lq N p = 2 * cQ N Y := by exact_mod_cast h2
  have h3 : cQ N Y ≤ 2 * ((fb bag v).card * (fb bag w).card) := by
    rw [h2'] at hs; nlinarith
  have hsz := sz_eq H N Y
  rw [Fin.sum_univ_five, h] at hsz
  have h0 := cn0 H N Y
  -- sizes by kinds
  have hc : ∀ v, N.π v = Y → ((fb bag v).card = 4 → cn N L M₀ M₁ P₀ Y 0 = 1 ∧ kd tr bag L M₀ M₁ P₀ v = 0) ∧
      (fb bag v).card ≤ 4 ∧
      ((fb bag v).card = 3 → 1 ≤ cn N L M₀ M₁ P₀ Y 0 ∧ kd tr bag L M₀ M₁ P₀ v = 0 ∨ 1 ≤ cn N L M₀ M₁ P₀ Y 1) := by
    intro v hv
    have hi : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
      card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
    refine ⟨fun h4 => ?_, (fb_card H v).1, fun h4 => ?_⟩
    · by_cases h5 : kd tr bag L M₀ M₁ P₀ v = 0
      · rw [h5] at hi; exact ⟨by omega, h5⟩
      · have := fb_card' H h5; omega
    · rcases H.kind v with ⟨e, h'⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
      · rw [e] at hi; exact Or.inl ⟨hi, e⟩
      · rw [e] at hi; exact Or.inr hi
      · have := h.card.1; omega
      · have := h.card.1; omega
      · have := h.card; omega
  have hne : ¬ (kd tr bag L M₀ M₁ P₀ v = 0 ∧ kd tr bag L M₀ M₁ P₀ w = 0) := fun h =>
    hvw ((kd_zero h.1).trans (kd_zero h.2).symm)
  have hJ2 : (fb bag v).card = 3 → (fb bag w).card = 3 → cn N L M₀ M₁ P₀ Y 0 = 0 →
      2 ≤ cn N L M₀ M₁ P₀ Y 1 := by
    intro a b c
    have : ∀ v, N.π v = Y → (fb bag v).card = 3 → v ∈ ki N L M₀ M₁ P₀ Y 1 := by
      intro v hv hv3
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, ?_⟩
      have hi : 1 ≤ cn N L M₀ M₁ P₀ Y (kd tr bag L M₀ M₁ P₀ v) :=
        card_pos.2 ⟨v, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hv⟩, rfl⟩⟩
      rcases H.kind v with ⟨e, h'⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩ | ⟨e, h⟩
      · rw [e] at hi; omega
      · exact e
      · have := h.card.1; omega
      · have := h.card.1; omega
      · have := h.card; omega
    exact one_lt_card.2 ⟨v, this v hv a, w, this w hw b, hvw⟩
  obtain ⟨a1, a2, a3⟩ := hc v hv
  obtain ⟨b1, b2, b3⟩ := hc w hw
  have a4 := (fb_card H v).2
  have b4 := (fb_card H w).2
  generalize (fb bag v).card = x at *
  generalize (fb bag w).card = y at *
  have key2 : cQ N Y ≤ 8 + (cn N L M₀ M₁ P₀ Y 0 * 16 + cn N L M₀ M₁ P₀ Y 1 * 5) ∧ cQ N Y ≤ 24 := by
    clear hk hk' k1 k2 key hs hc h2 h2'
    interval_cases x <;> interval_cases y <;> simp at a1 b1 a3 b3 hJ2 ⊢ <;> omega
  exact ⟨by exact_mod_cast key2.1, key2.2⟩

/-- **The shares.** -/
lemma exists_share (hJ : ∀ Y, cn N L M₀ M₁ P₀ Y 1 + 2 ≤ L) (Y : N.P) : ∃ x : Finset N.P → ℚ,
    ∑ B ∈ (big N).filter (fun B => Y ∈ B), x B ≤ m * ((sz N Y : ℚ) - 2) + cL N Y - cQ N Y +
      m * ((big N).filter fun B => Y ∈ B).card + (oY C N Y + al L m M₀ M₁ P₀ N Y) ∧
    ∀ B, Sh tr bag m C N B Y (x B) := by
  have hm : (85 : ℚ) ≤ m := by exact_mod_cast H.hm
  have hT : (tt N Y : ℚ) = ∑ B ∈ (big N).filter (fun B => Y ∈ B), (cT N B Y : ℚ) := by
    rw [tt_eq]; push_cast; rfl
  have hsz := sz_pos N Y
  have hd : ((∑ t, ct N Y t : ℕ) : ℚ) = 2 * cQ N Y + 3 * cE N Y + cL N Y + tt N Y := by
    exact_mod_cast split_deg (ta_card H.card3) N Y
  have ho := oY_nonneg H N Y
  have ha := al_nonneg (L := L) (m := m) (M₀ := M₀) (M₁ := M₁) (P₀ := P₀) N Y
  set 𝓢 := (big N).filter (fun B => Y ∈ B)
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ 3 ≤ sz N Y) with h | h | h
  · have hq : cQ N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    obtain ⟨δ, d1, d2, d3, d4, d5⟩ := one_loss H N h
    rw [hq, h]
    rw [hq, he] at hd
    set los := oY C N Y + al L m M₀ M₁ P₀ N Y
    set Δ : ℚ := ((∑ t, ct N Y t : ℕ) : ℚ) with hΔ
    push_cast at hd ⊢
    have hTB : ∀ B, (cT N B Y : ℚ) ≤ Δ := fun B => by rw [hΔ]; exact_mod_cast cT_le N B Y
    have hT0 : ∀ B, (0 : ℚ) ≤ cT N B Y := fun B => by positivity
    have hδ0 : 0 < δ := by linarith
    have hr : m / δ ≤ 1 := by rw [div_le_one hδ0]; exact d2
    have hr0 : 0 ≤ m / δ := by positivity
    have hr1 : m / δ * δ = m := by field_simp
    refine ⟨fun B => m - m / δ * cT N B Y, ?_, fun B => ⟨fun _ => ⟨?_, ?_, ?_⟩, fun _ h1 h2 => ?_, by omega,
      by omega⟩⟩
    · rw [sum_sub_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
      have h6 : (tt N Y : ℚ) ≤ δ := by have : (0 : ℚ) ≤ cL N Y := by positivity
                                       linarith
      have h7 := mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 h6)
      nlinarith
    · have := mul_le_mul_of_nonneg_left ((hTB B).trans d1) hr0
      linarith
    · have := mul_le_mul_of_nonneg_right hr (hT0 B)
      linarith
    · have h6 : 1 / 4 ≤ m / δ := by rw [le_div_iff₀ hδ0]; linarith
      have := mul_le_mul_of_nonneg_right h6 (sub_nonneg.2 ((hTB B).trans d1))
      nlinarith
    · have h3 : m / δ ≤ m / (2 * m - 4) := by
        have := d5 h1 h2
        gcongr
        linarith
      have := mul_le_mul_of_nonneg_right h3 (hT0 B)
      linarith
  · obtain ⟨q1, q2⟩ := two_q H N hJ h
    have he : cE N Y = 0 :=
      sum_eq_zero fun t _ => ite_eq_right (by have := ct_le_sz' N Y t; omega)
    have hL0 : (0 : ℚ) ≤ L := by positivity
    have c0 : (0 : ℚ) ≤ cn N L M₀ M₁ P₀ Y 0 := by positivity
    have c1 : (0 : ℚ) ≤ cn N L M₀ M₁ P₀ Y 1 := by positivity
    have c2 := mul_nonneg c0 hL0
    have c3 := mul_nonneg c1 hL0
    have hal : (cn N L M₀ M₁ P₀ Y 0 * (7 * L + 20) + cn N L M₀ M₁ P₀ Y 1 * (2 * L + 5) : ℚ) ≤
        al L m M₀ M₁ P₀ N Y := by
      rw [al]
      have : (0 : ℚ) ≤ if m < 2 * (cn N L M₀ M₁ P₀ Y 2 + cn N L M₀ M₁ P₀ Y 3) then
          6 * (L : ℚ) + 44 else 0 := by split_ifs <;> positivity
      linarith
    refine ⟨fun B => m - 8, ?_, fun B => ⟨by omega, by omega, fun _ => le_rfl, by omega⟩⟩
    rw [sum_const, nsmul_eq_mul, h]
    push_cast
    have hl0 : (0 : ℚ) ≤ cL N Y := by positivity
    rcases 𝓢.eq_empty_or_nonempty with h6 | h6
    · rw [h6, sum_empty] at hT
      rw [h6, card_empty]
      have h7 := deg_part H N Y
      have q2' : (cQ N Y : ℚ) ≤ 24 := by exact_mod_cast q2
      rw [hd, he, hT, h] at h7
      push_cast at h7 ⊢
      linarith
    · have : (1 : ℚ) ≤ 𝓢.card := by exact_mod_cast card_pos.2 h6
      nlinarith
  · refine ⟨fun B => m + 9 / m * cT N B Y, ?_, fun B => ⟨by omega, by omega, by omega, fun _ => le_rfl⟩⟩
    have hl0 := loss H N h (hJ Y)
    rw [sum_add_distrib, ← mul_sum, ← hT, sum_const, nsmul_eq_mul]
    rw [hh] at hl0
    linarith

end

end ReflFine
