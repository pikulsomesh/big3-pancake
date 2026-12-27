import SmallM.Pays

/-! Lemma 1 of `SMALL_M.md`: a block around which there are many hexagons gets enough. -/

namespace SmallM

universe u

set_option linter.unusedSectionVars false

open Finset HardCase Sparse
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v N₀ : ℕ}

section Defs
variable (N : Normal τ) (Z : Finset V) (m : ℕ)

/-- A part with one bag that is not special. -/
def Pur (Y : N.P) : Prop := ¬ (Spc N Z Y ∨ 2 ≤ sz N Y)

/-- The bags of a block that are parts. -/
noncomputable def AA (B : Finset N.P) : Finset V := univ.filter fun x => N.π x ∈ B ∧ Pur N Z (N.π x)
/-- The other parts of a block. -/
noncomputable def JJ (B : Finset N.P) : Finset N.P := B.filter fun Y => ¬ Pur N Z Y

/-- incidences of the bag `x` with the triples of the block -/
noncomputable def tq (B : Finset N.P) (x : V) : ℕ := (univ.filter fun t => In3 N B t ∧ x ∈ τ t).card

/-- incidences of the bags in `AA` with other triples -/
noncomputable def co (B : Finset N.P) : ℕ :=
  ∑ x ∈ AA N Z B, (univ.filter fun t => x ∈ τ t ∧ ¬ In3 N B t).card

/-- what the bags in `AA` pay -/
noncomputable def CC (B : Finset N.P) : ℚ := ∑ x ∈ AA N Z B, ((m : ℚ) - 1) * (1 - tq N B x / dg τ x)

end Defs

section
variable (N : Normal τ)

lemma pur_iff {Y : N.P} : Pur N Z Y ↔ ¬ Spc N Z Y ∧ sz N Y = 1 := by
  have := sz_pos N Y
  unfold Pur; constructor
  · intro h; obtain ⟨h1, h2⟩ := not_or.1 h; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩ h; rcases h with h | h
    · exact h1 h
    · omega

lemma one_inj {x y : V} (h : sz N (N.π x) = 1) (hxy : N.π y = N.π x) : y = x := by
  obtain ⟨z, hz⟩ := card_eq_one.1 h
  have h1 : x ∈ univ.filter fun y => N.π y = N.π x := by simp
  have h2 : y ∈ univ.filter fun y => N.π y = N.π x := by simp [hxy]
  rw [hz, mem_singleton] at h1 h2; rw [h1, h2]

lemma mem_AA {B : Finset N.P} {x : V} : x ∈ AA N Z B ↔ N.π x ∈ B ∧ Pur N Z (N.π x) := by simp [AA]

lemma AA_Z {B : Finset N.P} {x : V} (h : x ∈ AA N Z B) : x ∉ Z := fun hx =>
  ((pur_iff N).1 ((mem_AA N).1 h).2).1 ⟨x, hx, rfl⟩

lemma AA_inj {B : Finset N.P} : Set.InjOn N.π (AA N Z B : Set V) := fun x _ y hy h =>
  one_inj N ((pur_iff N).1 ((mem_AA N).1 hy).2).2 h

lemma AA_image (B : Finset N.P) : (AA N Z B).image N.π = B.filter fun Y => Pur N Z Y := by
  ext Y; simp only [mem_image, mem_AA, mem_filter]
  constructor
  · rintro ⟨x, h, rfl⟩; exact h
  · rintro h; obtain ⟨x, rfl⟩ := N.surj Y; exact ⟨x, h, rfl⟩

lemma card_AJ (B : Finset N.P) : (AA N Z B).card + (JJ N Z B).card = B.card := by
  rw [← card_image_of_injOn (AA_inj N), AA_image, JJ, card_filter_add_card_filter_not]

variable (H : SysM τ w Z m v N₀)
include H

lemma dg_split (B : Finset N.P) (x : V) :
    tq N B x + (univ.filter fun t => x ∈ τ t ∧ ¬ In3 N B t).card = dg τ x := by
  rw [dg, ← card_filter_add_card_filter_not (s := univ.filter fun t => x ∈ τ t) fun t => In3 N B t,
    filter_filter, filter_filter, tq]
  congr 2; ext t; simp [and_comm]

omit H in
lemma tw_pur {B : Finset N.P} {x : V} (h : Pur N Z (N.π x)) : tw N Z B (N.π x) = tq N B x := by
  obtain ⟨h1, h2⟩ := (pur_iff N).1 h
  rw [tw, tq]; congr 1; refine filter_congr fun t _ => and_congr_right fun _ => ⟨?_, fun h => ⟨x, h, rfl, fun hx => h1 ⟨x, hx, rfl⟩⟩⟩
  rintro ⟨y, hy, hy', -⟩
  rwa [← one_inj N h2 hy']

omit H in
/-- the payment of a bag in `AA` -/
lemma pay_pur {B : Finset N.P} {x : V} (h : Pur N Z (N.π x)) :
    pay N Z m B (N.π x) = ((m : ℚ) - 1) * (1 - tq N B x / dg τ x) := by
  obtain ⟨h1, h2⟩ := (pur_iff N).1 h
  rw [pay, ite_eq_right (by rintro (h | h); exacts [h1 h, by omega]), ite_eq_left h2, tw_pur N h]
  have : Fw N Z (N.π x) = {x} := by
    ext y; simp only [Fw, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => one_inj N h2 h.1, ?_⟩
    rintro rfl; exact ⟨rfl, fun hx => h1 ⟨y, hx, rfl⟩⟩
  rw [this, sum_singleton]

omit H in
lemma pay_split (B : Finset N.P) : ∑ Y ∈ B, pay N Z m B Y = CC N Z m B + ∑ Y ∈ JJ N Z B, pay N Z m B Y := by
  rw [← sum_filter_add_sum_filter_not B fun Y => Pur N Z Y, ← AA_image, sum_image (AA_inj N)]
  congr 1
  exact sum_congr rfl fun x hx => pay_pur N ((mem_AA N).1 hx).2

lemma CC_ge (h7 : 7 ≤ m) (B : Finset N.P) : (co N Z B : ℚ) ≤ 2 * CC N Z m B := by
  rw [co, CC, mul_sum]; push_cast
  refine sum_le_sum fun x hx => ?_
  have h1 := dg_split N H B x
  obtain ⟨h2, h3⟩ := dg_pos H h7 (AA_Z N hx)
  have hm1 : ((m - 1 : ℕ) : ℚ) = m - 1 := by rw [Nat.cast_sub (by omega)]; simp
  generalize dg τ x = g at *
  generalize tq N B x = q at *
  generalize (univ.filter fun t => x ∈ τ t ∧ ¬ In3 N B t).card = c at *
  have g0 : (0 : ℚ) < g := by exact_mod_cast (by omega : 0 < g)
  have g3 : (g : ℚ) ≤ 2 * (m - 1) := by rw [← hm1]; exact_mod_cast h3
  have e : (q : ℚ) + c = g := by exact_mod_cast h1
  have e2 : 1 - (q : ℚ) / g = c / g := by field_simp; linarith
  rw [e2]
  have : (c : ℚ) = g * (c / g) := by field_simp
  have h0 : (0 : ℚ) ≤ c / g := by positivity
  nlinarith

/-- **(5)**: hexagons around the bags in `AA`. -/
lemma cr_le {B : Finset N.P} : cr τ Z (AA N Z B) ≤ co N Z B + ∑ Y ∈ JJ N Z B, tw N Z B Y := by
  have e1 : co N Z B = ∑ t, ((AA N Z B).filter fun x => x ∈ τ t ∧ ¬ In3 N B t).card := by
    simp only [co, card_filter]; exact sum_comm
  have e2 : ∑ Y ∈ JJ N Z B, tw N Z B Y =
      ∑ t, ((JJ N Z B).filter fun Y => In3 N B t ∧ ∃ x ∈ τ t, N.π x = Y ∧ x ∉ Z).card := by
    simp only [tw, card_filter]; exact sum_comm
  rw [e1, e2, cr, card_filter, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h
  swap
  · exact Nat.zero_le _
  obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA, hyZ⟩ := h
  by_cases h3 : In3 N B t
  · refine le_add_left (card_pos.2 ⟨N.π y, mem_filter.2 ⟨?_, h3, y, hy, rfl, hyZ⟩⟩)
    have h4 := h3.2 (mem_image_of_mem N.π hy)
    exact mem_filter.2 ⟨h4, fun hp => hyA ((mem_AA N).2 ⟨h4, hp⟩)⟩
  · exact le_add_right (card_pos.2 ⟨x, mem_filter.2 ⟨hxA, hx, h3⟩⟩)

variable (h7 : 7 ≤ m) (h20 : m ≤ 20)
include h7 h20

lemma cQ_le {Y : N.P} (hs : ¬ Spc N Z Y) (h2 : sz N Y ≤ 2) : cQ N Y ≤ 1 ∧ TT N Z Y + 2 * cQ N Y ≤ 4 * (m - 1) := by
  obtain ⟨s, d, F, P, hT⟩ := nums H N h7 h20 Y
  have hFw : (Fw N Z Y).card = sz N Y := by rw [sz_split N (Z := Z), Fz_empty N hs, card_empty, add_zero]
  have hc := F.card
  have := P.two hs (by omega)
  rw [qz_zero H N hs] at hT
  change _ + TT N Z Y ≤ _ at hT
  refine ⟨by omega, ?_⟩
  have h1 : s + d ≤ 2 := by omega
  have h3 : m * s + 2 * (m - 1) * d ≤ 4 * (m - 1) := by interval_cases m <;> omega
  omega

lemma m1 : ((m - 1 : ℕ) : ℚ) = m - 1 ∧ (7 : ℚ) ≤ m :=
  ⟨by rw [Nat.cast_sub (by omega)]; simp, by exact_mod_cast h7⟩

/-- Payments of parts with two bags. -/
lemma pay_two {B : Finset N.P} {Y : N.P} (hs : ¬ Spc N Z Y) (h2 : sz N Y = 2) :
    pay N Z m B Y = m - 1 - cQ N Y := by
  rw [pay, ite_eq_right (by rintro (h | h); exacts [hs h, by omega]), ite_eq_right (by omega)]

/-- Payments of large parts. -/
lemma pay_large {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (h : Spc N Z Y ∨ 3 ≤ sz N Y) :
    ∃ s : ℚ, pay N Z m B Y = m - 1 + s ∧ 0 ≤ s ∧ (4 * (m - 1) < (tw N Z B Y : ℚ) → 1 ≤ s) ∧
      (¬ Spc N Z Y → (tw N Z B Y : ℚ) - 2 * s ≤ 6 * (m - 1)) ∧ (Spc N Z Y → (tw N Z B Y : ℚ) ≤ 8 * s) ∧
      (s = 0 → tw N Z B Y = 0) := by
  obtain ⟨r1, r2⟩ := rem_facts H N h7 h20 Y
  obtain ⟨-, hm⟩ := m1 H h7 h20
  have hle : (tw N Z B Y : ℚ) ≤ TT N Z Y := by exact_mod_cast tw_le N Z hB Y
  have h0 : (0 : ℚ) ≤ tw N Z B Y := Nat.cast_nonneg _
  refine ⟨rem N Z m Y * (tw N Z B Y / TT N Z Y), by rw [pay, ite_eq_left h], ?_⟩
  rcases (Nat.cast_nonneg (α := ℚ) (TT N Z Y)).eq_or_lt with hT | hT
  · have ht : (tw N Z B Y : ℚ) = 0 := by linarith
    rw [ht]; simp only [zero_div, mul_zero]
    refine ⟨le_rfl, fun h => by linarith, fun _ => by linarith, fun _ => by linarith, fun _ => by exact_mod_cast ht⟩
  have hfr : (tw N Z B Y : ℚ) = TT N Z Y * (tw N Z B Y / TT N Z Y) := by field_simp
  have f0 : (0 : ℚ) ≤ tw N Z B Y / TT N Z Y := by positivity
  have f1 : (tw N Z B Y : ℚ) / TT N Z Y ≤ 1 := (div_le_one hT).2 hle
  set f : ℚ := tw N Z B Y / TT N Z Y with hf
  by_cases hs : Spc N Z Y
  · obtain ⟨r3, r4⟩ := r1 hs
    have k1 : (tw N Z B Y : ℚ) ≤ 8 * (rem N Z m Y * f) := by rw [hfr]; nlinarith
    refine ⟨mul_nonneg r3 f0, fun h => by linarith, fun h => absurd hs h, fun _ => k1, fun h => ?_⟩
    · have : (tw N Z B Y : ℚ) = 0 := by rw [h] at k1; linarith
      exact_mod_cast this
  · obtain ⟨r3, r4⟩ := r2 hs (h.resolve_left hs)
    refine ⟨mul_nonneg (by linarith) f0, fun h => ?_, fun _ => ?_, fun h => absurd h hs, fun h => ?_⟩
    · -- `T ≤ 4 (m - 1) rem`
      have : (TT N Z Y : ℚ) ≤ 4 * (m - 1) * rem N Z m Y := by nlinarith
      have : (tw N Z B Y : ℚ) ≤ 4 * (m - 1) * (rem N Z m Y * f) := by rw [hfr]; nlinarith
      by_contra hc
      nlinarith
    · have : (TT N Z Y - 2 * rem N Z m Y) * f ≤ 4 * (m - 1) := by
        by_cases h : (TT N Z Y : ℚ) - 2 * rem N Z m Y ≤ 0
        · have := mul_nonpos_of_nonpos_of_nonneg h f0; linarith
        · nlinarith
      nlinarith
    · have hf0 : f = 0 := (mul_eq_zero.1 h).resolve_left (by linarith)
      rw [hf0, mul_zero] at hfr; exact_mod_cast hfr

/-- Each part that is not in `AA` pays at least `m - 2`. -/
lemma pay_ge {B : Finset N.P} (hB : B ∈ big N) {Y : N.P} (hY : Y ∈ JJ N Z B) :
    (m : ℚ) - 2 ≤ pay N Z m B Y ∧ ((¬ Spc N Z Y ∧ sz N Y = 2) ∨ (Spc N Z Y ∨ 3 ≤ sz N Y)) := by
  have hp := (mem_filter.1 hY).2
  rw [Pur, not_not] at hp
  have h0 := sz_pos N Y
  by_cases h : Spc N Z Y ∨ 3 ≤ sz N Y
  · obtain ⟨s, h1, h2, -⟩ := pay_large N H h7 h20 hB h
    exact ⟨by rw [h1]; linarith, Or.inr h⟩
  · obtain ⟨h1, h2⟩ := not_or.1 h
    have h3 : sz N Y = 2 := by have := hp.resolve_left h1; omega
    refine ⟨?_, Or.inl ⟨h1, h3⟩⟩
    rw [pay_two N H h7 h20 h1 h3]
    have : (cQ N Y : ℚ) ≤ 1 := by exact_mod_cast (cQ_le N H h7 h20 h1 h3.le).1
    linarith

omit h20 in
lemma CC_nonneg (B : Finset N.P) : 0 ≤ CC N Z m B := by
  have := CC_ge N H h7 B
  have : (0 : ℚ) ≤ co N Z B := Nat.cast_nonneg _
  linarith

/-- What a block needs. -/
def need (n : ℕ) : ℚ := if n % 2 = 1 then 1 else 2

omit H h7 h20 in
lemma need_eq {n : ℕ} (h : 0 < n) : (n : ℚ) - wt n = need n := by
  unfold need wt
  split_ifs with h1
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * k + 1 - 1) / 2 = k by omega]; push_cast; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨n / 2 - 1, by omega⟩
    rw [show (2 * k + 2 - 1) / 2 = k by omega]; push_cast; ring

omit H h7 h20 in
lemma need_le (n : ℕ) : 1 ≤ need n ∧ need n ≤ 2 := by unfold need; split_ifs <;> norm_num

/-- With three parts outside `AA`, or two and an odd number, there is enough. -/
lemma many_parts {B : Finset N.P} (hB : B ∈ big N) (h : 3 ≤ (JJ N Z B).card ∨ (JJ N Z B).card = 2 ∧ B.card % 2 = 1) :
    need B.card * ((m : ℚ) - 1) ≤ ∑ Y ∈ B, pay N Z m B Y := by
  obtain ⟨-, hm⟩ := m1 H h7 h20
  rw [pay_split]
  have h0 := CC_nonneg N H h7 (B := B)
  have h1 : (JJ N Z B).card * ((m : ℚ) - 2) ≤ ∑ Y ∈ JJ N Z B, pay N Z m B Y := by
    rw [← nsmul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun Y hY => (pay_ge N H h7 h20 hB hY).1
  rcases h with h | ⟨h, h'⟩
  · have h2 : (3 : ℚ) ≤ (JJ N Z B).card := by exact_mod_cast h
    have := (need_le B.card).2
    nlinarith
  · rw [need, ite_eq_left h']
    rw [h] at h1; push_cast at h1; linarith

/-- **Lemma 1.** -/
lemma large {B : Finset N.P} (hB : B ∈ big N) (hcr : 8 * (m - 1) ≤ cr τ Z (AA N Z B)) :
    need B.card * ((m : ℚ) - 1) ≤ ∑ Y ∈ B, pay N Z m B Y := by
  obtain ⟨hm1, hm⟩ := m1 H h7 h20
  by_cases h3 : 3 ≤ (JJ N Z B).card ∨ (JJ N Z B).card = 2 ∧ B.card % 2 = 1
  · exact many_parts N H h7 h20 hB h3
  obtain ⟨h3, h3'⟩ := not_or.1 h3
  have hc : 8 * ((m : ℚ) - 1) ≤ co N Z B + ∑ Y ∈ JJ N Z B, (tw N Z B Y : ℚ) := by
    rw [← hm1]; exact_mod_cast hcr.trans (cr_le N H)
  have hC := CC_ge N H h7 B
  have hc0 : (0 : ℚ) ≤ co N Z B := Nat.cast_nonneg _
  rw [pay_split]
  have hn := (need_le B.card).2
  have hn' : need B.card * ((m : ℚ) - 1) ≤ 2 * (m - 1) := mul_le_mul_of_nonneg_right hn (by linarith)
  -- two bags
  have two : ∀ Y ∈ JJ N Z B, ¬ Spc N Z Y ∧ sz N Y = 2 → ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ pay N Z m B Y = m - 1 - q ∧
      (tw N Z B Y : ℚ) + 2 * q ≤ 4 * (m - 1) := by
    rintro Y hY ⟨h1, h2⟩
    obtain ⟨h4, h5⟩ := cQ_le N H h7 h20 h1 h2.le
    refine ⟨cQ N Y, Nat.cast_nonneg _, by exact_mod_cast h4, pay_two N H h7 h20 h1 h2, ?_⟩
    rw [← hm1]; exact_mod_cast (Nat.add_le_add_right (tw_le N Z hB Y) _).trans h5
  rcases (by omega : (JJ N Z B).card = 0 ∨ (JJ N Z B).card = 1 ∨ (JJ N Z B).card = 2) with h | h | h
  · rw [card_eq_zero.1 h] at hc ⊢
    rw [sum_empty] at hc ⊢
    linarith
  · obtain ⟨Y, hY⟩ := card_eq_one.1 h
    have hYm : Y ∈ JJ N Z B := by rw [hY]; exact mem_singleton_self Y
    rw [hY] at hc ⊢
    rw [sum_singleton] at hc ⊢
    rcases (pay_ge N H h7 h20 hB hYm).2 with h2 | h2
    · obtain ⟨q, q0, q1, q2, q3⟩ := two Y hYm h2
      rw [q2]; linarith
    · obtain ⟨s, s1, s0, -, s2, s3, -⟩ := pay_large N H h7 h20 hB h2
      rw [s1]
      by_cases hs : Spc N Z Y
      · have := s3 hs
        linarith
      · have := s2 hs
        linarith
  · have hodd : need B.card = 2 := by unfold need; rw [ite_eq_right fun h' => h3' ⟨h, h'⟩]
    rw [hodd]
    obtain ⟨Y, Y', hne, hY⟩ := card_eq_two.1 h
    have hYm : Y ∈ JJ N Z B := by rw [hY]; simp
    have hYm' : Y' ∈ JJ N Z B := by rw [hY]; simp
    rw [hY, sum_pair hne] at hc
    rw [hY, sum_pair hne]
    -- one part with two bags, one large part
    have mix : ∀ Y Y', Y ∈ JJ N Z B → Y' ∈ JJ N Z B → ¬ Spc N Z Y ∧ sz N Y = 2 → Spc N Z Y' ∨ 3 ≤ sz N Y' →
        8 * ((m : ℚ) - 1) ≤ co N Z B + ((tw N Z B Y : ℚ) + tw N Z B Y') →
        2 * ((m : ℚ) - 1) ≤ CC N Z m B + (pay N Z m B Y + pay N Z m B Y') := by
      intro Y Y' hY hY' h1 h2 hc
      obtain ⟨q, q0, q1, q2, q3⟩ := two Y hY h1
      obtain ⟨s, s1, s0, s4, -⟩ := pay_large N H h7 h20 hB h2
      rw [q2, s1]
      by_cases h5 : 4 * ((m : ℚ) - 1) < tw N Z B Y'
      · have := s4 h5; linarith
      · linarith
    rcases (pay_ge N H h7 h20 hB hYm).2 with h2 | h2 <;> rcases (pay_ge N H h7 h20 hB hYm').2 with h4 | h4
    · obtain ⟨q, q0, q1, q2, q3⟩ := two Y hYm h2
      obtain ⟨q', q0', q1', q2', q3'⟩ := two Y' hYm' h4
      rw [q2, q2']; linarith
    · exact mix Y Y' hYm hYm' h2 h4 hc
    · have := mix Y' Y hYm' hYm h4 h2 (by linarith); linarith
    · obtain ⟨s, s1, s0, -⟩ := pay_large N H h7 h20 hB h2
      obtain ⟨s', s1', s0', -⟩ := pay_large N H h7 h20 hB h4
      rw [s1, s1']
      linarith

end

end SmallM
