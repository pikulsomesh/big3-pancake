import ReflCells.LMan

/-! Chains of lines around points next to a big part without `C`. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {μ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma ch_mod {p : P} {S : ℕ → P} (h1 : ∀ j, S (j + μ) = S j) (j : ℕ) : ch p S j = ch p S (j % μ) := by
  unfold ch
  rw [per_mod h1 j, per_mod h1 (j + 1), per_mod h1 (j % μ + 1)]
  congr 3
  simp [Nat.add_mod]

/-- Two lines of a chain at the same neighbour. -/
lemma ch_two {p : P} {S : ℕ → P} (m3 : 3 ≤ μ) (h1 : ∀ j, S (j + μ) = S j)
    (h2 : ∀ j < μ, ∀ j' < μ, S j = S j' → j = j') (h3 : ∀ j, S j ≠ p) (j : ℕ) :
    S j ∈ ch p S j ∧ S j ∈ ch p S (j + (μ - 1)) ∧ ch p S j ≠ ch p S (j + (μ - 1)) := by
  have e : j + (μ - 1) + 1 = j + μ := by omega
  refine ⟨by simp [ch], by simp [ch, e, h1], fun h => ?_⟩
  have h4 : S (j + 1) ∈ ch p S (j + (μ - 1)) := by rw [← h]; simp [ch]
  simp only [ch, mem_insert, mem_singleton, e, h1] at h4
  have key : ∀ a b, a ≤ b → b < a + μ → S a = S b → a = b := by
    intro a b hab hb e
    rw [per_mod h1 a, per_mod h1 b] at e
    have h8 := h2 _ (Nat.mod_lt _ (by omega)) _ (Nat.mod_lt _ (by omega)) e
    have h9 : (b - a) % μ = 0 := Nat.sub_mod_eq_zero_of_mod_eq h8.symm
    rw [Nat.mod_eq_of_lt (by omega)] at h9
    omega
  rcases h4 with h4 | h4 | h4
  · exact h3 _ h4
  · have := key _ _ (by omega) (by omega) h4
    omega
  · have := key _ _ (by omega) (by omega) h4.symm
    omega

section
variable (H : Cz μ 𝓚 bag C M π 𝓒)
include H

/-- If a neighbour is in the block, both lines are. -/
lemma Cz.nb_full {B : Finset Q} (hB : B ∈ 𝓒) {p q : P} (hp : p ∈ Wp bag C π B) (hq : q ∈ nb3 (KB 𝓚 bag π B) p)
    {κ : Finset P} (hκ : κ ∈ 𝓚) (h1 : p ∈ κ) (h2 : q ∈ κ) : κ ∈ KB 𝓚 bag π B := by
  obtain ⟨S, R, hR, s1, s2, s3, -, s5, -, s7, -⟩ := H.kk hB hp
  have hqp := (mem_nb3.1 hq).1
  rw [s7] at hq
  obtain ⟨⟨r, j⟩, hx, rfl⟩ := mem_image.1 hq
  obtain ⟨hr, hj⟩ := mem_product.1 hx
  have r3 := mem_range.1 (hR hr)
  obtain ⟨a1, a2, a3⟩ := ch_two (p := p) H.m3 (s1 r) (fun j hj j' hj' e => (s2 r r3 r r3 j hj j' hj' e).2) (s3 r) j
  have b1 := s5 r hr j
  have b2 := s5 r hr (j + (μ - 1))
  have h3 := H.tet.two κ hκ p h1 _ h2 hqp.symm
  have h4 : ({ch p (S r) j, ch p (S r) (j + (μ - 1))} : Finset (Finset P)) = 𝓚.filter fun κ => p ∈ κ ∧ S r j ∈ κ := by
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      exacts [mem_filter.2 ⟨KB_sub B b1, by simp [ch], a1⟩, mem_filter.2 ⟨KB_sub B b2, by simp [ch], a2⟩]
    · rw [card_pair a3]; exact h3.le
  have h5 : κ ∈ 𝓚.filter fun κ => p ∈ κ ∧ S r j ∈ κ := mem_filter.2 ⟨hκ, h1, h2⟩
  rw [← h4] at h5
  simp only [mem_insert, mem_singleton] at h5
  rcases h5 with rfl | rfl <;> assumption

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cz.noC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h => by
  have : π (bag c) ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨h, Or.inr ⟨c, hc, rfl⟩⟩
  rw [(mem_DD.1 hB).2, mem_singleton] at this
  exact hY ⟨c, hc, this⟩

/-- One small part: every line of the block has one point in it. -/
lemma Cz.one_line {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h1 : (Sm bag C π B).card = 1) :
    ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card = 1 := by
  intro κ hκ
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB h1
  refine le_antisymm ?_ (H.cross_one hB x4 hκ)
  rw [card_le_one]
  intro p hp q hq
  by_contra hne
  obtain ⟨p1, p2⟩ := mem_inter.1 hp
  obtain ⟨q1, q2⟩ := mem_inter.1 hq
  have e : bag p = bag q := by
    obtain ⟨a, b⟩ := H.small x3
    rw [x4, mem_pts] at p2 q2
    obtain ⟨v, hv⟩ := card_eq_one.1 a
    have a1 : bag p ∈ univ.filter fun v => π v = X := mem_filter.2 ⟨mem_univ _, p2⟩
    have a2 : bag q ∈ univ.filter fun v => π v = X := mem_filter.2 ⟨mem_univ _, q2⟩
    rw [hv, mem_singleton] at a1 a2
    rw [a1, a2]
  obtain ⟨-, κ', k1, k2, k3, c, hc, hc'⟩ := H.bg.pr p q hne e fun h => (mem_Wp.1 p2).2 (Or.inr ⟨p, h, rfl⟩)
  have h2 : q ∈ nb3 (KB 𝓚 bag π B) p := mem_nb3.2 ⟨Ne.symm hne, κ, hκ, p1, q1⟩
  exact H.noKB (H.noC hY hB) ⟨c, hc, hc'⟩ (H.nb_full (H.DDB hB).1 p2 h2 k1 k2 k3)

/-- **The chains around points next to `Y`.** -/
lemma Cz.chains (hy : 2 ≤ (pts bag π Y).card) {𝓓 : Finset (Finset Q)} (hD : ∀ B ∈ 𝓓, B ∈ DD bag C π 𝓒 Y ∧ (Sm bag C π B).card = 1) :
    ∃ I c, ∑ B ∈ 𝓓, (KB 𝓚 bag π B).card ≤ μ * (I + c) ∧ 2 * c ≤ 3 * μ * uu bag C M π Y ∧
      2 * (∑ B ∈ 𝓓, (KB 𝓚 bag π B).card + I) ≤ (pts bag π Y).card * (pts bag π Y).card ∧
      (μ = 5 → 4 * I ≤ 3 * ww bag M π Y) ∧ (μ = 7 → 6 * I ≤ 5 * ww bag M π Y) := by
  obtain ⟨f, po, c1, c2, c3⟩ := H.bg.col
  choose S s1 s2 s3 s4 s5 using H.tet.lk
  have m3 := H.m3
  have nC := fun B hB => H.noC hY (hD B hB).1
  set 𝓛 := 𝓓.biUnion fun B => KB 𝓚 bag π B with h𝓛
  have eL : 𝓛.card = ∑ B ∈ 𝓓, (KB 𝓚 bag π B).card := by
    rw [h𝓛, card_biUnion]
    intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro κ h h'
    exact hne (H.uniq (mem_KB.1 h).2.1 (H.DDB (hD B (mem_coe.1 hB)).1).1 (H.DDB (hD B' (mem_coe.1 hB')).1).1
      (mem_KB.1 h).2.2 (mem_KB.1 h').2.2)
  have LC : ∀ κ ∈ 𝓛, ∀ c ∈ C, c ∉ κ := by
    intro κ hκ c hc h
    obtain ⟨B, hB, hκ⟩ := mem_biUnion.1 hκ
    exact H.noKB (nC B hB) ⟨c, hc, h⟩ hκ
  have cY : ∀ c ∈ C, c ∉ pts bag π Y := fun c hc h => hY ⟨c, hc, mem_pts.1 h⟩
  set T := pol 𝓚 f po (pts bag π Y ∩ M) with hT
  have TC : ∀ t ∈ T, ∃ c ∈ C, c ∈ t := by
    intro t ht
    obtain ⟨-, s, y, z, -, -, -, -, -, rfl⟩ := mem_filter.1 ht
    exact ⟨po s, c1 s, by simp⟩
  have hcl := c3 (pts bag π Y ∩ M) inter_subset_right fun p hp q hq => by
    obtain ⟨p1, p2⟩ := mem_inter.1 hp
    refine mem_inter.2 ⟨mem_pts.2 (by rw [hq]; exact mem_pts.1 p1), ?_⟩
    by_cases h : q = p
    · rw [h]; exact p2
    · refine (H.bg.pr q p h hq fun h' => ?_).1
      exact (H.bg.mt p p2).1 ((H.bg.Cb q h' p).1 hq.symm)
  -- the chains
  set CH : P → ℕ → Finset (Finset P) := fun p r => (range μ).image (ch p (S p r)) with hCH
  have inCH : ∀ p r j, ch p (S p r) j ∈ CH p r := fun p r j =>
    mem_image.2 ⟨j % μ, mem_range.2 (Nat.mod_lt _ (by omega)), (ch_mod (s1 p r) j).symm⟩
  obtain ⟨𝓙, h𝓙⟩ : ∃ 𝓙 : Finset (Finset (Finset P)), ∀ J, J ∈ 𝓙 ↔
      J ⊆ 𝓛 ∧ ∃ B ∈ 𝓓, ∃ p ∈ Wp bag C π B, ∃ r < 3, J = CH p r ∧ J ⊆ KB 𝓚 bag π B :=
    ⟨(𝓛.powerset).filter fun J => ∃ B ∈ 𝓓, ∃ p ∈ Wp bag C π B, ∃ r < 3, J = CH p r ∧ J ⊆ KB 𝓚 bag π B,
      fun J => by simp⟩
  have one : ∀ B ∈ 𝓓, ∀ κ ∈ KB 𝓚 bag π B, ∀ p ∈ Wp bag C π B, p ∈ κ → ∀ q ∈ κ, q ≠ p → q ∈ pts bag π Y := by
    intro B hB κ hκ p hp hpκ q hq hqp
    have h1 := card_le_one.1 (H.one_line hY (hD B hB).1 (hD B hB).2 κ hκ).le
    have h2 : q ∉ Wp bag C π B := fun h => hqp (h1 q (mem_inter.2 ⟨hq, h⟩) p (mem_inter.2 ⟨hpκ, hp⟩))
    refine mem_pts.2 ((H.DDB (hD B hB).1).2.2.2 _ ((mem_KB.1 hκ).2.2 q hq) fun h => h2 (mem_filter.2 ⟨mem_univ _, h⟩))
  have cov : 𝓛 ⊆ 𝓙.biUnion id := by
    intro κ hκ
    obtain ⟨B, hB, h1⟩ := mem_biUnion.1 hκ
    obtain ⟨p, hp⟩ := card_pos.1 (by rw [H.one_line hY (hD B hB).1 (hD B hB).2 κ h1]; norm_num : 0 < (κ ∩ Wp bag C π B).card)
    obtain ⟨p1, p2⟩ := mem_inter.1 hp
    obtain ⟨r, hr, j, hj, e⟩ := s5 p κ (KB_sub B h1) p1
    have h2 : CH p r ⊆ KB 𝓚 bag π B := by
      intro t ht
      obtain ⟨j', -, rfl⟩ := mem_image.1 ht
      refine H.dich (H.DDB (hD B hB).1).1 p2 (s1 p r) (fun j hj j' hj' e => (s2 p r hr r hr j hj j' hj' e).2) (s3 p r) (s4 p r)
        (j₁ := j) ?_ j'
      change κ = ch p (S p r) j at e
      rw [← e]; exact h1
    refine mem_biUnion.2 ⟨CH p r, (h𝓙 _).2 ⟨fun t ht => mem_biUnion.2 ⟨B, hB, h2 ht⟩, B, hB, p, p2, r, hr, rfl, h2⟩, ?_⟩
    change κ ∈ CH p r
    rw [e]; exact inCH p r j
  have dis : ∀ J ∈ 𝓙, ∀ J' ∈ 𝓙, ∀ κ ∈ J, κ ∈ J' → J = J' := by
    intro J hJ J' hJ' κ h h'
    obtain ⟨-, B, hB, p, hp, r, hr, rfl, a1⟩ := (h𝓙 _).1 hJ
    obtain ⟨-, B', hB', p', hp', r', hr', rfl, a1'⟩ := (h𝓙 _).1 hJ'
    have k1 := a1 h
    have k2 := a1' h'
    obtain rfl : B = B' := H.uniq (mem_KB.1 k1).2.1 (H.DDB (hD B hB).1).1 (H.DDB (hD B' hB').1).1 (mem_KB.1 k1).2.2 (mem_KB.1 k2).2.2
    obtain ⟨j, hj, e⟩ := mem_image.1 h
    obtain ⟨j', hj', e'⟩ := mem_image.1 h'
    have b1 : p ∈ κ := by rw [← e]; simp [ch]
    have b2 : p' ∈ κ := by rw [← e']; simp [ch]
    obtain rfl : p = p' := card_le_one.1 (H.one_line hY (hD B hB).1 (hD B hB).2 κ k1).le p (mem_inter.2 ⟨b1, hp⟩) p' (mem_inter.2 ⟨b2, hp'⟩)
    have b3 : S p r j ∈ ch p (S p r') j' := by rw [e', ← e]; simp [ch]
    simp only [ch, mem_insert, mem_singleton] at b3
    have lt : ∀ j, j % μ < μ := fun j => Nat.mod_lt _ (by omega)
    rcases b3 with b3 | b3 | b3
    · exact absurd b3 (s3 _ _ _)
    · rw [per_mod (s1 p r) j, per_mod (s1 p r') j'] at b3
      rw [(s2 p r hr r' hr' _ (lt _) _ (lt _) b3).1]
    · rw [per_mod (s1 p r) j, per_mod (s1 p r') (j' + 1)] at b3
      rw [(s2 p r hr r' hr' _ (lt _) _ (lt _) b3).1]
  have cJ : 𝓛.card ≤ μ * 𝓙.card := by
    refine (card_le_card cov).trans (card_biUnion_le.trans ?_)
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun J hJ => ?_
    obtain ⟨-, B, hB, p, hp, r, hr, rfl, -⟩ := (h𝓙 _).1 hJ
    exact card_image_le.trans (card_range μ).le
  set U := (pts bag π Y \ C) \ M with hU
  set JU := 𝓙.filter fun J => ∃ κ ∈ J, ∃ u ∈ U, u ∈ κ with hJU
  have cU : 2 * JU.card ≤ 3 * μ * U.card := by
    rw [← H.tet.sum_card, mul_comm, ← smul_eq_mul]
    refine (card_nsmul_le_sum JU (fun J => ∑ κ ∈ J, (κ ∩ U).card) 2 fun J hJ => ?_).trans ?_
    · obtain ⟨h1, κ, h2, u, h3, h4⟩ := mem_filter.1 hJ
      obtain ⟨-, B, hB, p, hp, r, hr, rfl, a1⟩ := (h𝓙 _).1 h1
      obtain ⟨j, hj, rfl⟩ := mem_image.1 h2
      have hup : u ≠ p := by
        rintro rfl
        have h5 := (mem_Wp.1 hp).2
        rw [mem_pts.1 (mem_sdiff.1 (mem_sdiff.1 h3).1).1] at h5
        exact h5 (H.DDB (hD B hB).1).2.2.1
      obtain ⟨i, rfl⟩ : ∃ i, u = S p r i := by
        simp only [ch, mem_insert, mem_singleton] at h4
        rcases h4 with h4 | h4 | h4
        exacts [absurd h4 hup, ⟨_, h4⟩, ⟨_, h4⟩]
      obtain ⟨t1, t2, t3⟩ := ch_two (p := p) m3 (s1 p r) (fun j hj j' hj' e => (s2 p r hr r hr j hj j' hj' e).2) (s3 p r) i
      have h6 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ U).card) (insert_subset (inCH p r i) (singleton_subset_iff.2 (inCH p r (i + (μ - 1)))))
      rw [sum_pair t3] at h6
      have h7 := card_pos.2 ⟨_, mem_inter.2 ⟨t1, h3⟩⟩
      have h8 := card_pos.2 ⟨_, mem_inter.2 ⟨t2, h3⟩⟩
      omega
    · rw [← sum_biUnion]
      · refine sum_le_sum_of_subset fun κ hκ => ?_
        obtain ⟨J, hJ, h⟩ := mem_biUnion.1 hκ
        obtain ⟨B, -, h⟩ := mem_biUnion.1 (((h𝓙 _).1 (mem_filter.1 hJ).1).1 h)
        exact KB_sub B h
      · intro J hJ J' hJ' hne
        rw [Function.onFun, disjoint_left]
        intro κ h h'
        exact hne (dis J (mem_filter.1 (mem_coe.1 hJ)).1 J' (mem_filter.1 (mem_coe.1 hJ')).1 κ h h')
  have c0 : (𝓙.filter fun J => ¬ ∃ κ ∈ J, ∃ u ∈ U, u ∈ κ).card ≤ T.card := by
    have ex : ∀ J ∈ 𝓙.filter (fun J => ¬ ∃ κ ∈ J, ∃ u ∈ U, u ∈ κ), ∃ t, t ∈ T ∧ ∃ κ ∈ J, ∃ y z, y ≠ z ∧ y ∈ pts bag π Y ∧
        z ∈ pts bag π Y ∧ y ∈ κ ∧ z ∈ κ ∧ ∃ c ∈ C, t = {c, y, z} := by
      intro J hJ
      obtain ⟨h1, h2⟩ := mem_filter.1 hJ
      obtain ⟨-, B, hB, p, hp, r, hr, rfl, a1⟩ := (h𝓙 _).1 h1
      have sY : ∀ j, S p r j ∈ pts bag π Y := fun j =>
        one B hB _ (a1 (inCH p r j)) p hp (by simp [ch]) _ (by simp [ch]) (s3 _ _ _)
      have sM : ∀ j, S p r j ∈ M := fun j => by
        by_contra h
        exact h2 ⟨_, inCH p r j, _, mem_sdiff.2 ⟨mem_sdiff.2 ⟨sY j, fun h' => cY _ h' (sY j)⟩, h⟩, by simp [ch]⟩
      obtain ⟨j, hj⟩ : ∃ j, f (S p r j) = f (S p r (j + 1)) := by
        by_contra hno
        push Not at hno
        have h3 : ∀ j, f (S p r j) = xor (f (S p r 0)) (decide (j % 2 = 1)) := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have h4 := hno j
            rw [ih] at h4
            have h5 : (decide ((j + 1) % 2 = 1)) = !(decide (j % 2 = 1)) := by
              rcases Nat.mod_two_eq_zero_or_one j with h | h
              · have : (j + 1) % 2 = 1 := by omega
                simp [h, this]
              · have : (j + 1) % 2 = 0 := by omega
                simp [h, this]
            rw [h5]
            revert h4
            generalize f (S p r (j + 1)) = x
            generalize f (S p r 0) = y
            generalize decide (j % 2 = 1) = z
            revert x y z; decide
        have h4 := h3 μ
        have h5 := s1 p r 0
        rw [zero_add] at h5
        rw [h5] at h4
        have h6 : decide (μ % 2 = 1) = true := by rcases H.m57 with h | h <;> rw [h] <;> decide
        rw [h6] at h4
        revert h4
        generalize f (S p r 0) = y
        revert y; decide
      have hne : S p r j ≠ S p r (j + 1) := fun e => by
        obtain ⟨t1, t2, t3⟩ := ch_two (p := p) m3 (s1 p r) (fun j hj j' hj' e => (s2 p r hr r hr j hj j' hj' e).2) (s3 p r) j
        have := H.tet.c3 _ (s4 p r j)
        rw [← e] at this
        have h5 := card_le_two (a := p) (b := S p r j)
        rw [pair_eq_singleton] at this
        omega
      have h3 : S p r (j + 1) ∈ nb3 𝓚 (S p r j) := mem_nb3.2 ⟨hne.symm, _, s4 p r j, by simp, by simp⟩
      have h4 := c2 _ (sM j)
      have h5 := c2 _ (sM (j + 1))
      rw [← hj] at h5
      refine ⟨_, mem_filter.2 ⟨H.tet.tri h3 h4 h5, f (S p r j), S p r j, S p r (j + 1), hne, mem_inter.2 ⟨sY _, sM _⟩,
        mem_inter.2 ⟨sY _, sM _⟩, rfl, hj.symm, rfl⟩, _, inCH p r j, _, _, hne, sY _, sY _, by simp [ch], by simp [ch], _, c1 _, rfl⟩
    choose! φ h1 h2 using ex
    refine card_le_card_of_injOn φ h1 fun J hJ J' hJ' e => ?_
    obtain ⟨κ, k1, y, z, k2, k3, k4, k5, k6, c, hc, k7⟩ := h2 J hJ
    obtain ⟨κ', l1, y', z', l2, l3, l4, l5, l6, c', hc', l7⟩ := h2 J' hJ'
    have e1 := e
    rw [k7, l7] at e1
    have j1 := (mem_filter.1 (mem_coe.1 hJ)).1
    have j2 := (mem_filter.1 (mem_coe.1 hJ')).1
    have q1 := ((h𝓙 _).1 j1).1 k1
    have q2 := ((h𝓙 _).1 j2).1 l1
    have inK : ∀ κ ∈ 𝓛, κ ∈ 𝓚 := fun κ hκ => by
      obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ; exact KB_sub B h
    have m : ∀ w ∈ pts bag π Y, w ∈ ({c, y, z} : Finset P) → w ∈ κ' := by
      intro w hw h
      rw [e1] at h
      simp only [mem_insert, mem_singleton] at h
      rcases h with rfl | rfl | rfl
      exacts [absurd hw (cY _ hc'), l5, l6]
    have my := m y k3 (by simp)
    have mz := m z k4 (by simp)
    have t1 := h1 J hJ
    have t2 := (mem_filter.1 t1).1
    have hc2 := H.tet.two κ (inK κ q1) y k5 z k6 k2
    have yt : y ∈ φ J := by rw [k7]; simp
    have zt : z ∈ φ J := by rw [k7]; simp
    have ct : c ∈ φ J := by rw [k7]; simp
    have kk' : κ = κ' := by
      by_contra hne
      have h3 : ({κ, κ', φ J} : Finset (Finset P)) ⊆ 𝓚.filter fun κ => y ∈ κ ∧ z ∈ κ := by
        intro t ht
        simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        exacts [mem_filter.2 ⟨inK _ q1, k5, k6⟩, mem_filter.2 ⟨inK _ q2, my, mz⟩, mem_filter.2 ⟨t2, yt, zt⟩]
      have h4 := card_le_card h3
      rw [hc2, card_insert_of_notMem, card_pair] at h4
      · omega
      · exact fun h => LC κ' q2 c hc (h ▸ ct)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hne, fun h => LC κ q1 c hc (h ▸ ct)⟩
    exact dis J j1 J' j2 κ k1 (kk' ▸ l1)
  refine ⟨T.card, JU.card, ?_, cU, ?_, hcl.1, hcl.2⟩
  · rw [← eL]
    refine cJ.trans (Nat.mul_le_mul_left _ ?_)
    have := card_filter_add_card_filter_not (s := 𝓙) fun J => ∃ κ ∈ J, ∃ u ∈ U, u ∈ κ
    rw [← hJU] at this
    omega
  · rw [← eL, ← card_union_of_disjoint]
    · refine le_trans (Nat.mul_le_mul_left _ (card_le_card fun κ hκ => ?_)) (H.tet.mantel _ hy)
      rcases mem_union.1 hκ with h | h
      · obtain ⟨B, hB, h1⟩ := mem_biUnion.1 h
        have h2 := H.one_line hY (hD B hB).1 (hD B hB).2 κ h1
        have h3 := H.sumY (hD B hB).1 h1
        exact mem_filter.2 ⟨KB_sub B h1, by omega⟩
      · obtain ⟨h1, s, y, z, hyz, h2, h3, -, -, rfl⟩ := mem_filter.1 h
        refine mem_filter.2 ⟨h1, ?_⟩
        rw [← card_pair hyz]
        congr 1
        ext w
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | h, h'⟩
          exacts [absurd h' (cY _ (c1 s)), h]
        · rintro (rfl | rfl)
          exacts [⟨Or.inr (Or.inl rfl), (mem_inter.1 h2).1⟩, ⟨Or.inr (Or.inr rfl), (mem_inter.1 h3).1⟩]
    · rw [disjoint_left]
      intro κ h h'
      obtain ⟨c, hc, h2⟩ := TC κ h'
      exact LC κ h c hc h2

end

end

end ReflCells
