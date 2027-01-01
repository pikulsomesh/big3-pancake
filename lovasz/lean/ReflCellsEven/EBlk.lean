import ReflCellsEven.ELnk

/-! What a block loses, for points and lines with three chains at each point. -/

namespace ReflCellsEven

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma Te.card_nb (H : Te g μ m 𝓚) (h3 : 3 ≤ μ) (p : P) : (nb3 𝓚 p).card = m := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H.lk p
  have : nb3 𝓚 p = (range g ×ˢ range μ).image (fun x => S x.1 x.2) := by
    ext q
    rw [mem_nb3, mem_image]
    constructor
    · rintro ⟨h1, κ, h2, h3, h4⟩
      obtain ⟨r, hr, j, hj, rfl⟩ := s5 κ h2 h3
      simp only [mem_insert, mem_singleton] at h4
      rcases h4 with h4 | h4 | h4
      · exact absurd h4 h1
      · exact ⟨(r, j), mem_product.2 ⟨mem_range.2 hr, mem_range.2 hj⟩, h4.symm⟩
      · refine ⟨(r, (j + 1) % μ), mem_product.2 ⟨mem_range.2 hr, mem_range.2 (Nat.mod_lt _ (by omega))⟩, ?_⟩
        rw [h4]; exact (per_mod (s1 r) _).symm
    · rintro ⟨⟨r, j⟩, -, rfl⟩
      exact ⟨s3 _ _, _, s4 r j, by simp, by simp⟩
  rw [this, card_image_of_injOn, card_product, card_range, card_range, ← H.hm]
  rintro ⟨r, j⟩ h ⟨r', j'⟩ h' e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h h'
  obtain ⟨a, b⟩ := s2 r h.1 r' h'.1 j h.2 j' h'.2 e
  rw [a, b]

/-- Pairs of points on lines. -/
lemma Te.pairs (H : Te g μ m 𝓚) (A : Finset P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) :
    ∑ κ ∈ 𝓛, (κ ∩ A).card * ((κ ∩ A).card - 1) ≤ 2 * (A.card * (A.card - 1)) := by
  have e : ∀ B : Finset P, B.card * (B.card - 1) = B.offDiag.card := fun B => by
    rw [offDiag_card, Nat.mul_sub_one]
  rw [e A, sum_congr rfl fun κ _ => e (κ ∩ A)]
  have h1 : ∀ κ ∈ 𝓛, (κ ∩ A).offDiag.card = ∑ x ∈ A.offDiag, if x.1 ∈ κ ∧ x.2 ∈ κ then 1 else 0 := by
    intro κ _
    rw [← card_filter]
    congr 1; ext x
    simp only [mem_offDiag, mem_inter, mem_filter]
    tauto
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← card_filter]
  obtain ⟨-, -, hne⟩ := mem_offDiag.1 hx
  rcases (𝓛.filter fun κ => x.1 ∈ κ ∧ x.2 ∈ κ).eq_empty_or_nonempty with h | ⟨κ, hκ⟩
  · rw [h]; simp
  · obtain ⟨k1, k2, k3⟩ := mem_filter.1 hκ
    rw [← H.two κ (hL k1) _ k2 _ k3 hne]
    exact card_le_card (filter_subset_filter _ hL)

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒)
include H

/-- Many points are neighbours of two neighbours in `C`. -/
lemma Ce.stars : ∃ T : Finset P, 2 * m ≤ T.card + 2 ∧ ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ ∃ c ∈ C, c ∈ κ := by
  obtain ⟨c, hc, c', hc', h⟩ := H.bg.adj
  have h1 := H.tet.com c c' h
  have h2 := card_union_add_card_inter (nb3 𝓚 c) (nb3 𝓚 c')
  rw [H.tet.card_nb H.m3, H.tet.card_nb H.m3] at h2
  refine ⟨nb3 𝓚 c ∪ nb3 𝓚 c', by omega, fun p hp => ?_⟩
  rcases mem_union.1 hp with hp | hp <;> obtain ⟨-, κ, h3, h4, h5⟩ := mem_nb3.1 hp
  exacts [⟨κ, h3, h5, c, hc, h4⟩, ⟨κ, h3, h5, c', hc', h4⟩]

/-- Points with a line outside the block. -/
lemma Ce.esc {B : Finset Q} (hB : B ∈ 𝓒) {T : Finset P} (hT : ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ κ ∉ KB 𝓚 bag π B) :
    μ * (T ∩ Wp bag C π B).card + Ph 𝓚 bag C π B ≤ m * (Wp bag C π B).card := by
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) hB
  rw [k2, H.tet.hm, mul_comm g μ, mul_assoc, ← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have h1 : (T ∩ Wp bag C π B).card = ∑ p ∈ Wp bag C π B, if p ∈ T then 1 else 0 := by
    rw [← card_filter, inter_comm, filter_mem_eq_inter]
  rw [h1, ← sum_add_distrib, mul_comm g, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun p hp => ?_
  obtain ⟨a1, a2, -⟩ := k1 p hp
  split_ifs with h
  swap
  · omega
  obtain ⟨κ, h3, h4, h5⟩ := hT p h
  have h6 : (KB 𝓚 bag π B).filter (fun κ => p ∈ κ) ⊂ 𝓚.filter fun κ => p ∈ κ := by
    refine ⟨filter_subset_filter _ (KB_sub B), fun h7 => ?_⟩
    exact h5 (mem_filter.1 (h7 (mem_filter.2 ⟨h3, h4⟩))).1
  have h7 := card_lt_card h6
  rw [a2, H.tet.dg, H.tet.hm, mul_comm g] at h7
  have := Nat.lt_of_mul_lt_mul_left h7
  omega

lemma Ce.noKB {B : Finset Q} (hC : ∀ c ∈ C, π (bag c) ∉ B) {κ : Finset P} (h : ∃ c ∈ C, c ∈ κ) : κ ∉ KB 𝓚 bag π B := by
  obtain ⟨c, hc, h⟩ := h
  exact fun h' => hC c hc ((mem_KB.1 h').2.2 c h)

lemma Ce.g5 : 5 * g ≤ m ∨ 16 ≤ m ∧ 4 * g ≤ m := by
  have hm := H.tet.hm
  have m4 := H.bg.m4
  rcases (by omega : μ = 4 ∨ 5 ≤ μ) with h | h
  · rw [h] at hm
    exact Or.inr ⟨by have := H.bg.m18; omega, by omega⟩
  · rw [hm, mul_comm]; exact Or.inl (Nat.mul_le_mul_left _ h)

/-- The set outside is large. -/
lemma Ce.big_out {B : Finset Q} (hB : B ∈ 𝓒) (hC : ∀ c ∈ C, π (bag c) ∉ B)
    (hE : m * (Wp bag C π B).card + 1 ≤ Ph 𝓚 bag C π B + 4 * m) {A : Finset P}
    (hA4 : A.card ≤ 4) : ∃ Z : Finset P, 8 ≤ Z.card ∧ Disjoint Z (Wp bag C π B) ∧ Disjoint Z A := by
  obtain ⟨T, t1, t2⟩ := H.stars
  have h1 := H.esc hB (T := T) fun p hp => by
    obtain ⟨κ, h1, h2, h3⟩ := t2 p hp
    exact ⟨κ, h1, h2, H.noKB hC h3⟩
  have h2 : (T ∩ Wp bag C π B).card + 1 ≤ 4 * g := by
    by_contra h
    have h3 : μ * (4 * g) ≤ μ * (T ∩ Wp bag C π B).card := Nat.mul_le_mul_left _ (by omega)
    have h4 : μ * (4 * g) = 4 * m := by rw [H.tet.hm]; ring
    omega
  have h5 := H.g5
  have h6 := H.bg.m18
  refine ⟨(T \ Wp bag C π B) \ A, ?_, ?_, ?_⟩
  · have h3 := card_sdiff_add_card_inter T (Wp bag C π B)
    have h4 := le_card_sdiff A (T \ Wp bag C π B)
    omega
  · exact (disjoint_sdiff_self_left).mono_left sdiff_subset
  · exact disjoint_sdiff_self_left

/-- The cut of the points of the small parts. -/
lemma Ce.cutW (B : Finset Q) : (cr3 𝓚 (Wp bag C π B)).card ≤ ∑ κ ∈ KB 𝓚 bag π B, (3 - (κ ∩ Wp bag C π B).card) +
    ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
  rw [cr3, card_filter, ← sum_sdiff (KB_sub (bag := bag) (π := π) B), add_comm]
  refine Nat.add_le_add (sum_le_sum fun κ hκ => ?_) (sum_le_sum fun κ hκ => ?_)
  · split_ifs with h
    swap
    · omega
    obtain ⟨-, p, hp, hpW⟩ := h
    have h1 : κ ∩ Wp bag C π B ⊂ κ := ⟨inter_subset_left, fun h => hpW (mem_inter.1 (h hp)).2⟩
    have h2 := card_lt_card h1
    rw [H.tet.c3 κ (KB_sub B hκ)] at h2
    omega
  · split_ifs with h
    swap
    · omega
    obtain ⟨⟨p, hp, hpW⟩, -⟩ := h
    exact card_pos.2 ⟨p, mem_inter.2 ⟨hp, hpW⟩⟩

/-- No big part. -/
lemma Ce.none {B : Finset Q} (hB : B ∈ 𝓒) (h : B.filter (fun X => Big bag C π X) = ∅) :
    lag 𝓚 bag C π B ≤ 2 * m * wt B.card := by
  have m3 := H.m3
  obtain ⟨h1, h2⟩ := H.lag_le B
  have h3 : (B.filter fun X => Big bag C π X).card + (Sm bag C π B).card = B.card := card_filter_add_card_filter_not _
  have h4 := H.two_le B hB
  rw [h, card_empty, zero_add] at h3
  have sm : ∀ X ∈ B, ¬ Big bag C π X := fun X hX hb => by
    have : X ∈ B.filter (fun X => Big bag C π X) := mem_filter.2 ⟨hX, hb⟩
    rw [h] at this; exact absurd this (notMem_empty _)
  have hC : ∀ c ∈ C, π (bag c) ∉ B := fun c hc h' => sm _ h' (Or.inr ⟨c, hc, rfl⟩)
  by_contra hcon
  push Not at hcon
  have h5 : 2 * m * (Sm bag C π B).card ≤ 2 * m * wt B.card + 4 * m := by
    calc _ ≤ 2 * m * (wt B.card + 2) := Nat.mul_le_mul_left _ (by unfold wt; omega)
      _ = _ := by ring
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) hB
  have inW : ∀ p ∈ Wp bag C π B, μ * k p + 1 ≤ (Wp bag C π B).card := by
    intro p hp
    have hnot : p ∉ nb3 (KB 𝓚 bag π B) p := fun h => (mem_nb3.1 h).1 rfl
    rw [← (k1 p hp).2.2, ← card_insert_of_notMem hnot]
    refine card_le_card fun q hq => ?_
    rcases mem_insert.1 hq with rfl | hq
    · exact hp
    · have := (H.nb_in hq).1
      exact mem_Wp.2 ⟨this, sm _ this⟩
  by_cases h6 : (Wp bag C π B).card ≤ 5
  · by_cases h0 : ∀ p ∈ Wp bag C π B, k p = 0
    · rw [sum_eq_zero h0, mul_zero] at k2
      omega
    push Not at h0
    obtain ⟨p, hp, h0⟩ := h0
    have h8 : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
    have h9 := inW p hp
    have m4 := H.bg.m4
    have h10 : μ = 4 := by omega
    have h11 : (Wp bag C π B).card = 5 := by omega
    have h12 : μ * ∑ p ∈ Wp bag C π B, k p ≤ 5 * 4 := by
      rw [mul_sum, ← h11, ← smul_eq_mul (Wp bag C π B).card]
      exact sum_le_card_nsmul _ _ _ fun p hp => by have := inW p hp; omega
    have h14 := H.bg.m18
    have h13 := H.tet.hm
    rw [h10] at h13
    rw [h11] at h2
    have h15 : ∀ q ∈ Wp bag C π B, nb3 (KB 𝓚 bag π B) q = (Wp bag C π B).erase q := fun q hq => by
      refine eq_of_subset_of_card_le (fun x hx => mem_erase.2 ⟨(mem_nb3.1 hx).1, ?_⟩) ?_
      · have := (H.nb_in hx).1
        exact mem_Wp.2 ⟨this, sm _ this⟩
      · rw [(k1 q hq).2.2, card_erase_of_mem hq, h11]
        by_contra h
        have e : k q = 0 := by
          by_contra h0
          have : μ * 1 ≤ μ * k q := Nat.mul_le_mul_left _ (by omega)
          omega
        have h16 : ∑ x ∈ (Wp bag C π B).erase q, μ * k x ≤ ((Wp bag C π B).erase q).card • 4 :=
          sum_le_card_nsmul _ _ _ fun x hx => by have := inW x (mem_of_mem_erase hx); omega
        rw [← mul_sum, card_erase_of_mem hq, h11, smul_eq_mul] at h16
        rw [← add_sum_erase _ _ hq, e, zero_add] at k2
        omega
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne (by omega : 1 < (Wp bag C π B).card) p
    have h17 := H.tet.com p q (H.nb_in (by rw [h15 p hp]; exact mem_erase.2 ⟨hqp, hq⟩)).2
    have h18 : ((Wp bag C π B).erase p).erase q ⊆ nb3 𝓚 p ∩ nb3 𝓚 q := fun x hx => by
      obtain ⟨x1, x2⟩ := mem_erase.1 hx
      obtain ⟨x3, x4⟩ := mem_erase.1 x2
      exact mem_inter.2 ⟨(H.nb_in (by rw [h15 p hp]; exact x2)).2, (H.nb_in (by rw [h15 q hq]; exact mem_erase.2 ⟨x1, x4⟩)).2⟩
    have h19 := card_le_card h18
    rw [card_erase_of_mem (mem_erase.2 ⟨hqp, hq⟩), card_erase_of_mem hp, h11] at h19
    omega
  · have h7 := H.out (C := C) B
    obtain ⟨Z, z1, z2, -⟩ := H.big_out hB hC (by omega) (A := ∅) (by simp)
    have h9 := H.tet.cut6 (Wp bag C π B) (by omega)
      ((by omega : 6 ≤ Z.card).trans (card_le_card fun z hz => mem_compl.2 (disjoint_left.1 z2 hz)))
    have h10 := H.cutW (C := C) B
    have h11 : ∑ κ ∈ KB 𝓚 bag π B, (3 - (κ ∩ Wp bag C π B).card) = 0 := sum_eq_zero fun κ hκ => by
      have : κ ∩ Wp bag C π B = κ := inter_eq_left.2 fun p hp => by
        have := (mem_KB.1 hκ).2.2 p hp
        exact mem_Wp.2 ⟨this, sm _ this⟩
      rw [this, H.tet.c3 κ (KB_sub B hκ), Nat.sub_self]
    rw [h11] at h10
    have := H.bg.m18
    omega

end

/-! ### One big part -/

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒) {Y : Q} {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
include H hB

lemma Ce.dvd_ls : μ ∣ lag 𝓚 bag C π B - 2 * m * wt B.card := by
  refine Nat.dvd_sub ?_ ⟨2 * g * wt B.card, by rw [H.tet.hm]; ring⟩
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
  refine dvd_sum fun X hX => Dvd.dvd.mul_left ?_ _
  have : Flg 𝓚 bag π X B = ∑ p ∈ pts bag π X, ((KB 𝓚 bag π B).filter fun κ => p ∈ κ).card := by
    have h1 : ∀ κ ∈ KB 𝓚 bag π B, (κ ∩ pts bag π X).card = ∑ p ∈ pts bag π X, if p ∈ κ then 1 else 0 := fun κ _ => by
      rw [inter_comm, ← filter_mem_eq_inter, card_filter]
    change ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ pts bag π X).card = _
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun p _ => by rw [card_filter]
  rw [this]
  refine dvd_sum fun p hp => ?_
  have hW : p ∈ Wp bag C π B := mem_filter.2 ⟨mem_univ _, by rw [mem_pts.1 hp]; exact hX⟩
  rw [(k1 p hW).2.1]
  exact dvd_mul_right _ _

/-- The neighbours in the block are in `W ∪ Y`. -/
lemma Ce.nb_WY {p : P} : nb3 (KB 𝓚 bag π B) p ⊆ (Wp bag C π B ∪ pts bag π Y).erase p := by
  intro q hq
  refine mem_erase.2 ⟨(mem_nb3.1 hq).1, ?_⟩
  have h1 := (H.nb_in hq).1
  by_cases h : π (bag q) ∈ Sm bag C π B
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_pts.2 ((H.DDB hB).2.2.2 _ h1 h))

lemma Ce.WY_dis : Disjoint (Wp bag C π B) (pts bag π Y) := by
  rw [disjoint_left]; intro x h h'
  have h5 := (mem_Wp.1 h).2
  rw [mem_pts.1 h'] at h5
  exact h5 (H.DDB hB).2.2.1

lemma Ce.nb_le {p : P} (hp : p ∈ Wp bag C π B) :
    (nb3 (KB 𝓚 bag π B) p).card + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card := by
  have h1 := card_le_card (H.nb_WY hB (p := p))
  rw [card_erase_of_mem (mem_union_left _ hp), card_union_of_disjoint (H.WY_dis hB)] at h1
  have := card_pos.2 ⟨p, hp⟩
  omega

/-- lines of a block with two points in `Y` -/
noncomputable def RR (𝓚 : Finset (Finset P)) (bag : P → V) (π : V → Q) (Y : Q) (B : Finset Q) : Finset (Finset P) :=
  (KB 𝓚 bag π B).filter fun κ => (κ ∩ pts bag π Y).card = 2

omit H hB in
lemma RR_le (Y : Q) (B : Finset Q) : 2 * (RR 𝓚 bag π Y B).card ≤ Flg 𝓚 bag π Y B := by
  have h1 : ∑ κ ∈ RR 𝓚 bag π Y B, (κ ∩ pts bag π Y).card = 2 * (RR 𝓚 bag π Y B).card := by
    have h2 : ∀ κ ∈ RR 𝓚 bag π Y B, (κ ∩ pts bag π Y).card = 2 := fun κ hκ => (mem_filter.1 hκ).2
    rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
  rw [← h1]
  exact sum_le_sum_of_subset (filter_subset _ _)

/-- Three to five points. -/
lemma Ce.few {δ : ℕ} (h2 : δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B)
    (h3 : 3 ≤ (Wp bag C π B).card) (h5 : (Wp bag C π B).card ≤ 5) : δ + m ≤ (RR 𝓚 bag π Y B).card + 12 := by
  have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
  have h8 : Ph 𝓚 bag C π B ≤ (RR 𝓚 bag π Y B).card +
      ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card * ((κ ∩ Wp bag C π B).card - 1) := by
    rw [RR, card_filter, Ph, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := H.sumY hB hκ
    generalize (κ ∩ Wp bag C π B).card = x at *
    generalize (κ ∩ pts bag π Y).card = y at *
    have hx : x ≤ 3 := by omega
    interval_cases x
    · omega
    · rw [ite_eq_left (by omega : y = 2)]
    · omega
    · omega
  have := H.bg.m18
  generalize (Wp bag C π B).card = s at *
  interval_cases s <;> omega

/-- Four or five points. -/
lemma Ce.few' {δ : ℕ} (h2 : δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B)
    (h5 : (Wp bag C π B).card ≤ 5) (h3 : 4 ≤ (Wp bag C π B).card) (h16 : 16 ≤ m) : δ + 2 * m ≤ (RR 𝓚 bag π Y B).card + 24 := by
  have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
  have h8 : Ph 𝓚 bag C π B ≤ (RR 𝓚 bag π Y B).card +
      ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card * ((κ ∩ Wp bag C π B).card - 1) := by
    rw [RR, card_filter, Ph, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := H.sumY hB hκ
    generalize (κ ∩ Wp bag C π B).card = x at *
    generalize (κ ∩ pts bag π Y).card = y at *
    have hx : x ≤ 3 := by omega
    interval_cases x
    · omega
    · rw [ite_eq_left (by omega : y = 2)]
    · omega
    · omega
  have := H.bg.m18
  generalize (Wp bag C π B).card = s at *
  interval_cases s <;> omega

/-- Six or more points. -/
lemma Ce.lots {δ : ℕ} (h2 : δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B) (h0 : 0 < δ)
    (h6 : 6 ≤ (Wp bag C π B).card) :
    ((pts bag π Y).card ≤ 8 → 8 ≤ (Wp bag C π B).card) ∧
    (6 ≤ (Wp bag C π B)ᶜ.card → 4 * m + δ ≤ Flg 𝓚 bag π Y B + 24) ∧
    (8 ≤ (Wp bag C π B).card → 8 ≤ (Wp bag C π B)ᶜ.card → 6 * m + δ ≤ Flg 𝓚 bag π Y B + 40) := by
  obtain ⟨f1, f2⟩ := H.FlY hB
  have h10 := H.cutW (C := C) B
  have h11 := H.out (C := C) B
  rw [← f1] at h10
  refine ⟨fun y8 => ?_, fun h7 => ?_, fun h8 h7 => ?_⟩
  · obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
    have m18 := H.bg.m18
    have m4 := H.bg.m4
    have hm := H.tet.hm
    have h4 : g * (Wp bag C π B).card < 2 * g + ∑ p ∈ Wp bag C π B, k p := by
      have : μ * (g * (Wp bag C π B).card) < μ * (2 * g + ∑ p ∈ Wp bag C π B, k p) := by
        rw [mul_add, ← k2, ← mul_assoc, mul_comm μ g, ← hm, show μ * (2 * g) = 2 * m by rw [hm]; ring]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    -- two points with many neighbours in the block
    have pair : ∀ p ∈ Wp bag C π B, ∀ q ∈ nb3 (KB 𝓚 bag π B) p, q ∈ Wp bag C π B →
        μ * k p + μ * k q ≤ (Wp bag C π B).card + (pts bag π Y).card + 2 := fun p hp q hq hq' => by
      have h5 := H.tet.com p q (H.nb_in hq).2
      have h6 := card_union_add_card_inter (nb3 (KB 𝓚 bag π B) p) (nb3 (KB 𝓚 bag π B) q)
      have sb : ∀ p, nb3 (KB 𝓚 bag π B) p ⊆ nb3 𝓚 p := fun p x hx => (H.nb_in hx).2
      have h7 := card_le_card (inter_subset_inter (sb p) (sb q))
      have h8 := card_le_card (union_subset ((H.nb_WY hB (p := p)).trans (erase_subset _ _)) ((H.nb_WY hB (p := q)).trans (erase_subset _ _)))
      rw [(k1 p hp).2.2, (k1 q hq').2.2] at h6
      rw [card_union_of_disjoint (H.WY_dis hB)] at h8
      omega
    by_cases h44 : μ = 4 ∧ g = 4
    · obtain ⟨rfl, rfl⟩ := h44
      by_contra h8
      have le3 : ∀ p ∈ Wp bag C π B, k p ≤ 3 := fun p hp => by
        have h5 := H.nb_le hB hp
        rw [(k1 p hp).2.2] at h5
        omega
      set F := (Wp bag C π B).filter fun p => k p = 3 with hF
      have hT : ∑ p ∈ Wp bag C π B, k p ≤ 2 * (Wp bag C π B).card + F.card := by
        have h5 : ∑ p ∈ Wp bag C π B, k p ≤ ∑ p ∈ Wp bag C π B, (2 + if k p = 3 then 1 else 0) :=
          sum_le_sum fun p hp => by have := le3 p hp; split_ifs <;> omega
        rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul, mul_comm] at h5
        exact h5
      have hFW := card_le_card (filter_subset (fun p => k p = 3) (Wp bag C π B))
      change F.card ≤ _ at hFW
      obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < F.card)
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      have h9 : ¬ Disjoint (nb3 (KB 𝓚 bag π B) p) (F.erase p) := fun h => by
        have h5 := card_le_card (union_subset (H.nb_WY hB (p := p))
          (fun x hx => mem_erase.2 ⟨(mem_erase.1 hx).1, mem_union_left _ (mem_filter.1 (mem_erase.1 hx).2).1⟩ : F.erase p ⊆ _))
        rw [card_union_of_disjoint h, (k1 p p1).2.2, p2, card_erase_of_mem hp, card_erase_of_mem (mem_union_left _ p1),
          card_union_of_disjoint (H.WY_dis hB)] at h5
        omega
      obtain ⟨q, q1, q2⟩ := not_disjoint_iff.1 h9
      obtain ⟨q3, q4⟩ := mem_filter.1 (mem_erase.1 q2).2
      have := pair p p1 q q1 q3
      omega
    by_cases h16 : m < 16
    · -- `m = 14`, `μ = 7`: two points that are next to all others
      have g2 := H.bg.g2 h16
      have n4 : μ ≠ 4 := fun h => by rw [h] at hm; omega
      obtain ⟨o, ho⟩ := H.bg.ev
      have hg : g = 2 := by
        by_contra h
        have : 3 * 5 ≤ g * μ := Nat.mul_le_mul (by omega) (by omega)
        omega
      rw [hg] at h4 hm
      by_contra h8
      have hmu : μ = 7 := by omega
      have le2 : ∀ p ∈ Wp bag C π B, k p ≤ 2 := fun p hp => by
        have h5 := H.nb_le hB hp
        rw [(k1 p hp).2.2, hmu] at h5
        omega
      have hT : 1 < ((Wp bag C π B).filter fun p => k p = 2).card := by
        have h5 : ∑ p ∈ Wp bag C π B, k p ≤ ∑ p ∈ Wp bag C π B, (1 + if k p = 2 then 1 else 0) :=
          sum_le_sum fun p hp => by have := le2 p hp; split_ifs <;> omega
        rw [sum_add_distrib, ← card_filter, sum_const, smul_eq_mul] at h5
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hT
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      obtain ⟨q1, q2⟩ := mem_filter.1 hq
      have full : ∀ p ∈ Wp bag C π B, k p = 2 → nb3 (KB 𝓚 bag π B) p = (Wp bag C π B ∪ pts bag π Y).erase p := fun p p1 p2 => by
        refine eq_of_subset_of_card_le (H.nb_WY hB) ?_
        rw [(k1 p p1).2.2, p2, hmu, card_erase_of_mem (mem_union_left _ p1), card_union_of_disjoint (H.WY_dis hB)]
        omega
      have sb : ∀ p, nb3 (KB 𝓚 bag π B) p ⊆ nb3 𝓚 p := fun p x hx => (H.nb_in hx).2
      have hqp : q ∈ nb3 𝓚 p := sb p (by rw [full p p1 p2]; exact mem_erase.2 ⟨hpq.symm, mem_union_left _ q1⟩)
      have h9 : ((Wp bag C π B ∪ pts bag π Y).erase p).erase q ⊆ nb3 𝓚 p ∩ nb3 𝓚 q := fun x hx => by
        obtain ⟨x1, x2⟩ := mem_erase.1 hx
        obtain ⟨x3, x4⟩ := mem_erase.1 x2
        exact mem_inter.2 ⟨sb p (by rw [full p p1 p2]; exact x2), sb q (by rw [full q q1 q2]; exact mem_erase.2 ⟨x1, x4⟩)⟩
      have h10 := (card_le_card h9).trans (H.tet.com p q hqp)
      rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, mem_union_left _ q1⟩), card_erase_of_mem (mem_union_left _ p1),
        card_union_of_disjoint (H.WY_dis hB)] at h10
      omega
    obtain ⟨p, hp, h⟩ : ∃ p ∈ Wp bag C π B, 15 ≤ μ * k p := by
      by_contra hno
      push Not at hno
      by_cases hg : g ≤ 3
      · have h3 : ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card • (g - 1) := by
          refine sum_le_card_nsmul (Wp bag C π B) k (g - 1) fun p hp => ?_
          have h5 := hno p hp
          by_contra h
          have : μ * g ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
          rw [mul_comm, ← hm] at this
          omega
        rw [smul_eq_mul] at h3
        have g1 := H.bg.g1
        interval_cases g <;> omega
      · by_cases h5m : 5 ≤ μ
        · have h3 : ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card • 2 := by
            refine sum_le_card_nsmul (Wp bag C π B) k 2 fun p hp => ?_
            have h5 := hno p hp
            by_contra h
            have : μ * 3 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
            omega
          rw [smul_eq_mul] at h3
          generalize (Wp bag C π B).card = s at *
          obtain ⟨e, rfl⟩ : ∃ e, g = e + 4 := ⟨g - 4, by omega⟩
          have h5 : (e + 2) * 6 ≤ (e + 2) * s := Nat.mul_le_mul_left _ h6
          have h6 : (e + 4) * s = (e + 2) * s + 2 * s := by ring
          omega
        · have h3 : ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card • 3 := by
            refine sum_le_card_nsmul (Wp bag C π B) k 3 fun p hp => ?_
            have h5 := hno p hp
            by_contra h
            have : μ * 4 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
            omega
          rw [smul_eq_mul] at h3
          generalize (Wp bag C π B).card = s at *
          have h44' := h44
          have h44 : μ = 4 := by omega
          have hm' := hm
          have h45 : g ≠ 4 := fun h => h44' ⟨h44, h⟩
          rw [h44] at hm'
          obtain ⟨e, rfl⟩ : ∃ e, g = e + 5 := ⟨g - 5, by omega⟩
          have h5 : (e + 2) * 6 ≤ (e + 2) * s := Nat.mul_le_mul_left _ h6
          have h6 : (e + 5) * s = (e + 2) * s + 3 * s := by ring
          omega
    have h9 := H.nb_le hB hp
    rw [(k1 p hp).2.2] at h9
    omega
  · have h9 := H.tet.cut6 (Wp bag C π B) h6 h7
    omega
  · have h9 := H.tet.cut8 (Wp bag C π B) h8 h7
    omega

end

end ReflCellsEven
