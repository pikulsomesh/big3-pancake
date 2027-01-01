import ReflCells.LLnk

/-! What a block loses, for points and lines with three chains at each point. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {μ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma Tl.card_nb (H : Tl μ 𝓚) (h3 : 3 ≤ μ) (p : P) : (nb3 𝓚 p).card = 3 * μ := by
  obtain ⟨S, s1, s2, s3, s4, s5⟩ := H.lk p
  have : nb3 𝓚 p = (range 3 ×ˢ range μ).image (fun x => S x.1 x.2) := by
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
  rw [this, card_image_of_injOn, card_product, card_range, card_range]
  rintro ⟨r, j⟩ h ⟨r', j'⟩ h' e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h h'
  obtain ⟨a, b⟩ := s2 r h.1 r' h'.1 j h.2 j' h'.2 e
  rw [a, b]

/-- Pairs of points on lines. -/
lemma Tl.pairs (H : Tl μ 𝓚) (A : Finset P) {𝓛 : Finset (Finset P)} (hL : 𝓛 ⊆ 𝓚) :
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
variable (H : Cz μ 𝓚 bag C M π 𝓒)
include H

lemma Cz.m3 : 3 ≤ μ := by rcases H.m57 with h | h <;> omega

/-- Many points are neighbours of two neighbours in `C`. -/
lemma Cz.stars : ∃ T : Finset P, 6 * μ ≤ T.card + 2 ∧ ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ ∃ c ∈ C, c ∈ κ := by
  obtain ⟨c, hc, c', hc', h⟩ := H.bg.adj
  have h1 := H.tet.com c c' h
  have h2 := card_union_add_card_inter (nb3 𝓚 c) (nb3 𝓚 c')
  rw [H.tet.card_nb H.m3, H.tet.card_nb H.m3] at h2
  refine ⟨nb3 𝓚 c ∪ nb3 𝓚 c', by omega, fun p hp => ?_⟩
  rcases mem_union.1 hp with hp | hp <;> obtain ⟨-, κ, h3, h4, h5⟩ := mem_nb3.1 hp
  exacts [⟨κ, h3, h5, c, hc, h4⟩, ⟨κ, h3, h5, c', hc', h4⟩]

/-- Points with a line outside the block. -/
lemma Cz.esc {B : Finset Q} (hB : B ∈ 𝓒) {T : Finset P} (hT : ∀ p ∈ T, ∃ κ ∈ 𝓚, p ∈ κ ∧ κ ∉ KB 𝓚 bag π B) :
    μ * (T ∩ Wp bag C π B).card + Ph 𝓚 bag C π B ≤ 3 * μ * (Wp bag C π B).card := by
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) hB
  rw [k2, mul_comm 3 μ, mul_assoc, ← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  have h1 : (T ∩ Wp bag C π B).card = ∑ p ∈ Wp bag C π B, if p ∈ T then 1 else 0 := by
    rw [← card_filter, inter_comm, filter_mem_eq_inter]
  rw [h1, ← sum_add_distrib, mul_comm, ← smul_eq_mul]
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
  rw [a2, H.tet.dg, mul_comm 3] at h7
  have := Nat.lt_of_mul_lt_mul_left h7
  omega

lemma Cz.noKB {B : Finset Q} (hC : ∀ c ∈ C, π (bag c) ∉ B) {κ : Finset P} (h : ∃ c ∈ C, c ∈ κ) : κ ∉ KB 𝓚 bag π B := by
  obtain ⟨c, hc, h⟩ := h
  exact fun h' => hC c hc ((mem_KB.1 h').2.2 c h)

/-- The set outside is large. -/
lemma Cz.big_out {B : Finset Q} (hB : B ∈ 𝓒) (hC : ∀ c ∈ C, π (bag c) ∉ B)
    (hE : 3 * μ * (Wp bag C π B).card + 1 ≤ Ph 𝓚 bag C π B + 12 * μ) {A : Finset P}
    (hA4 : A.card ≤ 4) : ∃ Z : Finset P, 12 ≤ Z.card ∧ Disjoint Z (Wp bag C π B) ∧ Disjoint Z A := by
  obtain ⟨T, t1, t2⟩ := H.stars
  have h1 := H.esc hB (T := T) fun p hp => by
    obtain ⟨κ, h1, h2, h3⟩ := t2 p hp
    exact ⟨κ, h1, h2, H.noKB hC h3⟩
  have h2 : (T ∩ Wp bag C π B).card ≤ 11 := by
    by_contra h
    have h3 : μ * 12 ≤ μ * (T ∩ Wp bag C π B).card := Nat.mul_le_mul_left _ (by omega)
    omega
  refine ⟨(T \ Wp bag C π B) \ A, ?_, ?_, ?_⟩
  · have h3 := card_sdiff_add_card_inter T (Wp bag C π B)
    have h4 := le_card_sdiff A (T \ Wp bag C π B)
    rcases H.m57 with rfl | rfl <;> omega
  · exact (disjoint_sdiff_self_left).mono_left sdiff_subset
  · exact disjoint_sdiff_self_left

/-- The cut of the points of the small parts. -/
lemma Cz.cutW (B : Finset Q) : (cr3 𝓚 (Wp bag C π B)).card ≤ ∑ κ ∈ KB 𝓚 bag π B, (3 - (κ ∩ Wp bag C π B).card) +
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
lemma Cz.none {B : Finset Q} (hB : B ∈ 𝓒) (h : B.filter (fun X => Big bag C π X) = ∅) :
    lag 𝓚 bag C π B ≤ 2 * (3 * μ) * wt B.card := by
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
  have h5 : 2 * (3 * μ) * (Sm bag C π B).card ≤ 2 * (3 * μ) * wt B.card + 12 * μ := by
    calc _ ≤ 2 * (3 * μ) * (wt B.card + 2) := Nat.mul_le_mul_left _ (by unfold wt; omega)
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
  · have h7 : ∑ p ∈ Wp bag C π B, k p = 0 := sum_eq_zero fun p hp => by
      have := inW p hp
      by_contra h
      have h8 : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
      rcases H.m57 with rfl | rfl <;> omega
    rw [h7, mul_zero] at k2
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
    rcases H.m57 with rfl | rfl <;> omega

end

/-! ### One big part -/

section
variable (H : Cz μ 𝓚 bag C M π 𝓒) {Y : Q} {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y)
include H hB

lemma Cz.dvd_ls : μ ∣ lag 𝓚 bag C π B - 2 * (3 * μ) * wt B.card := by
  refine Nat.dvd_sub ?_ ⟨2 * 3 * wt B.card, by ring⟩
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
lemma Cz.nb_WY {p : P} : nb3 (KB 𝓚 bag π B) p ⊆ (Wp bag C π B ∪ pts bag π Y).erase p := by
  intro q hq
  refine mem_erase.2 ⟨(mem_nb3.1 hq).1, ?_⟩
  have h1 := (H.nb_in hq).1
  by_cases h : π (bag q) ∈ Sm bag C π B
  · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
  · exact mem_union_right _ (mem_pts.2 ((H.DDB hB).2.2.2 _ h1 h))

lemma Cz.WY_dis : Disjoint (Wp bag C π B) (pts bag π Y) := by
  rw [disjoint_left]; intro x h h'
  have h5 := (mem_Wp.1 h).2
  rw [mem_pts.1 h'] at h5
  exact h5 (H.DDB hB).2.2.1

lemma Cz.nb_le {p : P} (hp : p ∈ Wp bag C π B) :
    (nb3 (KB 𝓚 bag π B) p).card + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card := by
  have h1 := card_le_card (H.nb_WY hB (p := p))
  rw [card_erase_of_mem (mem_union_left _ hp), card_union_of_disjoint (H.WY_dis hB)] at h1
  have := card_pos.2 ⟨p, hp⟩
  omega

/-- Three to five points. -/
lemma Cz.few {δ : ℕ} (h2 : δ + 3 * μ * (Wp bag C π B).card ≤ 2 * (3 * μ) + Ph 𝓚 bag C π B) (h0 : 0 < δ)
    (h3 : 3 ≤ (Wp bag C π B).card) (h5 : (Wp bag C π B).card ≤ 5) :
    (2 * μ ≤ (pts bag π Y).card + 2 ∧ 6 * μ + 2 * δ ≤ Flg 𝓚 bag π Y B + 18 ∧ ((pts bag π Y).card + 2 = 2 * μ → δ ≤ μ)) ∨
    (2 * μ ≤ (pts bag π Y).card + 2 ∧ 12 * μ + 2 * δ ≤ Flg 𝓚 bag π Y B + 36 ∧ ((pts bag π Y).card + 4 ≤ 3 * μ → δ ≤ 2 * μ)) ∨
    (2 * μ ≤ (pts bag π Y).card + 3 ∧ 18 * μ + 2 * δ ≤ Flg 𝓚 bag π Y B + 60) := by
  obtain ⟨f1, f2⟩ := H.FlY hB
  have h7 := H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)
  have h8 : 4 * Ph 𝓚 bag C π B ≤ 2 * Flg 𝓚 bag π Y B +
      3 * ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card * ((κ ∩ Wp bag C π B).card - 1) := by
    rw [f1, Ph, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c3 κ (KB_sub B hκ))
    generalize (κ ∩ Wp bag C π B).card = x at *
    interval_cases x <;> omega
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
  have n1 : ∀ p ∈ Wp bag C π B, μ * k p + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card := fun p hp => by
    rw [← (k1 p hp).2.2]; exact H.nb_le hB hp
  have key : 3 * (Wp bag C π B).card ≤ ∑ p ∈ Wp bag C π B, k p + 5 := by
    by_contra h
    have : μ * (∑ p ∈ Wp bag C π B, k p + 6) ≤ μ * (3 * (Wp bag C π B).card) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, ← k2, ← mul_assoc, mul_comm μ 3] at this
    omega
  -- one point with two chains
  have one : 2 * μ + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card := by
    obtain ⟨p, hp, h⟩ : ∃ p ∈ Wp bag C π B, 2 ≤ k p := by
      by_contra hno
      push Not at hno
      have : ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card • 1 :=
        sum_le_card_nsmul (Wp bag C π B) k 1 fun p hp => by have := hno p hp; omega
      rw [smul_eq_mul] at this
      omega
    have h9 := n1 p hp
    have : μ * 2 ≤ μ * k p := Nat.mul_le_mul_left _ h
    omega
  -- two points with two chains
  have two : (Wp bag C π B).card + (pts bag π Y).card = 2 * μ + 1 → ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card + 1 := by
    intro hn
    by_contra hno
    have le2 : ∀ p ∈ Wp bag C π B, k p ≤ 2 := fun p hp => by
      by_contra h
      have : μ * 3 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
      have := n1 p hp
      have := H.m3
      omega
    have h9 : 1 < ((Wp bag C π B).filter fun p => 2 ≤ k p).card := by
      have h10 : ∑ p ∈ Wp bag C π B, k p ≤ ∑ p ∈ Wp bag C π B, (1 + if 2 ≤ k p then 1 else 0) :=
        sum_le_sum fun p hp => by have := le2 p hp; split_ifs <;> omega
      rw [sum_add_distrib, ← card_filter, ← card_eq_sum_ones] at h10
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 h9
    have full : ∀ p ∈ (Wp bag C π B).filter fun p => 2 ≤ k p,
        nb3 (KB 𝓚 bag π B) p = (Wp bag C π B ∪ pts bag π Y).erase p := fun p hp => by
      obtain ⟨p1, p2⟩ := mem_filter.1 hp
      refine eq_of_subset_of_card_le (H.nb_WY hB) ?_
      rw [card_erase_of_mem (mem_union_left _ p1), card_union_of_disjoint (H.WY_dis hB), hn, (k1 p p1).2.2]
      have : μ * 2 ≤ μ * k p := Nat.mul_le_mul_left _ p2
      omega
    have pU : p ∈ Wp bag C π B ∪ pts bag π Y := mem_union_left _ (mem_filter.1 hp).1
    have qU : q ∈ Wp bag C π B ∪ pts bag π Y := mem_union_left _ (mem_filter.1 hq).1
    have h10 : q ∈ nb3 𝓚 p := by
      refine (H.nb_in (B := B) ?_).2
      rw [full p hp]; exact mem_erase.2 ⟨hpq.symm, qU⟩
    have h11 := H.tet.com p q h10
    have h12 : ((Wp bag C π B ∪ pts bag π Y).erase p).erase q ⊆ nb3 𝓚 p ∩ nb3 𝓚 q := by
      intro x hx
      simp only [mem_erase] at hx
      refine mem_inter.2 ⟨(H.nb_in (B := B) ?_).2, (H.nb_in (B := B) ?_).2⟩
      · rw [full p hp]; exact mem_erase.2 hx.2
      · rw [full q hq]; exact mem_erase.2 ⟨hx.1, hx.2.2⟩
    have h13 := card_le_card h12
    rw [card_erase_of_mem (mem_erase.2 ⟨hpq.symm, qU⟩), card_erase_of_mem pU, card_union_of_disjoint (H.WY_dis hB), hn] at h13
    have := H.m3
    omega
  have tw : (Wp bag C π B).card + (pts bag π Y).card ≤ 3 * μ → ∑ p ∈ Wp bag C π B, k p ≤ 2 * (Wp bag C π B).card := by
    intro hn
    rw [mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => ?_
    by_contra h
    have : μ * 3 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
    have := n1 p hp
    omega
  rw [k2] at h2 h8
  generalize ∑ p ∈ Wp bag C π B, k p = K at *
  generalize (Wp bag C π B).card = s at *
  generalize (pts bag π Y).card = y at *
  rcases H.m57 with rfl | rfl <;> interval_cases s <;> omega

/-- Six or more points. -/
lemma Cz.lots {δ : ℕ} (h2 : δ + 3 * μ * (Wp bag C π B).card ≤ 2 * (3 * μ) + Ph 𝓚 bag C π B) (h0 : 0 < δ)
    (h6 : 6 ≤ (Wp bag C π B).card) :
    3 * μ + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card ∧
    (6 ≤ (Wp bag C π B)ᶜ.card → 12 * μ + δ ≤ Flg 𝓚 bag π Y B + 24) ∧
    (8 ≤ (Wp bag C π B).card → 8 ≤ (Wp bag C π B)ᶜ.card → 18 * μ + δ ≤ Flg 𝓚 bag π Y B + 40) := by
  obtain ⟨f1, f2⟩ := H.FlY hB
  have h10 := H.cutW (C := C) B
  have h11 := H.out (C := C) B
  rw [← f1] at h10
  refine ⟨?_, fun h7 => ?_, fun h8 h7 => ?_⟩
  · obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
    obtain ⟨p, hp, h⟩ : ∃ p ∈ Wp bag C π B, 3 ≤ k p := by
      by_contra hno
      push Not at hno
      have h3 : ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card • 2 :=
        sum_le_card_nsmul (Wp bag C π B) k 2 fun p hp => by have := hno p hp; omega
      rw [smul_eq_mul] at h3
      have h4 : μ * (∑ p ∈ Wp bag C π B, k p + 6) ≤ μ * (3 * (Wp bag C π B).card) := Nat.mul_le_mul_left _ (by omega)
      rw [mul_add, ← k2, ← mul_assoc, mul_comm μ 3] at h4
      omega
    have h9 := H.nb_le hB hp
    rw [(k1 p hp).2.2] at h9
    have : μ * 3 ≤ μ * k p := Nat.mul_le_mul_left _ h
    omega
  · have h9 := H.tet.cut6 (Wp bag C π B) h6 h7
    omega
  · have h9 := H.tet.cut8 (Wp bag C π B) h8 h7
    omega

end

end ReflCells
