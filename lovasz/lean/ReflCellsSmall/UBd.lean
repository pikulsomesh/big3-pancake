import ReflCellsSmall.UChn
import ReflCellsSmall.UAr
import ReflCellsSmall.UOct

/-! What a big part pays, for chains of length at least 4 at every point. -/

namespace ReflCellsSmall.U

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflCells
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {g μ m κ₀ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- the loss of a block -/
noncomputable def lz (m : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : ℕ :=
  lag 𝓚 bag C π B - 2 * m * wt B.card

section
variable (H : Ce g μ m κ₀ 𝓚 bag C M π 𝓒)
include H

lemma Ce.sum_Fl (Y : Q) : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤
    ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B), (κ ∩ pts bag π Y).card := by
  unfold Flg
  rw [← sum_biUnion]
  · refine sum_le_sum_of_subset fun κ hκ => ?_
    obtain ⟨B, hB, h⟩ := mem_biUnion.1 hκ
    obtain ⟨h1, h2, h3⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨h1, h2, B, hB, h3⟩
  · intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro κ h h'
    obtain ⟨-, h2, h3⟩ := mem_filter.1 h
    obtain ⟨-, -, h4⟩ := mem_filter.1 h'
    exact hne (H.uniq h2 (mem_DD.1 (mem_coe.1 hB)).1 (mem_DD.1 (mem_coe.1 hB')).1 h3 h4)

lemma Ce.gm : g = 2 ∧ μ = 5 := by
  have m4 := H.bg.m4
  have hm := H.tet.hm
  have m18 := H.bg.m18
  have g2 := H.bg.g2
  have : g * 4 ≤ g * μ := Nat.mul_le_mul_left _ m4
  have : g ≤ 3 := by omega
  interval_cases g <;> omega

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

/-- The incidences that the blocks can use. -/
lemma Ce.sum_FlA : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B + 2 * ww bag M π Y ≤ m * (pts bag π Y).card := by
  have h0 := H.sum_Fl Y
  have h1 : ∑ κ ∈ 𝓚.filter (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B), (κ ∩ pts bag π Y).card ≤
      ∑ κ ∈ 𝓚.filter (fun κ => ∀ c ∈ C, c ∉ κ), (κ ∩ pts bag π Y).card := by
    refine sum_le_sum_of_subset fun κ hκ => ?_
    obtain ⟨h1, -, B, hB, h3⟩ := mem_filter.1 hκ
    exact mem_filter.2 ⟨h1, fun c hc h => H.noC hY hB c hc (h3 c h)⟩
  have h2 : 2 * ww bag M π Y ≤ ∑ κ ∈ 𝓚.filter (fun κ => ¬ ∀ c ∈ C, c ∉ κ), (κ ∩ pts bag π Y).card := by
    have e1 : ∀ κ ∈ 𝓚.filter (fun κ => ¬ ∀ c ∈ C, c ∉ κ), (∑ p ∈ pts bag π Y ∩ M, if p ∈ κ then 1 else 0) ≤ (κ ∩ pts bag π Y).card := by
      intro κ _
      rw [← card_filter]
      refine card_le_card fun p hp => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_inter.2 ⟨h2, (mem_inter.1 h1).1⟩
    refine le_trans ?_ (sum_le_sum e1)
    rw [sum_comm, mul_comm, ww, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p hp => ?_
    obtain ⟨c, c1, h3⟩ := H.bg.col p (mem_inter.1 hp).2
    obtain ⟨h4, κ, h5, h6, h7⟩ := mem_nb3.1 h3
    rw [← card_filter, ← H.tet.two κ h5 p h6 _ h7 h4.symm]
    refine card_le_card fun t ht => ?_
    obtain ⟨t1, t2, t3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_filter.2 ⟨t1, fun h => h _ c1 t3⟩, t2⟩
  have h3 := sum_filter_add_sum_filter_not 𝓚 (fun κ => ∀ c ∈ C, c ∉ κ) fun κ => (κ ∩ pts bag π Y).card
  rw [H.tet.sum_card] at h3
  omega

/-- No block with six points at a part with at most four points. -/
lemma Ce.zero {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (hy : (pts bag π Y).card ≤ 4) (h6 : 6 ≤ (Wp bag C π B).card)
    (hE : m * (Wp bag C π B).card + 5 ≤ 2 * m + Ph 𝓚 bag C π B) : False := by
  have nC := H.noC hY hB
  obtain ⟨Z', z1, z2, z3⟩ := H.big_out (H.DDB hB).1 nC (by omega) hy
  set Z := (Wp bag C π B ∪ pts bag π Y)ᶜ with hZ
  have mZ : ∀ {z}, z ∈ Z ↔ z ∉ Wp bag C π B ∧ z ∉ pts bag π Y := fun {z} => by rw [hZ, mem_compl, mem_union, not_or]
  have z6 : 6 ≤ Z.card := (by omega : 6 ≤ Z'.card).trans (card_le_card fun z hz =>
    mZ.2 ⟨disjoint_left.1 z2 hz, disjoint_left.1 z3 hz⟩)
  have c1 := H.tet.cut6 (Wp bag C π B) h6 (z6.trans (card_le_card fun z hz => mem_compl.2 (mZ.1 hz).1))
  have c2 := H.tet.cut6 Z z6 (h6.trans (card_le_card fun z hz => mem_compl.2 fun h => (mZ.1 h).1 hz))
  have c3 : (cr3 𝓚 (Wp bag C π B)).card + (cr3 𝓚 Z).card ≤ ∑ κ ∈ 𝓚, (κ ∩ pts bag π Y).card +
      2 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
    rw [cr3, cr3, card_filter, card_filter, ← sum_add_distrib, ← sum_sdiff (KB_sub (bag := bag) (π := π) B),
      ← sum_sdiff (f := fun κ : Finset P => (κ ∩ pts bag π Y).card) (KB_sub (bag := bag) (π := π) B)]
    have i1 : ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, ((if (∃ p ∈ κ, p ∈ Wp bag C π B) ∧ ∃ p ∈ κ, p ∉ Wp bag C π B then 1 else 0) +
        if (∃ p ∈ κ, p ∈ Z) ∧ ∃ p ∈ κ, p ∉ Z then 1 else 0) ≤ ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card +
        2 * ∑ κ ∈ 𝓚 \ KB 𝓚 bag π B, (κ ∩ Wp bag C π B).card := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun κ _ => ?_
      have a1 : (if (∃ p ∈ κ, p ∈ Wp bag C π B) ∧ ∃ p ∈ κ, p ∉ Wp bag C π B then 1 else 0) ≤ (κ ∩ Wp bag C π B).card := by
        split_ifs with h
        · obtain ⟨⟨p, h1, h2⟩, -⟩ := h
          exact card_pos.2 ⟨p, mem_inter.2 ⟨h1, h2⟩⟩
        · omega
      have a2 : (if (∃ p ∈ κ, p ∈ Z) ∧ ∃ p ∈ κ, p ∉ Z then 1 else 0) ≤ (κ ∩ Wp bag C π B).card + (κ ∩ pts bag π Y).card := by
        split_ifs with h
        · obtain ⟨-, p, h1, h2⟩ := h
          by_cases h3 : p ∈ Wp bag C π B
          · have := card_pos.2 ⟨p, mem_inter.2 ⟨h1, h3⟩⟩; omega
          · have h4 : p ∈ pts bag π Y := by_contra fun h4 => h2 (mZ.2 ⟨h3, h4⟩)
            have := card_pos.2 ⟨p, mem_inter.2 ⟨h1, h4⟩⟩; omega
        · omega
      omega
    have i2 : ∑ κ ∈ KB 𝓚 bag π B, ((if (∃ p ∈ κ, p ∈ Wp bag C π B) ∧ ∃ p ∈ κ, p ∉ Wp bag C π B then 1 else 0) +
        if (∃ p ∈ κ, p ∈ Z) ∧ ∃ p ∈ κ, p ∉ Z then 1 else 0) ≤ ∑ κ ∈ KB 𝓚 bag π B, (κ ∩ pts bag π Y).card := by
      refine sum_le_sum fun κ hκ => ?_
      have inn : ∀ p ∈ κ, p ∈ Wp bag C π B ∨ p ∈ pts bag π Y := fun p hp => by
        by_cases h : π (bag p) ∈ Sm bag C π B
        · exact Or.inl (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact Or.inr (mem_pts.2 ((H.DDB hB).2.2.2 _ ((mem_KB.1 hκ).2.2 p hp) h))
      have a2 : ¬ ((∃ p ∈ κ, p ∈ Z) ∧ ∃ p ∈ κ, p ∉ Z) := by
        rintro ⟨⟨p, h1, h2⟩, -⟩
        rcases inn p h1 with h | h
        exacts [(mZ.1 h2).1 h, (mZ.1 h2).2 h]
      rw [ite_eq_right a2]
      split_ifs with h
      · obtain ⟨-, p, h1, h2⟩ := h
        have := card_pos.2 ⟨p, mem_inter.2 ⟨h1, (inn p h1).resolve_left h2⟩⟩
        omega
      · omega
    omega
  rw [H.tet.sum_card] at c3
  have c4 := H.out (C := C) B
  have c5 : m * (pts bag π Y).card ≤ m * 4 := Nat.mul_le_mul_left _ hy
  have := H.bg.m18
  omega

/-- The lines at single parts. -/
lemma Ce.one_dvd {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h1 : (Sm bag C π B).card = 1) :
    μ ∣ (KB 𝓚 bag π B).card ∧ (0 < (KB 𝓚 bag π B).card → μ ≤ (pts bag π Y).card ∧
      ((pts bag π Y).card ≤ 4 → ∃ p ∈ Wp bag C π B, nb3 (KB 𝓚 bag π B) p = pts bag π Y)) := by
  have h4 := H.one_line hY hB h1
  have hP : Ph 𝓚 bag C π B = (KB 𝓚 bag π B).card := by
    rw [Ph, sum_congr rfl h4, sum_const, smul_eq_mul, mul_one]
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
  refine ⟨⟨_, by rw [← hP, k2]⟩, fun h => ?_⟩
  obtain ⟨κ, hκ⟩ := card_pos.1 h
  obtain ⟨p, hp⟩ := card_pos.1 (by rw [h4 κ hκ]; norm_num : 0 < (κ ∩ Wp bag C π B).card)
  obtain ⟨p1, p2⟩ := mem_inter.1 hp
  obtain ⟨a1, a2, a3⟩ := k1 p p2
  have h5 : 0 < k p := by
    by_contra h6
    have : k p = 0 := by omega
    rw [this, mul_zero, card_eq_zero] at a2
    exact absurd (mem_filter.2 ⟨hκ, p1⟩) (by rw [a2]; exact notMem_empty _)
  have h6 : nb3 (KB 𝓚 bag π B) p ⊆ pts bag π Y := by
    intro q hq
    obtain ⟨q1, t, t1, t2, t3⟩ := mem_nb3.1 hq
    have h7 := mem_of_mem_erase (H.nb_WY hB hq)
    refine (mem_union.1 h7).resolve_left fun h8 => q1 ?_
    exact card_le_one.1 (h4 t t1).le q (mem_inter.2 ⟨t3, h8⟩) p (mem_inter.2 ⟨t2, p2⟩)
  have h7 := card_le_card h6
  have m4 := H.bg.m4
  have : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ h5
  exact ⟨by omega, fun hy => ⟨p, p2, eq_of_subset_of_card_le h6 (by omega)⟩⟩

omit hY in
/-- No loss for three to five points at a part with at most four points. -/
lemma Ce.no_small {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) {δ : ℕ} (h2 : δ + m * (Wp bag C π B).card ≤ 2 * m + Ph 𝓚 bag C π B)
    (h0 : 0 < δ) (h3 : 3 ≤ (Wp bag C π B).card) (h5 : (Wp bag C π B).card ≤ 5) (hy : (pts bag π Y).card ≤ 4) : False := by
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
  have m4 := H.bg.m4
  have hm := H.tet.hm
  have h4 : g * (Wp bag C π B).card < 2 * g + ∑ p ∈ Wp bag C π B, k p := by
    have : μ * (g * (Wp bag C π B).card) < μ * (2 * g + ∑ p ∈ Wp bag C π B, k p) := by
      rw [mul_add, ← k2, ← mul_assoc, mul_comm μ g, ← hm, show μ * (2 * g) = 2 * m by rw [hm]; ring]
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have le : ∀ p ∈ Wp bag C π B, μ * k p + 1 ≤ (Wp bag C π B).card + (pts bag π Y).card := fun p hp => by
    have h5 := H.nb_le hB hp
    rwa [(k1 p hp).2.2] at h5
  have bd : ∀ l, (∀ p ∈ Wp bag C π B, k p ≤ l) → ∑ p ∈ Wp bag C π B, k p ≤ (Wp bag C π B).card * l := fun l h => by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h
  -- points with all others as neighbours
  have fin : ∀ l, (∀ p ∈ Wp bag C π B, k p = l) → (pts bag π Y).card < μ * l →
      (Wp bag C π B).card + (pts bag π Y).card + 2 < 2 * (μ * l) → False := by
    intro l hl a1 a2
    obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < (Wp bag C π B).card)
    obtain ⟨q, hqn, hqY⟩ : ∃ q ∈ nb3 (KB 𝓚 bag π B) p, q ∉ pts bag π Y := by
      by_contra hno
      push Not at hno
      have h6 := card_le_card (show nb3 (KB 𝓚 bag π B) p ⊆ pts bag π Y from hno)
      rw [(k1 p hp).2.2, hl p hp] at h6
      omega
    have hq : q ∈ Wp bag C π B := (mem_union.1 (mem_of_mem_erase (H.nb_WY hB hqn))).resolve_right hqY
    have sb : ∀ p, nb3 (KB 𝓚 bag π B) p ⊆ nb3 𝓚 p := fun p x hx => (H.nb_in hx).2
    have h7 := H.tet.com p q (sb p hqn)
    have h8 := card_union_add_card_inter (nb3 (KB 𝓚 bag π B) p) (nb3 (KB 𝓚 bag π B) q)
    have h9 := card_le_card (inter_subset_inter (sb p) (sb q))
    have h10 := card_le_card (union_subset ((H.nb_WY hB (p := p)).trans (erase_subset _ _)) ((H.nb_WY hB (p := q)).trans (erase_subset _ _)))
    rw [(k1 p hp).2.2, (k1 q hq).2.2, hl p hp, hl q hq] at h8
    rw [card_union_of_disjoint (H.WY_dis hB)] at h10
    omega
  have ful : ∀ l, (∀ p ∈ Wp bag C π B, k p ≤ l) → (Wp bag C π B).card * l ≤ ∑ p ∈ Wp bag C π B, k p →
      ∀ p ∈ Wp bag C π B, k p = l := by
    intro l hl h p hp
    have h6 : ∑ p ∈ Wp bag C π B, k p = ∑ p ∈ Wp bag C π B, l := by
      rw [sum_const, smul_eq_mul]; exact le_antisymm (bd l hl) h
    exact (sum_eq_sum_iff_of_le hl).1 h6 p hp
  obtain ⟨rfl, rfl⟩ := H.gm
  have l1 : ∀ p ∈ Wp bag C π B, k p ≤ 1 := fun p hp => by have := le p hp; omega
  have b1 := bd 1 l1
  have s3 : (Wp bag C π B).card = 3 := by omega
  exact fin 1 (ful 1 l1 (by omega)) (by omega) (by omega)

/-- One block: lines with two points in `Y`, and the larger blocks. -/
lemma Ce.ty {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h6 : (Wp bag C π B).card ≤ 5) :
    lz m 𝓚 bag C π B ≤ 2 * (RR 𝓚 bag π Y B).card ∧ ((pts bag π Y).card ≤ 4 → 0 < lz m 𝓚 bag C π B →
      μ = 4 ∧ (pts bag π Y).card = 4 ∧ ∃ p ∈ Wp bag C π B, nb3 (KB 𝓚 bag π B) p = pts bag π Y) := by
  rcases Nat.eq_zero_or_pos (lz m 𝓚 bag C π B) with h0 | h0
  · omega
  have m18 := H.bg.m18
  have m4 := H.bg.m4
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := lz m 𝓚 bag C π B) rfl h0
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · have h7 := H.few10 hB H.gm.2 l3 (by have := Nat.le_of_dvd h0 (H.dvd_ls hB); have := H.gm; omega) h3 h6
    exact ⟨h7, fun hy _ => (H.no_small hB l3 h0 h3 h6 hy).elim⟩
  · obtain ⟨r1, r2⟩ := l4.resolve_right h3
    have h4 := H.one_line hY hB r1
    have hP : Ph 𝓚 bag C π B = (KB 𝓚 bag π B).card := by
      rw [Ph, sum_congr rfl h4, sum_const, smul_eq_mul, mul_one]
    have h5 : RR 𝓚 bag π Y B = KB 𝓚 bag π B := filter_eq_self.2 fun κ hκ => by
      have := H.sumY hB hκ
      have := h4 κ hκ
      omega
    have h7 := (H.one_dvd hY hB r1).2
    rw [h5]
    refine ⟨by omega, fun hy _ => ?_⟩
    obtain ⟨h8, h9⟩ := h7 (by omega)
    exact ⟨by omega, by omega, h9 hy⟩

/-- **A big part without `C`** pays for its blocks, up to `Ex`. -/
lemma Ce.payA (hb : Big bag C π Y) :
    ∑ B ∈ DD bag C π 𝓒 Y, lz m 𝓚 bag C π B + 4 * m ≤ 2 * m * cc π Y + Ex (ww bag M π Y) := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  have m18 := H.bg.m18
  obtain ⟨z1, z2⟩ := H.sizes Y
  rw [ite_eq_right hY, add_zero] at z1 z2
  have s7 := H.sum_FlA hY
  set 𝓓 := DD bag C π 𝓒 Y with h𝓓
  set 𝓢 := 𝓓.filter fun B => (Wp bag C π B).card ≤ 5 ∧ 0 < lz m 𝓚 bag C π B with h𝓢
  set 𝓛 := 𝓓.filter fun B => 6 ≤ (Wp bag C π B).card ∧ 0 < lz m 𝓚 bag C π B with h𝓛
  have mS : ∀ {B}, B ∈ 𝓢 ↔ B ∈ 𝓓 ∧ (Wp bag C π B).card ≤ 5 ∧ 0 < lz m 𝓚 bag C π B := fun {B} => mem_filter
  have mL : ∀ {B}, B ∈ 𝓛 ↔ B ∈ 𝓓 ∧ 6 ≤ (Wp bag C π B).card ∧ 0 < lz m 𝓚 bag C π B := fun {B} => mem_filter
  have dis : Disjoint 𝓢 𝓛 := by
    rw [disjoint_left]; intro B h1 h2
    have := (mS.1 h1).2.1
    have := (mL.1 h2).2.1
    omega
  have e1 : ∑ B ∈ 𝓓, lz m 𝓚 bag C π B = ∑ B ∈ 𝓢, lz m 𝓚 bag C π B + ∑ B ∈ 𝓛, lz m 𝓚 bag C π B := by
    rw [← sum_union dis]
    refine (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun B hB h => ?_).symm
    by_contra h0
    refine h (mem_union.2 ?_)
    by_cases h5 : (Wp bag C π B).card ≤ 5
    · exact Or.inl (mS.2 ⟨hB, h5, Nat.pos_of_ne_zero h0⟩)
    · exact Or.inr (mL.2 ⟨hB, by omega, Nat.pos_of_ne_zero h0⟩)
  have e2 : ∑ B ∈ 𝓢, Flg 𝓚 bag π Y B + ∑ B ∈ 𝓛, Flg 𝓚 bag π Y B ≤ ∑ B ∈ 𝓓, Flg 𝓚 bag π Y B := by
    rw [← sum_union dis]
    exact sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  -- the lines with two points in `Y`
  have rS : ∑ B ∈ 𝓢, lz m 𝓚 bag C π B ≤ 2 * ∑ B ∈ 𝓢, (RR 𝓚 bag π Y B).card := by
    rw [mul_sum]
    exact sum_le_sum fun B hB => (H.ty hY (mS.1 hB).1 (mS.1 hB).2.1).1
  have fS : 2 * ∑ B ∈ 𝓢, (RR 𝓚 bag π Y B).card ≤ ∑ B ∈ 𝓢, Flg 𝓚 bag π Y B := by
    rw [mul_sum]
    exact sum_le_sum fun B hB => RR_le Y B
  have y2 : 2 ≤ (pts bag π Y).card := by omega
  set 𝓡 := 𝓢.biUnion fun B => RR 𝓚 bag π Y B with h𝓡
  have cR : 𝓡.card = ∑ B ∈ 𝓢, (RR 𝓚 bag π Y B).card := by
    refine card_biUnion ?_
    intro B hB B' hB' hne
    rw [Function.onFun, disjoint_left]
    intro κ h h'
    have h := (mem_filter.1 h).1
    have h' := (mem_filter.1 h').1
    exact hne (H.uniq (mem_KB.1 h).2.1 (mem_DD.1 (mS.1 (mem_coe.1 hB)).1).1
      (mem_DD.1 (mS.1 (mem_coe.1 hB')).1).1 (mem_KB.1 h).2.2 (mem_KB.1 h').2.2)
  obtain ⟨W₀, W₁, T, evW, w1, mant, t1, t2⟩ := H.mant hY (𝓡 := 𝓡)
    (fun κ hκ => by obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ; exact KB_sub B (mem_filter.1 h).1)
    (fun κ hκ => by obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ; exact (mem_filter.1 h).2)
    (fun κ hκ c hc h' => by
      obtain ⟨B, hB, h⟩ := mem_biUnion.1 hκ
      exact H.noC hY (mS.1 hB).1 c hc ((mem_KB.1 (mem_filter.1 h).1).2.2 c h'))
  have mant0 : 2 * ∑ B ∈ 𝓢, (RR 𝓚 bag π Y B).card ≤ (pts bag π Y).card * (pts bag π Y).card := by
    refine le_trans (Nat.mul_le_mul_left 2 ?_) (H.tet.mantel (pts bag π Y) y2)
    rw [← cR]
    refine card_le_card fun κ hκ => ?_
    obtain ⟨B, -, h⟩ := mem_biUnion.1 hκ
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨KB_sub B h1, h2⟩
  rw [cR] at mant
  have wM : ww bag M π Y ≤ M.card := card_le_card inter_subset_right
  have few := H.bg.few
  have turn := H.bg.turn
  obtain ⟨o, ho⟩ := H.bg.ev
  -- the larger blocks
  have lL : ∀ B ∈ 𝓛, 5 ≤ (pts bag π Y).card ∧ (4 * m - 24) + lz m 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B ∧
      ((pts bag π Y).card ≤ 8 → (4 * m - 24) + lz m 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B) := by
    intro B hB
    obtain ⟨b1, b2, b3⟩ := mL.1 hB
    have nC := H.noC hY b1
    obtain ⟨l1, l2, l3, l4⟩ := H.loss b1 (δ := lz m 𝓚 bag C π B) rfl b3
    obtain ⟨m2, m3⟩ := H.lots b1 l3 b3 b2
    obtain ⟨Z', z1, z2, -⟩ := H.big_out (H.DDB b1).1 nC (by omega) (A := ∅) (by simp)
    rw [card_empty] at z1
    have hc := card_le_card (fun z hz => mem_compl.2 (disjoint_left.1 z2 hz) : Z' ⊆ (Wp bag C π B)ᶜ)
    refine ⟨?_, ?_, fun h => ?_⟩
    · by_contra h
      have d5 := Nat.le_of_dvd b3 (H.dvd_ls b1)
      have gm := H.gm
      exact H.zero hY b1 (by omega) b2 (by omega)
    · have := m2 (by omega); omega
    · have := m2 (by omega); omega
  have sL : ∀ a, (∀ B ∈ 𝓛, a + lz m 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B) →
      a * 𝓛.card + ∑ B ∈ 𝓛, lz m 𝓚 bag C π B ≤ ∑ B ∈ 𝓛, Flg 𝓚 bag π Y B := fun a h => by
    have := sum_le_sum h
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm] at this
    exact this
  rw [e1, show 2 * m * cc π Y = m * (ww bag M π Y + 2 * uu bag C M π Y) by rw [← z1]; ring]
  rw [z2] at s7 mant t1 mant0
  have z3 := z2
  have tq := H.bg.tq
  have hdv : μ ∣ ∑ B ∈ 𝓢, lz m 𝓚 bag C π B + ∑ B ∈ 𝓛, lz m 𝓚 bag C π B := by
    rw [← e1]
    exact dvd_sum fun B hB => H.dvd_ls hB
  have sL1 := sL _ fun B hB => (lL B hB).2.1
  have sL2 := fun h => sL _ fun B hB => (lL B hB).2.2 h
  have y4 : (pts bag π Y).card ≤ 4 → 𝓛.card = 0 := fun h => by
    refine card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun B hB => ?_)
    have := (lL B hB).1
    omega
  have n0 : 𝓛.card = 0 → ∑ B ∈ 𝓛, lz m 𝓚 bag C π B = 0 := fun h => by rw [card_eq_zero.1 h, sum_empty]
  have r0 : ww bag M π Y + 2 * uu bag C M π Y = 4 → ∑ B ∈ 𝓢, (RR 𝓚 bag π Y B).card = 0 := fun h => by
    refine sum_eq_zero fun B hB => ?_
    obtain ⟨b1, b2, b3⟩ := mS.1 hB
    obtain ⟨a1, a2, p, a3, a4⟩ := (H.ty hY b1 b2).2 (by omega) b3
    refine (H.no4 hY a1 a2 (inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left ?_)) b1 a3 a4).elim
    change _ ≤ ww bag M π Y
    omega
  rw [z2] at y4 sL2
  have evw : Even (ww bag M π Y) := ⟨cc π Y - uu bag C M π Y, by omega⟩
  have gm := H.gm
  have hdv4 : μ ∣ ∑ B ∈ 𝓛, lz m 𝓚 bag C π B := dvd_sum fun B hB => H.dvd_ls (mL.1 hB).1
  clear_value 𝓢 𝓛 𝓓
  subst m18
  exact ar_main gm evw (by omega) (by omega) evW w1 rS mant mant0 t1 t2 (by omega) sL1 sL2 n0 y4 r0 hdv hdv4

end

/-! ### The part with `C` -/

section
variable {Y : Q} (hY : ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Ce.C_sub : C ⊆ pts bag π Y := by
  obtain ⟨c, hc, rfl⟩ := hY
  exact fun x hx => mem_pts.2 (by rw [(H.bg.Cb c hc x).2 hx])

omit hY in
lemma Ce.ptC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (hno : ¬ (6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5)) :
    lz m 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B := by
  rcases Nat.eq_zero_or_pos (lz m 𝓚 bag C π B) with h0 | h0
  · omega
  have m18 := H.bg.m18
  have m4 := H.bg.m4
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := lz m 𝓚 bag C π B) rfl h0
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · by_cases h5 : (Wp bag C π B).card ≤ 5
    · have h8 := H.few10 hB H.gm.2 l3 (by have := Nat.le_of_dvd h0 (H.dvd_ls hB); have := H.gm; omega) h3 h5
      have h9 := RR_le (𝓚 := 𝓚) (bag := bag) (π := π) Y B
      omega
    · have := (H.lots hB l3 h0 (by omega)).1 (by omega)
      omega
  obtain ⟨r1, r2⟩ := l4.resolve_right h3
  obtain ⟨X, x1, x2, x3, x4, x5⟩ := H.one_part hB r1
  obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB).1
  have a1 : (KB 𝓚 bag π B).card ≤ Ph 𝓚 bag C π B := by
    rw [Ph, card_eq_sum_ones]; exact sum_le_sum fun κ hκ => H.cross_one hB x4 hκ
  have a2 : 2 * Ph 𝓚 bag C π B ≤ 2 * (KB 𝓚 bag π B).card + 2 * ((pts bag π X).card * ((pts bag π X).card - 1)) := by
    rw [← x4]
    refine le_trans ?_ (Nat.add_le_add_left (H.tet.pairs (Wp bag C π B) (KB_sub (bag := bag) (π := π) B)) _)
    rw [Ph, mul_sum, mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun κ hκ => ?_
    have := (card_le_card (inter_subset_left : κ ∩ Wp bag C π B ⊆ κ)).trans_eq (H.tet.c3 κ (KB_sub B hκ))
    generalize (κ ∩ Wp bag C π B).card = x at *
    interval_cases x <;> omega
  have a3 := (H.FlY hB).2
  have a4 : 4 ≤ (KB 𝓚 bag π B).card := by
    obtain ⟨p, hp, h⟩ : ∃ p ∈ Wp bag C π B, 1 ≤ k p := by
      by_contra hno
      push Not at hno
      have : ∑ p ∈ Wp bag C π B, k p = 0 := sum_eq_zero fun p hp => by have := hno p hp; omega
      rw [this, mul_zero] at k2
      omega
    have h1 := card_le_card (filter_subset (fun κ => p ∈ κ) (KB 𝓚 bag π B))
    rw [(k1 p hp).2.1] at h1
    have : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ h
    omega
  obtain ⟨s1, s2, s3⟩ := H.small_pts x3
  have s4 := H.pts_pos X
  rcases (by omega : (pts bag π X).card = 1 ∨ (pts bag π X).card = 2) with h | h <;> rw [h] at a2 x5 <;> omega

/-- **The part with `C`** pays for its blocks, up to `2m - 1`. -/
lemma Ce.payC : ∑ B ∈ DD bag C π 𝓒 Y, lz m 𝓚 bag C π B + 1 ≤ 2 * m * cc π Y + 2 * m := by
  have m18 := H.bg.m18
  have m4 := H.bg.m4
  have hcc := H.cc_pos Y
  by_cases hex : ∃ B ∈ DD bag C π 𝓒 Y, 6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5
  · obtain ⟨B, hB, h6, h5⟩ := hex
    have sub5 : ∀ B' ∈ (DD bag C π 𝓒 Y).erase B, Wp bag C π B' ∪ pts bag π Y ⊆ (Wp bag C π B)ᶜ := by
      intro B' hB'e x hx
      obtain ⟨hne, hB'⟩ := mem_erase.1 hB'e
      rw [mem_compl]
      intro h10
      rcases mem_union.1 hx with hx | hx
      · obtain ⟨c1, c2⟩ := mem_Wp.1 h10
        obtain ⟨d1, d2⟩ := mem_Wp.1 hx
        obtain ⟨a1, a2, a3, -⟩ := H.DDB hB
        obtain ⟨b1, b2, -, -⟩ := H.DDB hB'
        exact hne (H.inter B' b1 B a1 _ Y (fun h => c2 (by rw [h]; exact a3)) d1 b2 c1 a2)
      · exact disjoint_left.1 (H.WY_dis hB) h10 hx
    have h2 : lz m 𝓚 bag C π B ≤ 2 * m := by
      rcases Nat.eq_zero_or_pos (lz m 𝓚 bag C π B) with h | h
      · omega
      · exact (H.loss hB rfl h).1
    have h3 : ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, lz m 𝓚 bag C π B' ≤ ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, 8 * (Wp bag C π B').card := by
      refine sum_le_sum fun B' hB'e => ?_
      obtain ⟨hne, hB'⟩ := mem_erase.1 hB'e
      obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB').1
      have h7 : μ * ∑ p ∈ Wp bag C π B', k p ≤ (Wp bag C π B').card * 4 := by
        rw [mul_sum, ← smul_eq_mul (Wp bag C π B').card]
        refine sum_le_card_nsmul _ _ _ fun p hp => ?_
        have h8 := H.nb_le hB' hp
        rw [(k1 p hp).2.2, ← card_union_of_disjoint (H.WY_dis hB')] at h8
        have h11 := (card_le_card (sub5 B' hB'e)).trans h5
        omega
      have h4 := (H.lag_le B').1
      unfold lz; omega
    have h9 : ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, (Wp bag C π B').card + (pts bag π Y).card ≤ 5 := by
      have hY2 : 2 ≤ (pts bag π Y).card := H.bg.C2.trans (card_le_card (H.C_sub hY))
      have hYc : pts bag π Y ⊆ (Wp bag C π B)ᶜ := fun x hx => mem_compl.2 fun h => disjoint_left.1 (H.WY_dis hB) h hx
      have h9 := card_sdiff_add_card_eq_card hYc
      suffices ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, (Wp bag C π B').card ≤ ((Wp bag C π B)ᶜ \ pts bag π Y).card by omega
      rw [← card_biUnion]
      · refine card_le_card fun x hx => ?_
        obtain ⟨B', hB', h⟩ := mem_biUnion.1 hx
        exact mem_sdiff.2 ⟨sub5 B' hB' (mem_union_left _ h), disjoint_left.1 (H.WY_dis (mem_erase.1 hB').2) h⟩
      · intro B' hB' B'' hB'' hne
        rw [Function.onFun, disjoint_left]
        intro x h h'
        obtain ⟨c1, c2⟩ := mem_Wp.1 h
        obtain ⟨d1, d2⟩ := mem_Wp.1 h'
        obtain ⟨a1, a2, a3, -⟩ := H.DDB (mem_erase.1 (mem_coe.1 hB')).2
        obtain ⟨b1, b2, -, -⟩ := H.DDB (mem_erase.1 (mem_coe.1 hB'')).2
        exact hne (H.inter B' a1 B'' b1 _ Y (fun h => c2 (by rw [h]; exact a3)) c1 a2 d1 b2)
    have hY2 : 2 ≤ (pts bag π Y).card := H.bg.C2.trans (card_le_card (H.C_sub hY))
    have h12 : (pts bag π Y).card = 2 → ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, lz m 𝓚 bag C π B' = 0 := by
      intro hy
      refine sum_eq_zero fun B' hB'e => ?_
      by_contra hne0
      have h0 := Nat.pos_of_ne_zero hne0
      obtain ⟨hne, hB'⟩ := mem_erase.1 hB'e
      obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB').1
      obtain ⟨-, l2, l3, -⟩ := H.loss hB' (δ := lz m 𝓚 bag C π B') rfl h0
      have h11 := (card_le_card (sub5 B' hB'e)).trans h5
      rw [card_union_of_disjoint (H.WY_dis hB')] at h11
      have h8 : ∀ p ∈ Wp bag C π B', μ * k p + 1 ≤ (Wp bag C π B').card + (pts bag π Y).card := fun p hp => by
        have h8 := H.nb_le hB' hp
        rwa [(k1 p hp).2.2] at h8
      have h7 : μ * ∑ p ∈ Wp bag C π B', k p ≤ (Wp bag C π B').card * 4 := by
        rw [mul_sum, ← smul_eq_mul (Wp bag C π B').card]
        exact sum_le_card_nsmul _ _ _ fun p hp => by have := h8 p hp; omega
      have gm := H.gm
      have : ∑ p ∈ Wp bag C π B', k p = 0 := sum_eq_zero fun p hp => by
        by_contra h
        have h1 : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
        have := h8 p hp
        omega
      rw [this, mul_zero] at k2
      omega
    rw [← mul_sum] at h3
    rw [← add_sum_erase _ _ hB]
    have h1 : 2 * m * 1 ≤ 2 * m * cc π Y := Nat.mul_le_mul_left _ hcc
    omega
  push Not at hex
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC hB fun h => absurd (hex B hB h.1) (by omega)
  have h3 := H.sum_Fl Y
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_left hY] at s1 s2
  have h5 := H.tet.sum_card (pts bag π Y)
  have hCY := H.C_sub hY
  have e1 : 2 * m * cc π Y = m * ww bag M π Y + 2 * (m * uu bag C M π Y) + 2 * m := by
    calc _ = m * (2 * cc π Y) := by ring
      _ = _ := by rw [s1]; ring
  rcases H.bg.C4 with h6 | ⟨h6, h7⟩
  · have h8 := h3.trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [s2, h6, mul_add, mul_add] at h5
    omega
  · have hd : Disjoint (𝓚.filter fun κ => κ ⊆ C) (𝓚.filter fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) := by
      rw [disjoint_left]
      intro κ h h'
      obtain ⟨-, ⟨p, hp, q, hq, hne⟩, -⟩ := mem_filter.1 h'
      have h9 := (mem_filter.1 h).2
      exact hne ((mem_pts.1 (hCY (h9 hp))).trans (mem_pts.1 (hCY (h9 hq))).symm)
    have h8 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ pts bag π Y).card)
      (union_subset (filter_subset (fun κ => κ ⊆ C) 𝓚) (filter_subset (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) 𝓚))
    rw [sum_union hd] at h8
    have h9 : 2 * 3 ≤ ∑ κ ∈ 𝓚.filter (fun κ => κ ⊆ C), (κ ∩ pts bag π Y).card := by
      refine (Nat.mul_le_mul_right 3 h7).trans ?_
      rw [← smul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun κ hκ => ?_
      obtain ⟨k1, k2⟩ := mem_filter.1 hκ
      rw [inter_eq_left.2 (k2.trans hCY), H.tet.c3 κ k1]
    rw [s2, h6, mul_add, mul_add] at h5
    omega

/-- Lines through `W` and `C`. -/
lemma Ce.SW {W : Finset P} (hWM : ∀ p ∈ W, p ∈ M ∧ π (bag p) ≠ Y ∧ Big bag C π (π (bag p))) :
    W.card ≤ ∑ κ ∈ 𝓚.filter (fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ), (κ ∩ pts bag π Y).card := by
  have hCY := H.C_sub hY
  set 𝓢 := 𝓚.filter fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ with h𝓢
  have h9 : 𝓢.card ≤ ∑ κ ∈ 𝓢, (κ ∩ pts bag π Y).card := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun κ hκ => ?_
    obtain ⟨-, -, c, c1, c2⟩ := mem_filter.1 hκ
    exact card_pos.2 ⟨c, mem_inter.2 ⟨c2, hCY c1⟩⟩
  refine le_trans ?_ h9
  have h10 : W.card ≤ 𝓢.card := by
    have a1 : ∑ p ∈ W, (𝓢.filter fun κ => p ∈ κ).card = ∑ κ ∈ 𝓢, (κ ∩ W).card := by
      rw [sum_congr rfl fun p _ => card_filter _ _, sum_comm]
      refine sum_congr rfl fun κ _ => ?_
      rw [← card_filter, filter_mem_eq_inter, inter_comm]
    have a2 : W.card • 2 ≤ ∑ p ∈ W, (𝓢.filter fun κ => p ∈ κ).card := by
      refine card_nsmul_le_sum _ _ _ fun p hp => ?_
      obtain ⟨c, c1, h⟩ := H.bg.col p (hWM p hp).1
      obtain ⟨b1, κ, b2, b3, b4⟩ := mem_nb3.1 h
      rw [← H.tet.two κ b2 p b3 c b4 b1.symm]
      refine card_le_card fun x hx => ?_
      obtain ⟨d1, d2, d3⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨mem_filter.2 ⟨d1, ⟨p, hp, d2⟩, c, c1, d3⟩, d2⟩
    have a3 : ∑ κ ∈ 𝓢, (κ ∩ W).card ≤ 𝓢.card • 2 := by
      refine sum_le_card_nsmul _ _ _ fun κ hκ => ?_
      obtain ⟨d1, -, c, c1, c2⟩ := mem_filter.1 hκ
      have d4 : κ ∩ W ⊆ κ.erase c := fun x hx => by
        obtain ⟨x1, x2⟩ := mem_inter.1 hx
        refine mem_erase.2 ⟨fun e => (hWM x x2).2.1 ?_, x1⟩
        rw [e, mem_pts.1 (hCY c1)]
      have := card_le_card d4
      rwa [card_erase_of_mem c2, H.tet.c3 κ d1] at this
    rw [smul_eq_mul] at a2 a3
    omega
  exact h10

/-- Lines through `W` and `C`, if `W` has 12 points. -/
lemma Ce.SM {W : Finset P} (hWM : M ⊆ W) (hM : M.card = 12) :
    16 ≤ ∑ κ ∈ 𝓚.filter (fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ), (κ ∩ pts bag π Y).card := by
  have hCY := H.C_sub hY
  obtain ⟨c, hc, c', hc', hne, F, hF, F', hF', f6, f6', hp, hp'⟩ := H.bg.arc hM
  have a1 := H.tet.touch H.gm.2 H.gm.1 f6 hp
  have a2 := H.tet.touch H.gm.2 H.gm.1 f6' hp'
  set 𝓢 := 𝓚.filter fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ with h𝓢
  have b : ∀ {c F}, c ∈ C → F ⊆ M → (𝓚.filter fun κ => c ∈ κ ∧ ∃ q ∈ F, q ∈ κ).card ≤ ∑ κ ∈ 𝓢, if c ∈ κ then 1 else 0 := by
    intro c F hc hF
    rw [← card_filter]
    refine card_le_card fun κ hκ => ?_
    obtain ⟨d1, d2, q, d3, d4⟩ := mem_filter.1 hκ
    exact mem_filter.2 ⟨mem_filter.2 ⟨d1, ⟨q, hWM (hF d3), d4⟩, c, hc, d2⟩, d2⟩
  have b1 := b hc hF
  have b2 := b hc' hF'
  have b3 : ∑ κ ∈ 𝓢, ((if c ∈ κ then 1 else 0) + if c' ∈ κ then 1 else 0) ≤ ∑ κ ∈ 𝓢, (κ ∩ pts bag π Y).card := by
    refine sum_le_sum fun κ _ => ?_
    have h1 : ({c, c'} : Finset P).filter (fun x => x ∈ κ) ⊆ κ ∩ pts bag π Y := fun x hx => by
      obtain ⟨x1, x2⟩ := mem_filter.1 hx
      simp only [mem_insert, mem_singleton] at x1
      rcases x1 with rfl | rfl
      exacts [mem_inter.2 ⟨x2, hCY hc⟩, mem_inter.2 ⟨x2, hCY hc'⟩]
    have h2 := card_le_card h1
    rw [card_filter, sum_pair hne] at h2
    exact h2
  rw [sum_add_distrib] at b3
  omega

/-- **The part with `C`**, if there is another part with six points: the lines through its pairs and `C` are not used. -/
lemma Ce.payC2 {Y' : Q} (hne : Y' ≠ Y) (hb : Big bag C π Y') (h6 : 4 ≤ (pts bag π Y').card) {W : Finset P}
    (hWM : ∀ p ∈ W, p ∈ M ∧ π (bag p) ≠ Y ∧ Big bag C π (π (bag p))) {s : ℕ}
    (hs : s ≤ ∑ κ ∈ 𝓚.filter (fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ), (κ ∩ pts bag π Y).card) :
    ∑ B ∈ DD bag C π 𝓒 Y, lz m 𝓚 bag C π B + (s + 6) ≤ 2 * m * cc π Y + 2 * m := by
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC hB fun h => by
    have h7 : pts bag π Y' ⊆ (Wp bag C π B)ᶜ := fun q hq => mem_compl.2 fun h8 => (mem_Wp.1 h8).2 (by rw [mem_pts.1 hq]; exact hb)
    have h9 : pts bag π Y ⊆ (Wp bag C π B)ᶜ := fun q hq => mem_compl.2 fun h8 => disjoint_left.1 (H.WY_dis hB) h8 hq
    have h10 : Disjoint (pts bag π Y') (pts bag π Y) := by
      rw [disjoint_left]; intro q h1 h2; exact hne ((mem_pts.1 h1).symm.trans (mem_pts.1 h2))
    have h11 := card_le_card (union_subset h7 h9)
    rw [card_union_of_disjoint h10] at h11
    have h12 : 2 ≤ (pts bag π Y).card := H.bg.C2.trans (card_le_card (H.C_sub hY))
    omega
  have h3 := H.sum_Fl Y
  have m18 := H.bg.m18
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_left hY] at s1 s2
  have h5 := H.tet.sum_card (pts bag π Y)
  have hCY := H.C_sub hY
  have e1 : 2 * m * cc π Y = m * ww bag M π Y + 2 * (m * uu bag C M π Y) + 2 * m := by
    calc _ = m * (2 * cc π Y) := by ring
      _ = _ := by rw [s1]; ring
  set 𝓢 := 𝓚.filter fun κ => (∃ p ∈ W, p ∈ κ) ∧ ∃ c ∈ C, c ∈ κ with h𝓢
  have dis : Disjoint 𝓢 (𝓚.filter fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) := by
    rw [disjoint_left]
    intro κ h h'
    obtain ⟨-, ⟨p, p1, p2⟩, -⟩ := mem_filter.1 h
    obtain ⟨-, -, B, hB, h⟩ := mem_filter.1 h'
    have h8 := h p p2
    exact (hWM p p1).2.1 ((H.DDB hB).2.2.2 _ h8 fun h9 => (mem_Sm.1 h9).2 (hWM p p1).2.2)
  have h8 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ pts bag π Y).card)
    (union_subset (filter_subset _ _ : 𝓢 ⊆ 𝓚) (filter_subset (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) 𝓚))
  rw [sum_union dis] at h8
  rcases H.bg.C4 with h | ⟨h, h7⟩
  · rw [s2, h, mul_add, mul_add] at h5; omega
  have nW : ∀ p ∈ W, p ∉ C := fun p hp => (H.bg.mt p (hWM p hp).1).1
  have hd : Disjoint (𝓚.filter fun κ => κ ⊆ C) (𝓢 ∪ 𝓚.filter fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) := by
    rw [disjoint_left]
    intro κ h h'
    have h9 := (mem_filter.1 h).2
    rcases mem_union.1 h' with h' | h'
    · obtain ⟨-, ⟨p, p1, p2⟩, -⟩ := mem_filter.1 h'
      exact nW p p1 (h9 p2)
    · obtain ⟨-, ⟨p, hp, q, hq, hne⟩, -⟩ := mem_filter.1 h'
      exact hne ((mem_pts.1 (hCY (h9 hp))).trans (mem_pts.1 (hCY (h9 hq))).symm)
  have h12 := sum_le_sum_of_subset (f := fun κ : Finset P => (κ ∩ pts bag π Y).card)
    (union_subset (filter_subset (fun κ => κ ⊆ C) 𝓚) (union_subset (filter_subset _ _ : 𝓢 ⊆ 𝓚)
      (filter_subset (fun κ => Cr bag π κ ∧ ∃ B ∈ DD bag C π 𝓒 Y, In bag π κ B) 𝓚)))
  rw [sum_union hd, sum_union dis] at h12
  have h11 : 2 * 3 ≤ ∑ κ ∈ 𝓚.filter (fun κ => κ ⊆ C), (κ ∩ pts bag π Y).card := by
    refine (Nat.mul_le_mul_right 3 h7).trans ?_
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun κ hκ => ?_
    obtain ⟨k1, k2⟩ := mem_filter.1 hκ
    rw [inter_eq_left.2 (k2.trans hCY), H.tet.c3 κ k1]
  rw [s2, h, mul_add, mul_add] at h5; omega

end

end

end ReflCellsSmall.U
