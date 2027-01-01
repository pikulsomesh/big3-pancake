import ReflCells.LChn
import ReflCells.LAr

/-! What a big part pays, for three chains of length 5 or 7 at every point. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {μ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

/-- the loss of a block -/
noncomputable def lz (μ : ℕ) (𝓚 : Finset (Finset P)) (bag : P → V) (C : Finset P) (π : V → Q) (B : Finset Q) : ℕ :=
  lag 𝓚 bag C π B - 2 * (3 * μ) * wt B.card

lemma agg {ι : Type*} (S : Finset ι) {a k : ℕ} {q F : ι → ℕ} (h : ∀ B ∈ S, a + k * q B ≤ F B) :
    a * S.card + k * ∑ B ∈ S, q B ≤ ∑ B ∈ S, F B := by
  have := sum_le_sum h
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm] at this
  exact this

lemma agg' {ι : Type*} (S : Finset ι) {a : ℕ} {q : ι → ℕ} (h : ∀ B ∈ S, q B ≤ a) : ∑ B ∈ S, q B ≤ a * S.card := by
  rw [mul_comm, ← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ h

section
variable (H : Cz μ 𝓚 bag C M π 𝓒)
include H

lemma Cz.sum_Fl (Y : Q) : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B ≤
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

section
variable {Y : Q} (hY : ¬ ∃ c ∈ C, π (bag c) = Y)
include hY

/-- The incidences that the blocks can use. -/
lemma Cz.sum_FlA : ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B + 2 * ww bag M π Y ≤ 3 * μ * (pts bag π Y).card := by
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
    obtain ⟨f, po, c1, c2, -⟩ := H.bg.col
    have h3 := c2 p (mem_inter.1 hp).2
    obtain ⟨h4, κ, h5, h6, h7⟩ := mem_nb3.1 h3
    rw [← card_filter, ← H.tet.two κ h5 p h6 _ h7 h4.symm]
    refine card_le_card fun t ht => ?_
    obtain ⟨t1, t2, t3⟩ := mem_filter.1 ht
    exact mem_filter.2 ⟨mem_filter.2 ⟨t1, fun h => h _ (c1 _) t3⟩, t2⟩
  have h3 := sum_filter_add_sum_filter_not 𝓚 (fun κ => ∀ c ∈ C, c ∉ κ) fun κ => (κ ∩ pts bag π Y).card
  rw [H.tet.sum_card] at h3
  omega

/-- No block with six points at a part with at most four points. -/
lemma Cz.zero {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (hy : (pts bag π Y).card ≤ 4) (h6 : 6 ≤ (Wp bag C π B).card)
    (hE : 3 * μ * (Wp bag C π B).card + 1 ≤ 2 * (3 * μ) + Ph 𝓚 bag C π B) : False := by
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
  have c5 : 3 * μ * (pts bag π Y).card ≤ 3 * μ * 4 := Nat.mul_le_mul_left _ hy
  rcases H.m57 with h | h <;> subst h <;> omega

/-- the types of losses -/
def Ty (μ y δ F r k : ℕ) (i : Fin 6) : Prop :=
  match i with
  | 0 => r = 1 ∧ δ ≤ 2 * k ∧ 2 * k ≤ F
  | 1 => 2 * μ ≤ y + 2 ∧ 6 * μ + 2 * δ ≤ F + 18 ∧ (y + 2 = 2 * μ → δ ≤ μ)
  | 2 => 2 * μ ≤ y + 2 ∧ 12 * μ + 2 * δ ≤ F + 36 ∧ (y + 4 ≤ 3 * μ → δ ≤ 2 * μ)
  | 3 => 2 * μ ≤ y + 3 ∧ 18 * μ + 2 * δ ≤ F + 60
  | 4 => 5 ≤ y ∧ 12 * μ + δ ≤ F + 24 ∧ (y + 8 ≤ 3 * μ + 1 → 18 * μ + δ ≤ F + 40)
  | 5 => δ = 0

lemma Cz.ty {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) : ∃ i, Ty μ (pts bag π Y).card (lz μ 𝓚 bag C π B) (Flg 𝓚 bag π Y B)
    (Sm bag C π B).card (KB 𝓚 bag π B).card i := by
  rcases Nat.eq_zero_or_pos (lz μ 𝓚 bag C π B) with h0 | h0
  · exact ⟨5, h0⟩
  have nC := H.noC hY hB
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := lz μ 𝓚 bag C π B) rfl h0
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · by_cases h5 : (Wp bag C π B).card ≤ 5
    · rcases H.few hB l3 h0 h3 h5 with h | h | h
      exacts [⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]
    · obtain ⟨m1, m2, m3⟩ := H.lots hB l3 h0 (by omega)
      obtain ⟨Z', z1, z2, -⟩ := H.big_out (H.DDB hB).1 nC (by omega) (A := ∅) (by simp)
      have hc := card_le_card (fun z hz => mem_compl.2 (disjoint_left.1 z2 hz) : Z' ⊆ (Wp bag C π B)ᶜ)
      refine ⟨4, ?_, m2 (by omega), fun h => m3 (by omega) (by omega)⟩
      by_contra h
      exact H.zero hY hB (by omega) (by omega) (by omega)
  · obtain ⟨r1, r2⟩ := l4.resolve_right h3
    have h4 := H.one_line hY hB r1
    have hP : Ph 𝓚 bag C π B = (KB 𝓚 bag π B).card := by
      rw [Ph, sum_congr rfl h4, sum_const, smul_eq_mul, mul_one]
    have h5 := (H.FlY hB).2
    exact ⟨0, r1, by omega, by omega⟩

/-- The lines at single parts. -/
lemma Cz.one_dvd {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (h1 : (Sm bag C π B).card = 1) :
    μ ∣ (KB 𝓚 bag π B).card ∧ (0 < (KB 𝓚 bag π B).card → μ ≤ (pts bag π Y).card) := by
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
  rw [a3] at h7
  have : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ h5
  omega

/-- **A big part without `C`** pays for its blocks. -/
lemma Cz.payA (hb : Big bag C π Y) :
    ∑ B ∈ DD bag C π 𝓒 Y, lz μ 𝓚 bag C π B + 4 * (3 * μ) ≤ 2 * (3 * μ) * cc π Y := by
  have hcc : 2 ≤ cc π Y := hb.resolve_right hY
  have ex : ∀ B, ∃ i, B ∈ DD bag C π 𝓒 Y → Ty μ (pts bag π Y).card (lz μ 𝓚 bag C π B) (Flg 𝓚 bag π Y B)
      (Sm bag C π B).card (KB 𝓚 bag π B).card i := fun B => by
    by_cases h : B ∈ DD bag C π 𝓒 Y
    · obtain ⟨i, hi⟩ := H.ty hY h; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose τ hτ using ex
  have hdv : ∀ B ∈ DD bag C π 𝓒 Y, ∃ q, lz μ 𝓚 bag C π B = μ * q := fun B hB => H.dvd_ls hB
  choose! q hq using hdv
  have hle : ∀ B ∈ DD bag C π 𝓒 Y, q B ≤ 6 := fun B hB => by
    have h1 : lz μ 𝓚 bag C π B ≤ 2 * (3 * μ) := by
      rcases Nat.eq_zero_or_pos (lz μ 𝓚 bag C π B) with h0 | h0
      · omega
      · exact (H.loss hB rfl h0).1
    rw [hq B hB] at h1
    have := H.m3
    by_contra h
    have : μ * 7 ≤ μ * q B := Nat.mul_le_mul_left _ (by omega)
    omega
  have hT : ∀ i, ∀ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = i), B ∈ DD bag C π 𝓒 Y ∧ Ty μ (pts bag π Y).card (μ * q B) (Flg 𝓚 bag π Y B)
      (Sm bag C π B).card (KB 𝓚 bag π B).card i := fun i B hB => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hB
    exact ⟨h1, by rw [← hq B h1, ← h2]; exact hτ B h1⟩
  have hQ : ∀ i, ∀ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = i), q B ≤ 6 := fun i B hB => hle B (mem_filter.1 hB).1
  have sD : ∑ B ∈ DD bag C π 𝓒 Y, lz μ 𝓚 bag C π B = ∑ i : Fin 6, ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = i), μ * q B := by
    rw [sum_congr rfl hq, sum_fiberwise]
  have sF : ∑ i : Fin 6, ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = i), Flg 𝓚 bag π Y B = ∑ B ∈ DD bag C π 𝓒 Y, Flg 𝓚 bag π Y B :=
    sum_fiberwise _ _ _
  rw [Fin.sum_univ_six] at sD sF
  have s7 := H.sum_FlA hY
  obtain ⟨z1, z2⟩ := H.sizes Y
  rw [ite_eq_right hY, add_zero] at z1 z2
  obtain ⟨I, c, i1, i2, i3, i4, i5⟩ := H.chains hY (by omega) (𝓓 := (DD bag C π 𝓒 Y).filter fun B => τ B = 0) fun B hB =>
    ⟨(hT 0 B hB).1, (hT 0 B hB).2.1⟩
  have kd : μ ∣ ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), (KB 𝓚 bag π B).card :=
    dvd_sum fun B hB => (H.one_dvd hY (hT 0 B hB).1 (hT 0 B hB).2.1).1
  have kp : 0 < ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), (KB 𝓚 bag π B).card → μ ≤ (pts bag π Y).card := fun h => by
    obtain ⟨B, hB, h1⟩ := exists_ne_zero_of_sum_ne_zero (ne_of_gt h)
    exact (H.one_dvd hY (hT 0 B hB).1 (hT 0 B hB).2.1).2 (Nat.pos_of_ne_zero h1)
  obtain ⟨k, hk⟩ := kd
  have f0 : 2 * ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), (KB 𝓚 bag π B).card ≤
      ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), Flg 𝓚 bag π Y B := by
    rw [mul_sum]; exact sum_le_sum fun B hB => (hT 0 B hB).2.2.2
  have g0 : ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), μ * q B ≤
      2 * ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 0), (KB 𝓚 bag π B).card := by
    rw [mul_sum]; exact sum_le_sum fun B hB => (hT 0 B hB).2.2.1
  have g5 : ∑ B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = 5), μ * q B = 0 := sum_eq_zero fun B hB => (hT 5 B hB).2
  rw [hk] at i1 i3 f0 g0
  rw [hk] at kp
  rw [g5] at sD
  rw [← mul_sum] at g0
  simp only [← mul_sum] at sD
  rw [sD, show 2 * (3 * μ) * cc π Y = 3 * μ * (ww bag M π Y + 2 * uu bag C M π Y) by rw [← z1]; ring]
  have hev : ww bag M π Y = 2 * (ww bag M π Y / 2) := by omega
  have pos : ∀ i, 0 < ((DD bag C π 𝓒 Y).filter (fun B => τ B = i)).card → ∃ B, B ∈ (DD bag C π 𝓒 Y).filter (fun B => τ B = i) :=
    fun i h => card_pos.1 h
  have hM : ww bag M π Y ≤ M.card := card_le_card inter_subset_right
  have T1 := hT 1
  have T2 := hT 2
  have T3 := hT 3
  have T4 := hT 4
  simp only [Ty] at T1 T2 T3 T4
  rw [z2] at T1 T2 T3 T4 i3 kp s7
  rcases H.bg.few with ⟨h57, few⟩ | ⟨h57, few⟩
  · subst h57
    have kp' : 0 < k → 5 ≤ ww bag M π Y + uu bag C M π Y := fun h => kp (by omega)
    have A1 := agg _ (a := 12) (k := 10) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T1 B hB).2; omega
    have A2 := agg _ (a := 24) (k := 10) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T2 B hB).2; omega
    have A3 := agg _ (a := 30) (k := 10) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T3 B hB).2; omega
    have A4 := agg _ (a := 36) (k := 5) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T4 B hB).2; omega
    refine (Nat.add_le_add_right ?_ _).trans (ar5 (e := ww bag M π Y / 2) (by omega) hev (by omega) i1 i2 i3 (i4 rfl) kp' le_rfl (le_trans ?_ sF.le) s7 f0
      (fun h => ?_) A1 (fun h => ?_) (agg' _ (hQ 1)) (fun h => ?_) A2 (fun h => ?_) (agg' _ (hQ 2)) (fun h => ?_) A3 (agg' _ (hQ 3))
      (fun h => ?_) A4 (fun h => ?_) (agg' _ (hQ 4)))
    · omega
    · exact Nat.le_add_right _ _
    · obtain ⟨B, hB⟩ := pos 1 h; exact (T1 B hB).2.1
    · have := agg' (a := 1) _ fun B hB => by have := (T1 B hB).2.2.2 h; change q B ≤ 1; omega
      omega
    · obtain ⟨B, hB⟩ := pos 2 h; exact (T2 B hB).2.1
    · exact agg' _ fun B hB => by have := (T2 B hB).2.2.2 h; omega
    · obtain ⟨B, hB⟩ := pos 3 h; exact (T3 B hB).2.1
    · obtain ⟨B, hB⟩ := pos 4 h; exact (T4 B hB).2.1
    · exact agg _ (a := 50) (k := 5) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T4 B hB).2.2.2 h; omega
  · subst h57
    have kp' : 0 < k → 7 ≤ ww bag M π Y + uu bag C M π Y := fun h => kp (by omega)
    have A1 := agg _ (a := 24) (k := 14) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T1 B hB).2; omega
    have A2 := agg _ (a := 48) (k := 14) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T2 B hB).2; omega
    have A3 := agg _ (a := 66) (k := 14) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T3 B hB).2; omega
    have A4 := agg _ (a := 60) (k := 7) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T4 B hB).2; omega
    refine (Nat.add_le_add_right ?_ _).trans (ar7 (e := ww bag M π Y / 2) (by omega) hev (by omega) i1 i2 i3 (i5 rfl) kp' le_rfl (le_trans ?_ sF.le) s7 f0
      (fun h => ?_) A1 (fun h => ?_) (agg' _ (hQ 1)) (fun h => ?_) A2 (fun h => ?_) (agg' _ (hQ 2)) (fun h => ?_) A3 (agg' _ (hQ 3))
      (fun h => ?_) A4 (fun h => ?_) (agg' _ (hQ 4)))
    · omega
    · exact Nat.le_add_right _ _
    · obtain ⟨B, hB⟩ := pos 1 h; exact (T1 B hB).2.1
    · have := agg' (a := 1) _ fun B hB => by have := (T1 B hB).2.2.2 h; change q B ≤ 1; omega
      omega
    · obtain ⟨B, hB⟩ := pos 2 h; exact (T2 B hB).2.1
    · exact agg' _ fun B hB => by have := (T2 B hB).2.2.2 h; omega
    · obtain ⟨B, hB⟩ := pos 3 h; exact (T3 B hB).2.1
    · obtain ⟨B, hB⟩ := pos 4 h; exact (T4 B hB).2.1
    · exact agg _ (a := 86) (k := 7) (q := q) (F := fun B => Flg 𝓚 bag π Y B) fun B hB => by have := (T4 B hB).2.2.2 h; omega

end

/-! ### The part with `C` -/

section
variable {Y : Q} (hY : ∃ c ∈ C, π (bag c) = Y)
include hY

lemma Cz.C_sub : C ⊆ pts bag π Y := by
  obtain ⟨c, hc, rfl⟩ := hY
  exact fun x hx => mem_pts.2 (by rw [(H.bg.Cb c hc x).2 hx])

omit hY in
lemma Cz.ptC {B : Finset Q} (hB : B ∈ DD bag C π 𝓒 Y) (hno : ¬ (6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5)) :
    lz μ 𝓚 bag C π B ≤ Flg 𝓚 bag π Y B := by
  rcases Nat.eq_zero_or_pos (lz μ 𝓚 bag C π B) with h0 | h0
  · omega
  have h57 := H.m57
  obtain ⟨l1, l2, l3, l4⟩ := H.loss hB (δ := lz μ 𝓚 bag C π B) rfl h0
  by_cases h3 : 3 ≤ (Wp bag C π B).card
  · by_cases h5 : (Wp bag C π B).card ≤ 5
    · rcases H.few hB l3 h0 h3 h5 with h | h | h <;> omega
    · have := (H.lots hB l3 h0 (by omega)).2.1 (by omega)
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
  have a4 : 5 ≤ (KB 𝓚 bag π B).card := by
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

/-- **The part with `C`** pays for its blocks, up to `6 · 3μ - 1`. -/
lemma Cz.payC : ∑ B ∈ DD bag C π 𝓒 Y, lz μ 𝓚 bag C π B + 1 ≤ 2 * (3 * μ) * cc π Y + 2 * (3 * μ) := by
  have h57 := H.m57
  have hcc := H.cc_pos Y
  by_cases hex : ∃ B ∈ DD bag C π 𝓒 Y, 6 ≤ (Wp bag C π B).card ∧ (Wp bag C π B)ᶜ.card ≤ 5
  · obtain ⟨B, hB, h6, h5⟩ := hex
    have h2 : lz μ 𝓚 bag C π B ≤ 2 * (3 * μ) := by
      rcases Nat.eq_zero_or_pos (lz μ 𝓚 bag C π B) with h | h
      · omega
      · exact (H.loss hB rfl h).1
    have h3 : ∑ B' ∈ (DD bag C π 𝓒 Y).erase B, lz μ 𝓚 bag C π B' = 0 := by
      refine sum_eq_zero fun B' hB'e => ?_
      obtain ⟨hne, hB'⟩ := mem_erase.1 hB'e
      obtain ⟨k, k1, k2⟩ := H.k_ex (C := C) (H.DDB hB').1
      have h7 : ∑ p ∈ Wp bag C π B', k p = 0 := sum_eq_zero fun p hp => by
        have h8 := H.nb_le hB' hp
        rw [(k1 p hp).2.2, ← card_union_of_disjoint (H.WY_dis hB')] at h8
        have h9 : Wp bag C π B' ∪ pts bag π Y ⊆ (Wp bag C π B)ᶜ := by
          intro x hx
          rw [mem_compl]
          intro h10
          rcases mem_union.1 hx with hx | hx
          · obtain ⟨c1, c2⟩ := mem_Wp.1 h10
            obtain ⟨d1, d2⟩ := mem_Wp.1 hx
            obtain ⟨a1, a2, a3, -⟩ := H.DDB hB
            obtain ⟨b1, b2, -, -⟩ := H.DDB hB'
            exact hne (H.inter B' b1 B a1 _ Y (fun h => c2 (by rw [h]; exact a3)) d1 b2 c1 a2)
          · exact disjoint_left.1 (H.WY_dis hB) h10 hx
        have h11 := (card_le_card h9).trans h5
        by_contra h
        have : μ * 1 ≤ μ * k p := Nat.mul_le_mul_left _ (by omega)
        omega
      rw [h7, mul_zero] at k2
      have h4 := (H.lag_le B').1
      unfold lz; omega
    rw [← add_sum_erase _ _ hB, h3]
    have h1 : 2 * (3 * μ) * 1 ≤ 2 * (3 * μ) * cc π Y := Nat.mul_le_mul_left _ hcc
    omega
  push Not at hex
  have h1 := sum_le_sum fun B (hB : B ∈ DD bag C π 𝓒 Y) => H.ptC hB fun h => absurd (hex B hB h.1) (by omega)
  have h3 := H.sum_Fl Y
  obtain ⟨s1, s2⟩ := H.sizes Y
  rw [ite_eq_left hY] at s1 s2
  have h5 := H.tet.sum_card (pts bag π Y)
  have hCY := H.C_sub hY
  have e1 : 2 * (3 * μ) * cc π Y = 3 * μ * ww bag M π Y + 2 * (3 * μ * uu bag C M π Y) + 2 * (3 * μ) := by
    calc _ = 3 * μ * (2 * cc π Y) := by ring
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

end

end

end ReflCells
