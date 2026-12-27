import FaceAny.Parts

/-! If every set of at most half of the points has many edges to other points, then the forest exists
(`lovasz/two_letter/EXPANSION.md`, Theorem A′, with a shorter count). `Z` is the set of the points of
the loop. It is not merged, and it lies in one part of the normal form. Every triple has the weight
`w`, every point the weight `n`, and no point has more than `ν` neighbours in `Z`. -/

namespace LargeOdd

universe u

set_option linter.unusedSectionVars false

open Finset HardCase FaceAny
open Face (nZ)
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {w n ν : ℚ}
  {Z : Finset V}

/-- The conditions of the theorem. The degree is `2n`. -/
structure SysE (τ : T → Finset V) (s : V) (w n ν : ℚ) (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  wpos : 0 < w
  hn : 8 ≤ n
  hν : 3 * ν ≤ n
  deg : ∀ x, w * (univ.filter fun t => x ∈ τ t).card = n
  cod : ∀ x y, x ≠ y → w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 1
  mem : s ∈ Z
  two : 2 ≤ Z.card
  even : Even (Fintype.card V)
  /-- every point has at most `ν` neighbours in `Z` -/
  nb : ∀ x, μ w (fun t => if x ∈ τ t then np τ (Z.erase x) t else 0) ≤ ν
  /-- sets of at most half of the points have many leaving edges -/
  ex : ∀ A : Finset V, A.Nonempty → 2 * A.card ≤ Fintype.card V →
    (ν + 4) * A.card ≤ μ w fun t => np τ A t * np τ Aᶜ t

/-- edges from `A` to points outside `A` and `Z` -/
noncomputable def eU (τ : T → Finset V) (w : ℚ) (Z A : Finset V) : ℚ :=
  μ w fun t => np τ A t * (3 - np τ A t - nZ τ Z t)

section
variable (H : SysE τ s w n ν Z)
include H

lemma np_le (A : Finset V) (t : T) : np τ A t ≤ 3 := (card_filter_le _ _).trans (H.card3 t).le

lemma np_compl (A : Finset V) (t : T) : np τ A t + np τ Aᶜ t = 3 := by
  rw [← np_add disjoint_compl_right, union_compl, np, filter_true_of_mem fun x _ => mem_univ x, H.card3]

/-- three disjoint sets -/
lemma np_two {A B : Finset V} (h : Disjoint A B) (t : T) : np τ A t + np τ B t ≤ 3 := by
  rw [← np_add h]; exact np_le H _ t

lemma inc_all (A : Finset V) : μ w (np τ A) = A.card * n := by
  have h := inc (τ := τ) (w := w) (fun _ => True) A
  simp only [ite_true, true_and] at h
  rw [show np τ A = fun t => np τ A t from rfl, h, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun x _ => by rw [μ_card, H.deg]

lemma pairs_le {A B : Finset V} (h : Disjoint A B) :
    μ w (fun t => np τ A t * np τ B t) ≤ A.card * B.card := by
  rw [pairs, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun x hx => ?_
  rw [← nsmul_one, ← Finset.sum_const]
  refine sum_le_sum fun y hy => H.cod x y fun e => disjoint_left.1 h hx (e ▸ hy)

lemma pairs_self (A : Finset V) :
    μ w (fun t => np τ A t * (np τ A t - 1)) ≤ A.card * (A.card - 1) := by
  have h1 := pairs (τ := τ) (w := w) A A
  have h2 : μ w (fun t => np τ A t * np τ A t) = μ w (fun t => np τ A t * (np τ A t - 1)) + A.card * n := by
    rw [← inc_all H, ← μ_add]
    refine μ_congr fun t => ?_
    rcases Nat.eq_zero_or_pos (np τ A t) with h | h
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [hk]; simp; ring
  have h3 : ∑ x ∈ A, ∑ y ∈ A, w * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤
      A.card * ((A.card - 1) + n) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← sum_erase_add _ _ hx]
    simp only [and_self, H.deg]
    have := sum_le_card_nsmul (A.erase x) (fun y => w * ((univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card : ℚ)) 1
      fun y hy => H.cod x y (ne_of_mem_erase hy).symm
    rw [nsmul_one, card_erase_of_mem hx, Nat.cast_sub (card_pos.2 ⟨x, hx⟩)] at this
    push_cast at this
    linarith
  rw [h1] at h2
  linarith

/-- edges from a set to `Z` -/
lemma zeta_le {A : Finset V} (hA : Disjoint A Z) : μ w (fun t => nZ τ Z t * np τ A t) ≤ A.card * ν := by
  have h : μ w (fun t => nZ τ Z t * np τ A t) =
      ∑ x ∈ A, μ w fun t => if x ∈ τ t then np τ (Z.erase x) t else 0 := by
    rw [← μ_sum]
    refine μ_congr fun t => ?_
    rw [np_sum A, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [erase_eq_of_notMem (disjoint_left.1 hA hx), np_Z]; split_ifs <;> simp
  rw [h, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => H.nb x

/-- pairs of neighbours in `Z` -/
lemma inner_le : μ w (fun t => nZ τ Z t * (nZ τ Z t - 1)) ≤ Z.card * ν := by
  have h : μ w (fun t => nZ τ Z t * (nZ τ Z t - 1)) =
      ∑ x ∈ Z, μ w fun t => if x ∈ τ t then np τ (Z.erase x) t else 0 := by
    rw [← μ_sum]
    refine μ_congr fun t => ?_
    have h1 : ∀ x ∈ Z, (if x ∈ τ t then np τ (Z.erase x) t else 0) =
        if x ∈ τ t then nZ τ Z t - 1 else 0 := fun x hx => by
      split_ifs with h
      · have := np_add (τ := τ) (disjoint_singleton_left.2 (notMem_erase x Z)) t
        rw [← insert_eq, insert_erase hx, np_single, ite_eq_left h, np_Z] at this
        omega
      · rfl
    rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
    congr 1
    rw [← np_Z, np]; congr 1; ext x; simp only [mem_filter]; tauto
  rw [h, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => H.nb x

lemma nZ_add {A : Finset V} (hA : Disjoint A Z) (t : T) : np τ A t + nZ τ Z t ≤ 3 := np_two H hA t

lemma cut_eq {A : Finset V} (hA : Disjoint A Z) :
    μ w (fun t => np τ A t * np τ Aᶜ t) = eU τ w Z A + μ w (fun t => nZ τ Z t * np τ A t) := by
  rw [eU, ← μ_add]
  refine μ_congr fun t => ?_
  have h1 := np_compl H A t
  have h2 := nZ_add H hA t
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h2
  rw [show np τ Aᶜ t = nZ τ Z t + r by omega, show 3 - np τ A t - nZ τ Z t = r by omega]
  ring

lemma eU_ex {A : Finset V} (hA : Disjoint A Z) (h0 : A.Nonempty) (h : 2 * A.card ≤ Fintype.card V) :
    4 * A.card ≤ eU τ w Z A := by
  have h1 := H.ex A h0 h
  rw [cut_eq H hA] at h1
  have h2 := zeta_le H hA
  linarith

lemma eU_deg {A : Finset V} (hA : Disjoint A Z) : A.card * (2 * n + 1 - ν - A.card) ≤ eU τ w Z A := by
  have h1 := zeta_le H hA
  have h2 := pairs_self H A
  have h3 := inc_all H A
  have h4 : μ w (fun t => 2 * np τ A t) = eU τ w Z A + μ w (fun t => nZ τ Z t * np τ A t) +
      μ w (fun t => np τ A t * (np τ A t - 1)) := by
    rw [eU, ← μ_add, ← μ_add]
    refine μ_congr fun t => ?_
    have := nZ_add H hA t
    generalize np τ A t = a at *
    generalize nZ τ Z t = z at *
    have : a ≤ 3 := by omega
    have : z ≤ 3 := by omega
    interval_cases a <;> interval_cases z <;> simp at *
  rw [show (fun t => 2 * np τ A t) = fun t => 2 * (np τ A) t from rfl, μ_mul, h3] at h4
  push_cast at h4
  linarith
end

/-! ### Parts -/

section
variable {e o : ℕ} (N : Normal τ e o)

/-- two points in `Y`, one outside -/
noncomputable def qE (w : ℚ) (Y : N.P) : ℚ := μ w fun t => if ct N Y t = 2 then 1 else 0
/-- one point in `Y`, two in another part that is not the special one -/
noncomputable def gE (w : ℚ) (s : V) (Y : N.P) : ℚ :=
  μ w fun t => if ct N Y t = 1 ∧ (im N t).card = 2 ∧ ct N (N.π s) t = 0 then 1 else 0
/-- one point in `Y`, two in the special part, `i` of them in `Z` -/
noncomputable def hE (w : ℚ) (Z : Finset V) (s : V) (i : ℕ) (Y : N.P) : ℚ :=
  μ w fun t => if ct N Y t = 1 ∧ ct N (N.π s) t = 2 ∧ nZ τ Z t = i then 1 else 0
/-- three points in `Y` -/
noncomputable def eE (w : ℚ) (Y : N.P) : ℚ := μ w fun t => if ct N Y t = 3 then 1 else 0

/-- what a part gives to a block -/
noncomputable def xE (w n : ℚ) (Z : Finset V) (B : Finset N.P) (Y : N.P) : ℚ :=
  if sz N Y = 1 then cc N w Z B Y - n else if sz N Y = 2 then -(6 / 5) else
    if sz N Y = 3 then 0 else 2 / 5 * tt N w B Y

/-- the value of a block -/
noncomputable def valE (w n : ℚ) (Z : Finset V) (s : V) (B : Finset N.P) : ℚ :=
  n * wt B.card + ∑ Y ∈ B.erase (N.π s), xE N w n Z B Y + ta N w Z s B
end

section
variable {e o : ℕ} (H : SysE τ s w n ν Z) (N : Normal τ e o) (hZ : ∀ z ∈ Z, N.π z = N.π s)
include H

lemma ct_sum_le (S : Finset N.P) (t : T) : ∑ Y ∈ S, ct N Y t ≤ 3 := by
  simp only [ct_eq]
  rw [← np_biUnion S (PY N) fun i _ j _ h => PY_disj N h]
  exact np_le H _ t

lemma ct_pair {Y Y' : N.P} (h : Y ≠ Y') (t : T) : ct N Y t + ct N Y' t ≤ 3 := by
  have := ct_sum_le H N {Y, Y'} t
  rwa [sum_pair h] at this

lemma exists_big {t : T} (h : (im N t).card = 3) : ∃ B ∈ big N, In3 N B t := by
  obtain ⟨B, hB, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
  exact ⟨B, mem_filter.2 ⟨hB, h ▸ card_le_card hs⟩, h, hs⟩

lemma sum_In3 (f : T → ℕ) (t : T) :
    ∑ B ∈ big N, (if In3 N B t then f t else 0) = if (im N t).card = 3 then f t else 0 := by
  split_ifs with h
  · obtain ⟨B, hB, hb⟩ := exists_big H N h
    rw [sum_eq_single_of_mem B hB, ite_eq_left hb]
    exact fun C hC hne => ite_eq_right fun hc => hne (In3_unique N hC hB hc hb)
  · exact sum_eq_zero fun B _ => ite_eq_right fun h' => h h'.1

lemma shape (Y : N.P) (t : T) : ct N Y t = 0 ∨ (ct N Y t = 1 ∧ ((im N t).card = 2 ∨ (im N t).card = 3)) ∨
    (ct N Y t = 2 ∧ (im N t).card = 2) ∨ (ct N Y t = 3 ∧ (im N t).card = 1) := by
  by_cases hY : Y ∈ im N t
  swap
  · exact Or.inl (ct_zero N hY)
  have h2 := (ct_pos N).2 hY
  have h3 := ct_le H.card3 N Y t
  have h4 := ct_add H.card3 N hY
  rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2 ∨ ct N Y t = 3) with h | h | h
  · have h7 := card_pos.2 ⟨Y, hY⟩
    have : (im N t).card ≠ 1 := by
      intro h8
      obtain ⟨Z, hZ⟩ := card_eq_one.1 h8
      have h9 := sum_ct H.card3 N t
      rw [hZ, mem_singleton] at hY
      rw [hZ, sum_singleton, ← hY, h] at h9
      omega
    omega
  · have := ct_two H.card3 N h; omega
  · have := ct_three H.card3 N h; rw [this]; simp [h]

/-- in a triple with two parts, the other part has the other points -/
lemma other {Y Y' : N.P} (hne : Y ≠ Y') {t : T} (h : ct N Y t = 1) (h2 : (im N t).card = 2)
    (h' : ct N Y' t ≠ 0) : ct N Y' t = 2 := by
  have hY := (ct_pos N).1 (show 0 < ct N Y t by omega)
  have hY' := (ct_pos N).1 (Nat.pos_of_ne_zero h')
  have he : im N t = {Y, Y'} := (eq_of_subset_of_card_le (insert_subset hY (singleton_subset_iff.2 hY'))
    (by rw [h2, card_pair hne])).symm
  have h3 := sum_ct H.card3 N t
  rw [he, sum_pair hne, h] at h3
  omega

include hZ in
/-- The numbers of a part that is not the special one. -/
lemma split (Y : N.P) (hY : Y ≠ N.π s) : sz N Y * n = 2 * qE N w Y + 3 * eE N w Y + gE N w s Y +
      hE N w Z s 0 Y + hE N w Z s 1 Y + hE N w Z s 2 Y + ∑ B ∈ big N, tt N w B Y := by
  rw [← card_PY, ← inc_all H]
  simp only [tt]
  rw [← μ_sum, qE, eE, gE, hE, hE, hE, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num,
    show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_mul, ← μ_add, ← μ_add, ← μ_add, ← μ_add,
    ← μ_add, ← μ_add]
  refine μ_congr fun t => ?_
  rw [sum_In3 H N (fun t => ct N Y t), ← ct_eq]
  have h1 := shape H N Y t
  have h2 := nZ_le N hZ t
  have h3 := shape H N (N.π s) t
  have h4 := other H N hY (t := t)
  rcases h1 with h | ⟨h, h' | h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h]
  · have h4 := h4 h h'
    by_cases h5 : ct N (N.π s) t = 0
    · simp [h, h', h5]
    · have h4 := h4 h5
      simp only [h, h', h4] at h2 ⊢
      generalize nZ τ Z t = z at *
      interval_cases z <;> simp
  · have : ct N (N.π s) t ≠ 2 := fun h5 => by omega
    simp [h, h', this]
  · simp [h, h']
  · simp [h, h']

include hZ in
lemma split_nb (Y : N.P) (hY : Y ≠ N.π s) : 2 * hE N w Z s 2 Y + hE N w Z s 1 Y ≤ sz N Y * ν := by
  have hd : Disjoint (PY N Y) Z := disjoint_left.2 fun x hx hz =>
    hY (((mem_PY N).1 hx).symm.trans (hZ x hz))
  refine le_trans ?_ (zeta_le H hd)
  rw [hE, hE, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul, ← μ_add]
  refine μ_le H.wpos fun t => ?_
  change _ ≤ nZ τ Z t * np τ (PY N Y) t
  rw [← ct_eq]
  split_ifs with h h' h' <;> simp_all

lemma split_q (Y : N.P) : 2 * qE N w Y ≤ sz N Y * (sz N Y - 1) := by
  refine le_trans ?_ (pairs_self H (PY N Y))
  rw [qE, show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, ← μ_mul]
  refine μ_le H.wpos fun t => ?_
  rw [← ct_eq]
  split_ifs with h
  · rw [h]
  · exact Nat.zero_le _

include hZ in
lemma cc_eq (Y : N.P) (hY : Y ≠ N.π s) (B : Finset N.P) :
    cc N w Z B Y = sz N Y * n - hE N w Z s 2 Y - tt N w B Y := by
  rw [← card_PY, ← inc_all H, sub_sub, eq_sub_iff_add_eq, cc, hE, tt, ← μ_add, ← μ_add]
  refine μ_congr fun t => ?_
  rw [← ct_eq]
  have h2 := nZ_le N hZ t
  have h3 := ct_pair H N hY t
  have h4 : In3 N B t → ct N (N.π s) t ≤ 1 := fun h => by
    have := shape H N (N.π s) t
    have := h.1
    omega
  by_cases h : In3 N B t
  · have := h4 h
    have h5 : ct N (N.π s) t ≠ 2 := by omega
    simp [h, h5]
  · simp only [h, not_false_eq_true, and_true, ite_false]
    split_ifs <;> omega

lemma ne0 (f : T → ℕ) : 0 ≤ μ w f := μ_nonneg H.wpos

include hZ in
/-- What a part gives is covered. -/
lemma part (Y : N.P) (hY : Y ≠ N.π s) : ∑ B ∈ (big N).filter (fun B => Y ∈ B), xE N w n Z B Y ≤
    n * (sz N Y - 2) + 6 / 5 * gE N w s Y + 2 * hE N w Z s 0 Y + hE N w Z s 1 Y - 6 / 5 * qE N w Y := by
  have h1 := split H N hZ Y hY
  have h2 := split_nb H N hZ Y hY
  have h3 := split_q H N Y
  have g0 : 0 ≤ gE N w s Y := ne0 H _
  have q0 : 0 ≤ qE N w Y := ne0 H _
  have e0 : 0 ≤ eE N w Y := ne0 H _
  have a0 : 0 ≤ hE N w Z s 0 Y := ne0 H _
  have a1 : 0 ≤ hE N w Z s 1 Y := ne0 H _
  have a2 : 0 ≤ hE N w Z s 2 Y := ne0 H _
  have hn := H.hn
  have hν := H.hν
  have hT : ∑ B ∈ big N, tt N w B Y = ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y := by
    rw [sum_filter]
    refine sum_congr rfl fun B _ => ?_
    split_ifs with h
    · rfl
    · rw [tt, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
      exact fun t _ => by
        split_ifs with h'
        · exact ct_zero N fun hy => h (h'.2 hy)
        · rfl
  rw [hT] at h1
  have t0 : 0 ≤ ∑ B ∈ (big N).filter (fun B => Y ∈ B), tt N w B Y := sum_nonneg fun B _ => ne0 H _
  have hk := sz_pos N Y
  have heq : sz N Y ≤ 2 → eE N w Y = 0 := fun h => by
    rw [eE, μ, sum_eq_zero, Nat.cast_zero, mul_zero]
    exact fun t _ => ite_eq_right fun h' => by have := ct_le_sz N Y t; omega
  rcases (by omega : sz N Y = 1 ∨ sz N Y = 2 ∨ sz N Y = 3 ∨ sz N Y = 4 ∨ 5 ≤ sz N Y) with h | h | h | h | h
  · have hq : qE N w Y = 0 := by rw [h] at h3; push_cast at h3; linarith
    have he := heq (by omega)
    rw [sum_congr rfl fun B _ => show xE N w n Z B Y = -(hE N w Z s 2 Y) - tt N w B Y by
      rw [xE, ite_eq_left h, cc_eq H N hZ Y hY, h]; push_cast; ring]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [h] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    rcases ((big N).filter fun B => Y ∈ B).eq_empty_or_nonempty with h0 | h0
    · rw [h0] at h1 ⊢
      simp only [sum_empty, card_empty, Nat.cast_zero] at h1 ⊢
      nlinarith
    · have : (1 : ℚ) ≤ ((big N).filter fun B => Y ∈ B).card := by exact_mod_cast card_pos.2 h0
      have := mul_le_mul_of_nonneg_right this a2
      linarith
  · have he := heq (by omega)
    rw [sum_congr rfl fun B _ => show xE N w n Z B Y = -(6 / 5) by
      rw [xE, ite_eq_right (by omega), ite_eq_left h], sum_const, nsmul_eq_mul]
    rw [h] at h1 h2 h3 ⊢
    push_cast at h1 h2 h3 ⊢
    rcases ((big N).filter fun B => Y ∈ B).eq_empty_or_nonempty with h0 | h0
    · rw [h0] at h1 ⊢
      simp only [sum_empty, card_empty, Nat.cast_zero] at h1 ⊢
      linarith
    · have : (1 : ℚ) ≤ ((big N).filter fun B => Y ∈ B).card := by exact_mod_cast card_pos.2 h0
      linarith
  · rw [sum_eq_zero fun B _ => show xE N w n Z B Y = 0 by
      rw [xE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]]
    rw [h] at h3 ⊢
    push_cast at h3 ⊢
    linarith
  all_goals
    rw [sum_congr rfl fun B _ => show xE N w n Z B Y = 2 / 5 * tt N w B Y by
      rw [xE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)], ← mul_sum]
  · rw [h] at h1 h3 ⊢
    push_cast at h1 h3 ⊢
    linarith
  · have h5 : (5 : ℚ) ≤ sz N Y := by exact_mod_cast h
    nlinarith

include hZ in
/-- **The account.** -/
lemma main (hN : e = 4) (ho : o = Z.card) : 2 * n + ∑ B ∈ big N, valE N w n Z s B ≤ 0 := by
  subst hN; subst ho
  have hn := H.hn
  have h1 := sum_le_sum fun Y hY => part H N hZ Y (ne_of_mem_erase (s := univ) (a := N.π s) hY)
  -- two-part triples that avoid the special part
  have h2 : ∑ Y ∈ univ.erase (N.π s), gE N w s Y ≤ ∑ Y ∈ univ.erase (N.π s), qE N w Y := by
    simp only [gE, qE]
    rw [← μ_sum, ← μ_sum]
    refine μ_le H.wpos fun t => ?_
    rw [← card_filter, ← card_filter]
    by_cases h : ∃ Y, Y ≠ N.π s ∧ ct N Y t = 1 ∧ (im N t).card = 2 ∧ ct N (N.π s) t = 0
    swap
    · rw [filter_eq_empty_iff.2 fun Y hY h' => h ⟨Y, ne_of_mem_erase hY, h'⟩]; exact Nat.zero_le _
    obtain ⟨A, h0, h1, h2, h5⟩ := h
    have hA : A ∈ im N t := (ct_pos N).1 (by omega)
    obtain ⟨B, hB, hne⟩ := exists_mem_ne (by omega : 1 < (im N t).card) A
    have hB2 := other H N hne.symm h1 h2 ((ct_pos N).2 hB).ne'
    calc _ ≤ ({A} : Finset N.P).card := card_le_card fun Y hY => by
          obtain ⟨-, hY, -⟩ := mem_filter.1 hY
          by_contra h6
          rw [mem_singleton] at h6
          have := other H N (Ne.symm h6) h1 h2 (by omega)
          omega
      _ = ({B} : Finset N.P).card := by simp
      _ ≤ _ := card_le_card fun Y hY => by
          rw [mem_singleton] at hY; subst hY
          exact mem_filter.2 ⟨mem_erase.2 ⟨fun h => by rw [h] at hB2; omega, mem_univ _⟩, hB2⟩
  -- the special part
  have h3 : ∑ Y ∈ univ.erase (N.π s), (2 * hE N w Z s 0 Y + hE N w Z s 1 Y) + ∑ B ∈ big N, ta N w Z s B ≤
      (sz N (N.π s) - Z.card) * n := by
    rw [sub_mul, ← inc_all H Z, ← card_PY, ← inc_all H, le_sub_iff_add_le]
    simp only [ta, hE]
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]
    simp only [← μ_mul, ← μ_add]
    rw [← μ_sum, ← μ_sum, ← μ_add, ← μ_add]
    refine μ_le H.wpos fun t => ?_
    rw [sum_In3 H N (fun t => ct N (N.π s) t - nZ τ Z t), ← ct_eq, np_Z]
    have h1 := shape H N (N.π s) t
    have h2 := nZ_le N hZ t
    have h3 := ct_sum_le H N univ t
    rw [← sum_erase_add _ _ (mem_univ (N.π s))] at h3
    by_cases h : ct N (N.π s) t = 2
    · have h4 : ∑ Y ∈ univ.erase (N.π s), (2 * (if ct N Y t = 1 ∧ ct N (N.π s) t = 2 ∧ nZ τ Z t = 0 then 1 else 0) +
          if ct N Y t = 1 ∧ ct N (N.π s) t = 2 ∧ nZ τ Z t = 1 then 1 else 0) ≤
          ∑ Y ∈ univ.erase (N.π s), (2 - nZ τ Z t) * ct N Y t := by
        refine sum_le_sum fun Y _ => ?_
        by_cases h5 : ct N Y t = 1
        · simp only [h5, h, true_and, mul_one]; split_ifs <;> omega
        · simp [h5]
      rw [← mul_sum] at h4
      have h6 : (im N t).card ≠ 3 := by omega
      rw [ite_eq_right h6]
      have h7 : ∑ Y ∈ univ.erase (N.π s), ct N Y t ≤ 1 := by omega
      have h8 := Nat.mul_le_mul_left (2 - nZ τ Z t) h7
      omega
    · rw [sum_eq_zero fun Y _ => by simp [h]]
      split_ifs <;> omega
  have h5 : ∑ Y ∈ univ.erase (N.π s), ((sz N Y : ℚ) - 2) + (sz N (N.π s) - 2) =
      (Fintype.card V : ℕ) - 2 * (Fintype.card N.P : ℕ) := by
    rw [sum_erase_add _ _ (mem_univ (N.π s)), sum_sub_distrib, ← sum_sz N]
    simp; ring
  have h4 : ((Fintype.card V : ℕ) : ℚ) + 4 + ∑ B ∈ big N, (wt B.card : ℚ) ≤
      2 * (Fintype.card N.P : ℕ) + Z.card := by
    have a1 := N.count
    have a2 : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact_mod_cast (Nat.add_le_add_left a2 _).trans a1
  have h6 : ∑ B ∈ big N, valE N w n Z s B = n * ∑ B ∈ big N, (wt B.card : ℚ) +
      ∑ Y ∈ univ.erase (N.π s), ∑ B ∈ (big N).filter (fun B => Y ∈ B), xE N w n Z B Y +
        ∑ B ∈ big N, ta N w Z s B := by
    simp only [valE]
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum]
    congr 2
    rw [sum_comm' (t' := univ.erase (N.π s)) (s' := fun Y => (big N).filter fun B => Y ∈ B)]
    intro B Y; simp only [mem_erase, mem_filter, mem_univ, and_true]; tauto
  rw [h6]
  have h7 : ∑ Y ∈ univ.erase (N.π s), (n * ((sz N Y : ℚ) - 2) + 6 / 5 * gE N w s Y + 2 * hE N w Z s 0 Y +
      hE N w Z s 1 Y - 6 / 5 * qE N w Y) = n * ∑ Y ∈ univ.erase (N.π s), ((sz N Y : ℚ) - 2) +
      6 / 5 * ∑ Y ∈ univ.erase (N.π s), gE N w s Y +
      ∑ Y ∈ univ.erase (N.π s), (2 * hE N w Z s 0 Y + hE N w Z s 1 Y) -
      6 / 5 * ∑ Y ∈ univ.erase (N.π s), qE N w Y := by
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun Y _ => by ring
  rw [h7] at h1
  have h8 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℚ) ≤ n)
  have h9 : n * ∑ Y ∈ univ.erase (N.π s), ((sz N Y : ℚ) - 2) + n * (sz N (N.π s) - 2) =
      n * ((Fintype.card V : ℕ) - 2 * (Fintype.card N.P : ℕ)) := by rw [← mul_add, h5]
  linarith
end

end LargeOdd
