import HardCase.Blocks

/-! The accounting behind the contraction criteria (`lovasz/PROOF.md`, sections 5 to 7, and
`lovasz/LOOP.md`, sections 3 and 4), for an abstract system of triples with one special point. -/

namespace HardCase

universe u

set_option linter.unusedSectionVars false

open Finset
open Classical

/-- A system of triples with a special point `s` (the contracted set). Every other point lies on
`m` triples, two other points have at most `2m/d` common triples, and there are two cut
conditions. `c` colours the points other than `s` by "components". -/
structure Sys {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (s : V) (m d : ℕ)
    (c : V → V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  mpos : 0 < m
  six : 6 ≤ d
  odd : Odd (Fintype.card V)
  deg : ∀ x, x ≠ s → (univ.filter fun t => x ∈ τ t).card = m
  codeg : ∀ x y, x ≠ s → y ≠ s → x ≠ y → d * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * m
  cut : ∀ A : Finset V, s ∉ A → 3 ≤ A.card →
    2 * m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card
  cut' : ∀ A : Finset V, s ∉ A → (∃ x ∈ A, ∃ y ∉ A, y ≠ s ∧ c x = c y) →
    m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A ∧ x ≠ s).card
  comp_even : ∀ i, Even (univ.filter fun x => x ≠ s ∧ c x = i).card
  comp_few : ((univ.filter fun x => x ≠ s).image c).card < d

/-- The part of these assumptions that concerns blocks without the special part. The cut condition
is only needed for sets that avoid a given set `Z`. -/
structure SysC {V T : Type u} [Fintype V] [Fintype T] (τ : T → Finset V) (s : V) (m d : ℕ)
    (Z : Finset V) : Prop where
  card3 : ∀ t, (τ t).card = 3
  mpos : 0 < m
  six : 6 ≤ d
  deg : ∀ x, x ≠ s → (univ.filter fun t => x ∈ τ t).card = m
  codeg : ∀ x y, x ≠ s → y ≠ s → x ≠ y → d * (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ 2 * m
  cut : ∀ A : Finset V, (∀ z ∈ Z, z ∉ A) → 3 ≤ A.card →
    2 * m ≤ (univ.filter fun t => (∃ x ∈ τ t, x ∈ A) ∧ ∃ x ∈ τ t, x ∉ A).card

lemma Sys.toC {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {s : V} {m d : ℕ}
    {c : V → V} (H : Sys τ s m d c) : SysC τ s m d {s} :=
  ⟨H.card3, H.mpos, H.six, H.deg, H.codeg, fun A hA => H.cut A (hA s (mem_singleton_self s))⟩

section Triple
variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} (h3 : ∀ t, (τ t).card = 3)
  {e o : ℕ} (N : Normal τ e o)

instance : Fintype N.P := N.fin

/-- parts met by a triple -/
noncomputable def im (t : T) : Finset N.P := (τ t).image N.π
/-- number of points of a triple in a part -/
noncomputable def ct (Y : N.P) (t : T) : ℕ := ((τ t).filter fun x => N.π x = Y).card
/-- a triple with three different parts, all in `B` -/
def In3 (B : Finset N.P) (t : T) : Prop := (im N t).card = 3 ∧ im N t ⊆ B

lemma mem_im {Y : N.P} {t : T} : Y ∈ im N t ↔ ∃ x ∈ τ t, N.π x = Y := mem_image

lemma ct_pos {Y : N.P} {t : T} : 0 < ct N Y t ↔ Y ∈ im N t := by
  rw [ct, card_pos, mem_im]
  constructor
  · rintro ⟨x, hx⟩; exact ⟨x, mem_filter.1 hx⟩
  · rintro ⟨x, hx⟩; exact ⟨x, mem_filter.2 hx⟩

lemma ct_zero {Y : N.P} {t : T} (h : Y ∉ im N t) : ct N Y t = 0 := by
  by_contra h'; exact h ((ct_pos N).1 (Nat.pos_of_ne_zero h'))

include h3 in
lemma sum_ct (t : T) : ∑ Y ∈ im N t, ct N Y t = 3 := by
  rw [← h3 t, card_eq_sum_card_image N.π (τ t)]; rfl

include h3 in
lemma ct_add {Y : N.P} {t : T} (h : Y ∈ im N t) :
    ct N Y t + ((im N t).card - 1) ≤ 3 := by
  have h1 := sum_ct h3 N t
  rw [← add_sum_erase _ _ h] at h1
  have h2 : ((im N t).erase Y).card ≤ ∑ Z ∈ (im N t).erase Y, ct N Z t := by
    rw [card_eq_sum_ones]
    exact sum_le_sum fun Z hZ => (ct_pos N).2 (mem_of_mem_erase hZ)
  rw [card_erase_of_mem h] at h2
  omega

include h3 in
lemma ct_one {Y : N.P} {t : T} (h : Y ∈ im N t) (h' : (im N t).card = 3) : ct N Y t = 1 := by
  have h1 := ct_add h3 N h
  have h2 := (ct_pos N).2 h
  omega

include h3 in
lemma ct_three {Y : N.P} {t : T} (h : ct N Y t = 3) : im N t = {Y} := by
  have hY := (ct_pos N).1 (by omega : 0 < ct N Y t)
  have h1 := ct_add h3 N hY
  have h2 := card_pos.2 ⟨Y, hY⟩
  obtain ⟨Z, hZ⟩ := card_eq_one.1 (show (im N t).card = 1 by omega)
  rw [hZ, mem_singleton] at hY; rw [hZ, hY]

include h3 in
lemma ct_two {Y : N.P} {t : T} (h : ct N Y t = 2) : (im N t).card = 2 := by
  have hY := (ct_pos N).1 (by omega : 0 < ct N Y t)
  have h1 := ct_add h3 N hY
  have h2 := card_pos.2 ⟨Y, hY⟩
  by_contra hn
  obtain ⟨Z, hZ⟩ := card_eq_one.1 (show (im N t).card = 1 by omega)
  have h4 := sum_ct h3 N t
  rw [hZ, mem_singleton] at hY
  rw [hZ, sum_singleton, ← hY, h] at h4
  omega

include h3 in
lemma ct_le (Y : N.P) (t : T) : ct N Y t ≤ 3 := by
  rw [← h3 t]; exact card_filter_le _ _

/-- A triple with two parts in a block lies in the block. -/
lemma two_in {B : Finset N.P} (hB : B ∈ N.𝓑) {t : T} {Y Z : N.P} (hY : Y ∈ im N t)
    (hZ : Z ∈ im N t) (hne : Y ≠ Z) (hYB : Y ∈ B) (hZB : Z ∈ B) : im N t ⊆ B := by
  obtain ⟨C, hC, h⟩ := N.cover t (one_lt_card.2 ⟨Y, hY, Z, hZ, hne⟩)
  by_cases e : C = B
  · rw [← e]; exact h
  · have h1 := N.inter C hC B hB e
    have h2 : 1 < (C ∩ B).card := one_lt_card.2
      ⟨Y, mem_inter.2 ⟨h hY, hYB⟩, Z, mem_inter.2 ⟨h hZ, hZB⟩, hne⟩
    omega

/-! Counts -/

/-- the blocks with at least three parts -/
noncomputable def big : Finset (Finset N.P) := N.𝓑.filter fun B => 3 ≤ B.card

/-- the size of a part -/
noncomputable def sz (Y : N.P) : ℕ := (univ.filter fun x => N.π x = Y).card
noncomputable def cE (Y : N.P) : ℕ := ∑ t, if ct N Y t = 3 then 1 else 0
noncomputable def cQ (Y : N.P) : ℕ := ∑ t, if ct N Y t = 2 then 1 else 0
noncomputable def cL (Y : N.P) : ℕ := ∑ t, if ct N Y t = 1 ∧ (im N t).card = 2 then 1 else 0
/-- incidences of `Y` with the three-part triples of `B` -/
noncomputable def cT (B : Finset N.P) (Y : N.P) : ℕ := ∑ t, if In3 N B t then ct N Y t else 0
/-- incidences of the parts in `S` with the other triples -/
noncomputable def cC (B S : Finset N.P) : ℕ :=
  ∑ t, if In3 N B t then 0 else ∑ Y ∈ S, ct N Y t
/-- triples that touch only the part `Y` of `B` and leave it -/
noncomputable def cF (B : Finset N.P) (Y : N.P) : ℕ :=
  ∑ t, if im N t ∩ B = {Y} ∧ im N t ≠ {Y} then 1 else 0
/-- two-part triples of `B` at `Y` -/
noncomputable def cW (B : Finset N.P) (Y : N.P) : ℕ :=
  ∑ t, if im N t ⊆ B ∧ (im N t).card = 2 ∧ Y ∈ im N t then 1 else 0

lemma sum_sz : ∑ Y : N.P, sz N Y = Fintype.card V := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := N.π) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  rfl

lemma sz_pos (Y : N.P) : 0 < sz N Y := by
  obtain ⟨x, hx⟩ := N.surj Y
  exact card_pos.2 ⟨x, by simp [hx]⟩

/-- Double counting of incidences. -/
lemma sum_deg (Y : N.P) :
    ∑ x ∈ univ.filter (fun x => N.π x = Y), (univ.filter fun t => x ∈ τ t).card =
      ∑ t, ct N Y t := by
  have h1 : ∀ x : V, (univ.filter fun t => x ∈ τ t).card = ∑ t, if x ∈ τ t then 1 else 0 :=
    fun x => card_filter _ _
  have h2 : ∀ t, ct N Y t = ∑ x ∈ univ.filter (fun x => N.π x = Y), if x ∈ τ t then 1 else 0 := by
    intro t
    rw [ct, ← card_filter]
    congr 1; ext x; simp [and_comm]
  simp only [h1, h2]
  exact sum_comm

include h3 in
/-- `mk = 2q + 3e + l + t`. -/
lemma split_deg (Y : N.P) :
    ∑ t, ct N Y t = 2 * cQ N Y + 3 * cE N Y + cL N Y + ∑ B ∈ big N, cT N B Y := by
  have h1 : ∑ B ∈ big N, cT N B Y = ∑ t, ∑ B ∈ big N, if In3 N B t then ct N Y t else 0 := sum_comm
  rw [h1, cQ, cE, cL, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases hY : Y ∈ im N t
  swap
  · simp [ct_zero N hY]
  have h2 := (ct_pos N).2 hY
  have h3' := ct_le h3 N Y t
  by_cases h4 : (im N t).card = 3
  · have h5 := ct_one h3 N hY h4
    obtain ⟨B, hB, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
    have hB' : B ∈ big N := mem_filter.2 ⟨hB, h4 ▸ card_le_card hs⟩
    have : ∑ B ∈ big N, (if In3 N B t then ct N Y t else 0) = ct N Y t := by
      rw [sum_eq_single_of_mem B hB', ite_eq_left ⟨h4, hs⟩]
      intro C hC hne
      rw [ite_eq_right]
      rintro ⟨-, hC'⟩
      have h6 := N.inter C (mem_filter.1 hC).1 B hB hne
      have h7 := card_le_card (subset_inter hC' hs)
      change (im N t).card ≤ _ at h7
      omega
    rw [this, h5]; simp [h4]
  · have : ∑ B ∈ big N, (if In3 N B t then ct N Y t else 0) = 0 :=
      sum_eq_zero fun B _ => ite_eq_right fun h => h4 h.1
    rw [this]
    rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2 ∨ ct N Y t = 3) with h | h | h
    · have h5 := ct_add h3 N hY
      have h6 : (im N t).card = 2 := by
        by_contra h7
        have h8 := card_pos.2 ⟨Y, hY⟩
        obtain ⟨Z, hZ⟩ := card_eq_one.1 (show (im N t).card = 1 by omega)
        have h9 := sum_ct h3 N t
        rw [hZ, mem_singleton] at hY
        rw [hZ, sum_singleton, ← hY, h] at h9
        omega
      simp [h, h6]
    · simp [h]
    · simp [h]

include h3 in
/-- Every two-part triple has two points in one part and one in the other. -/
lemma sum_l_le : ∑ Y, cL N Y ≤ ∑ Y, cQ N Y := by
  simp only [cL, cQ]
  rw [sum_comm, sum_comm (s := (univ : Finset N.P))]
  refine sum_le_sum fun t _ => ?_
  rw [← card_filter, ← card_filter]
  by_cases h : (im N t).card = 2
  swap
  · simp [h]
  obtain ⟨A, B, hne, he⟩ := card_eq_two.1 h
  have h1 := sum_ct h3 N t
  rw [he, sum_pair hne] at h1
  have hA := (ct_pos N).2 (show A ∈ im N t by simp [he])
  have hB := (ct_pos N).2 (show B ∈ im N t by simp [he])
  have key : ∀ A B : N.P, im N t = {A, B} → ct N A t = 1 → ct N B t = 2 →
      (univ.filter fun Y => ct N Y t = 1 ∧ (im N t).card = 2).card ≤
        (univ.filter fun Y => ct N Y t = 2).card := by
    intro A B he h1 h2
    calc _ ≤ ({A} : Finset N.P).card := card_le_card fun Y hY => by
          obtain ⟨-, hY, -⟩ := mem_filter.1 hY
          have := (ct_pos N).1 (by omega : 0 < ct N Y t)
          rw [he, mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact mem_singleton_self _
          · omega
      _ = ({B} : Finset N.P).card := by simp
      _ ≤ _ := card_le_card fun Y hY => by
          rw [mem_singleton] at hY; subst hY; simp [h2]
  rcases (by omega : ct N A t = 1 ∧ ct N B t = 2 ∨ ct N B t = 1 ∧ ct N A t = 2) with h | h
  · exact key A B he h.1 h.2
  · exact key B A (by rw [he, pair_comm]) h.1 h.2

include h3 in
/-- (4) of `PROOF.md`. -/
lemma four {B : Finset N.P} (Y : N.P) :
    cF N B Y + cT N B Y + cW N B Y + cQ N Y + 3 * cE N Y ≤ ∑ t, ct N Y t := by
  rw [cF, cT, cW, cQ, cE, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases hY : Y ∈ im N t
  swap
  · have h1 : ¬ (im N t ∩ B = {Y} ∧ im N t ≠ {Y}) := fun h => hY (by
      have : Y ∈ im N t ∩ B := by rw [h.1]; exact mem_singleton_self _
      exact (mem_inter.1 this).1)
    simp [ct_zero N hY, hY, h1]
  have h2 := (ct_pos N).2 hY
  have h3' := ct_le h3 N Y t
  -- a triple inside `B` with at least two parts is not counted in `F`
  have hF : im N t ⊆ B → ¬ (im N t ∩ B = {Y} ∧ im N t ≠ {Y}) := fun h h' => by
    rw [inter_eq_left.2 h] at h'; exact h'.2 h'.1
  rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2 ∨ ct N Y t = 3) with h | h | h
  · by_cases h4 : In3 N B t
    · have := hF h4.2
      simp [h4, h, this, h4.1]
    · by_cases h5 : im N t ⊆ B ∧ (im N t).card = 2 ∧ Y ∈ im N t
      · simp [h4, h, hF h5.1, h5]
      · rw [ite_eq_right h4, ite_eq_right h5, h]; split_ifs <;> omega
  · have h6 := ct_two h3 N h
    have h4 : ¬ In3 N B t := fun h => by have := h.1; omega
    by_cases h5 : im N t ⊆ B ∧ (im N t).card = 2 ∧ Y ∈ im N t
    · rw [ite_eq_right h4, ite_eq_left h5, ite_eq_right (hF h5.1), h]; simp
    · rw [ite_eq_right h4, ite_eq_right h5, h]; split_ifs <;> omega
  · have h6 := ct_three h3 N h
    simp [h, h6, In3]

lemma one_le_sum {S : Finset N.P} {t : T} {x : V} (hx : x ∈ τ t) (h : N.π x ∈ S) :
    1 ≤ ∑ Y ∈ S, ct N Y t := by
  have h1 := (ct_pos N).2 ((mem_im N).2 ⟨x, hx, rfl⟩)
  exact Nat.succ_le_of_lt (h1.trans_le (single_le_sum (f := fun Y => ct N Y t) (fun _ _ => Nat.zero_le _) h))

/-- The cut (W): around the union of a block. `B = S ∪ O`. -/
lemma cutW {B S O : Finset N.P} (hB : B ∈ N.𝓑) (hSO : S ∪ O = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ B) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ B).card ≤ cC N B S + ∑ Y ∈ O, cF N B Y := by
  have h1 : ∑ Y ∈ O, cF N B Y = ∑ t, ∑ Y ∈ O, if im N t ∩ B = {Y} ∧ im N t ≠ {Y} then 1 else 0 :=
    sum_comm
  rw [h1, cC, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h h2
  · -- a triple inside `B` does not cross
    obtain ⟨-, y, hy, hyB⟩ := h
    exact absurd (by simpa using h2.2 ((mem_im N).2 ⟨y, hy, rfl⟩)) hyB
  · obtain ⟨⟨x, hx, hxB⟩, y, hy, hyB⟩ := h
    simp only [mem_filter, mem_univ, true_and] at hxB hyB
    have hxi := (mem_im N).2 ⟨x, hx, rfl⟩
    have hyi := (mem_im N).2 ⟨y, hy, rfl⟩
    rw [← hSO, mem_union] at hxB
    rcases hxB with hS | hO
    · exact (one_le_sum N hx hS).trans (Nat.le_add_right _ _)
    · refine le_trans ?_ (Nat.le_add_left _ _)
      have hxB : N.π x ∈ B := hSO ▸ mem_union_right _ hO
      have hF : im N t ∩ B = {N.π x} ∧ im N t ≠ {N.π x} := by
        constructor
        · ext Z
          rw [mem_inter, mem_singleton]
          constructor
          · rintro ⟨h3, h4⟩
            by_contra h5
            exact hyB (two_in N hB h3 hxi h5 h4 hxB hyi)
          · rintro rfl; exact ⟨hxi, hxB⟩
        · intro h3
          rw [h3, mem_singleton] at hyi
          exact hyB (hyi ▸ hxB)
      calc 1 = if im N t ∩ B = {N.π x} ∧ im N t ≠ {N.π x} then 1 else 0 := (ite_eq_left hF).symm
        _ ≤ _ := single_le_sum (f := fun Y => if im N t ∩ B = {Y} ∧ im N t ≠ {Y} then 1 else 0)
            (fun _ _ => Nat.zero_le _) hO
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The cut (Z): around the singles of a block. -/
lemma cutZ {B S O : Finset N.P} (hSO : S ∪ O = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ S) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ S).card ≤ cC N B S + ∑ Y ∈ O, cT N B Y := by
  have h1 : ∑ Y ∈ O, cT N B Y = ∑ t, ∑ Y ∈ O, if In3 N B t then ct N Y t else 0 := sum_comm
  rw [h1, cC, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  split_ifs with h h2
  · obtain ⟨-, y, hy, hyS⟩ := h
    simp only [mem_filter, mem_univ, true_and] at hyS
    have hyB := h2.2 ((mem_im N).2 ⟨y, hy, rfl⟩)
    rw [← hSO, mem_union] at hyB
    exact (one_le_sum N hy (hyB.resolve_left hyS)).trans (Nat.le_add_left _ _)
  · obtain ⟨⟨x, hx, hxS⟩, -⟩ := h
    simp only [mem_filter, mem_univ, true_and] at hxS
    exact (one_le_sum N hx hxS).trans (Nat.le_add_right _ _)
  · exact Nat.zero_le _
  · exact Nat.zero_le _

include h3 in
/-- The cut (ZY): around the singles and one other part. -/
lemma cutZY {B S : Finset N.P} {Y₁ Y₂ : N.P} (hB : B ∈ N.𝓑) (hSO : S ∪ {Y₁, Y₂} = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y₁ S) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ insert Y₁ S).card ≤
      cC N B S + cF N B Y₁ + cT N B Y₂ + cW N B Y₁ := by
  have hY₁ : Y₁ ∈ B := hSO ▸ mem_union_right _ (by simp)
  rw [cC, cF, cT, cW, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y₁ S) ∧
      ∃ x ∈ τ t, x ∉ univ.filter fun x => N.π x ∈ insert Y₁ S
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS⟩ := h
  simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hxS hyS
  have hxi := (mem_im N).2 ⟨x, hx, rfl⟩
  have hyi := (mem_im N).2 ⟨y, hy, rfl⟩
  by_cases h2 : In3 N B t
  · have hyB := h2.2 hyi
    rw [← hSO, mem_union, mem_insert, mem_singleton] at hyB
    have h4 : N.π y = Y₂ := (hyB.resolve_left hyS.2).resolve_left hyS.1
    have h5 := (ct_pos N).2 (h4 ▸ hyi)
    simp only [ite_eq_left h2]
    omega
  · simp only [ite_eq_right h2]
    rcases hxS with hxY | hxS
    swap
    · have := one_le_sum N hx hxS
      omega
    by_cases h6 : im N t ∩ B = {Y₁} ∧ im N t ≠ {Y₁}
    · rw [ite_eq_left h6]; omega
    · have h7 : im N t ⊆ B := by
        by_contra hn
        apply h6
        constructor
        · ext Z
          rw [mem_inter, mem_singleton]
          constructor
          · rintro ⟨h3, h4⟩
            by_contra h5
            exact hn (two_in N hB h3 (hxY ▸ hxi) h5 h4 hY₁)
          · rintro rfl; exact ⟨hxY ▸ hxi, hY₁⟩
        · intro h3
          rw [h3, mem_singleton] at hyi
          exact hyS.1 hyi
      have h8 : (im N t).card = 2 := by
        have h9 : 1 < (im N t).card := one_lt_card.2 ⟨_, hxi, _, hyi, by rw [hxY]; exact Ne.symm hyS.1⟩
        have h10 : (im N t).card ≠ 3 := fun h => h2 ⟨h, h7⟩
        have h11 := ct_add h3 N hxi
        have h12 := (ct_pos N).2 hxi
        omega
      have h13 : im N t ⊆ B ∧ (im N t).card = 2 ∧ Y₁ ∈ im N t := ⟨h7, h8, hxY ▸ hxi⟩
      rw [ite_eq_left h13]; omega

/-- incidences of the points of the special part other than `s` with the three-part triples of
`B` -/
noncomputable def cS (s : V) (B : Finset N.P) : ℕ :=
  ∑ t, if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0

/-- The second cut around the singles of a block with the special part. -/
lemma cutZ' {s : V} {B S O : Finset N.P} (hSO : insert (N.π s) (S ∪ O) = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ S) ∧
      ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ S) ∧ x ≠ s).card ≤
      cC N B S + cS N s B + ∑ Y ∈ O, cT N B Y := by
  have h1 : ∑ Y ∈ O, cT N B Y = ∑ t, ∑ Y ∈ O, if In3 N B t then ct N Y t else 0 := sum_comm
  rw [h1, cC, cS, ← sum_add_distrib, ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ S) ∧
      ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ S) ∧ x ≠ s
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS, hys⟩ := h
  simp only [mem_filter, mem_univ, true_and] at hxS hyS
  by_cases h2 : In3 N B t
  · have hyB := h2.2 ((mem_im N).2 ⟨y, hy, rfl⟩)
    rw [← hSO, mem_insert, mem_union] at hyB
    rcases hyB with h4 | h4 | h4
    · have : In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s := ⟨h2, y, hy, h4, hys⟩
      rw [ite_eq_left this]; omega
    · exact absurd h4 hyS
    · have := one_le_sum N hy h4
      simp only [ite_eq_left h2]; omega
  · have := one_le_sum N hx hxS
    simp only [ite_eq_right h2]; omega

include h3 in
/-- The second cut around the singles and one other part of a block with the special part. -/
lemma cutZY' {s : V} {B S : Finset N.P} {Y : N.P} (hSO : insert (N.π s) (S ∪ {Y}) = B) :
    (univ.filter fun t => (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y S) ∧
      ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ insert Y S) ∧ x ≠ s).card ≤
      cC N B S + cS N s B + (cQ N Y + cL N Y + ∑ C ∈ (big N).erase B, cT N C Y) := by
  have h1 : ∑ C ∈ (big N).erase B, cT N C Y =
      ∑ t, ∑ C ∈ (big N).erase B, if In3 N C t then ct N Y t else 0 := sum_comm
  rw [h1, cC, cS, cQ, cL, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib, card_filter]
  refine sum_le_sum fun t _ => ?_
  by_cases h : (∃ x ∈ τ t, x ∈ univ.filter fun x => N.π x ∈ insert Y S) ∧
      ∃ x ∈ τ t, x ∉ (univ.filter fun x => N.π x ∈ insert Y S) ∧ x ≠ s
  swap
  · rw [ite_eq_right h]; exact Nat.zero_le _
  rw [ite_eq_left h]
  obtain ⟨⟨x, hx, hxS⟩, y, hy, hyS, hys⟩ := h
  simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hxS hyS
  have hxi := (mem_im N).2 ⟨x, hx, rfl⟩
  have hyi := (mem_im N).2 ⟨y, hy, rfl⟩
  by_cases h2 : In3 N B t
  · have hyB := h2.2 hyi
    rw [← hSO, mem_insert, mem_union, mem_singleton] at hyB
    have h4 : N.π y = N.π s := hyB.resolve_right fun h => h.elim hyS.2 hyS.1
    have : In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s := ⟨h2, y, hy, h4, hys⟩
    rw [ite_eq_left this]; omega
  · rcases hxS with hxY | hxS
    swap
    · have := one_le_sum N hx hxS
      simp only [ite_eq_right h2]; omega
    have hYi : Y ∈ im N t := hxY ▸ hxi
    have h5 := (ct_pos N).2 hYi
    have h6 := ct_add h3 N hYi
    have h7 : 1 < (im N t).card :=
      one_lt_card.2 ⟨_, hxi, _, hyi, by rw [hxY]; exact Ne.symm hyS.1⟩
    by_cases h8 : (im N t).card = 3
    · obtain ⟨C, hC, hs⟩ := N.cover t (by change 2 ≤ (im N t).card; omega)
      have hCB : C ≠ B := fun h => h2 ⟨h8, h ▸ hs⟩
      have hC' : C ∈ (big N).erase B :=
        mem_erase.2 ⟨hCB, mem_filter.2 ⟨hC, h8 ▸ card_le_card hs⟩⟩
      have h9 : ct N Y t ≤ ∑ C ∈ (big N).erase B, if In3 N C t then ct N Y t else 0 := by
        have := single_le_sum (f := fun C => if In3 N C t then ct N Y t else 0)
          (fun _ _ => Nat.zero_le _) hC'
        rwa [ite_eq_left (show In3 N C t from ⟨h8, hs⟩)] at this
      omega
    · have h9 : (im N t).card = 2 := by omega
      rcases (by omega : ct N Y t = 1 ∨ ct N Y t = 2) with h | h
      · simp only [h, h9]; simp; omega
      · simp only [h, h9]; simp; omega

include h3 in
/-- The special part. -/
lemma star (s : V) : cQ N (N.π s) + ∑ B ∈ big N, cS N s B ≤
    ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s, (univ.filter fun t => x ∈ τ t).card := by
  have h1 : ∑ B ∈ big N, cS N s B = ∑ t, ∑ B ∈ big N,
      if In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0 := sum_comm
  have h2 : ∑ x ∈ (univ.filter fun x => N.π x = N.π s).erase s,
      (univ.filter fun t => x ∈ τ t).card = ∑ t, ((τ t).filter fun x =>
        N.π x = N.π s ∧ x ≠ s).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [← card_filter, ← card_filter]
    congr 1; ext x; simp only [mem_filter, mem_erase, mem_univ, true_and]; tauto
  rw [h1, h2, cQ, ← sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  by_cases h : ∃ B ∈ big N, In3 N B t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s
  · obtain ⟨B, hB, h4, x, hx, h5, h6⟩ := h
    have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) ≤ 1 := by
      rw [sum_eq_single_of_mem B hB]
      · split_ifs <;> omega
      intro C hC hne
      rw [ite_eq_right]
      rintro ⟨hC', -⟩
      have h8 := N.inter C (mem_filter.1 hC).1 B (mem_filter.1 hB).1 hne
      have h9 := card_le_card (subset_inter hC'.2 h4.2)
      have := h4.1
      omega
    have h8 : ct N (N.π s) t ≠ 2 := by
      intro h9
      have := ct_two h3 N h9
      have := h4.1
      omega
    have h9 : 0 < ((τ t).filter fun x => N.π x = N.π s ∧ x ≠ s).card :=
      card_pos.2 ⟨x, mem_filter.2 ⟨hx, h5, h6⟩⟩
    rw [ite_eq_right h8]; omega
  · have h7 : ∑ C ∈ big N, (if In3 N C t ∧ ∃ x ∈ τ t, N.π x = N.π s ∧ x ≠ s then 1 else 0) = 0 :=
      sum_eq_zero fun C hC => ite_eq_right fun h' => h ⟨C, hC, h'⟩
    rw [h7, add_zero]
    split_ifs with h8
    · obtain ⟨x, hx, hxs⟩ := exists_mem_ne (show 1 < ((τ t).filter fun x => N.π x = N.π s).card by
        change 1 < ct N (N.π s) t; omega) s
      rw [mem_filter] at hx
      exact card_pos.2 ⟨x, mem_filter.2 ⟨hx.1, hx.2, hxs⟩⟩
    · exact Nat.zero_le _

end Triple

end HardCase
