import ReflCells.Tet

/-! Points and cells, every point in two cells: the points are the edges of a 4-regular graph without triangles. -/

namespace ReflCellsSmall

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open ReflCells (cut star mt mem_star mem_mt)
open Classical

variable {P V : Type u} [Fintype P] [Fintype V]

/-- The conditions on points and cells, without cuts. -/
structure Tw (𝓚 : Finset (Finset P)) : Prop where
  c4 : ∀ κ ∈ 𝓚, κ.card = 4
  d3 : ∀ p, (𝓚.filter fun κ => p ∈ κ).card = 2
  one : ∀ κ ∈ 𝓚, ∀ κ' ∈ 𝓚, ∀ p q, p ≠ q → p ∈ κ → q ∈ κ → p ∈ κ' → q ∈ κ' → κ = κ'
  tri : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → ∀ κ ∈ 𝓚, ∀ κ₁ ∈ 𝓚, ∀ κ₂ ∈ 𝓚, x ∈ κ → y ∈ κ → x ∈ κ₁ → z ∈ κ₁ →
    y ∈ κ₂ → z ∈ κ₂ → z ∈ κ

variable {𝓚 : Finset (Finset P)}

section
variable (H : Tw 𝓚)
include H

lemma Tw.sum_card (W : Finset P) : ∑ κ ∈ 𝓚, (κ ∩ W).card = 2 * W.card := by
  have h1 : ∀ κ ∈ 𝓚, (κ ∩ W).card = ∑ p ∈ W, if p ∈ κ then 1 else 0 := fun κ _ => by
    rw [inter_comm, ← filter_mem_eq_inter, card_filter]
  rw [sum_congr rfl h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun p _ => ?_
  rw [← card_filter, H.d3]

/-- A point is not in three cells. -/
lemma Tw.not_three {p : P} {κ κ' κ'' : Finset P} (h : κ ∈ 𝓚) (h' : κ' ∈ 𝓚) (h'' : κ'' ∈ 𝓚) (p1 : p ∈ κ) (p2 : p ∈ κ')
    (p3 : p ∈ κ'') (n1 : κ ≠ κ') (n2 : κ ≠ κ'') : κ' = κ'' := by
  by_contra n3
  have : ({κ, κ', κ''} : Finset (Finset P)) ⊆ 𝓚.filter fun κ => p ∈ κ := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_filter.2 ⟨by assumption, by assumption⟩
  have h1 := card_le_card this
  rw [H.d3, card_insert_of_notMem (by simp [n1, n2]), card_pair n3] at h1
  omega

/-- There are no three cells that meet in pairs. -/
lemma Tw.no_tri {κ κ' κ'' : Finset P} (h : κ ∈ 𝓚) (h' : κ' ∈ 𝓚) (h'' : κ'' ∈ 𝓚)
    (n1 : κ ≠ κ') (n2 : κ ≠ κ'') (n3 : κ' ≠ κ'') (h1 : (κ ∩ κ').Nonempty) (h2 : (κ ∩ κ'').Nonempty)
    (h3 : (κ' ∩ κ'').Nonempty) : False := by
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  obtain ⟨z, hz⟩ := h3
  rw [mem_inter] at hx hy hz
  have exy : x ≠ y := by rintro rfl; exact n3 (H.not_three h h' h'' hx.1 hx.2 hy.2 n1 n2)
  have exz : x ≠ z := by rintro rfl; exact n3 (H.not_three h h' h'' hx.1 hx.2 hz.2 n1 n2)
  have eyz : y ≠ z := by rintro rfl; exact n3 (H.not_three h h' h'' hy.1 hz.1 hy.2 n1 n2)
  have := H.tri x y z exy exz eyz κ h κ' h' κ'' h'' hx.1 hy.1 hx.2 hz.1 hy.2 hz.2
  exact n3 (H.not_three h h' h'' this hz.1 hz.2 n1 n2)

lemma Tw.inter_le {κ κ' : Finset P} (h : κ ∈ 𝓚) (h' : κ' ∈ 𝓚) (n : κ ≠ κ') : (κ ∩ κ').card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  by_contra hne
  rw [mem_inter] at hx hy
  exact n (H.one κ h κ' h' x y hne hx.1 hy.1 hx.2 hy.2)

/-- The other cell at a point. -/
lemma Tw.other {κ : Finset P} {p : P} (hp : p ∈ κ) : ∃ κ' ∈ 𝓚, κ' ≠ κ ∧ p ∈ κ' := by
  have h1 : 1 < (𝓚.filter fun κ => p ∈ κ).card := by rw [H.d3]; norm_num
  obtain ⟨κ', h2, h3⟩ := exists_mem_ne h1 κ
  exact ⟨κ', (mem_filter.1 h2).1, h3, (mem_filter.1 h2).2⟩

/-- **The cut bound** for 5 to 8 points. -/
lemma Tw.cut_small (A : Finset P) (h5 : 5 ≤ A.card) (h8 : A.card ≤ 8) : 13 ≤ cut 𝓚 A := by
  by_contra hlt
  have hcut : cut 𝓚 A ≤ 12 := by omega
  clear hlt
  set 𝓕 := 𝓚.filter fun κ => κ ⊆ A with h𝓕
  set 𝓟 := 𝓚.filter fun κ => ¬ κ ⊆ A ∧ (κ ∩ A).Nonempty with h𝓟
  have mF : ∀ {κ}, κ ∈ 𝓕 ↔ κ ∈ 𝓚 ∧ κ ⊆ A := fun {κ} => mem_filter
  have mP : ∀ {κ}, κ ∈ 𝓟 ↔ κ ∈ 𝓚 ∧ ¬ κ ⊆ A ∧ (κ ∩ A).Nonempty := fun {κ} => mem_filter
  have dj : Disjoint 𝓕 𝓟 := by
    rw [disjoint_left]; intro κ h1 h2; exact (mP.1 h2).2.1 (mF.1 h1).2
  have hsub : 𝓕 ∪ 𝓟 ⊆ 𝓚 := union_subset (filter_subset _ _) (filter_subset _ _)
  have off : ∀ κ ∈ 𝓚, κ ∉ 𝓕 ∪ 𝓟 → (κ ∩ A).card = 0 := by
    intro κ h1 h2
    rw [mem_union, mF, mP] at h2
    rw [card_eq_zero]
    by_contra h3
    have h4 := nonempty_iff_ne_empty.2 h3
    tauto
  have e1 : 4 * 𝓕.card + ∑ κ ∈ 𝓟, (κ ∩ A).card = 2 * A.card := by
    rw [← H.sum_card A, ← sum_subset hsub off, sum_union dj]
    congr 1
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun κ h => by rw [inter_eq_left.2 (mF.1 h).2, H.c4 κ (mF.1 h).1]
  have e2 : ∑ κ ∈ 𝓟, (κ ∩ A).card * (4 - (κ ∩ A).card) ≤ 12 := by
    refine le_trans ?_ hcut
    exact sum_le_sum_of_subset (filter_subset _ _)
  have b3 : ∀ κ ∈ 𝓟, 1 ≤ (κ ∩ A).card ∧ (κ ∩ A).card ≤ 3 := by
    intro κ h
    obtain ⟨h1, h2, h3⟩ := mP.1 h
    refine ⟨card_pos.2 h3, ?_⟩
    have h4 : κ ∩ A ⊂ κ := ⟨inter_subset_left, fun h => h2 (h.trans inter_subset_right)⟩
    have := card_lt_card h4
    rw [H.c4 κ h1] at this
    omega
  have c3 : ∀ κ ∈ 𝓟, 3 ≤ (κ ∩ A).card * (4 - (κ ∩ A).card) := by
    intro κ h
    obtain ⟨h1, h2⟩ := b3 κ h
    generalize (κ ∩ A).card = x at *
    interval_cases x <;> omega
  have t4 : 𝓟.card ≤ 4 := by
    have := (card_nsmul_le_sum _ _ _ c3).trans e2
    rw [smul_eq_mul] at this; omega
  have touch : ∀ κ ∈ 𝓚, ∀ p ∈ κ, p ∈ A → κ ∉ 𝓕 → κ ∈ 𝓟 := fun κ h p h1 h2 h3 =>
    mP.2 ⟨h, fun h4 => h3 (mF.2 ⟨h, h4⟩), p, mem_inter.2 ⟨h1, h2⟩⟩
  -- two points of a partial cell lead to different cells
  rcases (by omega : 𝓕.card = 0 ∨ 𝓕.card = 1 ∨ 𝓕.card = 2 ∨ 3 ≤ 𝓕.card) with h | h | h | h
  · -- no full cell
    have hF : ∀ κ, κ ∉ 𝓕 := by rw [card_eq_zero] at h; rw [h]; simp
    set 𝓣 := 𝓟.filter fun κ => (κ ∩ A).card = 3 with h𝓣
    have g1 : ∀ κ ∈ 𝓟, 2 * (κ ∩ A).card ≤ (κ ∩ A).card * (4 - (κ ∩ A).card) + 
        (if (κ ∩ A).card = 3 then 3 else 0) := by
      intro κ h
      obtain ⟨h1, h2⟩ := b3 κ h
      generalize (κ ∩ A).card = x at *
      interval_cases x <;> simp
    have g2 := sum_le_sum g1
    rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at g2
    have g3 : 3 ≤ 𝓣.card := by
      change _ ≤ _ + 𝓣.card * 3 at g2
      rw [h] at e1
      have g4 : ∑ κ ∈ 𝓟, ((κ ∩ A).card + (if (κ ∩ A).card = 3 then 0 else 1)) ≤ ∑ κ ∈ 𝓟, 3 :=
        sum_le_sum fun κ h => by
          obtain ⟨h1, h2⟩ := b3 κ h
          split_ifs <;> omega
      rw [sum_add_distrib, sum_const, smul_eq_mul] at g4
      have g5 : ∑ κ ∈ 𝓟, (if (κ ∩ A).card = 3 then 0 else 1) + 𝓣.card = 𝓟.card := by
        rw [h𝓣, card_filter, ← sum_add_distrib, card_eq_sum_ones]
        exact sum_congr rfl fun κ _ => by split_ifs <;> rfl
      have g6 : ∑ κ ∈ 𝓟, ((κ ∩ A).card * (4 - (κ ∩ A).card)) ≥ ∑ κ ∈ 𝓟, (3 + (if (κ ∩ A).card = 2 then 1 else 0)) :=
        sum_le_sum fun κ h => by
          obtain ⟨h1, h2⟩ := b3 κ h
          generalize (κ ∩ A).card = x at *
          interval_cases x <;> simp
      have g7 : ∑ κ ∈ 𝓟, (κ ∩ A).card ≤ ∑ κ ∈ 𝓟, (1 + (if (κ ∩ A).card = 2 then 1 else 0) + (if (κ ∩ A).card = 3 then 2 else 0)) :=
        sum_le_sum fun κ h => by
          obtain ⟨h1, h2⟩ := b3 κ h
          generalize (κ ∩ A).card = x at *
          interval_cases x <;> simp
      have g8 : ∑ κ ∈ 𝓟, (if (κ ∩ A).card = 3 then 2 else 0) = 𝓣.card * 2 := by
        rw [← sum_filter, sum_const, smul_eq_mul]
      rw [sum_add_distrib, sum_const, smul_eq_mul] at g6
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, g8] at g7
      omega
    obtain ⟨κ₁, κ₂, κ₃, k1, k2, k3, n1, n2, n3⟩ := two_lt_card_iff.1 g3
    have meet : ∀ κ ∈ 𝓣, ∀ κ' ∈ 𝓟, κ ≠ κ' → (κ ∩ κ').Nonempty := by
      intro κ hκ κ' hκ' hne
      obtain ⟨a1, a2⟩ := mem_filter.1 hκ
      have a3 := (mP.1 a1).1
      have q : ∀ p ∈ κ ∩ A, ∃ κ'' ∈ 𝓟.erase κ, p ∈ κ'' := by
        intro p hp
        obtain ⟨p1, p2⟩ := mem_inter.1 hp
        obtain ⟨κ'', q1, q2, q3⟩ := H.other p1
        exact ⟨κ'', mem_erase.2 ⟨q2, touch κ'' q1 p q3 p2 (hF _)⟩, q3⟩
      choose! φ q1 q2 using q
      have q3 : (κ ∩ A).image φ = 𝓟.erase κ := by
        refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact q1 p hp
        · rw [card_image_of_injOn, a2, card_erase_of_mem a1]; · omega
          intro p hp p' hp' e
          by_contra hpp
          have b1 := q1 p hp
          have b2 := q2 p' hp'
          change φ p = φ p' at e
          rw [← e] at b2
          exact (mem_erase.1 b1).1 (H.one _ (mP.1 (mem_erase.1 b1).2).1 κ a3 p p' hpp (q2 p hp) b2
            (mem_inter.1 hp).1 (mem_inter.1 hp').1)
      obtain ⟨p, p1, rfl⟩ := mem_image.1 (by rw [q3]; exact mem_erase.2 ⟨hne.symm, hκ'⟩ : κ' ∈ (κ ∩ A).image φ)
      exact ⟨p, mem_inter.2 ⟨(mem_inter.1 p1).1, q2 p p1⟩⟩
    have a1 := (mem_filter.1 k1).1
    have a2 := (mem_filter.1 k2).1
    have a3 := (mem_filter.1 k3).1
    exact H.no_tri (mP.1 a1).1 (mP.1 a2).1 (mP.1 a3).1 n1 n2 n3 (meet _ k1 _ a2 n1) (meet _ k1 _ a3 n2) (meet _ k2 _ a3 n3)
  · -- one full cell
    obtain ⟨κ, hκ⟩ := card_eq_one.1 h
    obtain ⟨k1, k2⟩ := mF.1 (by rw [hκ]; simp : κ ∈ 𝓕)
    have hF : ∀ κ', κ' ≠ κ → κ' ∉ 𝓕 := by rw [hκ]; simp
    have q : ∀ p ∈ κ, ∃ κ'' ∈ 𝓟, κ'' ≠ κ ∧ p ∈ κ'' := by
      intro p hp
      obtain ⟨κ'', q1, q2, q3⟩ := H.other hp
      exact ⟨κ'', touch κ'' q1 p q3 (k2 hp) (hF _ q2), q2, q3⟩
    choose! φ q1 q0 q2 using q
    have q3 : κ.image φ = 𝓟 := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx; exact q1 p hp
      · rw [card_image_of_injOn, H.c4 κ k1]; · omega
        intro p hp p' hp' e
        by_contra hpp
        have b2 := q2 p' hp'
        change φ p = φ p' at e
        rw [← e] at b2
        exact q0 p hp (H.one _ (mP.1 (q1 p hp)).1 κ k1 p p' hpp (q2 p hp) b2 hp hp')
    have meet : ∀ κ' ∈ 𝓟, κ' ≠ κ ∧ (κ ∩ κ').Nonempty := by
      intro κ' hκ'
      obtain ⟨p, p1, rfl⟩ := mem_image.1 (by rw [q3]; exact hκ' : κ' ∈ κ.image φ)
      exact ⟨q0 p p1, p, mem_inter.2 ⟨p1, q2 p p1⟩⟩
    obtain ⟨z, z1, z2⟩ : ∃ z ∈ A, z ∉ κ := by
      by_contra hno
      push Not at hno
      have := card_le_card (show A ⊆ κ from hno)
      rw [H.c4 κ k1] at this; omega
    obtain ⟨κ₁, κ₂, n, e⟩ := card_eq_two.1 (H.d3 z)
    obtain ⟨a1, a2⟩ := mem_filter.1 (by rw [e]; simp : κ₁ ∈ 𝓚.filter fun κ => z ∈ κ)
    obtain ⟨b1, b2⟩ := mem_filter.1 (by rw [e]; simp : κ₂ ∈ 𝓚.filter fun κ => z ∈ κ)
    obtain ⟨c1, c2⟩ := meet κ₁ (touch κ₁ a1 z a2 z1 (hF _ fun h => z2 (h ▸ a2)))
    obtain ⟨d1, d2⟩ := meet κ₂ (touch κ₂ b1 z b2 z1 (hF _ fun h => z2 (h ▸ b2)))
    exact H.no_tri k1 a1 b1 c1.symm d1.symm n c2 d2 ⟨z, mem_inter.2 ⟨a2, b2⟩⟩
  · -- two full cells
    obtain ⟨κ, κ', hne, hκ⟩ := card_eq_two.1 h
    obtain ⟨k1, k2⟩ := mF.1 (by rw [hκ]; simp : κ ∈ 𝓕)
    obtain ⟨l1, l2⟩ := mF.1 (by rw [hκ]; simp : κ' ∈ 𝓕)
    have i1 := H.inter_le k1 l1 hne
    have i2 := card_union_add_card_inter κ κ'
    rw [H.c4 κ k1, H.c4 κ' l1] at i2
    have i3 := card_le_card (union_subset k2 l2)
    have two : ∀ κ'' ∈ 𝓟, (κ'' ∩ A).card ≤ 2 ∧ (A.card = 7 → (κ'' ∩ A).card ≤ 1) := by
      intro κ'' hκ''
      obtain ⟨m1, m2, -⟩ := mP.1 hκ''
      have n1 : κ'' ≠ κ := fun h => m2 (h ▸ k2)
      have n2 : κ'' ≠ κ' := fun h => m2 (h ▸ l2)
      have j1 := H.inter_le m1 k1 n1
      have j2 := H.inter_le m1 l1 n2
      have j3 : κ'' ∩ A ⊆ (κ'' ∩ κ) ∪ (κ'' ∩ κ') ∪ (A \ (κ ∪ κ')) := by
        intro x hx
        simp only [mem_union, mem_inter, mem_sdiff] at hx ⊢
        tauto
      have j4 := (card_le_card j3).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      have j5 := card_sdiff_add_card_eq_card (union_subset k2 l2)
      by_cases hi : (κ ∩ κ').Nonempty
      · have j6 : (κ'' ∩ κ).card = 0 ∨ (κ'' ∩ κ').card = 0 := by
          by_contra h0
          push Not at h0
          exact H.no_tri k1 l1 m1 hne n1.symm n2.symm hi (by rw [inter_comm]; exact card_pos.1 (Nat.pos_of_ne_zero h0.1))
            (by rw [inter_comm]; exact card_pos.1 (Nat.pos_of_ne_zero h0.2))
        omega
      · rw [not_nonempty_iff_eq_empty] at hi
        rw [hi, card_empty] at i2
        omega
    have j1 : ∀ κ'' ∈ 𝓟, 2 * (κ'' ∩ A).card + (if A.card = 7 then 1 else 0) ≤ (κ'' ∩ A).card * (4 - (κ'' ∩ A).card) := by
      intro κ'' h
      obtain ⟨h1, h2⟩ := b3 κ'' h
      obtain ⟨h3, h4⟩ := two κ'' h
      generalize (κ'' ∩ A).card = x at *
      have : x ≤ 2 := h3
      split_ifs with h6
      · have := h4 h6
        interval_cases x; norm_num
      · interval_cases x <;> norm_num
    have j2 := (sum_le_sum j1).trans e2
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at j2
    split_ifs at j2 with h6
    · have : 0 < 𝓟.card := by
        by_contra h0
        rw [card_eq_zero.1 (Nat.le_zero.1 (not_lt.1 h0)), sum_empty] at e1
        omega
      omega
    · omega
  · obtain ⟨κ₁, κ₂, κ₃, k1, k2, k3, n1, n2, n3⟩ := two_lt_card_iff.1 h
    rw [mF] at k1 k2 k3
    have a1 := H.inter_le k1.1 k2.1 n1
    have a2 := H.inter_le k1.1 k3.1 n2
    have a3 := H.inter_le k2.1 k3.1 n3
    have b1 := card_union_add_card_inter κ₁ κ₂
    have b2 := card_union_add_card_inter (κ₁ ∪ κ₂) κ₃
    rw [union_inter_distrib_right] at b2
    have b3 := card_union_le (κ₁ ∩ κ₃) (κ₂ ∩ κ₃)
    have b4 := card_le_card (union_subset (union_subset k1.2 k2.2) k3.2)
    have := H.c4 _ k1.1
    have := H.c4 _ k2.1
    have := H.c4 _ k3.1
    omega

end

end ReflCellsSmall
