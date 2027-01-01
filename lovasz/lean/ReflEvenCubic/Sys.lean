import ReflCubic.Sys4

/-! Regions for `m ≥ 15` lines at a point, `m` even or odd. If a set `Y` leaves at least half as many regions as it has points,
up to one, then all regions are points, up to one region with two points, and the number of lines inside `Y` is small. A point of
`Y` with few neighbours outside `Y` is on many lines inside `Y`. -/

namespace ReflEvenCubic

universe u

set_option linter.unusedSectionVars false

open Finset HardCase ReflMap ReflCubic
open Classical

variable {P V T : Type u} [Fintype P] [Fintype V] [Fintype T] {tr : T → Finset P} {m : ℕ}

/-- **Regions, in general.** -/
theorem regions (H : Map tr m) (hm : 15 ≤ m)
    (cut6 : ∀ A : Finset P, 6 ≤ A.card → 6 ≤ Aᶜ.card → 4 * m ≤ (crs tr A).card)
    {ι : Type*} {Y : Finset P} (I : Finset ι) (A : ι → Finset P)
    (hA : ∀ i ∈ I, Reg tr Y (A i)) (hd : ∀ i ∈ I, Disjoint (A i) Y) (h0 : ∀ i ∈ I, (A i).Nonempty)
    (hdd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) (h2 : 2 ≤ I.card) (hY : Y.card ≤ 2 * I.card + 2) :
    m ≤ Y.card ∧ 2 * m * I.card + 3 * (ins tr Y).card ≤ m * Y.card ∧
      ((∀ i ∈ I, (A i).card = 1) ∨ Y.card = 2 * I.card + 2 ∧ 3 * (ins tr Y).card ≤ 6 ∧
        ∃ i ∈ I, (A i).card = 2 ∧ ∀ j ∈ I, j ≠ i → (A j).card = 1) := by
  have hT := H.tough_sum I A hA hd hdd
  have hw : ∀ i ∈ I, (A i).card = 1 ∧ 2 * m ≤ (crs tr (A i)).card + (one tr (A i)).card ∨
      (A i).card = 2 ∧ 4 * m ≤ (crs tr (A i)).card + (one tr (A i)).card + 6 ∨
      4 * m + 1 ≤ (crs tr (A i)).card + (one tr (A i)).card := by
    intro i hi
    obtain ⟨j, hj, hji⟩ := exists_mem_ne (by omega : 1 < I.card) i
    obtain ⟨z, hz⟩ := h0 j hj
    exact H.weight4 hm cut6 (hA i hi) (hd i hi) (h0 i hi) (disjoint_left.1 (hdd j hj i hi hji) hz)
      (disjoint_left.1 (hd j hj) hz)
  have hw2 : ∀ i ∈ I, 2 * m ≤ (crs tr (A i)).card + (one tr (A i)).card := fun i hi => by
    rcases hw i hi with h | h | h <;> omega
  have hs : 2 * m * I.card + 3 * (ins tr Y).card ≤ m * Y.card := by
    refine le_trans (Nat.add_le_add_right ?_ _) hT
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ hw2
  have hY' : m * Y.card ≤ 2 * m * I.card + 2 * m := by
    calc _ ≤ m * (2 * I.card + 2) := Nat.mul_le_mul_left m hY
      _ = _ := by ring
  have hY1 : Y.card ≤ 2 * I.card + 1 → m * Y.card ≤ 2 * m * I.card + m := fun h => by
    calc _ ≤ m * (2 * I.card + 1) := Nat.mul_le_mul_left m h
      _ = _ := by ring
  -- one region
  have one1 : ∀ i ∈ I, (crs tr (A i)).card + (one tr (A i)).card + 2 * m * (I.card - 1) + 3 * (ins tr Y).card ≤
      m * Y.card := by
    intro i hi
    rw [← add_sum_erase _ _ hi] at hT
    have : 2 * m * (I.card - 1) ≤ ∑ j ∈ I.erase i, ((crs tr (A j)).card + (one tr (A j)).card) := by
      rw [← card_erase_of_mem hi, mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => hw2 j (mem_of_mem_erase hj)
    omega
  have e1 : 2 * m * I.card = 2 * m * (I.card - 1) + 2 * m := by
    conv_lhs => rw [show I.card = (I.card - 1) + 1 by omega]
    ring
  have c12 : ∀ i ∈ I, (A i).card = 1 ∨ (A i).card = 2 ∧ 3 * (ins tr Y).card ≤ 6 ∧ Y.card = 2 * I.card + 2 := by
    intro i hi
    have := one1 i hi
    rcases hw i hi with h | h | h
    · exact Or.inl h.1
    · refine Or.inr ⟨h.1, by omega, ?_⟩
      by_contra h'
      have := hY1 (by omega)
      omega
    · omega
  -- not two regions with two points
  have two2 : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (A i).card = 1 ∨ (A j).card = 1 := by
    intro i hi j hj hij
    by_contra hno
    push Not at hno
    have a1 : 4 * m ≤ (crs tr (A i)).card + (one tr (A i)).card + 6 := by
      rcases hw i hi with h | h | h
      exacts [absurd h.1 hno.1, h.2, by omega]
    have a2 : 4 * m ≤ (crs tr (A j)).card + (one tr (A j)).card + 6 := by
      rcases hw j hj with h | h | h
      exacts [absurd h.1 hno.2, h.2, by omega]
    have hj' : j ∈ I.erase i := mem_erase.2 ⟨hij.symm, hj⟩
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj'] at hT
    have h3 : 2 * m * (I.card - 2) ≤ ∑ j ∈ (I.erase i).erase j, ((crs tr (A j)).card + (one tr (A j)).card) := by
      have : ((I.erase i).erase j).card = I.card - 2 := by
        rw [card_erase_of_mem hj', card_erase_of_mem hi]; omega
      rw [← this, mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun j hj => hw2 j (mem_of_mem_erase (mem_of_mem_erase hj))
    have e2 : 2 * m * I.card = 2 * m * (I.card - 2) + 4 * m := by
      conv_lhs => rw [show I.card = (I.card - 2) + 2 by omega]
      ring
    omega
  have hmY : m ≤ Y.card := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < I.card)
    have : ∃ i ∈ I, (A i).card = 1 := by
      rcases two2 i hi j hj hij with h | h
      exacts [⟨i, hi, h⟩, ⟨j, hj, h⟩]
    obtain ⟨i, hi, h⟩ := this
    obtain ⟨x, hx⟩ := card_eq_one.1 h
    exact H.single_nbs (hx ▸ hA i hi)
  refine ⟨hmY, hs, ?_⟩
  by_cases h : ∀ i ∈ I, (A i).card = 1
  · exact Or.inl h
  push Not at h
  obtain ⟨i, hi, h1⟩ := h
  obtain ⟨h3, h4, h5⟩ := (c12 i hi).resolve_left h1
  exact Or.inr ⟨h5, h4, i, hi, h3, fun j hj hji => (two2 j hj i hi hji).resolve_right h1⟩

/-- **A point of `Y`** is on at least `m - 2x` lines inside `Y`, if it has `x` neighbours outside `Y`. -/
lemma ins_ge (H : Map tr m) {Y : Finset P} {p : P} (hp : p ∈ Y) : m ≤ (ins tr Y).card + 2 * (nbs tr p \ Y).card := by
  have h2 := H.sum_nbs p Yᶜ (by simpa using hp)
  have h3 : nbs tr p ∩ Yᶜ = nbs tr p \ Y := by ext; simp
  rw [h3] at h2
  rw [← h2, ← H.deg p]
  have h4 : ((At tr p).filter fun t => ¬ tr t ⊆ Y).card ≤ ∑ t ∈ At tr p, (tr t ∩ Yᶜ).card := by
    rw [card_filter]
    refine sum_le_sum fun t _ => ?_
    split_ifs with h
    · exact Nat.zero_le _
    · obtain ⟨q, hq, hq'⟩ := not_subset.1 h
      exact card_pos.2 ⟨q, mem_inter.2 ⟨hq, mem_compl.2 hq'⟩⟩
  have h5 := card_filter_add_card_filter_not (s := At tr p) fun t => tr t ⊆ Y
  have h6 : ((At tr p).filter fun t => tr t ⊆ Y).card ≤ (ins tr Y).card :=
    card_le_card fun t ht => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ht).2⟩
  omega

/-- **The numbers.** `y` points in `Y`, `c` regions, `k < c` bags, `Cn` points on the curve, `M` points in bands, `I` lines inside
`Y`, `x` neighbours outside `Y` of a point of the curve, `d = 1` if a region has two points. -/
lemma numbers {m κ v y c k t1 t3 Tb Cn M M' I x d : ℕ} (hm : 15 ≤ m) (hv : 3 * m ≤ v + 12) (hκ : 2 * κ + 2 ≤ m)
    (hk : k < c) (h3 : t3 ≤ Tb) (hT : Tb ≤ 2) (hC : Cn ≤ 4) (few : M + Tb + 4 ≤ 4 * κ) (hM : M' ≤ M)
    (e1 : y + t1 + 2 = 2 * k + t3 + Cn) (e2 : y ≤ Cn + M' + t1) (e3 : v ≤ y + c + d)
    (e4 : 2 * m * c + 3 * I ≤ m * y) (hx : x + 2 * κ + Cn ≤ m + 3 + 2 * d) (hI : m ≤ I + 2 * x)
    (hd : d = 0 ∨ d = 1 ∧ y = 2 * c + 2 ∧ 3 * I ≤ 6) : False := by
  have hc : 2 * c ≤ y := by
    have : m * (2 * c) ≤ m * y := by rw [show m * (2 * c) = 2 * m * c by ring]; omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hc
  have hj : j ≤ 2 := by omega
  have e5 : m * (2 * c + j) = 2 * m * c + m * j := by ring
  rw [e5] at e4
  interval_cases j <;> omega

end ReflEvenCubic
