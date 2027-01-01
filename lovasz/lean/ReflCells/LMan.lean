import ReflCells.LBlk

/-! Lines with two points in a set, and the chains around points next to a big part. -/

namespace ReflCells

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {P V Q : Type u} [Fintype P] [Fintype V] [Fintype Q]
variable {μ : ℕ} {𝓚 : Finset (Finset P)} {bag : P → V} {C M : Finset P} {π : V → Q} {𝓒 : Finset (Finset Q)}

lemma mantel_arith {y m q : ℕ} (h1 : 2 * q ≤ 2 * m) (h2 : 2 * (m * m) + 2 * y * q ≤ y * (y + 2) * m) (hy : 2 ≤ y) :
    2 * q ≤ y * y := by
  by_contra h
  push Not at h
  have h3 : y * y < 2 * m := by omega
  have h4 : 2 * y ≤ y * y := Nat.mul_le_mul_right y hy
  have h5 : y * (y * y) < y * (2 * q) := Nat.mul_lt_mul_of_pos_left h (by omega)
  zify at *
  nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ 2 * m - y * y) (by linarith : (0 : ℤ) ≤ m - y)]

/-- **Lines with two points in a set.** -/
lemma Tl.mantel (H : Tl μ 𝓚) (A : Finset P) (hA : 2 ≤ A.card) :
    2 * (𝓚.filter fun κ => (κ ∩ A).card = 2).card ≤ A.card * A.card := by
  set 𝓡 := 𝓚.filter fun κ => (κ ∩ A).card = 2 with h𝓡
  set N := nb3 𝓚 with hN
  have sy : ∀ p q, q ∈ N p → p ∈ N q := fun p q h => by
    obtain ⟨h1, κ, h2, h3, h4⟩ := mem_nb3.1 h
    exact mem_nb3.2 ⟨h1.symm, κ, h2, h4, h3⟩
  -- two points
  have two : ∀ p ∈ A, ∀ q ∈ N p ∩ A, (𝓡.filter fun κ => p ∈ κ ∧ q ∈ κ).card + ((N p ∩ A) ∩ (N q ∩ A)).card ≤ 2 := by
    intro p hp q hq
    obtain ⟨hq, hqA⟩ := mem_inter.1 hq
    have hpq := (mem_nb3.1 hq).1
    have h1 : (𝓡.filter fun κ => p ∈ κ ∧ q ∈ κ).card ≤ ((N p ∩ N q) \ A).card := by
      refine (card_le_card (t := ((N p ∩ N q) \ A).image fun z => ({p, q, z} : Finset P)) fun κ hκ => ?_).trans card_image_le
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hκ
      obtain ⟨h4, h5⟩ := mem_filter.1 h1
      have h6 : κ ∩ A = {p, q} := (eq_of_subset_of_card_le (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [mem_inter.2 ⟨h2, hp⟩, mem_inter.2 ⟨h3, hqA⟩]) (by rw [h5, card_pair hpq.symm])).symm
      have h7 := card_sdiff_add_card_inter κ A
      rw [H.c3 κ h4, h5] at h7
      obtain ⟨z, hz⟩ := card_eq_one.1 (by omega : (κ \ A).card = 1)
      have hz1 : z ∈ κ \ A := by rw [hz]; simp
      obtain ⟨z1, z2⟩ := mem_sdiff.1 hz1
      refine mem_image.2 ⟨z, mem_sdiff.2 ⟨mem_inter.2 ⟨mem_nb3.2 ⟨fun h => z2 (h ▸ hp), κ, h4, h2, z1⟩,
        mem_nb3.2 ⟨fun h => z2 (h ▸ hqA), κ, h4, h3, z1⟩⟩, z2⟩, ?_⟩
      rw [← sdiff_union_inter κ A, hz, h6]
      ext x; simp only [mem_insert, mem_singleton, mem_union]; tauto
    have h2 := card_sdiff_add_card_inter (N p ∩ N q) A
    have h3 : (N p ∩ A) ∩ (N q ∩ A) = (N p ∩ N q) ∩ A := by ext; simp only [mem_inter]; tauto
    rw [h3]
    have := H.com p q hq
    change (N p ∩ N q).card ≤ 2 at this
    omega
  set m := ∑ p ∈ A, (N p ∩ A).card with hm
  have h1 : 2 * 𝓡.card ≤ ∑ p ∈ A, ∑ q ∈ N p ∩ A, (𝓡.filter fun κ => p ∈ κ ∧ q ∈ κ).card := by
    have e1 : ∑ p ∈ A, ∑ q ∈ N p ∩ A, (𝓡.filter fun κ => p ∈ κ ∧ q ∈ κ).card =
        ∑ κ ∈ 𝓡, ∑ p ∈ A, ∑ q ∈ N p ∩ A, if p ∈ κ ∧ q ∈ κ then 1 else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => by rw [card_filter]
    rw [e1, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun κ hκ => ?_
    obtain ⟨h4, h5⟩ := mem_filter.1 hκ
    obtain ⟨x, y, hxy, e⟩ := card_eq_two.1 h5
    have hx : x ∈ κ ∩ A := by rw [e]; simp
    have hy : y ∈ κ ∩ A := by rw [e]; simp
    rw [mem_inter] at hx hy
    have nn : ∀ x y, x ≠ y → x ∈ κ ∧ x ∈ A → y ∈ κ ∧ y ∈ A → 1 ≤ ∑ q ∈ N x ∩ A, if x ∈ κ ∧ q ∈ κ then 1 else 0 := by
      intro x y hxy hx hy
      rw [← card_filter]
      exact card_pos.2 ⟨y, mem_filter.2 ⟨mem_inter.2 ⟨mem_nb3.2 ⟨hxy.symm, κ, h4, hx.1, hy.1⟩, hy.2⟩, hx.1, hy.1⟩⟩
    have a1 := nn x y hxy hx hy
    have a2 := nn y x hxy.symm hy hx
    have a3 : ∑ p ∈ ({x, y} : Finset P), ∑ q ∈ N p ∩ A, (if p ∈ κ ∧ q ∈ κ then 1 else 0) ≤
        ∑ p ∈ A, ∑ q ∈ N p ∩ A, if p ∈ κ ∧ q ∈ κ then 1 else 0 :=
      sum_le_sum_of_subset fun z hz => by
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hx.2, hy.2]
    rw [sum_pair hxy] at a3
    omega
  have h2 : 2 * 𝓡.card ≤ 2 * m := by
    refine h1.trans ?_
    rw [hm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun q hq => by have := two p hp q hq; omega
  have h3 : ∑ p ∈ A, ∑ q ∈ N p ∩ A, ((N p ∩ A).card + (N q ∩ A).card) + 2 * 𝓡.card ≤ (A.card + 2) * m := by
    refine (Nat.add_le_add_left h1 _).trans ?_
    rw [← sum_add_distrib, hm, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [← sum_add_distrib, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    have a1 := card_union_add_card_inter (N p ∩ A) (N q ∩ A)
    have a2 := card_le_card (union_subset (inter_subset_right : N p ∩ A ⊆ A) (inter_subset_right : N q ∩ A ⊆ A))
    have := two p hp q hq
    omega
  have h4 : ∑ p ∈ A, ∑ q ∈ N p ∩ A, (N q ∩ A).card = ∑ p ∈ A, ∑ q ∈ N p ∩ A, (N p ∩ A).card := by
    have e : ∀ g : P → P → ℕ, ∑ p ∈ A, ∑ q ∈ N p ∩ A, g p q = ∑ p ∈ A, ∑ q ∈ A, if q ∈ N p then g p q else 0 := by
      intro g
      refine sum_congr rfl fun p _ => ?_
      rw [inter_comm, ← filter_mem_eq_inter, sum_filter]
    rw [e, e, sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases h : q ∈ N p
    · rw [ite_eq_left h, ite_eq_left (sy _ _ h)]
    · rw [ite_eq_right h, ite_eq_right fun h' => h (sy _ _ h')]
  simp only [sum_add_distrib] at h3
  rw [h4] at h3
  simp only [sum_const, smul_eq_mul] at h3
  have h5 : m * m ≤ A.card * ∑ p ∈ A, (N p ∩ A).card * (N p ∩ A).card := by
    have h5 : ∑ p ∈ A, ∑ q ∈ A, 2 * ((N p ∩ A).card * (N q ∩ A).card) ≤
        ∑ p ∈ A, ∑ q ∈ A, ((N p ∩ A).card * (N p ∩ A).card + (N q ∩ A).card * (N q ∩ A).card) :=
      sum_le_sum fun p _ => sum_le_sum fun q _ => by nlinarith [two_mul_le_add_sq (N p ∩ A).card (N q ∩ A).card]
    simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← sum_mul] at h5
    rw [← hm] at h5
    have h6 : ∑ p ∈ A, A.card * ((N p ∩ A).card * (N p ∩ A).card) = ∑ p ∈ A, (N p ∩ A).card * (A.card * (N p ∩ A).card) :=
      sum_congr rfl fun p _ => by ring
    rw [← mul_sum] at h6
    have h7 : m * m = ∑ p ∈ A, (N p ∩ A).card * m := by rw [← sum_mul]
    omega
  refine mantel_arith (m := m) h2 ?_ hA
  generalize ∑ p ∈ A, (N p ∩ A).card * (N p ∩ A).card = z at *
  calc 2 * (m * m) + 2 * A.card * 𝓡.card ≤ 2 * (A.card * z) + 2 * A.card * 𝓡.card := by omega
    _ = A.card * (z + z + 2 * 𝓡.card) := by ring
    _ ≤ A.card * ((A.card + 2) * m) := Nat.mul_le_mul_left _ h3
    _ = _ := by ring

/-- Three points that are pairwise on lines are on a line. -/
lemma Tl.tri (H : Tl μ 𝓚) {x y z : P} (h1 : z ∈ nb3 𝓚 y) (h2 : x ∈ nb3 𝓚 y) (h3 : x ∈ nb3 𝓚 z) : ({x, y, z} : Finset P) ∈ 𝓚 := by
  obtain ⟨hzy, κ, k1, k2, k3⟩ := mem_nb3.1 h1
  have h4 := H.two κ k1 y k2 z k3 hzy.symm
  have hc := H.com y z h1
  have h5 : (𝓚.filter fun κ => y ∈ κ ∧ z ∈ κ) ⊆ (nb3 𝓚 y ∩ nb3 𝓚 z).image fun x => ({x, y, z} : Finset P) := by
    intro κ hκ
    obtain ⟨a1, a2, a3⟩ := mem_filter.1 hκ
    obtain ⟨w, hw⟩ : ((κ.erase y).erase z).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_erase.2 ⟨hzy, a3⟩), card_erase_of_mem a2, H.c3 κ a1]; norm_num
    obtain ⟨b1, hw⟩ := mem_erase.1 hw
    obtain ⟨b2, hw⟩ := mem_erase.1 hw
    refine mem_image.2 ⟨w, mem_inter.2 ⟨mem_nb3.2 ⟨b2, κ, a1, a2, hw⟩, mem_nb3.2 ⟨b1, κ, a1, a3, hw⟩⟩, ?_⟩
    refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    · rw [H.c3 κ a1, card_insert_of_notMem, card_pair hzy.symm]
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨b2, b1⟩
  have h6 := eq_of_subset_of_card_le h5 (by rw [h4]; exact card_image_le.trans hc)
  have h7 : ({x, y, z} : Finset P) ∈ (nb3 𝓚 y ∩ nb3 𝓚 z).image fun x => ({x, y, z} : Finset P) :=
    mem_image.2 ⟨x, mem_inter.2 ⟨h2, h3⟩, rfl⟩
  rw [← h6] at h7
  exact (mem_filter.1 h7).1

end ReflCells
