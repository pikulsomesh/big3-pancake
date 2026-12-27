import Sparse.Bad
import PathTheorem.Contract

/-! The end of the count of `SPARSE.md` (section 8): the free hexagons contain a tree that joins all
bags. -/

namespace Sparse

universe u

set_option linter.unusedSectionVars false

open Finset HardCase
open Classical

variable {V T : Type u} [Fintype V] [Fintype T] {τ : T → Finset V} {w : V → ℕ} {Z : Finset V}
  {m v : ℕ}

/-- the bags that are neither special nor in `A` -/
noncomputable def rest (Z A : Finset V) : Finset V := univ.filter fun x => x ∉ A ∧ x ∉ Z

lemma phi_rest {A : Finset V} (hA : ∀ x ∈ A, x ∉ Z) : phi τ Z (rest Z A) = phi τ Z A := by
  rw [phi, phi]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_comm]
  congr 2
  · refine filter_congr fun x _ => ?_
    simp only [rest, mem_filter, mem_univ, true_and, not_and, not_not]
    exact ⟨fun h => by by_contra h'; exact h.2 (h.1 h'), fun h => ⟨fun h' => absurd h h', hA x h⟩⟩
  · refine filter_congr fun x _ => ?_
    simp only [rest, mem_filter, mem_univ, true_and]

section
variable (H : SysS τ w Z m v)
include H

lemma phi_small {B : Finset V} (hB : ∀ x ∈ B, x ∉ Z) :
    B.card * (6 * (2 * m - 4)) ≤ phi τ Z B + B.card * ((B.card - 1) * 6) := by
  -- the pairs at one bag
  have key : ∀ x ∈ B, 6 * (2 * m - 4) ≤ (∑ t, if x ∈ τ t then ((τ t).filter fun y => y ∉ B ∧ y ∉ Z).card else 0) +
      (B.card - 1) * 6 := by
    intro x hx
    have h1 := H.nb x (hB x hx)
    have h2 : 2 * dg τ x ≤ (∑ t, if x ∈ τ t then ((τ t).filter fun y => y ∉ B ∧ y ∉ Z).card else 0) +
        cz τ Z x + ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card := by
      have e : ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card =
          ∑ t, ((B.erase x).filter fun y => x ∈ τ t ∧ y ∈ τ t).card := by
        simp only [card_filter]; exact sum_comm
      rw [e, dg, cz, card_filter _ univ, card_filter _ univ, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun t _ => ?_
      by_cases hxt : x ∈ τ t
      swap
      · simp [hxt]
      simp only [hxt, ite_true, true_and, mul_one]
      have h3 : (τ t).erase x ⊆ ((τ t).filter fun y => y ∉ B ∧ y ∉ Z) ∪ ((τ t).filter fun y => y ∈ Z) ∪
          (B.erase x).filter fun y => y ∈ τ t := by
        intro y hy
        obtain ⟨h4, h5⟩ := mem_erase.1 hy
        by_cases h6 : y ∈ B
        · exact mem_union_right _ (mem_filter.2 ⟨mem_erase.2 ⟨h4, h6⟩, h5⟩)
        by_cases h7 : y ∈ Z
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨h5, h7⟩))
        · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨h5, h6, h7⟩))
      have h4 := (card_le_card h3).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [card_erase_of_mem hxt, H.card3] at h4
      have h5 : ((τ t).filter fun y => y ∈ Z).card ≤ if ∃ z ∈ τ t, z ∈ Z then 1 else 0 := by
        split_ifs with h
        · rw [card_le_one]
          intro y hy z hz
          exact H.Z1 t y (mem_filter.1 hy).1 z (mem_filter.1 hz).1 (mem_filter.1 hy).2 (mem_filter.1 hz).2
        · rw [filter_eq_empty_iff.2 fun y hy hh => h ⟨y, hy, hh⟩]; simp
      omega
    have h3 : ∑ y ∈ B.erase x, (univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ (B.card - 1) * 6 := by
      rw [← card_erase_of_mem hx, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun y hy =>
        H.cod x y (hB x hx) (hB y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm
    omega
  have h1 := card_nsmul_le_sum _ _ _ key
  rw [smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, sum_comm] at h1
  refine h1.trans (Nat.add_le_add_right (sum_le_sum fun t _ => ?_) _)
  rw [← sum_filter, sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ (card_le_card fun x hx => ?_)
  obtain ⟨h2, h3⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨h3, h2⟩

lemma card_le_w (B : Finset V) : B.card ≤ ∑ x ∈ B, w x := by
  rw [card_eq_sum_ones]; exact sum_le_sum fun x _ => by rcases H.w12 x with h | h <;> omega

variable (N : Normal τ)

/-- the special bags in different parts -/
lemma sum_dl : ∑ Y : N.P, dl N Z Y = ((univ.filter fun Y : N.P => (Fz N Z Y).card = 1).card : ℚ) := by
  rw [card_filter]; push_cast; rfl

/-- A bag of `A` in a triple with `z ∉ A` whose other bags are in `A`: the part of `z` belongs to the
block. -/
lemma belongs {B : Finset N.P} (hB : B ∈ big N) {t : T} {z : V} (hz : z ∈ τ t) (hzA : z ∉ AA N Z B)
    (h : ∀ x ∈ τ t, x ≠ z → x ∈ AA N Z B) : In3 N B t := by
  have h2 : ((τ t).erase z).card = 2 := by rw [card_erase_of_mem hz, H.card3]
  obtain ⟨x, y, hxy, he⟩ := card_eq_two.1 h2
  obtain ⟨x1, x2⟩ := mem_erase.1 (show x ∈ (τ t).erase z by rw [he]; simp)
  obtain ⟨y1, y2⟩ := mem_erase.1 (show y ∈ (τ t).erase z by rw [he]; simp)
  have hx := h x x2 x1
  have hy := h y y2 y1
  have sx := (mem_filter.1 hx).2.2.1
  have sy := (mem_filter.1 hy).2.2.1
  refine in3 N H.card3 hB x2 hx ?_
  have h3 : 2 < (im N t).card := two_lt_card.2 ⟨_, mem_image_of_mem _ x2, _, mem_image_of_mem _ y2, _,
    mem_image_of_mem _ hz, fun h => hxy (one_inj N sx h.symm).symm, fun h => hzA (one_inj N sx h.symm ▸ hx),
    fun h => hzA (one_inj N sy h.symm ▸ hy)⟩
  have h4 : (im N t).card ≤ 3 := card_image_le.trans (H.card3 t).le
  omega

include N in
/-- **There is no normal form.** -/
theorem no_normal : False := by
  have hm := (m1 H).2
  have hm' := H.hm
  set I : Finset N.P → ℚ := fun B => ∑ Y ∈ B, pay N Z m B Y with hI
  have hI0 : ∀ B ∈ big N, 0 ≤ I B := fun B hB => sum_nonneg fun Y hY => pay_nonneg H N hB hY
  set σ := (univ.filter fun Y : N.P => (Fz N Z Y).card = 1).card with hσ
  have hσ2 : σ ≤ 2 := by
    refine le_trans ?_ H.Z2
    refine (card_le_card (t := Z.image N.π) fun Y hY => ?_).trans card_image_le
    obtain ⟨z, hz⟩ := card_pos.1 (show 0 < (Fz N Z Y).card by rw [(mem_filter.1 hY).2]; omega)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hz
    exact mem_image.2 ⟨z, h2, h1⟩
  have hdef : ∀ B ∈ big N, (B.card : ℚ) - wt B.card ≤ 2 := by
    intro B hB
    have hB3 := (mem_filter.1 hB).2
    have : B.card ≤ wt B.card + 2 := by unfold wt; omega
    have : (B.card : ℚ) ≤ wt B.card + 2 := by exact_mod_cast this
    linarith
  -- (7)
  have h7 : 6 * ((m : ℚ) - 1) * (3 - σ) ≤ ∑ B ∈ big N, (6 * (m - 1) * ((B.card : ℚ) - wt B.card) - I B) := by
    have e1 : ∑ B ∈ big N, I B = ∑ Y : N.P, ∑ B ∈ (big N).filter (fun B => Y ∈ B), pay N Z m B Y := by
      refine sum_comm' fun B Y => ?_
      simp only [mem_filter, mem_univ, and_true]
    have e2 : ∑ B ∈ big N, (B.card : ℚ) = ∑ Y : N.P, (rr N Y : ℚ) := by
      have : ∑ B ∈ big N, B.card = ∑ Y : N.P, rr N Y := by
        simp only [rr, card_eq_sum_ones]
        refine sum_comm' fun B Y => ?_
        simp only [mem_filter, mem_univ, and_true]
      exact_mod_cast this
    have e3 : (∑ Y : N.P, (sz N Y : ℚ)) = Fintype.card V := by exact_mod_cast sum_sz N
    have e4 : (∑ Y : N.P, (cL N Y : ℚ)) ≤ ∑ Y : N.P, (cQ N Y : ℚ) := by exact_mod_cast sum_l_le H.card3 N
    have e5 : (Fintype.card V : ℚ) + 3 + ∑ B ∈ big N, (wt B.card : ℚ) ≤ 2 * Fintype.card N.P := by
      have : ∑ B ∈ big N, wt B.card ≤ ∑ B ∈ N.𝓑, wt B.card := sum_le_sum_of_subset (filter_subset _ _)
      have h3 := N.count
      exact_mod_cast (by omega : Fintype.card V + 3 + ∑ B ∈ big N, wt B.card ≤ 2 * Fintype.card N.P)
    have e6 := sum_le_sum fun Y (_ : Y ∈ (univ : Finset N.P)) => part_pay H N Y
    rw [← e1] at e6
    have e7 : ∑ Y : N.P, (6 * ((m : ℚ) - 1) * ((sz N Y : ℚ) - 2 + rr N Y) + cL N Y - cQ N Y + 6 * (m - 1) * dl N Z Y) =
        6 * (m - 1) * (∑ Y : N.P, (sz N Y : ℚ) - 2 * Fintype.card N.P + ∑ Y : N.P, (rr N Y : ℚ)) +
          ∑ Y : N.P, (cL N Y : ℚ) - ∑ Y : N.P, (cQ N Y : ℚ) + 6 * (m - 1) * σ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_dl H N, sum_add_distrib,
        sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; ring
    rw [e7, e3, ← e2] at e6
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
    have := mul_le_mul_of_nonneg_left e5 (by linarith : (0 : ℚ) ≤ 6 * (m - 1))
    nlinarith
  -- bad blocks
  have bad : ∀ B ∈ big N, I B < 6 * (m - 1) * ((B.card : ℚ) - wt B.card) →
      phi τ Z (AA N Z B) < 6 * (16 * m - 8) ∧ v < 2 * ∑ x ∈ AA N Z B, w x := by
    intro B hB h
    have h1 : I B < 12 * ((m : ℚ) - 1) := by
      have := mul_le_mul_of_nonneg_left (hdef B hB) (by linarith : (0 : ℚ) ≤ 6 * (m - 1))
      linarith
    have h2 : phi τ Z (AA N Z B) < 6 * (16 * m - 8) := by
      obtain ⟨n, h3, h4⟩ := five H N hB
      change _ ≤ 8 * I B + _ at h3
      change _ ≤ I B at h4
      have h5 : n < 3 := by
        by_contra hn
        have : (3 : ℚ) ≤ n := by exact_mod_cast not_lt.1 hn
        nlinarith
      have h5' : (n : ℚ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      have h6 : (phi τ Z (AA N Z B) : ℚ) < ((6 * (16 * m - 8) : ℕ) : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; linarith
      exact_mod_cast h6
    refine ⟨h2, ?_⟩
    by_contra h3
    exact absurd (H.key _ (fun x hx => AA_Z N hx) ((six H N hB h).trans (card_le_w H _)) (not_lt.1 h3))
      (not_le.2 h2)
  -- there is one
  have hσ' : (σ : ℚ) ≤ 2 := by exact_mod_cast hσ2
  obtain ⟨B, hB, hbad⟩ : ∃ B ∈ big N, I B < 6 * (m - 1) * ((B.card : ℚ) - wt B.card) := by
    by_contra h
    push Not at h
    have : ∑ B ∈ big N, (6 * ((m : ℚ) - 1) * ((B.card : ℚ) - wt B.card) - I B) ≤ 0 :=
      sum_nonpos fun B hB => by linarith [h B hB]
    nlinarith
  have only : ∀ C ∈ big N, C ≠ B → 6 * ((m : ℚ) - 1) * ((C.card : ℚ) - wt C.card) - I C ≤ 0 := by
    intro C hC hne
    by_contra h
    have h1 := (bad B hB hbad).2
    have h2 := (bad C hC (by linarith)).2
    have h3 : Disjoint (AA N Z B) (AA N Z C) := disjoint_left.2 fun x hx hx' => hne
      (card_le_one.1 (mem_filter.1 hx).2.2.2.2.le C (mem_filter.2 ⟨hC, (mem_filter.1 hx').2.1⟩) B
        (mem_filter.2 ⟨hB, (mem_filter.1 hx).2.1⟩))
    have h4 : ∑ x ∈ AA N Z B, w x + ∑ x ∈ AA N Z C, w x ≤ v := by
      rw [← sum_union h3]
      refine (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩).trans H.tot
      rcases mem_union.1 hx with h | h <;> exact AA_Z N h
    omega
  have h8 : 6 * ((m : ℚ) - 1) * (3 - σ) ≤ 6 * (m - 1) * ((B.card : ℚ) - wt B.card) - I B := by
    refine h7.trans ?_
    rw [← add_sum_erase _ _ hB]
    have := sum_nonpos fun C hC => only C (mem_of_mem_erase hC) (ne_of_mem_erase hC)
    linarith
  have hI1 : I B ≤ 6 * (m - 1) * (σ - 1) := by
    have := mul_le_mul_of_nonneg_left (hdef B hB) (by linarith : (0 : ℚ) ≤ 6 * (m - 1))
    linarith
  -- the rest
  set A := AA N Z B with hA
  have hAZ : ∀ x ∈ A, x ∉ Z := fun x hx => AA_Z N hx
  set R := rest Z A with hR
  have hRZ : ∀ x ∈ R, x ∉ Z := fun x hx => (mem_filter.1 hx).2.2
  obtain ⟨b1, b2⟩ : phi τ Z A < 6 * (16 * m - 8) ∧ v < 2 * ∑ x ∈ A, w x := bad B hB hbad
  have hRm : R.card ≤ m - 5 := by
    have h1 : ∑ x ∈ A, w x + ∑ x ∈ R, w x ≤ v := by
      rw [← sum_union (disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2.1 hx)]
      refine (sum_le_sum_of_subset fun x hx => mem_filter.2 ⟨mem_univ _, ?_⟩).trans H.tot
      rcases mem_union.1 hx with h | h
      exacts [hAZ x h, hRZ x h]
    by_contra h
    have h2 := H.key R hRZ ((by omega : m - 4 ≤ R.card).trans (card_le_w H _)) (by omega)
    rw [hR, phi_rest hAZ] at h2
    omega
  have hRs := phi_small H hRZ
  rw [hR, phi_rest hAZ, ← hR] at hRs
  have mem3 : ∀ x, x ∉ Z → x ∉ R → x ∈ A := fun x h h' => by
    by_contra h''; exact h' (mem_filter.2 ⟨mem_univ _, h'', h⟩)
  have paysp : ∀ t : T, In3 N B t → ∀ z ∈ τ t, z ∈ Z → N.π z ∈ B ∧ 6 * ((m : ℚ) - 1) ≤ pay N Z m B (N.π z) := by
    intro t ht z hz hzZ
    refine ⟨ht.2 (mem_image_of_mem _ hz), ?_⟩
    have h1 := pay_large H N (B := B) (Or.inl ⟨z, hzZ, rfl⟩ : (∃ z' ∈ Z, N.π z' = N.π z) ∨ 3 ≤ sz N (N.π z))
    have : (0 : ℚ) ≤ tw N Z B (N.π z) := Nat.cast_nonneg _
    linarith
  obtain ⟨n, f1, f2⟩ := five H N hB
  change _ ≤ 8 * I B + _ at f1
  change _ ≤ I B at f2
  have hB0 := hI0 B hB
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2) with h | h | h <;> rw [h] at hI1 <;> push_cast at hI1
  · linarith
  · -- one special part
    have hI2 : I B = 0 := by linarith
    have hn : n = 0 := by
      by_contra hn
      have : (1 : ℚ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      nlinarith
    rw [hI2, hn] at f1
    have hphi : phi τ Z A = 0 := by
      have : (phi τ Z A : ℚ) ≤ 0 := by push_cast at f1; linarith
      exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
    have hR0 : R = ∅ := by
      rw [← card_eq_zero]
      by_contra h0
      rw [hphi, zero_add] at hRs
      have := Nat.le_of_mul_le_mul_left hRs (Nat.pos_of_ne_zero h0)
      omega
    obtain ⟨u, hu, -⟩ := H.ZU
    obtain ⟨t, ht⟩ := H.Zpos u hu
    have h3 := belongs H N hB ht (fun h => AA_Z N h hu) fun x hx hne =>
      mem3 x (fun h => hne (H.Z1 t x hx u ht h hu)) (by rw [hR0]; exact notMem_empty _)
    obtain ⟨p1, p2⟩ := paysp t h3 u ht hu
    have p3 : pay N Z m B (N.π u) ≤ I B := single_le_sum (f := fun Y => pay N Z m B Y)
      (fun Y hY => pay_nonneg H N hB hY) p1
    linarith
  · -- two special parts
    have hI2 : I B ≤ 6 * (m - 1) := by linarith
    have hn : n ≤ 1 := by
      by_contra hn
      have : (2 : ℚ) ≤ n := by exact_mod_cast not_le.1 hn
      nlinarith
    have hn' : (n : ℚ) ≤ 1 := by exact_mod_cast hn
    have hphi : phi τ Z A < 48 * m := by
      have : (phi τ Z A : ℚ) < 48 * m := by linarith
      exact_mod_cast this
    have hR4 : R.card ≤ 4 := by
      by_contra h0
      obtain ⟨r, hr⟩ : ∃ r, R.card = r + 5 := ⟨R.card - 5, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, m = r + 10 + q := ⟨m - (r + 10), by omega⟩
      rw [hr, show 2 * m - 4 = 2 * r + 2 * q + 16 by omega, show r + 5 - 1 = r + 4 by omega] at hRs
      have h1 : (r + 5) * (6 * (2 * r + 2 * q + 16)) = (r + 5) * ((r + 4) * 6) + 6 * ((r + 5) * (r + 2 * q + 12)) := by
        ring
      have h2 : 6 * ((r + 5) * (r + 2 * q + 12)) < 48 * (r + 10 + q) := by rw [← hq]; omega
      nlinarith
    obtain ⟨u, hu, hU⟩ := H.ZU
    obtain ⟨t, ht, ht'⟩ := hU R hRZ hR4
    have h3 := belongs H N hB ht (fun h => AA_Z N h hu) fun x hx hne =>
      mem3 x (fun h => hne (H.Z1 t x hx u ht h hu)) (ht' x hx)
    obtain ⟨p1, -⟩ := paysp t h3 u ht hu
    have p2 : pay N Z m B (N.π u) = 6 * (m - 1) + (tw N Z B (N.π u) : ℚ) / 4 := by
      rw [pay, ite_eq_left ⟨u, hu, rfl⟩]
    -- no other part that is not pure, and no payment for triples
    have h0 : (0 : ℚ) ≤ tw N Z B (N.π u) := Nat.cast_nonneg _
    have hsum := add_sum_erase _ (fun Y => pay N Z m B Y) p1
    have hoth : ∀ Y ∈ B, Y ≠ N.π u → pay N Z m B Y ≤ 0 := by
      intro Y hY hne
      have := single_le_sum (f := fun Y => pay N Z m B Y) (s := B.erase (N.π u))
        (fun Y hY => pay_nonneg H N hB (mem_of_mem_erase hY)) (mem_erase.2 ⟨hne, hY⟩)
      change _ = I B at hsum
      linarith
    have htw : tw N Z B (N.π u) = 0 := by
      have h4 : 0 ≤ ∑ Y ∈ B.erase (N.π u), pay N Z m B Y :=
        sum_nonneg fun Y hY => pay_nonneg H N hB (mem_of_mem_erase hY)
      change _ = I B at hsum
      have : (tw N Z B (N.π u) : ℚ) ≤ 0 := by linarith
      exact_mod_cast le_antisymm this h0
    have hR0 : R = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have hxZ := hRZ x hx
      have hxA : x ∉ A := (mem_filter.1 hx).2.1
      -- a triple at `x` with two bags of `A`
      obtain ⟨t, ht, ht'⟩ : ∃ t, x ∈ τ t ∧ ∀ y ∈ τ t, y ≠ x → y ∈ A := by
        by_contra hcon
        push Not at hcon
        have h4 : (univ.filter fun t => x ∈ τ t) ⊆ (univ.filter fun t => x ∈ τ t ∧ ∃ z ∈ τ t, z ∈ Z) ∪
            (R.erase x).biUnion fun y => univ.filter fun t => x ∈ τ t ∧ y ∈ τ t := by
          intro t ht
          have ht := (mem_filter.1 ht).2
          obtain ⟨y, hy, hyx, hyA⟩ := hcon t ht
          by_cases hyZ : y ∈ Z
          · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ht, y, hy, hyZ⟩)
          · exact mem_union_right _ (mem_biUnion.2 ⟨y, mem_erase.2 ⟨hyx, mem_filter.2 ⟨mem_univ _, hyA, hyZ⟩⟩,
              mem_filter.2 ⟨mem_univ _, ht, hy⟩⟩)
        have h5 := (card_le_card h4).trans (card_union_le _ _)
        have h6 : ((R.erase x).biUnion fun y => univ.filter fun t => x ∈ τ t ∧ y ∈ τ t).card ≤ (R.card - 1) * 6 := by
          rw [← card_erase_of_mem hx, ← smul_eq_mul]
          exact card_biUnion_le.trans (sum_le_card_nsmul _ _ _ fun y hy =>
            H.cod x y hxZ (hRZ y (mem_of_mem_erase hy)) (ne_of_mem_erase hy).symm)
        have h7 := H.deg_ge x hxZ
        have h8 : cz τ Z x ≤ 36 := by
          rcases H.w12 x with h | h
          · exact (H.codZ1 x hxZ h).trans (by omega)
          · exact H.codZ2 x hxZ h
        unfold cz at h8
        unfold dg at h7
        omega
      have h4 := belongs H N hB ht hxA ht'
      have h5 := h4.2 (mem_image_of_mem _ ht)
      have h6 : N.π x = N.π u := by
        by_contra hne
        have := pay_half H N hB h5 fun hp => hxA (mem_filter.2 ⟨mem_univ _, h5, hp⟩)
        have := hoth _ h5 hne
        linarith
      rw [tw, card_eq_zero, filter_eq_empty_iff] at htw
      exact htw (mem_univ t) ⟨h4, x, ht, h6, hxZ⟩
    -- the other special part
    obtain ⟨Y, hY, hYu⟩ : ∃ Y ∈ univ.filter (fun Y : N.P => (Fz N Z Y).card = 1), Y ≠ N.π u := by
      obtain ⟨Y, Y', hne, he⟩ := card_eq_two.1 (hσ.symm.trans h)
      by_cases h' : Y = N.π u
      · exact ⟨Y', by rw [he]; simp, fun h'' => hne (h'.trans h''.symm)⟩
      · exact ⟨Y, by rw [he]; simp, h'⟩
    obtain ⟨p, hp⟩ := card_pos.1 (show 0 < (Fz N Z Y).card by rw [(mem_filter.1 hY).2]; omega)
    obtain ⟨-, rfl, hpZ⟩ := mem_filter.1 hp
    obtain ⟨t, ht⟩ := H.Zpos p hpZ
    have h3 := belongs H N hB ht (fun h => AA_Z N h hpZ) fun x hx hne =>
      mem3 x (fun h => hne (H.Z1 t x hx p ht h hpZ)) (by rw [hR0]; exact notMem_empty _)
    obtain ⟨p1, p2⟩ := paysp t h3 p ht hpZ
    have := hoth _ p1 hYu
    linarith

omit N in
/-- **The tree.** -/
theorem SysS.exists_forest (hodd : Odd (Fintype.card V)) :
    ∃ S : Finset T, IsForest τ S ∧ 2 * S.card + 1 = Fintype.card V :=
  (forest_or_normal Graphic.graphicParity τ H.card3 hodd).resolve_right fun ⟨N⟩ => no_normal H N

end

end Sparse
