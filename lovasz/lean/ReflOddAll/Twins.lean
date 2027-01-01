import ReflMap.Inst

/-! If points on a common hexagon have few common neighbours, there are more than three times as many
points as neighbours of a point. -/

namespace ReflOddAll

set_option linter.unusedSectionVars false

open Finset
open Classical

universe u

section
variable {P T : Type u} [Fintype P] [Fintype T] {A : P → P → Prop} {N : P → Finset P} {m L : ℕ}
  (hN : ∀ p q, q ∈ N p ↔ A p q) (hs : ∀ p q, A p q → A q p) (hc : ∀ p, (N p).card = m)
  (hL : ∀ p q, A p q → (N p ∩ N q).card ≤ L) (hv : Fintype.card P ≤ 3 * m + 1)
include hN hs hc hL hv

/-- Two points that form a triangle with the same two points. -/
lemma twin {p x y z : P} (h1 : A p x) (h2 : A p y) (h3 : A p z) (h4 : A x y) (h5 : A y z) :
    (N x \ N z).card ≤ 5 * L + 1 := by
  have key : ∀ x, A p x → A x y → m ≤ (N x \ (N p ∪ N y)).card + 2 * L := fun x h1 h4 => by
    have e1 := card_sdiff_add_card_inter (N x) (N p ∪ N y)
    have e2 : (N x ∩ (N p ∪ N y)).card ≤ (N p ∩ N x).card + (N x ∩ N y).card := by
      rw [inter_union_distrib_left, inter_comm (N x) (N p)]; exact card_union_le _ _
    have := hL _ _ h1; have := hL _ _ h4; have := hc x
    omega
  have k1 := key x h1 h4
  have k2 := key z h3 (hs _ _ h5)
  have e1 := card_union_add_card_inter (N p) (N y)
  have e2 := hL _ _ h2
  have e3 := card_union_add_card_inter (N x \ (N p ∪ N y)) (N z \ (N p ∪ N y))
  have e4 : ((N x \ (N p ∪ N y)) ∪ (N z \ (N p ∪ N y))).card + (N p ∪ N y).card ≤ Fintype.card P := by
    rw [← card_union_of_disjoint]
    · exact card_le_univ _
    · rw [disjoint_left]; intro q hq hq'
      rcases mem_union.1 hq with h | h <;> exact (mem_sdiff.1 h).2 hq'
  have e5 : ((N x \ (N p ∪ N y)) ∩ (N z \ (N p ∪ N y))).card ≤ (N x ∩ N z).card :=
    card_le_card fun q hq => mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hq).1).1, (mem_sdiff.1 (mem_inter.1 hq).2).1⟩
  have e6 := card_sdiff_add_card_inter (N x) (N z)
  have := hc p; have := hc x; have := hc y
  omega

variable {p₀ : P} {x : ℕ → P} (h0 : ∀ j, A p₀ (x j)) (hx : ∀ j, A (x j) (x (j + 1)))
include h0 hx

lemma twins (j k : ℕ) : (N (x (2 * j)) \ N (x (2 * (j + k)))).card ≤ (5 * L + 1) * k ∧
    (N (x (2 * (j + k))) \ N (x (2 * j))).card ≤ (5 * L + 1) * k := by
  have tri : ∀ X Y Z : Finset P, (X \ Z).card ≤ (X \ Y).card + (Y \ Z).card := fun X Y Z => by
    refine (card_le_card fun q hq => ?_).trans (card_union_le _ _)
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hq
    by_cases h : q ∈ Y
    · exact mem_union_right _ (mem_sdiff.2 ⟨h, h2⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨h1, h⟩)
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (j + (k + 1)) = 2 * (j + k) + 1 + 1 := by ring
    have t1 := twin hN hs hc hL hv (h0 (2 * (j + k))) (h0 _) (h0 _) (hx _) (hx (2 * (j + k) + 1))
    have t2 := twin hN hs hc hL hv (h0 (2 * (j + k) + 1 + 1)) (h0 _) (h0 _) (hs _ _ (hx (2 * (j + k) + 1)))
      (hs _ _ (hx (2 * (j + k))))
    have e' : (5 * L + 1) * (k + 1) = (5 * L + 1) * k + (5 * L + 1) := by ring
    rw [e, e']
    have t3 := tri (N (x (2 * j))) (N (x (2 * (j + k)))) (N (x (2 * (j + k) + 1 + 1)))
    have t4 := tri (N (x (2 * (j + k) + 1 + 1))) (N (x (2 * (j + k)))) (N (x (2 * j)))
    omega

lemma sum_dist (L : ℕ) : ∑ j ∈ range (2 * L + 1), ((L - j) + (j - L)) = L * (L + 1) := by
  have h1 : ∀ n : ℕ, (∑ j ∈ range (n + 1), (n - j)) * 2 = n * (n + 1) := fun n => by
    have := Finset.sum_range_reflect (fun j => j) (n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [show ∑ j ∈ range (n + 1), (n - j) = ∑ j ∈ range (n + 1), (n + 1 - 1 - j) from rfl] at *
    rw [this, Finset.sum_range_id_mul_two]; simp [mul_comm]
  have h2 : ∑ j ∈ range (L + 1), ((L - j) + (j - L)) = ∑ j ∈ range (L + 1), (L - j) :=
    sum_congr rfl fun j hj => by have := mem_range.1 hj; omega
  have h3 : ∑ j ∈ range L, ((L - (L + 1 + j)) + (L + 1 + j - L)) = ∑ j ∈ range L, (j + 1) :=
    sum_congr rfl fun j _ => by omega
  have h4 : ∑ j ∈ range L, (j + 1) = ∑ j ∈ range (L + 1), j := by rw [Finset.sum_range_succ']; simp
  have h5 := Finset.sum_range_id_mul_two (L + 1)
  have h6 := h1 L
  rw [show 2 * L + 1 = L + 1 + L by ring, Finset.sum_range_add, h2, h3, h4]
  simp only [Nat.add_sub_cancel] at h5
  nlinarith

variable {tr : T → Finset P} (h3 : ∀ t, (tr t).card = 3)
  (h2 : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2)
  (hd : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (ht : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → A p q)
include h3 h2 hd ht

/-- **Too few points.** -/
theorem no_twins (hm : 11 * (L * L) + 206 * L + 270 ≤ m)
    (hi : (∀ j ≤ 2 * L, ∀ k ≤ 2 * L, x (2 * j) = x (2 * k) → j = k) ∨ ∃ h ≤ 2 * L, A (x (2 * h)) (x (2 * 0))) :
    False := by
  rcases hi with hi | ⟨h, hh, hA⟩
  swap
  · have t1 := (twins hN hs hc hL hv h0 hx 0 h).1
    rw [zero_add] at t1
    have e1 := card_sdiff_add_card_inter (N (x (2 * 0))) (N (x (2 * h)))
    have e2 := hL _ _ (hs _ _ hA)
    have e3 := hc (x (2 * 0))
    have := Nat.mul_le_mul_left (5 * L + 1) hh
    nlinarith
  set y := x (2 * L) with hy
  set S := (range (2 * L + 1)).erase L with hS
  have cS : S.card = 2 * L := by rw [hS, card_erase_of_mem (by simp; omega), card_range]; omega
  let B : T → ℕ → Prop := fun t j => ∃ q ∈ tr t, q ≠ y ∧ q ∉ N (x (2 * j))
  have b1 : ∀ t ∈ univ.filter (fun t => y ∈ tr t), L + 1 ≤ (S.filter fun j => B t j).card := by
    intro t hty
    by_contra hcon
    have hyt := (mem_filter.1 hty).2
    have e1 := card_filter_add_card_filter_not (s := S) fun j => B t j
    obtain ⟨q, w, hqw, e⟩ := card_eq_two.1 (show ((tr t).erase y).card = 2 by
      rw [card_erase_of_mem hyt, h3])
    have hq := mem_erase.1 (show q ∈ (tr t).erase y by rw [e]; simp)
    have hw := mem_erase.1 (show w ∈ (tr t).erase y by rw [e]; simp)
    have h4 := hL q w (ht t q hq.2 w hw.2 hqw)
    have h5 : (insert L (S.filter fun j => ¬ B t j)).image (fun j => x (2 * j)) ⊆ N q ∩ N w := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      rw [mem_inter, hN, hN]
      rcases mem_insert.1 hj with rfl | hj
      · exact ⟨ht t q hq.2 _ hyt hq.1, ht t w hw.2 _ hyt hw.1⟩
      · have h6 := (mem_filter.1 hj).2
        simp only [B] at h6; push Not at h6
        exact ⟨hs _ _ ((hN _ _).1 (h6 q hq.2 hq.1)), hs _ _ ((hN _ _).1 (h6 w hw.2 hw.1))⟩
    have h6 := card_le_card h5
    rw [card_image_of_injOn, card_insert_of_notMem (by simp [hS])] at h6
    · omega
    · have hr : ∀ j ∈ insert L (S.filter fun j => ¬ B t j), j ≤ 2 * L := fun j hj => by
        rcases mem_insert.1 hj with rfl | hj
        · omega
        · have := mem_range.1 (mem_of_mem_erase (mem_filter.1 hj).1); omega
      exact fun j hj k hk h => hi j (hr j (mem_coe.1 hj)) k (hr k (mem_coe.1 hk)) h
  have b2 : ∀ j ∈ S, ((univ.filter fun t => y ∈ tr t).filter fun t => B t j).card ≤
      2 * ((5 * L + 1) * ((L - j) + (j - L))) := by
    intro j hj
    have h4 : (N y \ N (x (2 * j))).card ≤ (5 * L + 1) * ((L - j) + (j - L)) := by
      rcases le_total j L with h | h
      · have := (twins hN hs hc hL hv h0 hx j (L - j)).2
        rw [Nat.add_sub_cancel' h] at this
        rwa [Nat.sub_eq_zero_of_le h, add_zero]
      · have := (twins hN hs hc hL hv h0 hx L (j - L)).1
        rw [Nat.add_sub_cancel' h] at this
        rwa [Nat.sub_eq_zero_of_le h, zero_add]
    have h5 : ((univ.filter fun t => y ∈ tr t).filter fun t => B t j) ⊆
        (N y \ N (x (2 * j))).biUnion fun q => univ.filter fun t => y ∈ tr t ∧ q ∈ tr t := by
      intro t h
      obtain ⟨h1, q, hq, hne, h6⟩ := mem_filter.1 h
      have h1 := (mem_filter.1 h1).2
      exact mem_biUnion.2 ⟨q, mem_sdiff.2 ⟨(hN _ _).2 (ht t y h1 q hq hne.symm), h6⟩,
        mem_filter.2 ⟨mem_univ _, h1, hq⟩⟩
    have h6 := (card_le_card h5).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ 2 fun q hq => h2 y q fun h =>
      (by
        have h7 := (hN _ _).1 (mem_sdiff.1 hq).1
        have h8 := hL _ _ h7
        rw [← h, inter_self, hc] at h8
        omega)))
    rw [smul_eq_mul] at h6
    omega
  have h4 : m * (L + 1) ≤ ∑ t ∈ univ.filter (fun t => y ∈ tr t), (S.filter fun j => B t j).card := by
    rw [← hd y, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ b1
  have h5 : ∑ t ∈ univ.filter (fun t => y ∈ tr t), (S.filter fun j => B t j).card =
      ∑ j ∈ S, ((univ.filter fun t => y ∈ tr t).filter fun t => B t j).card := by
    simp only [card_filter]; exact sum_comm
  have h6 := sum_le_sum b2
  have h7 : ∑ j ∈ S, 2 * ((5 * L + 1) * ((L - j) + (j - L))) ≤ 2 * ((5 * L + 1) * (L * (L + 1))) := by
    rw [← sum_dist hN hs hc hL hv h0 hx L, mul_sum, mul_sum]
    exact sum_le_sum_of_subset (erase_subset _ _)
  have h8 : m * (L + 1) ≤ (10 * (L * L) + 2 * L) * (L + 1) := by
    refine (h4.trans (h5.le.trans (h6.trans h7))).trans (le_of_eq ?_); ring
  have := Nat.le_of_mul_le_mul_right h8 (Nat.succ_pos L)
  omega

end

end ReflOddAll

namespace ReflOddAll

set_option linter.unusedSectionVars false

open HardCase PathTheorem CoreLoop OddOrders ShortChains Finset
open Reflection (Fl)
open ReflMap (mem_hx nb_symm nb_shift At)
open TheoremD hiding Good Good.const Good.connected
open Dense (ColCommon)
open ManyNeighbours (trh mem_trh trh_hx deg_hx Hx)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G} {χ : G →* ℤˣ} {r : G} {n : ℕ}

/-- **The number of points.** -/
theorem many_points [Fintype G] (H : Pts a b c D) (I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (E : Fl a b c D χ r n) {L : ℕ} (hL : ColCommon a D L) (ho : Odd (orderOf (c * b)))
    (hm : 11 * (L * L) + 206 * L + 270 ≤ orderOf (c * b)) :
    3 * orderOf (c * b) + 2 ≤ Nat.card (G ⧸ D) := by
  by_contra hcon
  rw [Nat.card_eq_fintype_card] at hcon
  let N : G ⧸ D → Finset (G ⧸ D) := fun p => univ.filter fun q => Nb a D p q
  have hN : ∀ p q, q ∈ N p ↔ Nb a D p q := fun p q => by simp [N]
  have rot : ∀ z : ℤ, a * (c * b) ^ z * a ∈ D → (c * b) ^ z = 1 := fun z h => E.rot H xa xb xc z h
  have hc : ∀ p, (N p).card = orderOf (c * b) := by
    intro p
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    refine le_antisymm (ReflDense.nbs_card H E u) ?_
    rw [← card_range (orderOf (c * b)), ← card_image_of_injOn (s := range (orderOf (c * b)))
      (f := fun j => ((u * (c * b) ^ j * a : G) : G ⧸ D))]
    · refine card_le_card fun q hq => ?_
      obtain ⟨j, -, rfl⟩ := mem_image.1 hq
      exact (hN _ _).2 ⟨u * (c * b) ^ j, p_pow H _ _, rfl⟩
    · intro j hj l hl h
      have h1 := QuotientGroup.eq.1 h
      have h2 : a * (c * b) ^ (-(j : ℤ) + l) * a ∈ D := by
        convert h1 using 1
        rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, mul_assoc, inv_mul_cancel_left]
      have h3 := rot _ h2
      rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast, inv_mul_eq_one] at h3
      exact pow_injOn_Iio_orderOf (by simpa using hj) (by simpa using hl) h3
  let x : ℕ → G ⧸ D := fun j => (((c * b) ^ (n * j) * a : G) : G ⧸ D)
  have h0 : ∀ j, Nb a D ((1 : G) : G ⧸ D) (x j) := fun j =>
    ⟨(c * b) ^ (n * j), by have := p_pow H 1 (n * j); rwa [one_mul] at this, rfl⟩
  have hx : ∀ j, Nb a D (x j) (x (j + 1)) := by
    intro j
    have h1 := nb_shift H xb xc E 1 (n * j)
    simp only [one_mul] at h1
    refine nb_symm H ⟨(c * b) ^ (n * (j + 1)) * a * b, H.pb _, ?_⟩
    have h2 : (x j : G ⧸ D) = (((c * b) ^ (n * j + n) * b * a : G) : G ⧸ D) := h1.symm
    rw [h2, show (c * b) ^ (n * (j + 1)) * a * b * a = (c * b) ^ (n * j + n) * b * a * b by
      rw [mul_add, mul_one]; simp only [mul_assoc]; congr 1; simpa only [mul_assoc] using H.braid]
    exact H.pb _
  have hi : (∀ j ≤ 2 * L, ∀ k ≤ 2 * L, x (2 * j) = x (2 * k) → j = k) ∨
      ∃ h ≤ 2 * L, Nb a D (x (2 * h)) (x (2 * 0)) := by
    have or : Odd (orderOf ((c * b) ^ n)) := ho.of_dvd_nat (orderOf_pow_dvd n)
    obtain ⟨h, hh⟩ := or
    have key : ∀ j k, j < k → x (2 * j) = x (2 * k) → 2 * h + 1 ∣ k - j := by
      intro j k hjk e
      have h1 := QuotientGroup.eq.1 e
      have h2 : a * (c * b) ^ (-((n * (2 * j) : ℕ) : ℤ) + ((n * (2 * k) : ℕ) : ℤ)) * a ∈ D := by
        convert h1 using 1
        rw [zpow_add, zpow_neg, zpow_natCast, zpow_natCast]
        simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, mul_assoc]
      have h3 := rot _ h2
      have e1 : (-((n * (2 * j) : ℕ) : ℤ) + ((n * (2 * k) : ℕ) : ℤ)) = ((n * (2 * (k - j)) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hjk.le]; ring
      rw [e1, zpow_natCast, pow_mul] at h3
      have h4 := orderOf_dvd_of_pow_eq_one h3
      rw [hh] at h4
      exact (Nat.Coprime.dvd_mul_left (by simp)).1 h4
    by_cases h2L : 2 * L < 2 * h + 1
    · left
      have nl : ∀ j ≤ 2 * L, ∀ k ≤ 2 * L, x (2 * j) = x (2 * k) → ¬ j < k := by
        intro j _ k hk e hjk
        have := Nat.le_of_dvd (by omega) (key j k hjk e); omega
      intro j hj k hk e
      have := nl j hj k hk e
      have := nl k hk j hj e.symm
      omega
    · right
      refine ⟨h, by omega, ?_⟩
      have h1 := hx (2 * h)
      have h2 : x (2 * h + 1) = x (2 * 0) := by
        simp only [x]
        rw [pow_mul, ← hh, pow_orderOf_eq_one]; simp
      rwa [h2] at h1
  refine no_twins (A := Nb a D) (tr := trh a b D) hN (fun p q h => nb_symm H h) hc (L := L) (fun p q h => ?_)
    (by omega) h0 hx (ReflDense.geoL H xb xc E).card3 (fun p q h => ReflDense.two_lines H E h)
    (fun p => by rw [← deg_hx H xb xc p]) (fun t p hp q hq h => nb_of_on H h (mem_trh.1 hp) (mem_trh.1 hq)) hm hi
  have h1 := hL p q h
  rw [Set.ncard_eq_toFinset_card'] at h1
  refine le_trans (card_le_card fun s hs => ?_) h1
  obtain ⟨h2, h3⟩ := mem_inter.1 hs
  rw [Set.mem_toFinset]; exact ⟨(hN _ _).1 h2, (hN _ _).1 h3⟩

end ReflOddAll
