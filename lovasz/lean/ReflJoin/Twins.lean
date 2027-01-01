import ReflMap.Inst
import ReflJoin.Sumset

/-! If points on a common hexagon have few common neighbours, there are about three times as many points as
neighbours of a point. -/

namespace ReflJoin

set_option linter.unusedSectionVars false

open Finset
open Classical

universe u

section
variable {P T Z : Type u} [Fintype P] [Fintype T] [Group Z] [Fintype Z] {A : P → P → Prop} {N : P → Finset P}
  {m L : ℕ} (hN : ∀ p q, q ∈ N p ↔ A p q) (hs : ∀ p q, A p q → A q p) (hc : ∀ p, (N p).card = m)
  (hL : ∀ p q, A p q → (N p ∩ N q).card ≤ L) (hv : Fintype.card P + 9 ≤ 3 * m) (hmL : L < m)
include hN hs hc hL hv hmL

/-- Two points that form a triangle with the same two points. -/
lemma twin {p x y z : P} (h1 : A p x) (h2 : A p y) (h3 : A p z) (h4 : A x y) (h5 : A y z) :
    (N x \ N z).card + 11 ≤ 5 * L := by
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
  have hpy : p ≠ y := fun h => by
    have := hL _ _ h2
    rw [h, inter_self, hc] at this; omega
  have e5 : ((N x \ (N p ∪ N y)) ∩ (N z \ (N p ∪ N y))).card + 2 ≤ (N x ∩ N z).card := by
    rw [← card_pair hpy, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun q hq => mem_inter.2 ⟨(mem_sdiff.1 (mem_inter.1 hq).1).1,
        (mem_sdiff.1 (mem_inter.1 hq).2).1⟩) fun q hq => ?_)
      rw [mem_insert, mem_singleton] at hq
      rw [mem_inter, hN, hN]
      rcases hq with rfl | rfl
      exacts [⟨hs _ _ h1, hs _ _ h3⟩, ⟨h4, hs _ _ h5⟩]
    · refine disjoint_right.2 fun q hq hq' => (mem_sdiff.1 (mem_inter.1 hq').1).2 ?_
      rw [mem_insert, mem_singleton] at hq
      rw [mem_union, hN, hN]
      rcases hq with rfl | rfl
      exacts [Or.inr (hs _ _ h2), Or.inl h2]
  have e6 := card_sdiff_add_card_inter (N x) (N z)
  have := hc p; have := hc x; have := hc y
  omega

variable {p₀ : P} {x : Z → P} {S : Finset Z} (hS : S.card = L) (hinj : Function.Injective x)
  (ho : Odd (Fintype.card Z)) (hne : S.Nonempty) (h0 : ∀ z, A p₀ (x z))
  (hx : ∀ u w, A (x u) (x w) ↔ u⁻¹ * w ∈ S)
  {tr : T → Finset P} (h3 : ∀ t, (tr t).card = 3)
  (h2 : ∀ p q, p ≠ q → (univ.filter fun t => p ∈ tr t ∧ q ∈ tr t).card ≤ 2)
  (hd : ∀ p, (univ.filter fun t => p ∈ tr t).card = m) (ht : ∀ t, ∀ p ∈ tr t, ∀ q ∈ tr t, p ≠ q → A p q)
include hS hinj ho hne h0 hx h3 h2 hd ht

/-- **Too few points.** -/
theorem no_twins (h85 : 85 ≤ m) (hm : 30 * L ≤ m + 75) : False := by
  have hi : ∀ s ∈ S, s⁻¹ ∈ S := fun s h => by
    have h1 := hs _ _ ((hx 1 s).2 (by simpa using h))
    simpa using (hx _ _).1 h1
  have hL0 : 0 < L := hS ▸ card_pos.2 hne
  set y := x 1 with hy
  have tw : ∀ d ∈ SS S, (N y \ N (x d)).card + 11 ≤ 5 * L := by
    intro d h
    obtain ⟨t, ht, u, hu, rfl⟩ := mem_SS.1 h
    exact twin hN hs hc hL hv hmL (h0 1) (h0 t) (h0 _) ((hx _ _).2 (by simpa using ht))
      ((hx _ _).2 (by simpa using hu))
  have hd' : ∀ s ∈ S, s ∉ SS S := by
    intro s h h'
    have h1 := tw s h'
    have h4 := hL _ _ ((hx 1 s).2 (by simpa using h))
    have h5 := card_sdiff_add_card_inter (N y) (N (x s))
    rw [hc] at h5
    rw [← hy] at h4
    omega
  have hT := card_SS hi ho hne hd'
  have h1S : (1 : Z) ∈ SS S := by
    obtain ⟨s, h⟩ := hne
    exact mem_SS.2 ⟨s, h, _, hi s h, mul_inv_cancel s⟩
  set W := (SS S).erase 1 with hW
  have cW : W.card + 1 = (SS S).card := by rw [hW]; exact card_erase_add_one h1S
  let B : T → Z → Prop := fun t j => ∃ q ∈ tr t, q ≠ y ∧ q ∉ N (x j)
  have b1 : ∀ t ∈ univ.filter (fun t => y ∈ tr t), W.card + 1 ≤ (W.filter fun j => B t j).card + L := by
    intro t hty
    have hyt := (mem_filter.1 hty).2
    have e1 := card_filter_add_card_filter_not (s := W) fun j => B t j
    obtain ⟨q, w, hqw, e⟩ := card_eq_two.1 (show ((tr t).erase y).card = 2 by
      rw [card_erase_of_mem hyt, h3])
    have hq := mem_erase.1 (show q ∈ (tr t).erase y by rw [e]; simp)
    have hw := mem_erase.1 (show w ∈ (tr t).erase y by rw [e]; simp)
    have h4 := hL q w (ht t q hq.2 w hw.2 hqw)
    have h5 : (insert 1 (W.filter fun j => ¬ B t j)).image x ⊆ N q ∩ N w := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hz
      rw [mem_inter, hN, hN]
      rcases mem_insert.1 hj with rfl | hj
      · exact ⟨ht t q hq.2 _ hyt hq.1, ht t w hw.2 _ hyt hw.1⟩
      · have h6 := (mem_filter.1 hj).2
        simp only [B] at h6; push Not at h6
        exact ⟨hs _ _ ((hN _ _).1 (h6 q hq.2 hq.1)), hs _ _ ((hN _ _).1 (h6 w hw.2 hw.1))⟩
    have h6 := card_le_card h5
    rw [card_image_of_injective _ hinj, card_insert_of_notMem (by simp [hW])] at h6
    omega
  have b2 : ∀ j ∈ W, ((univ.filter fun t => y ∈ tr t).filter fun t => B t j).card + 22 ≤ 10 * L := by
    intro j hj
    have h4 := tw j (mem_of_mem_erase hj)
    have h5 : ((univ.filter fun t => y ∈ tr t).filter fun t => B t j) ⊆
        (N y \ N (x j)).biUnion fun q => univ.filter fun t => y ∈ tr t ∧ q ∈ tr t := by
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
  have h4 : m * (W.card + 1) ≤ ∑ t ∈ univ.filter (fun t => y ∈ tr t), ((W.filter fun j => B t j).card + L) := by
    rw [← hd y, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ b1
  rw [sum_add_distrib, sum_const, hd y, smul_eq_mul] at h4
  have h5 : ∑ t ∈ univ.filter (fun t => y ∈ tr t), (W.filter fun j => B t j).card =
      ∑ j ∈ W, ((univ.filter fun t => y ∈ tr t).filter fun t => B t j).card := by
    simp only [card_filter]; exact sum_comm
  have h6 : ∑ j ∈ W, (((univ.filter fun t => y ∈ tr t).filter fun t => B t j).card + 22) ≤ W.card * (10 * L) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ b2
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← h5] at h6
  rw [hS] at hT
  have h7 : 3 * L ≤ 2 * W.card + 2 := by omega
  generalize W.card = w at *
  have k1 : (m : ℤ) * (w + 1) + w * 22 ≤ w * (10 * L) + m * L := by exact_mod_cast (by linarith)
  have k2 : (3 : ℤ) * L ≤ 2 * w + 2 := by exact_mod_cast h7
  have k3 : (30 : ℤ) * L ≤ m + 75 := by exact_mod_cast hm
  have k4 : (85 : ℤ) ≤ m := by exact_mod_cast h85
  have k5 : (1 : ℤ) ≤ L := by exact_mod_cast hL0
  -- the worst case is `2w = 3L - 2`
  have k6 : 0 ≤ (2 * (w : ℤ) + 2 - 3 * L) * (m + 22 - 10 * L) := mul_nonneg (by linarith) (by linarith)
  have k7 : (m : ℤ) * L ≤ 30 * L * L - 86 * L + 44 := by nlinarith
  rcases le_or_gt L 4 with h | h
  · interval_cases L <;> norm_num at k7 <;> omega
  · have k8 : (5 : ℤ) ≤ L := by exact_mod_cast h
    nlinarith

end

end ReflJoin

namespace ReflJoin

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

lemma nb_mul (u : G) {y z : G} (h : Nb a D (y : G ⧸ D) (z : G ⧸ D)) :
    Nb a D ((u * y : G) : G ⧸ D) ((u * z : G) : G ⧸ D) := by
  obtain ⟨w, h1, h2⟩ := h
  refine ⟨u * w, ?_, ?_⟩
  · exact congrArg (fun p : G ⧸ D => u • p) h1
  · rw [mul_assoc]; exact congrArg (fun p : G ⧸ D => u • p) h2

/-- **The number of points.** -/
theorem many_points [Fintype G] (H : Pts a b c D) (_I : Invs a b c) (xa : χ a = -1) (xb : χ b = -1)
    (xc : χ c = -1) (E : Fl a b c D χ r n) {L : ℕ} (hL : ColCommon a D L) (ho : Odd (orderOf (c * b)))
    (h85 : 85 ≤ orderOf (c * b)) (hm : 30 * L ≤ orderOf (c * b) + 75) :
    3 * orderOf (c * b) ≤ Nat.card (G ⧸ D) + 8 := by
  by_contra hcon
  rw [Nat.card_eq_fintype_card] at hcon
  let N : G ⧸ D → Finset (G ⧸ D) := fun p => univ.filter fun q => Nb a D p q
  have hN : ∀ p q, q ∈ N p ↔ Nb a D p q := fun p q => by simp [N]
  have rot : ∀ z : ℤ, a * (c * b) ^ z * a ∈ D → (c * b) ^ z = 1 := fun z h => E.rot H xa xb xc z h
  let x : Subgroup.zpowers (c * b) → G ⧸ D := fun z => ((z.1 * a : G) : G ⧸ D)
  have hinj : Function.Injective x := by
    rintro ⟨y, hy⟩ ⟨z, hz⟩ h
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 (mul_mem (inv_mem hy) hz)
    have h1 := QuotientGroup.eq.1 h
    have h2 := rot j (by
      rw [hj]; convert h1 using 1
      simp only [mul_inv_rev, inv_eq_of_mul_eq_one_left H.a2, mul_assoc])
    rw [hj, inv_mul_eq_one] at h2
    exact Subtype.ext h2
  have zD : ∀ z : Subgroup.zpowers (c * b), z.1 ∈ D := fun z =>
    (Subgroup.zpowers_le.2 (D.mul_mem H.c_mem H.b_mem)) z.2
  have hc1 : ∀ p, (N p).card ≤ orderOf (c * b) := by
    intro p
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    exact ReflDense.nbs_card H E u
  have hcZ : Fintype.card (Subgroup.zpowers (c * b)) = orderOf (c * b) := Fintype.card_zpowers
  have im : ∀ u : G, N (u : G ⧸ D) = univ.image fun z : Subgroup.zpowers (c * b) => ((u * (z.1 * a) : G) : G ⧸ D) := by
    intro u
    symm
    refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
    · obtain ⟨z, -, rfl⟩ := mem_image.1 hq
      exact (hN _ _).2 ⟨u * z.1, QuotientGroup.mk_mul_of_mem u (zD z), by rw [mul_assoc]⟩
    · rw [card_image_of_injective, card_univ, hcZ]
      · exact hc1 _
      · intro y z h
        exact hinj (MulAction.injective u (show u • x y = u • x z from h))
  have hc : ∀ p, (N p).card = orderOf (c * b) := by
    intro p
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective p
    rw [show N (QuotientGroup.mk u) = _ from im u, card_image_of_injective, card_univ, hcZ]
    intro y z h
    exact hinj (MulAction.injective u (show u • x y = u • x z from h))
  let S : Finset (Subgroup.zpowers (c * b)) := univ.filter fun z => Nb a D (a : G ⧸ D) (x z)
  have hx : ∀ u w, Nb a D (x u) (x w) ↔ u⁻¹ * w ∈ S := by
    intro u w
    simp only [S, mem_filter, mem_univ, true_and, x]
    constructor
    · intro h
      have := nb_mul (a := a) (D := D) u.1⁻¹ h
      rw [inv_mul_cancel_left, ← mul_assoc] at this
      exact this
    · intro h
      have := nb_mul (a := a) (D := D) u.1 h
      rw [← mul_assoc] at this
      simpa using this
  have h1a : Nb a D ((1 : G) : G ⧸ D) (a : G ⧸ D) := ⟨1, rfl, by rw [one_mul]⟩
  have hSe : ∀ y : G, N (y : G ⧸ D) ∩ N ((y * a : G) : G ⧸ D) = S.image fun z => ((y * (z.1 * a) : G) : G ⧸ D) := by
    intro y
    rw [im]
    ext q
    simp only [mem_inter, mem_image, mem_univ, true_and, hN, S, mem_filter]
    constructor
    · rintro ⟨⟨z, rfl⟩, h⟩
      refine ⟨z, ?_, rfl⟩
      have := nb_mul (a := a) (D := D) y⁻¹ h
      rw [inv_mul_cancel_left, inv_mul_cancel_left] at this
      exact this
    · rintro ⟨z, h, rfl⟩
      exact ⟨⟨z, rfl⟩, nb_mul (a := a) (D := D) y h⟩
  have hSc : ∀ p q, Nb a D p q → (N p ∩ N q).card = S.card := by
    rintro _ _ ⟨y, rfl, rfl⟩
    rw [hSe, card_image_of_injective]
    intro u z h
    exact hinj (MulAction.injective y (show y • x u = y • x z from h))
  have hSL : S.card ≤ L := by
    rw [← hSc _ _ h1a]
    have h1 := hL _ _ h1a
    rw [Set.ncard_eq_toFinset_card'] at h1
    refine le_trans (card_le_card fun s hs => ?_) h1
    obtain ⟨h2, h3⟩ := mem_inter.1 hs
    rw [Set.mem_toFinset]; exact ⟨(hN _ _).1 h2, (hN _ _).1 h3⟩
  have hne : S.Nonempty := by
    have h1 := nb_shift H xb xc E 1 0
    simp only [one_mul, zero_add, pow_zero] at h1
    refine ⟨⟨(c * b) ^ n, Subgroup.npow_mem_zpowers _ _⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have h2 : ((a : G) : G ⧸ D) = (((c * b) ^ n * b * a : G) : G ⧸ D) := by
      have h2 : ((1 * a : G) : G ⧸ D) = (((c * b) ^ n * b * a : G) : G ⧸ D) := h1.symm
      rwa [one_mul] at h2
    rw [h2]
    refine nb_symm H ⟨(c * b) ^ n * a * b, H.pb _, ?_⟩
    rw [show (c * b) ^ n * a * b * a = (c * b) ^ n * b * a * b by
      simp only [mul_assoc]; congr 1; simpa only [mul_assoc] using H.braid]
    exact H.pb _
  refine no_twins (Z := Subgroup.zpowers (c * b)) (A := Nb a D) (tr := trh a b D) (x := x) (S := S) hN
    (fun p q h => nb_symm H h) hc (L := S.card) (fun p q h => (hSc p q h).le) (by omega) (by omega) rfl hinj
    (by rwa [hcZ]) hne (p₀ := ((1 : G) : G ⧸ D)) (fun z => ⟨z.1, by
      simpa using QuotientGroup.mk_mul_of_mem (1 : G) (zD z), rfl⟩) hx
    (ReflDense.geoL H xb xc E).card3 (fun p q h => ReflDense.two_lines H E h)
    (fun p => by rw [← deg_hx H xb xc p]) (fun t p hp q hq h => nb_of_on H h (mem_trh.1 hp) (mem_trh.1 hq))
    h85 (by omega)

end ReflJoin
