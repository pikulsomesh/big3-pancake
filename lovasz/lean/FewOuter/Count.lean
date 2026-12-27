import Explode.Main

/-! Counting involutions. If `D` contains many involutions that fix no neighbour of the point `D`, then
the number of points is bounded in terms of the number of non-neighbours of a point. -/

namespace FewOuter

universe u

open Finset HardCase Explode
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

variable {G : Type u} [Group G] [Fintype G] {a : G} {D : Subgroup G}

/-- The number of points that are no neighbours of a given point; the point itself is counted. -/
noncomputable def far (a : G) (D : Subgroup G) : ℕ := Nat.card (G ⧸ D) - (nbrs a D).ncard

lemma nbrs_add_far : (nbrs a D).ncard + far a D = Nat.card (G ⧸ D) := by
  have : (nbrs a D).ncard ≤ Nat.card (G ⧸ D) := Set.ncard_le_card _
  unfold far; omega

lemma card_sub (L : Subgroup G) : Nat.card L = (univ.filter fun x : G => x ∈ L).card := by
  rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype _

/-- At most `|D|` elements send `D` to a given point. -/
lemma card_send (q : G ⧸ D) : (univ.filter fun x : G => (x : G ⧸ D) = q).card ≤ Nat.card D := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [card_sub]
  refine card_le_card_of_injOn (fun x => g⁻¹ * x) (fun x hx => ?_) fun _ _ _ _ h => mul_left_cancel h
  have h := (mem_filter.1 (mem_coe.1 hx)).2
  exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, QuotientGroup.eq.1 h.symm⟩)

/-- At most `|D ∩ aDa|` involutions send `D` to a given neighbour. -/
lemma card_send_nbr (ha : a * a = 1) {q : G ⧸ D} (hq : q ∈ nbrs a D) :
    (univ.filter fun x : G => x * x = 1 ∧ (x : G ⧸ D) = q).card ≤
      Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G) := by
  obtain ⟨z, hz, rfl⟩ := hq
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  rcases (univ.filter fun x : G => x * x = 1 ∧ (x : G ⧸ D) = (z * a : G)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h]; simp
  obtain ⟨-, x2, hx⟩ := mem_filter.1 hx
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left x2
  have key : ∀ y : G, y * y = 1 → (y : G ⧸ D) = (z * a : G) → (z * a)⁻¹ * y ∈ D ∧ y * (z * a) ∈ D := by
    intro y y2 hy
    have iy : y⁻¹ = y := inv_eq_of_mul_eq_one_left y2
    refine ⟨QuotientGroup.eq.1 hy.symm, ?_⟩
    have := QuotientGroup.eq.1 hy
    rwa [iy] at this
  rw [card_sub]
  refine card_le_card_of_injOn (fun y => z⁻¹ * (x * y) * z) (fun y hy => ?_)
    fun _ _ _ _ h => mul_left_cancel (mul_left_cancel (mul_right_cancel h))
  obtain ⟨-, y2, hy⟩ := mem_filter.1 (mem_coe.1 hy)
  obtain ⟨x3, x4⟩ := key x x2 hx
  obtain ⟨y3, y4⟩ := key y y2 hy
  refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, Subgroup.mem_map.2 ⟨a * (z⁻¹ * (x * y) * z) * a, ?_, ?_⟩⟩)
  · refine D.mul_mem (D.mul_mem (D.inv_mem hz) ?_) hz
    have := D.mul_mem x4 y3
    rwa [show x * (z * a) * ((z * a)⁻¹ * y) = x * y by group] at this
  · have := D.mul_mem x3 y4
    rwa [show (z * a)⁻¹ * x * (y * (z * a)) = a * (z⁻¹ * (x * y) * z) * a by
      rw [mul_inv_rev, ia]; group] at this
  · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ia]
    simp only [mul_assoc, ha, mul_one, ← mul_assoc a a, one_mul]

/-- The number of fixed points. -/
noncomputable def fix (D : Subgroup G) (x : G) : ℕ := (univ.filter fun p : G ⧸ D => x • p = p).card

/-- The elements with square `1` and few fixed points. -/
noncomputable def invo (a : G) (D : Subgroup G) : Finset G :=
  univ.filter fun x => x * x = 1 ∧ fix D x ≤ far a D

lemma card_invo (ha : a * a = 1) : (invo a D).card ≤ (far a D + 1) * Nat.card D := by
  have h1 : (invo a D).card = ∑ q : G ⧸ D, ((invo a D).filter fun x : G => (x : G ⧸ D) = q).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
  have hN : (univ.filter fun q : G ⧸ D => q ∈ nbrs a D).card = (nbrs a D).ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  have hF : (univ.filter fun q : G ⧸ D => q ∉ nbrs a D).card = far a D := by
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (G ⧸ D))) fun q => q ∈ nbrs a D
    have h3 := nbrs_add_far (a := a) (D := D)
    rw [hN, card_univ, ← Nat.card_eq_fintype_card] at h2
    omega
  rw [h1, ← sum_filter_add_sum_filter_not _ fun q : G ⧸ D => q ∈ nbrs a D]
  have h2 : ∑ q ∈ univ.filter (fun q : G ⧸ D => q ∈ nbrs a D),
      ((invo a D).filter fun x : G => (x : G ⧸ D) = q).card ≤ Nat.card D := by
    refine (sum_le_card_nsmul _ _ (Nat.card (D ⊓ D.map (MulAut.conj a).toMonoidHom : Subgroup G))
      fun q hq => ?_).trans (by rw [hN, smul_eq_mul, card_nbrs ha])
    refine (card_le_card fun x hx => ?_).trans (card_send_nbr ha (mem_filter.1 hq).2)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2.1, h2⟩
  have h3 : ∑ q ∈ univ.filter (fun q : G ⧸ D => q ∉ nbrs a D),
      ((invo a D).filter fun x : G => (x : G ⧸ D) = q).card ≤ far a D * Nat.card D := by
    refine (sum_le_card_nsmul _ _ (Nat.card D) fun q _ => ?_).trans (by rw [hF, smul_eq_mul])
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (card_send q)
  rw [add_mul, one_mul]
  omega

/-- An involution of `D` without a conjugate in `aDa` fixes no neighbour. -/
lemma fix_le (ha : a * a = 1) {x : G} (hx : ∀ y ∈ D, a * (y⁻¹ * x * y) * a ∉ D) (g : G) :
    fix D (g * x * g⁻¹) ≤ far a D := by
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha
  have h1 : (univ.filter fun p : G ⧸ D => (g * x * g⁻¹) • p = p).card ≤
      (univ.filter fun q : G ⧸ D => q ∉ nbrs a D).card := by
    refine card_le_card_of_injOn (fun p => g⁻¹ • p) (fun p hp => ?_)
      fun _ _ _ _ h => MulAction.injective _ h
    have hp := (mem_filter.1 (mem_coe.1 hp)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rintro ⟨y, hy, h⟩
    have h' : g⁻¹ • p = ((y * a : G) : G ⧸ D) := h
    rw [inv_smul_eq_iff] at h'
    subst h'
    have h2 : ((g * x * g⁻¹ * (g * (y * a)) : G) : G ⧸ D) = (g * (y * a) : G) := hp
    have h3 := QuotientGroup.eq.1 h2.symm
    rw [show (g * (y * a))⁻¹ * (g * x * g⁻¹ * (g * (y * a))) = a * (y⁻¹ * x * y) * a by
      rw [mul_inv_rev, mul_inv_rev, ia]; group] at h3
    exact hx y hy h3
  refine h1.trans ?_
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (G ⧸ D))) fun q => q ∈ nbrs a D
  have h3 := nbrs_add_far (a := a) (D := D)
  have hN : (univ.filter fun q : G ⧸ D => q ∈ nbrs a D).card = (nbrs a D).ncard := by
    rw [Set.ncard_eq_toFinset_card']; congr 1; ext; simp
  rw [hN, card_univ, ← Nat.card_eq_fintype_card] at h2
  omega

/-- **The count.** Let `S` be a set of elements of `D` with square `1` that have no conjugate under `D`
in `aDa`. Then `v |S| ≤ e (e + 1) |D|`, where `v` is the number of points and `e` the number of
non-neighbours of a point. -/
theorem card_mul_le (ha : a * a = 1) (S : Finset G)
    (hS : ∀ x ∈ S, x ∈ D ∧ x * x = 1 ∧ ∀ y ∈ D, a * (y⁻¹ * x * y) * a ∉ D) :
    Nat.card (G ⧸ D) * S.card ≤ far a D * (far a D + 1) * Nat.card D := by
  have h1 : Nat.card (G ⧸ D) * S.card ≤
      ∑ p : G ⧸ D, ((invo a D).filter fun x => x • p = p).card := by
    rw [Nat.card_eq_fintype_card, ← card_univ, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun p _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective p
    refine card_le_card_of_injOn (fun x => g * x * g⁻¹) (fun x hx => ?_)
      fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)
    obtain ⟨h1, h2, h3⟩ := hS x hx
    refine mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, ?_, fix_le ha h3 g⟩, ?_⟩)
    · rw [show g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ by group, h2]; group
    · change ((g * x * g⁻¹ * g : G) : G ⧸ D) = g
      rw [inv_mul_cancel_right]; exact QuotientGroup.mk_mul_of_mem _ h1
  have h2 : ∑ p : G ⧸ D, ((invo a D).filter fun x => x • p = p).card ≤ (invo a D).card * far a D := by
    simp only [card_filter]
    rw [sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    rw [← card_filter]
    exact (mem_filter.1 hx).2.2
  calc _ ≤ _ := h1.trans h2
    _ ≤ (far a D + 1) * Nat.card D * far a D := Nat.mul_le_mul_right _ (card_invo ha)
    _ = _ := by ring

end FewOuter
