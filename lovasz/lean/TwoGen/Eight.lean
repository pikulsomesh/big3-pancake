import TwoGen.Shared

/-! Generators `a` of order 4 and `b` of order 8 with `a ^ 2 = b ^ 4`: a Hamilton cycle. The
matchings are chosen in the quotient by `a ^ 2`, where the cosets of `b` are 4-cycles. -/

open Finset SimpleGraph Subgroup

namespace TwoGen

variable {G : Type*} [Group G] [Fintype G]

/-- **Order 4 and order 8, sharing the element of order two.** The Cayley graph has a Hamilton
cycle. -/
theorem hamilton_four_eight_shared [DecidableEq G] (a b : G) (ha : orderOf a = 4)
    (hb : orderOf b = 8) (hab : a ^ 2 = b ^ 4) (hgen : closure {a, b} = ⊤) :
    ∃ v, ∃ p : (mulCayley ({a, b} : Set G)).Walk v v, p.IsHamiltonianCycle := by
  classical
  have hb1 : b ≠ 1 := by rintro rfl; simp at hb
  have h1 : a ≠ b := by rintro rfl; omega
  have h2 : a * b ≠ 1 := fun h => by
    rw [mul_eq_one_iff_eq_inv] at h
    rw [h, orderOf_inv] at ha; omega
  have hz1 : a ^ 2 ≠ 1 := fun h => by
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h); omega
  have hz2 : a ^ 2 * a ^ 2 = 1 := by
    have h := pow_orderOf_eq_one a
    rw [ha] at h
    rw [← pow_add]; exact h
  -- `a ^ 2` is central
  have hcen : ∀ g, g * a ^ 2 = a ^ 2 * g := by
    intro g
    have hg : g ∈ closure {a, b} := by rw [hgen]; exact mem_top g
    induction hg using closure_induction with
    | mem g hg =>
      rcases hg with rfl | hg
      · exact (pow_mul_comm' g 2).symm
      · rw [Set.mem_singleton_iff] at hg; subst hg
        rw [hab]; exact (pow_mul_comm' g 4).symm
    | one => simp
    | mul x y _ _ hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    | inv x _ hx => rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]
  let N := zpowers (a ^ 2)
  have hN : N.Normal := ⟨by
    rintro _ ⟨j, rfl⟩ g
    have h3 : Commute g (a ^ 2) := hcen g
    have h4 : g * (a ^ 2) ^ j = (a ^ 2) ^ j * g := h3.zpow_right j
    simp only
    rw [h4, mul_inv_cancel_right]
    exact zpow_mem_zpowers _ _⟩
  have mem_N : ∀ g ∈ N, g * g = 1 := by
    rintro _ ⟨j, rfl⟩
    simp only
    rw [← (Commute.refl (a ^ 2)).mul_zpow, hz2, one_zpow]
  let G' := G ⧸ N
  have : Fintype G' := Fintype.ofFinite _
  let π : G →* G' := QuotientGroup.mk' N
  have hπ : ∀ g, π g = 1 ↔ g ∈ N := fun g => QuotientGroup.eq_one_iff g
  have hy : orderOf (π b) = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
    · rw [← map_pow, hπ]
      intro h
      have h3 := mem_N _ h
      rw [← pow_add] at h3
      have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)
      omega
    · rw [← map_pow, hπ]
      change b ^ 4 ∈ N
      rw [← hab]; exact mem_zpowers _
  have hx : π a * π a = 1 := by rw [← map_mul, hπ, ← pow_two]; exact mem_zpowers _
  have hx1 : π a ≠ 1 := fun h => hz1 (by rw [pow_two]; exact mem_N _ ((hπ a).1 h))
  have hgen' : closure {π a, π b} = ⊤ := by
    have h3 := MonoidHom.map_closure π {a, b}
    rw [hgen, Set.image_pair, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 (QuotientGroup.mk'_surjective N)] at h3
    exact h3.symm
  have : Fintype (G' ⧸ zpowers (π b)) := Fintype.ofFinite _
  -- the choice in the quotient
  obtain ⟨c, hc⟩ := four_choice (ce (π b) 4 hy) (fun f => ∀ g, f (g * π a) = f g)
    (fun f g hf hg => sum_pair (β := fun x => x * π a) (fun x => by rw [mul_assoc, hx, mul_one])
      (fun x h => hx1 (mul_eq_left.1 h)) hf hg)
    (fun f hf hq => const_of_gen hgen' hf (of_coset_const hy hq))
  let β' := partner hy fun q => m4 (c q)
  have b1 : ∀ g, β' (β' g) = g := partner_partner hy _ fun q => m4_m4 (c q)
  have b2 : ∀ g, β' g = g * π b ∨ g = β' g * π b := partner_adj hy _ fun q => m4_adj (c q)
  have hne : ∀ g : G', g * π b ≠ g * (π b)⁻¹ := fun g h => by
    have h3 : π b ^ 2 = 1 := by
      rw [pow_two]; exact mul_eq_one_iff_eq_inv.2 (mul_left_cancel h)
    have := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3); omega
  -- the choice upstairs
  let β : G → G := fun g => if β' (π g) = π g * π b then g * b else g * b⁻¹
  have hβ : ∀ g, π (β g) = β' (π g) := by
    intro g
    by_cases h : β' (π g) = π g * π b
    · simp only [β, h, ite_true, map_mul]
    · simp only [β, h, ite_false, map_mul, map_inv]
      rw [← eq_mul_inv_iff_mul_eq.2 ((b2 (π g)).resolve_left h).symm]
  have hββ : ∀ g, β (β g) = g := by
    intro g
    have h3 : β' (π (β g)) = π g := by rw [hβ, b1]
    by_cases h : β' (π g) = π g * π b
    · have h4 : β g = g * b := by simp only [β, h, ite_true]
      have h5 : ¬ β' (π (β g)) = π (β g) * π b := by
        rw [h3, h4, map_mul]
        intro h6
        apply hne (π g * π b)
        rw [← h6, mul_inv_cancel_right]
      change (if β' (π (β g)) = π (β g) * π b then β g * b else β g * b⁻¹) = g
      simp only [h5, ite_false]
      rw [h4, mul_inv_cancel_right]
    · have h4 : β g = g * b⁻¹ := by simp only [β, h, ite_false]
      have h5 : β' (π (β g)) = π (β g) * π b := by
        rw [h3, h4, map_mul, map_inv, inv_mul_cancel_right]
      change (if β' (π (β g)) = π (β g) * π b then β g * b else β g * b⁻¹) = g
      simp only [h5, ite_true]
      rw [h4, inv_mul_cancel_right]
  refine finish_four ha hb1 h1 h2 hββ (fun g => ?_) fun f hf1 hf2 => ?_
  · by_cases h : β' (π g) = π g * π b
    · left; simp only [β, h, ite_true]
    · right; simp only [β, h, ite_false, inv_mul_cancel_right]
  -- functions that are constant on the cosets of `⟨a⟩` come from the quotient
  have hf3 : ∀ x y, π x = π y → f x = f y := by
    intro x y h
    obtain ⟨j, hj⟩ := QuotientGroup.eq.1 h
    have h3 : ∀ (m : ℕ) g, f (g * a ^ m) = f g := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => intro g; rw [pow_succ, ← mul_assoc, hf1, ih]
    have h4 : x⁻¹ * y ∈ zpowers a := by
      rw [← hj]; exact zpow_mem (npow_mem_zpowers a 2) j
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at h4
    obtain ⟨m, -, hm⟩ := h4
    rw [← h3 m x, hm, mul_inv_cancel_left]
  let f' : G' → ZMod 2 := fun q => f q.out
  have hf' : ∀ g, f' (π g) = f g := fun g => hf3 _ _ (Quotient.out_eq (π g))
  have key := hc f'
    (fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      change f' (π g * π a) = f' (π g)
      rw [← map_mul, hf', hf', hf1])
    (fun q i => by
      rw [← partner_ce hy (fun q => m4 (c q))]
      generalize ce (π b) 4 hy (q, i) = u
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N u
      change f' (β' (π g)) = f' (π g)
      rw [← hβ, hf', hf', hf2])
  intro x y
  rw [← hf' x, ← hf' y]
  exact key _ _

end TwoGen
