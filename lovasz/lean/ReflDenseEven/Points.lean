import ReflDenseEven.Dichotomy

/-! If there are few points, at most a small constant times `|bc|²`, then the closed chain of three
hexagons with a bounded turn has an even turn. -/

namespace ReflDenseEven

open HardCase PathTheorem CoreLoop OddOrders ShortChains
open ReflDense (Sol conj_pow)
open Classical

section
variable {G : Type*} [Group G] {s x r : G}

lemma sol_of_cube (hx : x * x = 1) {e : ℤ} (h : (s ^ e * x) ^ 3 = 1) : Sol s x e := by
  unfold Sol
  rw [zpow_neg]
  have h1 : s ^ e * (x * s ^ e * x) * s ^ e * x = 1 := by
    rw [← h, pow_three]; simp only [mul_assoc]
  have h2 := eq_inv_of_mul_eq_one_left h1
  rw [inv_eq_of_mul_eq_one_left hx] at h2
  calc x * s ^ e * x = (s ^ e)⁻¹ * (s ^ e * (x * s ^ e * x) * s ^ e) * (s ^ e)⁻¹ := by group
    _ = _ := by rw [h2]

/-- **`s²` commutes with a small power of `xsx`** if the group is small. -/
lemma exists_commute [Finite G] (hx : x * x = 1) (hr2 : r * r = 1) (hrs : r * s * r = s⁻¹)
    (hrx : r * x * r = x) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) {t : ℕ} (t0 : 0 < t)
    (c : Commute ((x * s * x) ^ t) (s ^ t)) (h : Nat.card G * t ^ 3 < orderOf s ^ 3) :
    ∃ q : ℕ, 0 < q ∧ q < orderOf s ∧ Commute (s ^ 2) ((x * s * x) ^ q) := by
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left hr2
  set v := x * s * x with hv
  set M := orderOf (s ^ t) with hM
  have m0 : 0 < orderOf s := orderOf_pos _
  have M0 : 0 < M := orderOf_pos _
  have G0 : 0 < Nat.card G := Nat.card_pos
  have hMt : orderOf s ≤ t * M := by
    refine Nat.le_of_dvd (Nat.mul_pos t0 M0) (orderOf_dvd_of_pow_eq_one ?_)
    rw [pow_mul]; exact pow_orderOf_eq_one _
  have vz : ∀ z : ℤ, v ^ z = x * s ^ z * x := fun z => (conj_pow hx z).symm
  have ct : ∀ i j : ℤ, Commute ((v ^ t) ^ i) ((s ^ t) ^ j) := fun i j => c.zpow_zpow i j
  -- the powers of `sᵗ` and `vᵗ` are independent
  have ind : ∀ i j : ℤ, (s ^ t) ^ i * (v ^ t) ^ j = 1 → (s ^ t) ^ i = 1 ∧ (v ^ t) ^ j = 1 := by
    intro i j h1
    have h2 : (v ^ t) ^ j = (s ^ t) ^ (-i) := by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right h1
    have h3 : x * s ^ ((t : ℤ) * j) * x = s ^ ((t : ℤ) * -i) := by
      rw [← vz, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]; exact h2
    have h4 := hr _ _ h3
    have h5 : (v ^ t) ^ j = 1 := by
      rw [← zpow_natCast, ← zpow_mul, vz, h4, mul_one, hx]
    rw [h5, mul_one] at h1
    exact ⟨h1, h5⟩
  have ov : orderOf (v ^ t) = M := by
    have : v ^ t = MulAut.conj x (s ^ t) := by
      rw [MulAut.conj_apply, ix, ← zpow_natCast, vz, zpow_natCast]
    rw [this]
    exact orderOf_injective (MulAut.conj x).toMonoidHom (MulAut.conj x).injective _
  set N := Nat.card G / (M * M) with hN
  have : Fintype G := Fintype.ofFinite G
  let f : ℕ × ℕ × ℕ → G := fun p => s * (v ^ t) ^ p.1 * s⁻¹ * ((s ^ t) ^ p.2.1 * (v ^ t) ^ p.2.2)
  obtain ⟨p, hp, p', hp', hne, hf⟩ : ∃ p ∈ Finset.range (N + 1) ×ˢ Finset.range M ×ˢ Finset.range M,
      ∃ p' ∈ Finset.range (N + 1) ×ˢ Finset.range M ×ˢ Finset.range M, p ≠ p' ∧ f p = f p' := by
    refine Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.univ) ?_
      fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_univ, ← Nat.card_eq_fintype_card, mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.mul_pos M0 M0)
  obtain ⟨k, i, j⟩ := p
  obtain ⟨k', i', j'⟩ := p'
  simp only [Finset.mem_product, Finset.mem_range] at hp hp'
  -- the difference
  have hd : s * (v ^ t) ^ ((k : ℤ) - k') * s⁻¹ = (s ^ t) ^ ((i' : ℤ) - i) * (v ^ t) ^ ((j' : ℤ) - j) := by
    have h1 : s * (v ^ t) ^ k * s⁻¹ * ((s ^ t) ^ i * (v ^ t) ^ j) =
      s * (v ^ t) ^ k' * s⁻¹ * ((s ^ t) ^ i' * (v ^ t) ^ j') := hf
    have h2 : s * (v ^ t) ^ ((k : ℤ) - k') * s⁻¹ =
        (s * (v ^ t) ^ k' * s⁻¹)⁻¹ * (s * (v ^ t) ^ k * s⁻¹) := by
      rw [show (k : ℤ) - k' = -k' + k by ring, zpow_add, zpow_neg, zpow_natCast, zpow_natCast]; group
    have h3 : s * (v ^ t) ^ k * s⁻¹ = s * (v ^ t) ^ k' * s⁻¹ * ((s ^ t) ^ i' * (v ^ t) ^ j') *
        ((s ^ t) ^ i * (v ^ t) ^ j)⁻¹ := by rw [← h1, mul_inv_cancel_right]
    rw [h2, h3]
    have e1 := (ct (-j) (-i)).eq
    have e2 := (ct (j' - j) (-i)).eq
    rw [zpow_sub, zpow_sub]
    simp only [zpow_natCast, zpow_neg, zpow_sub] at e1 e2 ⊢
    calc _ = (s ^ t) ^ i' * ((v ^ t) ^ j' * ((v ^ t) ^ j)⁻¹ * ((s ^ t) ^ i)⁻¹) := by group
      _ = _ := by rw [e2]; group
  have hkk : k ≠ k' := by
    rintro rfl
    rw [sub_self, zpow_zero, mul_one, mul_inv_cancel] at hd
    obtain ⟨h1, h2⟩ := ind _ _ hd.symm
    have b1 : i' = i := by
      rw [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at h1
      exact pow_injOn_Iio_orderOf (Set.mem_Iio.2 hp'.2.1) (Set.mem_Iio.2 hp.2.1) h1
    have b2 : j' = j := by
      rw [zpow_sub, mul_inv_eq_one, zpow_natCast, zpow_natCast] at h2
      exact pow_injOn_Iio_orderOf (Set.mem_Iio.2 (by rw [ov]; exact hp'.2.2))
        (Set.mem_Iio.2 (by rw [ov]; exact hp.2.2)) h2
    exact hne (by rw [b1, b2])
  -- `r` inverts everything
  have rc : ∀ y z : G, r * (y * z) * r = r * y * r * (r * z * r) := fun y z => by
    rw [show r * y * r * (r * z * r) = r * y * (r * r) * z * r by group, hr2]; group
  have rs : ∀ z : ℤ, r * s ^ z * r = (s ^ z)⁻¹ := fun z => by
    have h1 := conj_zpow (i := z) (a := r) (b := s)
    rw [ir, hrs, inv_zpow] at h1; exact h1.symm
  have rv : ∀ z : ℤ, r * v ^ z * r = (v ^ z)⁻¹ := fun z => by
    have h0 : r * v * r = v⁻¹ := by
      rw [hv, rc, rc, hrx, hrs]; simp only [mul_inv_rev, ix, mul_assoc]
    have h1 := conj_zpow (i := z) (a := r) (b := v)
    rw [ir, h0, inv_zpow] at h1; exact h1.symm
  have comm : ∀ z : ℤ, (∃ α β : ℤ, s * (v ^ t) ^ z * s⁻¹ = (s ^ t) ^ α * (v ^ t) ^ β) →
      Commute (s ^ 2) ((v ^ t) ^ z) := by
    rintro z ⟨α, β, h1⟩
    have r1 : r * (v ^ t) ^ z * r = ((v ^ t) ^ z)⁻¹ := by
      rw [← zpow_natCast v, ← zpow_mul]; exact rv _
    have r2 : r * (s ^ t) ^ α * r = ((s ^ t) ^ α)⁻¹ := by
      rw [← zpow_natCast s, ← zpow_mul]; exact rs _
    have r3 : r * (v ^ t) ^ β * r = ((v ^ t) ^ β)⁻¹ := by
      rw [← zpow_natCast v, ← zpow_mul]; exact rv _
    have r4 : r * s⁻¹ * r = s := by
      have := rs (-1); rwa [zpow_neg_one, inv_inv] at this
    have h2 := congrArg (fun y => r * y * r) h1
    simp only [rc, r1, r2, r3, r4, hrs] at h2
    have h3 : s⁻¹ * (v ^ t) ^ z * s = s * (v ^ t) ^ z * s⁻¹ := by
      rw [h1, (ct β α).eq.symm]
      have := congrArg (·⁻¹) h2
      simp only [mul_inv_rev, inv_inv] at this
      rw [← this]; group
    rw [Commute, SemiconjBy, sq]
    calc s * s * (v ^ t) ^ z = s * (s * (v ^ t) ^ z * s⁻¹) * s := by group
      _ = s * (s⁻¹ * (v ^ t) ^ z * s) * s := by rw [h3]
      _ = _ := by group
  have bound : ∀ κ : ℕ, κ ≤ N → t * κ < orderOf s := by
    intro κ hκ
    have h1 : κ * (M * M) ≤ Nat.card G :=
      (Nat.mul_le_mul_right _ hκ).trans (Nat.div_mul_le_self _ _)
    by_contra hcon
    push Not at hcon
    have h2 : orderOf s ^ 3 ≤ t * κ * ((t * M) * (t * M)) := by
      calc orderOf s ^ 3 = orderOf s * (orderOf s * orderOf s) := by ring
        _ ≤ _ := Nat.mul_le_mul hcon (Nat.mul_le_mul hMt hMt)
    have h3 : t * κ * ((t * M) * (t * M)) = κ * (M * M) * t ^ 3 := by ring
    have h4 := Nat.mul_le_mul_right (t ^ 3) h1
    omega
  have fin : ∀ κ : ℕ, 0 < κ → κ ≤ N → Commute (s ^ 2) ((v ^ t) ^ (κ : ℤ)) →
      ∃ q : ℕ, 0 < q ∧ q < orderOf s ∧ Commute (s ^ 2) (v ^ q) := fun κ k0 k1 h1 =>
    ⟨t * κ, Nat.mul_pos t0 k0, bound κ k1, by rw [pow_mul]; rwa [zpow_natCast] at h1⟩
  have hc := comm _ ⟨_, _, hd⟩
  rcases Nat.lt_or_gt_of_ne hkk with h1 | h1
  · refine fin (k' - k) (by omega) (by omega) ?_
    have := hc.inv_right
    rw [← zpow_neg] at this
    rwa [show -((k : ℤ) - k') = ((k' - k : ℕ) : ℤ) by push_cast [h1.le]; ring] at this
  · refine fin (k - k') (by omega) (by omega) ?_
    rwa [show ((k : ℤ) - k') = ((k - k' : ℕ) : ℤ) by push_cast [h1.le]; ring] at hc

/-- Then all solutions are odd. -/
lemma odd_of_commute (hx : x * x = 1) (hr : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1) {q : ℕ}
    (q0 : 0 < q) (q1 : q < orderOf s) (c : Commute (s ^ 2) ((x * s * x) ^ q)) {e : ℤ}
    (h : Sol s x e) : Odd e := by
  by_contra he
  obtain ⟨k, hk⟩ := Int.not_odd_iff_even.1 he
  have ix : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  set v := x * s * x with hv
  have vz : ∀ z : ℤ, v ^ z = x * s ^ z * x := fun z => (conj_pow hx z).symm
  have xx : ∀ y : G, x * (x * y * x) * x = y := fun y => by
    rw [show x * (x * y * x) * x = x * x * y * (x * x) by group, hx, one_mul, mul_one]
  have se : s ^ e = (s ^ 2) ^ k := by rw [hk, ← two_mul, zpow_mul]; norm_cast
  -- `sᵉ` commutes with `v^q`, `vᵉ` with `s^q`
  have c1 : s ^ e * v ^ (q : ℤ) = v ^ (q : ℤ) * s ^ e := by
    rw [se, zpow_natCast]; exact (c.zpow_left k).eq
  have xc : ∀ y z : G, x * (y * z) * x = x * y * x * (x * z * x) := fun y z => by
    rw [show x * y * x * (x * z * x) = x * y * (x * x) * z * x by group, hx]; group
  have c2 : v ^ e * s ^ (q : ℤ) = s ^ (q : ℤ) * v ^ e := by
    have := congrArg (fun y => x * y * x) c1
    simp only [xc] at this
    rw [vz (q : ℤ), xx, ← vz e] at this
    exact this
  have h1 : x * s ^ e * x = s ^ (-e) * x * s ^ (-e) := h
  rw [← vz] at h1
  have h2 : v ^ (q : ℤ) = s ^ (q : ℤ) := by
    have h3 : s ^ e * v ^ e * s ^ e = x := by
      rw [h1]; simp only [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
      rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have cs : s ^ e * s ^ (q : ℤ) = s ^ (q : ℤ) * s ^ e := by rw [← zpow_add, ← zpow_add, add_comm]
    have h4 : s ^ e * v ^ e * s ^ e * s ^ (q : ℤ) = s ^ (q : ℤ) * (s ^ e * v ^ e * s ^ e) := by
      calc s ^ e * v ^ e * s ^ e * s ^ (q : ℤ) = s ^ e * (v ^ e * (s ^ e * s ^ (q : ℤ))) := by group
        _ = s ^ e * (v ^ e * s ^ (q : ℤ)) * s ^ e := by rw [cs]; group
        _ = (s ^ e * s ^ (q : ℤ)) * v ^ e * s ^ e := by rw [c2]; group
        _ = _ := by rw [cs]; group
    rw [h3] at h4
    rw [vz, h4, mul_assoc, hx, mul_one]
  rw [vz] at h2
  have h5 := hr _ _ h2
  rw [zpow_natCast] at h5
  exact absurd (Nat.le_of_dvd q0 (orderOf_dvd_of_pow_eq_one h5)) (not_le.2 q1)

end

universe u

/-- **A Hamilton cycle, a chain with a small even turn, or many points.** A finite group is generated
by distinct involutions `a, b, c` with `(ab)³ = 1`; `D = ⟨b, c⟩`; `|bc| ≥ 10⁶⁴` may be even or odd. The
group `D ∩ aDa` contains an element that is not a power of `bc`, but no power of `bc` other than `1`.
Then the Cayley graph has a Hamilton cycle, or `((cb)^j b a)³ = 1` for an even `j` with
`0 < j ≤ 72·10¹⁷⁵`, or the number of points (cosets of `D`) is at least `|bc|²/10⁵³¹`. -/
theorem hamilton_cycle_or_even_chain {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    {a b c : G} (ha : orderOf a = 2) (hb : orderOf b = 2) (hc : orderOf c = 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgen : Subgroup.closure {a, b, c} = ⊤) (h3 : (a * b) ^ 3 = 1)
    {r : G} (hr : r ∈ Subgroup.closure {b, c}) (hrot : r ∉ Subgroup.zpowers (b * c))
    (har : a * r * a ∈ Subgroup.closure {b, c})
    (h0 : ∀ x ∈ Subgroup.zpowers (b * c), a * x * a ∈ Subgroup.closure {b, c} → x = 1)
    (hm0 : 10 ^ 64 ≤ orderOf (b * c)) :
    (∃ g, ∃ w : (SimpleGraph.mulCayley ({a, b, c} : Set G)).Walk g g, w.IsHamiltonianCycle) ∨
    (∃ j : ℕ, 0 < j ∧ j ≤ 72 * 10 ^ 175 ∧ Even j ∧ ((c * b) ^ j * (b * a)) ^ 3 = 1) ∨
    orderOf (b * c) ^ 2 ≤ 10 ^ 531 * Nat.card (G ⧸ Subgroup.closure {b, c}) := by
  rcases hamilton_cycle_or_progression ha hb hc hab hac hbc hgen h3 hr hrot har h0 hm0 with
    h | ⟨j, t, j0, jt, t1, hj⟩
  · exact Or.inl h
  have I := PathTheorem.invs_of_order ha hb hc hab hac hbc
  have braid := PathTheorem.braid_of_pow I h3
  by_cases hbip : (SimpleGraph.mulCayley ({a, b, c} : Set G)).IsBipartite
  swap
  · exact Or.inl (PathTheorem.hamilton_cycle_of_not_bipartite a b c ha hb hc hab hac hbc hgen h3 hbip)
  obtain ⟨χ, xa, xb, xc⟩ := exists_parity I hgen hbip
  by_cases haD : a ∈ Subgroup.closure ({b, c} : Set G)
  · exact Or.inl (cycle_of_mem I hgen haD)
  have H : Pts a b c (Subgroup.closure {b, c}) :=
    ⟨⟨I.a2, I.b2, braid, Subgroup.subset_closure (by simp)⟩, I.c2, rfl, hgen, haD⟩
  by_cases h2 : (r * b) ^ 2 = 1
  · refine Or.inl (hamilton_cycle_of_sq_mem ha hb hc hab hac hbc hgen h3 hr hrot har (K₀ := ⊥)
      (fun x => ⟨fun h => ?_, fun h => Subgroup.mem_bot.2 (h0 x h.1 h.2)⟩) ?_ ?_
      (Subgroup.mem_bot.2 h2) ?_)
    · rw [Subgroup.mem_bot.1 h, mul_one, I.a2]
      exact ⟨one_mem _, one_mem _⟩
    · rw [Subgroup.card_bot]; exact odd_one
    · rw [Subgroup.card_bot]; norm_num
    · rw [Subgroup.card_bot, Nat.div_one]; exact le_trans (by norm_num) hm0
  have hcb : orderOf (b * c) = orderOf (c * b) := by
    rw [← orderOf_inv (b * c), mul_inv_rev, inv_eq_of_mul_eq_one_left I.b2,
      inv_eq_of_mul_eq_one_left I.c2]
  obtain ⟨n, E⟩ := Reflection.exists_fl H I xa xb xc hr hrot har h0 h2
  right
  by_cases hv : orderOf (b * c) ^ 2 ≤ 10 ^ 531 * Nat.card (G ⧸ Subgroup.closure {b, c})
  · exact Or.inr hv
  left
  push Not at hv
  set s := c * b with hs
  set x := a * r with hxd
  have xx : x * x = 1 := E.xx H
  -- solutions
  have sol : ∀ k : ℤ, Sol s x (j + t * k - n) := fun k => by
    refine sol_of_cube xx ?_
    rw [show s ^ ((j : ℤ) + t * k - n) * x = s ^ ((j : ℤ) + t * k) * (b * a) by
      rw [hxd, E.com, E.eq, ← zpow_natCast (c * b) n, ← hs]
      simp only [← mul_assoc]
      rw [← zpow_add, sub_add_cancel]]
    exact hj k
  have soln : Sol s x (-(n : ℤ)) := by
    refine sol_of_cube xx ?_
    rw [show s ^ (-(n : ℤ)) * x = b * a by
      rw [hxd, E.com, E.eq, ← zpow_natCast (c * b) n, ← hs]
      simp only [← mul_assoc]
      rw [← zpow_add, neg_add_cancel, zpow_zero, one_mul]]
    have h5 : b * a = (a * b)⁻¹ := by
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_left I.a2, inv_eq_of_mul_eq_one_left I.b2]
    rw [h5, inv_pow, h3, inv_one]
  have hfree : ∀ z w : ℤ, x * s ^ z * x = s ^ w → s ^ z = 1 := by
    intro z w h
    have h1 := E.conj_a H z
    rw [h] at h1
    have h2 := E.rot H xa xb xc (-z) (by
      rw [← h1]; exact Subgroup.zpow_mem _ (mul_mem H.c_mem H.b_mem) _)
    rwa [zpow_neg, inv_eq_one] at h2
  have cm : Commute ((x * s * x) ^ t) (s ^ t) := by
    have e0 := sol 0
    have e1 := sol 1
    have e2 := sol 2
    have := Sol.comm xx (e := (j : ℤ) + t * 0 - n) (e' := (j : ℤ) + t * 1 - n) (d := (t : ℤ)) e0
      (by rw [show (j : ℤ) + t * 0 - n + t = j + t * 1 - n by ring]; exact e1) e1
      (by rw [show (j : ℤ) + t * 1 - n + t = j + t * 2 - n by ring]; exact e2)
    rw [show (j : ℤ) + t * 1 - n - (j + t * 0 - n) = t by ring, zpow_natCast, zpow_natCast] at this
    exact this
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left E.sq
  have hrs : r * s * r = s⁻¹ := by
    have := EvenRefl.Fl.conj H ⟨E.mem, E.sg, E.com, E.sq, E.only, E.eq, E.n0, E.nm⟩ 1
    rwa [zpow_one, zpow_neg_one] at this
  have hrx : r * x * r = x := by
    rw [hxd, ← mul_assoc, ← E.com, mul_assoc, E.sq, mul_one, E.com]
  have hcard : Nat.card G = 2 * orderOf s * Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G)) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.closure ({b, c} : Set G)),
      card_dihedral I, hcb]; ring
  have tb : 2 * t ^ 3 ≤ 10 ^ 531 := by
    refine (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left t1 3)).trans ?_
    rw [mul_pow, ← pow_mul, show (10 : ℕ) ^ 531 = 10 ^ 6 * 10 ^ (175 * 3) by rw [← pow_add],
      ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by norm_num)
  obtain ⟨q, q0, q1, hq⟩ := exists_commute xx E.sq hrs hrx hfree (lt_of_lt_of_le j0 jt) cm (by
    rw [hcard]
    set V := Nat.card (G ⧸ Subgroup.closure ({b, c} : Set G))
    rw [hcb] at hv
    have m0 : 0 < orderOf s := orderOf_pos _
    calc 2 * orderOf s * V * t ^ 3 = orderOf s * (2 * t ^ 3 * V) := by ring
      _ ≤ orderOf s * (10 ^ 531 * V) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ tb)
      _ < orderOf s * orderOf s ^ 2 := Nat.mul_lt_mul_of_pos_left hv m0
      _ = _ := by ring)
  have o1 := odd_of_commute xx hfree q0 q1 hq (sol 0)
  have o2 := odd_of_commute xx hfree q0 q1 hq soln
  refine ⟨j, j0, jt.trans t1, ?_, by simpa using hj 0⟩
  obtain ⟨k1, h1⟩ := o1
  obtain ⟨k2, h4⟩ := o2
  exact Nat.even_iff.2 (by omega)

end ReflDenseEven
