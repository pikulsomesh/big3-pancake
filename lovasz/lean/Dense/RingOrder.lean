import Dense.Defs
import SmallTurns.Algebra

/-! The odd pure values below the least even one: at most one pair at distance 2, and the number of free hexagons at a ring point. -/

namespace Dense

open HardCase PathTheorem OddOrders ShortChains

universe u

variable {G : Type u} [Group G] {a b c : G} {D : Subgroup G}

section
variable {r s u w : G}

/-- The three conjugates of `r` by the powers of `w`. -/
lemma cube_iff (hw : w ^ 3 = 1) (hs : s = w⁻¹ * r * w) (hu : u = w * r * w⁻¹) (x : ℤ) :
    (r ^ x * w) ^ 3 = 1 ↔ r ^ x * u ^ x * s ^ x = 1 := by
  have e1 : u ^ x = w * r ^ x * w⁻¹ := by rw [hu, conj_zpow]
  have e2 : s ^ x = w⁻¹ * r ^ x * w := by
    have := conj_zpow (a := w⁻¹) (b := r) (i := x)
    rw [inv_inv] at this
    rw [hs, this]
  have h2 : w⁻¹ * w⁻¹ = w := by
    have : w * w * w = 1 := by rw [← hw]; simp [pow_succ]
    rw [← mul_inv_rev, inv_eq_iff_mul_eq_one]
    exact this
  rw [e1, e2]
  have : r ^ x * (w * r ^ x * w⁻¹) * (w⁻¹ * r ^ x * w) = (r ^ x * w) ^ 3 := by
    calc r ^ x * (w * r ^ x * w⁻¹) * (w⁻¹ * r ^ x * w)
        = r ^ x * w * r ^ x * (w⁻¹ * w⁻¹) * r ^ x * w := by simp only [mul_assoc]
      _ = _ := by rw [h2]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [this]

/-- When `x + d` is pure, for a pure `x`. -/
lemma shift {x d : ℤ} (h : r ^ x * u ^ x * s ^ x = 1)
    (h' : r ^ (x + d) * u ^ (x + d) * s ^ (x + d) = 1) :
    s ^ x * r ^ d * (s ^ x)⁻¹ = (u ^ d * s ^ d)⁻¹ := by
  have h1 : r ^ x * u ^ x = (s ^ x)⁻¹ := eq_inv_of_mul_eq_one_left h
  have h2 : r ^ d * (s ^ x)⁻¹ * (u ^ d * s ^ d * s ^ x) = 1 := by
    rw [← h1, ← h', add_comm x d, zpow_add, zpow_add, zpow_add, ← zpow_add u, add_comm d x, zpow_add u]
    simp only [mul_assoc]
  refine eq_inv_of_mul_eq_one_left ?_
  have h3 : s ^ x * (r ^ d * (s ^ x)⁻¹ * (u ^ d * s ^ d * s ^ x)) * (s ^ x)⁻¹ = 1 := by
    rw [h2]; group
  rw [← h3]; group

end

/-- `x` is an odd pure value below `y`. -/
def Od (a b c : G) (y x : ℕ) : Prop := 0 < x ∧ x < y ∧ Pure a b c x

/-- At most one pair of odd pure values below `y` has distance 2. -/
theorem pair_two (H : Pts a b c D) (hm : Odd (orderOf (c * b))) {y : ℕ}
    (hmin : ∀ x : ℕ, 0 < x → x < y → Even x → ¬ Pure a b c x) {x₁ x₂ : ℕ}
    (h1 : Od a b c y x₁) (h1' : Od a b c y (x₁ + 2)) (h2 : Od a b c y x₂)
    (h2' : Od a b c y (x₂ + 2)) : x₁ = x₂ := by
  wlog hlt : x₂ < x₁ generalizing x₁ x₂
  · rcases Nat.lt_or_ge x₁ x₂ with h | h
    · exact (this h2 h2' h1 h1' h).symm
    · omega
  exfalso
  have o1 : ¬ Even x₁ := fun h => hmin _ h1.1 h1.2.1 h h1.2.2
  have o2 : ¬ Even x₂ := fun h => hmin _ h2.1 h2.2.1 h h2.2.2
  rw [Nat.not_even_iff_odd] at o1 o2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.a2
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.c2
  have hw : (b * a) ^ 3 = 1 := by
    have h3 : b * a * b * (a * b * a) = 1 := by
      rw [H.braid]
      have : b * a * b * (b * a * b) = b * a * (b * b) * a * b := by simp only [mul_assoc]
      rw [this, H.b2, mul_one, H.aa, H.b2]
    rw [← h3]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  set r := c * b with hr
  set w := b * a with hwd
  set s := w⁻¹ * r * w with hs
  set u := w * r * w⁻¹ with hu
  have P : ∀ x : ℤ, Pure a b c x ↔ r ^ x * u ^ x * s ^ x = 1 := fun x => cube_iff hw hs hu x
  have p1 := (P _).1 h1.2.2
  have p1' := (P _).1 h1'.2.2
  have p2 := (P _).1 h2.2.2
  have p2' := (P _).1 h2'.2.2
  push_cast at p1' p2'
  -- `s ^ t` commutes with `r ^ 2`, so with `r`
  set t : ℤ := (x₁ : ℤ) - x₂ with ht
  have e1 := (shift p1 p1').trans (shift p2 p2').symm
  have c2 : Commute (s ^ t) (r ^ (2 : ℤ)) := by
    have h3 : s ^ t = (s ^ (x₂ : ℤ))⁻¹ * s ^ (x₁ : ℤ) := by rw [ht, sub_eq_neg_add, zpow_add, zpow_neg]
    have h4 : s ^ t * r ^ (2 : ℤ) * (s ^ t)⁻¹ = r ^ (2 : ℤ) := by
      calc s ^ t * r ^ (2 : ℤ) * (s ^ t)⁻¹ = (s ^ (x₂ : ℤ))⁻¹ *
            (s ^ (x₁ : ℤ) * r ^ (2 : ℤ) * (s ^ (x₁ : ℤ))⁻¹) * s ^ (x₂ : ℤ) := by rw [h3]; group
        _ = _ := by rw [e1]; group
    exact mul_inv_eq_iff_eq_mul.1 h4
  have hr1 : (r ^ (2 : ℤ)) ^ ((orderOf r + 1) / 2) = r := by
    have h3 : r ^ (2 : ℤ) = r ^ 2 := by norm_cast
    obtain ⟨n, hn⟩ := hm
    rw [h3, ← pow_mul, show 2 * ((orderOf r + 1) / 2) = orderOf r + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  have c1 : Commute (s ^ t) r := by
    have := c2.pow_right ((orderOf r + 1) / 2)
    rwa [hr1] at this
  -- conjugation by `w` and `a`
  have hw1 : w⁻¹ = w * w := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [← hw]; simp [pow_succ]
  have k1 : w * r * w⁻¹ = u := rfl
  have k2 : w * s * w⁻¹ = r := by rw [hs]; group
  have k3 : w * u * w⁻¹ = s := by
    rw [hu, hs]
    have : w * (w * r * w⁻¹) * w⁻¹ = w * w * r * (w⁻¹ * w⁻¹) := by simp only [mul_assoc]
    rw [this, ← hw1]
    congr 1
    rw [hw1]
    calc w * w * (w * w) = w ^ 3 * w := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = w := by rw [hw, one_mul]
  have cj : ∀ {x x' z z' : G} (g : G), g * x * g⁻¹ = x' → g * z * g⁻¹ = z' → Commute x z →
      Commute x' z' := by
    rintro x x' z z' g rfl rfl h
    exact h.map (MulAut.conj g)
  have cz : ∀ {x x' : G} (g : G), g * x * g⁻¹ = x' → ∀ n : ℤ, g * x ^ n * g⁻¹ = x' ^ n := by
    rintro x x' g rfl n
    exact conj_zpow.symm
  have c3 : Commute (r ^ t) u := cj w (cz w k2 t) k1 c1
  have c4 : Commute (u ^ t) s := cj w (cz w k1 t) k3 c3
  have k4 : a * r * a⁻¹ = s⁻¹ := by
    have h3 : w⁻¹ = a * b := by rw [hwd, mul_inv_rev, ia, ib]
    rw [hs, h3, hwd, hr, ia, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev, mul_inv_rev,
      ia, ib, ic]
    rw [show a * b * (b * c * (b * a)) = a * (b * b) * c * (b * a) by simp only [mul_assoc], H.b2,
      mul_one]
    simp only [mul_assoc]
  have k5 : a * s * a⁻¹ = r⁻¹ := by
    have h3 : a * (a * r * a⁻¹) * a⁻¹ = a * s⁻¹ * a⁻¹ := by rw [k4]
    have h4 : a * (a * r * a⁻¹) * a⁻¹ = r := by
      rw [ia]
      calc a * (a * r * a) * a = a * a * r * (a * a) := by simp only [mul_assoc]
        _ = r := by rw [H.a2, one_mul, mul_one]
    rw [h4] at h3
    rw [h3]; group
  have c5 : Commute (r ^ t) s := by
    have h3 := cj a (cz a k5 t) k4 c1
    have h4 : (r⁻¹ : G) ^ t = (r ^ t)⁻¹ := inv_zpow _ _
    rw [h4] at h3
    simpa using h3.inv_inv
  have c6 : Commute (s ^ t) u := by
    exact cj w⁻¹ (x := r ^ t) (z := s) (by
      have h5 := cz w⁻¹ (x := r) (x' := s) (by rw [hs, inv_inv]) t
      exact h5) (by rw [← k3]; group) c5
  have crr : Commute (r ^ t) r := (Commute.refl r).zpow_left t
  -- `r ^ t` is a product, and so are its powers
  have h5 := shift (x := (x₂ : ℤ)) (d := t) p2 (by rw [ht]; simpa using p1)
  have h6 : r ^ t = (u ^ t * s ^ t)⁻¹ := by
    rw [← h5, ← (c5.zpow_right x₂).eq]; group
  have key : ∀ n : ℤ, r ^ ((x₂ : ℤ) + t * n) * u ^ ((x₂ : ℤ) + t * n) * s ^ ((x₂ : ℤ) + t * n) = 1 := by
    intro n
    have cus : Commute (u ^ t) (s ^ t) := c4.zpow_right t
    have h7 : r ^ (t * n) * (u ^ (t * n) * s ^ (t * n)) = 1 := by
      rw [zpow_mul, zpow_mul, zpow_mul, ← cus.mul_zpow, h6, inv_zpow, inv_mul_cancel]
    have d1 : Commute (r ^ (t * n)) (u ^ (x₂ : ℤ)) := by
      rw [zpow_mul]; exact (c3.zpow_left n).zpow_right _
    have d2 : Commute (r ^ (t * n)) (s ^ (x₂ : ℤ)) := by
      rw [zpow_mul]; exact (c5.zpow_left n).zpow_right _
    have d3 : Commute (u ^ (t * n)) (s ^ (x₂ : ℤ)) := by
      rw [zpow_mul]; exact (c4.zpow_left n).zpow_right _
    simp only [zpow_add]
    calc r ^ (x₂ : ℤ) * r ^ (t * n) * (u ^ (x₂ : ℤ) * u ^ (t * n)) * (s ^ (x₂ : ℤ) * s ^ (t * n))
        = r ^ (x₂ : ℤ) * (r ^ (t * n) * u ^ (x₂ : ℤ)) * (u ^ (t * n) * s ^ (x₂ : ℤ)) *
          s ^ (t * n) := by simp only [mul_assoc]
      _ = r ^ (x₂ : ℤ) * u ^ (x₂ : ℤ) * (r ^ (t * n) * s ^ (x₂ : ℤ)) * (u ^ (t * n) *
          s ^ (t * n)) := by rw [d1.eq, d3.eq]; simp only [mul_assoc]
      _ = r ^ (x₂ : ℤ) * u ^ (x₂ : ℤ) * s ^ (x₂ : ℤ) * (r ^ (t * n) * (u ^ (t * n) *
          s ^ (t * n))) := by rw [d2.eq]; simp only [mul_assoc]
      _ = 1 := by rw [p2, h7, one_mul]
  -- the greatest common divisor
  set T : ℕ := x₁ - x₂ with hT
  have htT : t = (T : ℤ) := by rw [ht, hT]; omega
  set δ := Nat.gcd T (orderOf r) with hδ
  have hodd : Odd δ := Odd.of_dvd_nat hm (Nat.gcd_dvd_right _ _)
  have hle : δ ≤ T := Nat.gcd_le_left _ (by omega)
  have hne : δ ≠ T := by
    rintro h
    rw [h] at hodd
    rcases o1 with ⟨n, hn⟩; rcases o2 with ⟨n', hn'⟩; rcases hodd with ⟨n'', hn''⟩; omega
  have hp : Pure a b c ((x₂ + δ : ℕ) : ℤ) := by
    rw [P]
    have h8 : ((x₂ + δ : ℕ) : ℤ) = (x₂ : ℤ) + t * Nat.gcdA T (orderOf r) +
        orderOf r * Nat.gcdB T (orderOf r) := by
      push_cast; rw [hδ, Nat.gcd_eq_gcd_ab, htT]; ring
    have h9 : ∀ (g z : G) (e : ℤ), (∃ v, z = v * r * v⁻¹) →
        z ^ (e + orderOf r * Nat.gcdB T (orderOf r)) = z ^ e := by
      rintro g z e ⟨v, rfl⟩
      rw [zpow_add, conj_zpow (i := _ * _), zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
      group
    rw [h8, h9 1 r _ ⟨1, by group⟩, h9 1 u _ ⟨w, rfl⟩, h9 1 s _ ⟨w⁻¹, by rw [inv_inv]⟩]
    exact key _
  refine hmin (x₂ + δ) (by have := h2.1; omega) (by have := h1.2.1; omega) ?_ hp
  exact o2.add_odd hodd

/-! ### Counting -/

/-- **Free numbers.** `O` is a set of odd numbers from 3 to `y - 1`, `y` even, with at most one pair
at distance 2. For `k` in `O` with `y - k` in `O` there are more than `2i` numbers `l < k` with `l`
and `k - l` not in `O`, where `i` counts the `k' < k` of the same kind (all at least `y / 2`). -/
theorem free_count {y k : ℕ} (hy : Even y) {O : ℕ → Prop} [DecidablePred O]
    (h0 : ∀ x, O x → 3 ≤ x ∧ x < y ∧ Odd x)
    (h2 : ∀ x x', O x → O (x + 2) → O x' → O (x' + 2) → x = x')
    (hk : O k) (hk' : O (y - k)) (hyk : y ≤ 2 * k) :
    2 * ((Finset.range k).filter fun k' => O k' ∧ O (y - k') ∧ y ≤ 2 * k').card <
      ((Finset.range k).filter fun l => 0 < l ∧ ¬ O l ∧ ¬ O (k - l)).card := by
  classical
  set R := (Finset.range k).filter fun k' => O k' ∧ O (y - k') ∧ y ≤ 2 * k' with hR
  set A := (Finset.range k).filter fun l => Odd l ∧ ¬ O l with hA
  obtain ⟨n, hn⟩ := hy
  obtain ⟨-, k1, q, hq⟩ := h0 k hk
  obtain ⟨k2, -, -⟩ := h0 _ hk'
  -- an injection of the smaller values into the odd numbers outside `O`
  let f : ℕ → ℕ := fun x => if ¬ O (x + 2) then x + 2 else if 2 * x = y then x - 2 else y - x + 2
  have hf : ∀ x ∈ R, f x ∈ A.erase 1 := by
    intro x hx
    simp only [hR, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨x5, x6, p, hp⟩ := h0 x x2
    obtain ⟨x7, -, p', hp'⟩ := h0 _ x3
    have x8 : x + 2 < k := by
      by_contra h
      have h3 : k = x + 2 := by omega
      have := h2 x (y - k) x2 (h3 ▸ hk) hk' (by rw [show y - k + 2 = y - x by omega]; exact x3)
      omega
    simp only [hA, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, f]
    split_ifs with c1 c2
    · have x9 : ¬ O (x - 2) := fun h => by
        have := h2 (x - 2) x h (by rwa [show x - 2 + 2 = x by omega]) x2 c1
        omega
      exact ⟨by omega, by omega, ⟨p - 1, by omega⟩, x9⟩
    · refine ⟨by omega, by omega, ⟨p' + 1, by omega⟩, fun h => ?_⟩
      have := h2 x (y - x) x2 c1 x3 h
      omega
    · exact ⟨by omega, by omega, ⟨p + 1, by omega⟩, c1⟩
  have hinj : Set.InjOn f R := by
    intro x hx x' hx' h
    simp only [hR, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hx'
    simp only [f] at h
    split_ifs at h with c1 c2 c3 c4 c5 c6
    all_goals first
      | omega
      | (exact h2 x x' hx.2.1 c1 hx'.2.1 (by assumption))
      | (exact h2 x x' hx.2.1 (by assumption) hx'.2.1 (by assumption))
  have c1 : R.card + 1 ≤ A.card := by
    have h3 := Finset.card_le_card_of_injOn f hf hinj
    have h4 : 1 ∈ A := by
      simp only [hA, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, odd_one, fun h => by have := (h0 1 h).1; omega⟩
    have := Finset.card_erase_add_one h4
    omega
  -- each such number gives two free ones
  have c2 : 2 * A.card ≤ ((Finset.range k).filter fun l => 0 < l ∧ ¬ O l ∧ ¬ O (k - l)).card := by
    have h3 : Disjoint A (A.image fun l => k - l) := by
      rw [Finset.disjoint_left]
      intro l h3 h4
      obtain ⟨l', h5, rfl⟩ := Finset.mem_image.1 h4
      simp only [hA, Finset.mem_filter, Finset.mem_range] at h3 h5
      obtain ⟨-, ⟨p, hp⟩, -⟩ := h3
      obtain ⟨-, ⟨p', hp'⟩, -⟩ := h5
      omega
    have h4 : (A.image fun l => k - l).card = A.card := Finset.card_image_of_injOn fun l h l' h' e => by
      simp only [hA, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at h h' e
      omega
    rw [two_mul]
    nth_rw 2 [← h4]
    rw [← Finset.card_union_of_disjoint h3]
    refine Finset.card_le_card fun l hl => ?_
    simp only [Finset.mem_filter, Finset.mem_range]
    have ev : ∀ l, Odd l → l < k → ¬ O (k - l) := by
      rintro l ⟨p, hp⟩ - h
      obtain ⟨-, -, p', hp'⟩ := h0 _ h
      omega
    rcases Finset.mem_union.1 hl with hl | hl
    · simp only [hA, Finset.mem_filter, Finset.mem_range] at hl
      obtain ⟨h5, ⟨p, hp⟩, h6⟩ := hl
      exact ⟨h5, by omega, h6, ev l ⟨p, hp⟩ h5⟩
    · obtain ⟨l', h5, rfl⟩ := Finset.mem_image.1 hl
      simp only [hA, Finset.mem_filter, Finset.mem_range] at h5
      obtain ⟨h5, ⟨p, hp⟩, h6⟩ := h5
      exact ⟨by omega, by omega, ev l' ⟨p, hp⟩ h5, by rwa [show k - (k - l') = l' by omega]⟩
  omega

end Dense
