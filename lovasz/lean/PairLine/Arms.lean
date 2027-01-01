import PairLine.Tree

/-! Trees of octagons around a set `W` of blocks. Outside `W` the 2-factor is the usual one: every
block has a special neighbour `M v`, and the octagons between a block and its parent are switched.
Inside `W` other edges may be changed; what is needed there is that a function that is constant along the
2-factor is constant on `W`. -/

set_option linter.unusedSectionVars false

namespace PairLine

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

section Block
variable (H : Base a b c z E) {S : Set (G ⧸ E)} {α : Type*} {f : G → α}
  (F : ∀ x : G, (x : G ⧸ E) ∈ S → f (x * c) = f x)
include H F

/-- Walking along the line of `g`. -/
lemma line_walk {g : G} (hg : (g : G ⧸ E) ∈ S) {n : ℕ} (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i < n → f (g * (b * c) ^ i * b) = f (g * (b * c) ^ i)) :
    f (g * (b * c) ^ n) = f (g * b) :=
  (walk f (fun x => (x : G ⧸ E) ∈ S) (fun x hx => by rwa [H.mk_mul H.bE]) F
    (fun x hx => by
      have e : x * c = x * b * (b * c) := by rw [← mul_assoc, H.rb]
      rwa [e, H.mk_mul H.rE, H.mk_mul H.bE]) g hg n h hn).1

/-- `z` carries a power of `b * c` to a power. -/
lemma pow_z (n : ℕ) : ∃ j : ℤ, ∀ g : G, g * z * (b * c) ^ n = g * (b * c) ^ j * z := by
  obtain ⟨j, hj⟩ := H.pow n
  refine ⟨j, fun g => ?_⟩
  rw [← hj, zpow_natCast]; simp only [← mul_assoc]; rw [H.rz]

/-- If all strands of a block but those of one octagon are constant, so are the last two. -/
lemma last {g : G} (hg : (g : G ⧸ E) ∈ S) (hm : 0 < orderOf (b * c))
    (h : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) → Plan.Z0 b z f x) : Plan.Z0 b z f g := by
  have key : ∀ i : ℤ, (b * c) ^ i ≠ 1 → Plan.Z0 b z f (g * (b * c) ^ i) := fun i hi =>
    h _ (H.mk_mul (E.zpow_mem H.rE i) g) fun ⟨t, ht, e⟩ =>
      hi (H.ind i (by rwa [mul_left_cancel e]))
  have hne : ∀ i : ℕ, 0 < i → i < orderOf (b * c) → (b * c) ^ i ≠ 1 := fun i h1 h2 h3 =>
    pow_ne_one_of_lt_orderOf h1.ne' h2 h3
  constructor
  · have := line_walk H F hg hm fun i h1 h2 => by
      have := (key i (by rw [zpow_natCast]; exact hne i h1 h2)).1
      rwa [zpow_natCast] at this
    rw [← this, pow_orderOf_eq_one, mul_one]
  · have := line_walk H F (g := g * z) (by rwa [H.mk_mul H.zE]) hm fun i h1 h2 => by
      obtain ⟨j, hj⟩ := pow_z H F i
      rw [hj]
      refine (key j fun h0 => hne i h1 h2 ?_).2
      have := hj z
      rw [h0, mul_one, H.zz, one_mul] at this
      exact this
    rw [← this, pow_orderOf_eq_one, mul_one]

/-- If all strands of a block but those of the octagons at `g` and `h = g (b c) ^ s` are constant, the values
at `g` move to `h`. -/
lemma two_eq {g h : G} (hg : (g : G ⧸ E) ∈ S) (hgh : (h : G ⧸ E) = g) (s : ℕ) (s0 : 0 < s)
    (sm : s < orderOf (b * c)) (hs : h = g * (b * c) ^ s)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Plan.Z0 b z f x) :
    f h = f (g * b) ∧ f g = f (h * b) ∧ f (h * z) = f (g * z * b) ∧ f (g * z) = f (h * z * b) := by
  set m := orderOf (b * c) with hmdef
  have nt : ∀ k : ℤ, ¬ (m : ℤ) ∣ k → (b * c) ^ k ≠ 1 := fun k hk h =>
    hk (orderOf_dvd_iff_zpow_eq_one.2 h)
  have key : ∀ i : ℤ, ¬ (m : ℤ) ∣ i → ¬ (m : ℤ) ∣ i - s → Plan.Z0 b z f (g * (b * c) ^ i) := by
    intro i h1 h2
    refine hz _ (H.mk_mul (E.zpow_mem H.rE i) g) (fun ⟨t, ht, e⟩ => ?_) fun ⟨t, ht, e⟩ => ?_
    · exact nt i h1 (H.ind i (by rwa [mul_left_cancel e]))
    · refine nt _ h2 (H.ind (i - s) ?_)
      rw [hs, mul_assoc] at e
      have := mul_left_cancel e
      rwa [zpow_sub, zpow_natCast, (Commute.refl (b * c)).zpow_left i |>.pow_right s |>.inv_right
        |>.eq, this, inv_mul_cancel_left]
  have nd : ∀ k : ℤ, 0 < k → k < m → ¬ (m : ℤ) ∣ k := fun k h1 h2 h3 =>
    absurd (Int.le_of_dvd h1 h3) (by omega)
  have nd' : ∀ k : ℤ, k < 0 → -m < k → ¬ (m : ℤ) ∣ k := fun k h1 h2 h3 =>
    nd (-k) (by omega) (by omega) ((dvd_neg).2 h3)
  have hh : (h : G ⧸ E) ∈ S := by rwa [hgh]
  -- both lines, from `g` to `h` and from `h` to `g`
  have a1 : f h = f (g * b) := by
    rw [hs]
    refine line_walk H F hg s0 fun i h1 h2 => ?_
    have := (key i (nd _ (by omega) (by omega)) (nd' _ (by omega) (by omega))).1
    rwa [zpow_natCast] at this
  have back : ∀ i : ℕ, h * (b * c) ^ i = g * (b * c) ^ (s + i) := fun i => by
    rw [hs, mul_assoc, ← pow_add]
  have a2 : f g = f (h * b) := by
    have := line_walk H F hh (n := m - s) (by omega) fun i h1 h2 => by
      have := (key (s + i : ℕ) (nd _ (by omega) (by omega)) (nd _ (by omega) (by omega))).1
      rwa [zpow_natCast, ← back] at this
    rw [← this, back, show s + (m - s) = m by omega, hmdef, pow_orderOf_eq_one, mul_one]
  -- the position of `h` on the other line
  obtain ⟨s', hs'0, hs'm, hs'⟩ : ∃ s' : ℕ, 0 < s' ∧ s' < m ∧
      ∀ x : G, x * z * (b * c) ^ s' = x * (b * c) ^ s * z := by
    obtain ⟨k, hk⟩ := H.pow s
    have hk' : (b * c) ^ (k % m) = (b * c) ^ k := zpow_mod_orderOf _ _
    have k0 := Int.emod_nonneg k (show (m : ℤ) ≠ 0 by omega)
    have k1 := Int.emod_lt_of_pos k (show (0 : ℤ) < m by omega)
    have e : (b * c) ^ (k % m).toNat = z * (b * c) ^ s * z := by
      rw [← zpow_natCast, Int.toNat_of_nonneg k0, hk', ← hk, zpow_natCast]
    refine ⟨(k % m).toNat, ?_, by omega, fun x => ?_⟩
    · by_contra h0
      have h0' : (k % m).toNat = 0 := by omega
      rw [h0', pow_zero] at e
      have : (b * c) ^ s = 1 := by
        have := congrArg (fun y => z * y * z) e
        simp only [← mul_assoc] at this
        rw [mul_one, H.zz, one_mul, H.rz] at this
        exact this.symm
      exact pow_ne_one_of_lt_orderOf s0.ne' sm this
    · rw [e]; simp only [← mul_assoc]; rw [H.rz]
  have key2 : ∀ i : ℕ, 0 < i → i < m → i ≠ s' →
      f (g * z * (b * c) ^ i * b) = f (g * z * (b * c) ^ i) := by
    intro i i0 im is
    obtain ⟨j, hj⟩ := pow_z H F i
    rw [hj]
    refine (key j (fun h0 => ?_) fun h0 => ?_).2
    · have h1 := orderOf_dvd_iff_zpow_eq_one.1 h0
      have := hj z
      rw [h1, mul_one, H.zz, one_mul] at this
      exact pow_ne_one_of_lt_orderOf i0.ne' im this
    · have h1 := orderOf_dvd_iff_zpow_eq_one.1 h0
      rw [zpow_sub, mul_inv_eq_one, zpow_natCast] at h1
      have h2 := hj g
      rw [h1, ← hs'] at h2
      exact is (pow_injOn_Iio_orderOf (Set.mem_Iio.2 im) (Set.mem_Iio.2 hs'm)
        (mul_left_cancel h2))
  have hgz : ((g * z : G) : G ⧸ E) ∈ S := by rwa [H.mk_mul H.zE]
  have hhz : ((h * z : G) : G ⧸ E) ∈ S := by rwa [H.mk_mul H.zE]
  have ez : h * z = g * z * (b * c) ^ s' := by rw [hs', hs]
  have b1 : f (h * z) = f (g * z * b) := by
    rw [ez]
    exact line_walk H F hgz hs'0 fun i h1 h2 => key2 i h1 (by omega) (by omega)
  have b2 : f (g * z) = f (h * z * b) := by
    have back : ∀ i : ℕ, h * z * (b * c) ^ i = g * z * (b * c) ^ (s' + i) := fun i => by
      rw [ez, mul_assoc, ← pow_add]
    have := line_walk H F hhz (n := m - s') (by omega) fun i h1 h2 => by
      rw [back]; exact key2 _ (by omega) (by omega) (by omega)
    rw [← this, back, show s' + (m - s') = m by omega, hmdef, pow_orderOf_eq_one, mul_one]
  exact ⟨a1, a2, b1, b2⟩

lemma two_aux {g h : G} (hg : (g : G ⧸ E) ∈ S) (hgh : (h : G ⧸ E) = g) (s : ℕ) (s0 : 0 < s)
    (sm : s < orderOf (b * c)) (hs : h = g * (b * c) ^ s)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Plan.Z0 b z f x) (hc : Plan.CR b z f g) : Plan.CR b z f h := by
  obtain ⟨a1, a2, b1, b2⟩ := two_eq H F hg hgh s s0 sm hs hz
  exact ⟨by rw [a1, hc.2, b2], by rw [← a2, hc.1, b1]⟩

/-- If all strands of a block but those of two octagons are constant, the values at one of them move to
the other. -/
lemma carry {g h : G} (hg : (g : G ⧸ E) ∈ S) (hgh : (h : G ⧸ E) = g)
    (hm : 0 < orderOf (b * c)) (hne : ¬ ∃ t, V4 b z t ∧ h = g * t)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Plan.Z0 b z f x) :
    ∃ t, V4 b z t ∧ (∃ i : ℤ, h = g * (b * c) ^ i * (b * t)) ∧ ∀ s, V4 b z s → f (h * s) = f (g * t * s) := by
  obtain ⟨i, t, ht, e⟩ := H.form' hgh.symm
  have hi : (b * c) ^ (i % orderOf (b * c)) = (b * c) ^ i := zpow_mod_orderOf _ _
  have k0 := Int.emod_nonneg i (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
  have k1 := Int.emod_lt_of_pos i (show (0 : ℤ) < orderOf (b * c) by omega)
  have e1 : (b * c) ^ (i % orderOf (b * c)).toNat = (b * c) ^ i := by
    rw [← zpow_natCast, Int.toNat_of_nonneg k0, hi]
  have hh : h * t⁻¹ = g * (b * c) ^ (i % orderOf (b * c)).toNat := by
    rw [e1, e, mul_inv_cancel_right]
  obtain ⟨a1, a2, b1, b2⟩ := two_eq H F (h := h * t⁻¹) hg (by rw [H.mk_mul (E.inv_mem (H.v4_mem ht)), hgh]) _
    (by
      by_contra h0
      have h0' : (i % orderOf (b * c)).toNat = 0 := by omega
      rw [h0', pow_zero, mul_one] at hh
      exact hne ⟨t, ht, by rw [← hh, inv_mul_cancel_right]⟩) (by omega) hh
    (fun x hx h1 h2 => hz x hx h1 fun ⟨s, hs, h3⟩ => h2 ⟨t * s, H.v4_mul ht hs, by
      rw [h3, mul_assoc h, inv_mul_cancel_left]⟩)
  have key : ∀ s, V4 b z s → f (h * t⁻¹ * s) = f (g * b * s) := by
    rintro s (h | h | h | h) <;> rw [h]
    · rw [mul_one, mul_one, a1]
    · rw [← a2, H.rb]
    · rw [b1, H.zb]
    · rw [← mul_assoc, ← mul_assoc, ← b2, H.zb (g * b), H.rb]
  refine ⟨b * t, H.v4_mul (by simp [V4]) ht, ⟨i, by rw [← mul_assoc b, H.bb, one_mul, e]⟩, fun s hs => ?_⟩
  have := key (t * s) (H.v4_mul ht hs)
  rw [mul_assoc h, inv_mul_cancel_left] at this
  rw [this]; simp only [mul_assoc]

/-- If all strands of a block but those of two octagons are constant and the lines cross at one of
the two, they cross at the other. -/
lemma two {g h : G} (hg : (g : G ⧸ E) ∈ S) (hgh : (h : G ⧸ E) = g)
    (hm : 0 < orderOf (b * c)) (hne : ¬ ∃ t, V4 b z t ∧ h = g * t)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Plan.Z0 b z f x) (hc : Plan.CR b z f g) : Plan.CR b z f h := by
  obtain ⟨i, t, ht, e⟩ := H.form' hgh.symm
  have hi : (b * c) ^ (i % orderOf (b * c)) = (b * c) ^ i := zpow_mod_orderOf _ _
  have k0 := Int.emod_nonneg i (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
  have k1 := Int.emod_lt_of_pos i (show (0 : ℤ) < orderOf (b * c) by omega)
  have e1 : (b * c) ^ (i % orderOf (b * c)).toNat = (b * c) ^ i := by
    rw [← zpow_natCast, Int.toNat_of_nonneg k0, hi]
  rw [← e1] at e
  have hh : h * t⁻¹ = g * (b * c) ^ (i % orderOf (b * c)).toNat := by
    rw [e, mul_inv_cancel_right]
  have := two_aux H F (h := h * t⁻¹) hg (by rw [H.mk_mul (E.inv_mem (H.v4_mem ht)), hgh]) _
    (by
      by_contra h0
      have h0' : (i % orderOf (b * c)).toNat = 0 := by omega
      rw [h0', pow_zero, mul_one] at e
      exact hne ⟨t, ht, e⟩) (by omega) hh
    (fun x hx h1 h2 => hz x hx h1 fun ⟨s, hs, h3⟩ => h2 ⟨t * s, H.v4_mul ht hs, by
      rw [h3, mul_assoc h, inv_mul_cancel_left]⟩) hc
  have := Plan.CR_v4 H ht this
  rwa [inv_mul_cancel_right] at this

/-- If all strands of a block are constant, the function is constant on it. -/
lemma block_const (hm : 0 < orderOf (b * c)) {v : G ⧸ E} (hv : v ∈ S)
    (h0 : ∀ x : G, (x : G ⧸ E) = v → Plan.Z0 b z f x) {q : G} (hq : (q : G ⧸ E) = v)
    (h1 : f (q * z) = f q) (x : G) (hx : (x : G ⧸ E) = v) : f x = f q := by
  have line : ∀ y : G, (y : G ⧸ E) = v → ∀ n : ℕ, f (y * (b * c) ^ n) = f y := by
    intro y hy n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [line_walk H F (by rwa [hy]) hn fun i _ _ =>
        (h0 _ (by rw [H.mk_mul (E.pow_mem H.rE i), hy])).1, (h0 y hy).1]
  have linez : ∀ y : G, (y : G ⧸ E) = v → ∀ n : ℤ, f (y * (b * c) ^ n) = f y := by
    intro y hy n
    have k0 := Int.emod_nonneg n (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
    have := line y hy (n % orderOf (b * c)).toNat
    rwa [← zpow_natCast, Int.toNat_of_nonneg k0, zpow_mod_orderOf] at this
  obtain ⟨i, t, ht, rfl⟩ := H.form' (hq.trans hx.symm)
  have hy : ((q * (b * c) ^ i : G) : G ⧸ E) = v := by rw [H.mk_mul (E.zpow_mem H.rE i), hq]
  have e1 := linez q hq i
  have e2 : f (q * (b * c) ^ i * z) = f q := by
    obtain ⟨j, hj⟩ := H.pow i
    have : q * (b * c) ^ i * z = q * z * (b * c) ^ j := by
      rw [← hj]; simp only [← mul_assoc]; rw [H.rz]
    rw [this, linez _ (by rw [H.mk_mul H.zE, hq]), h1]
  obtain ⟨k1, k2⟩ := h0 _ hy
  rcases ht with e | e | e | e <;> rw [e]
  · rw [mul_one, e1]
  · rw [k1, e1]
  · exact e2
  · rw [← mul_assoc, k2, e2]

end Block

/-- Rooted trees on the blocks outside `W`, with roots attached to `W`. `rep v` lies in the octagon that
joins `v` to its parent. `M v` is the partner of `v`. -/
structure Arms (a b z : G) (E : Subgroup G) where
  W : Set (G ⧸ E)
  M : G ⧸ E → G ⧸ E
  par : G ⧸ E → G ⧸ E
  rk : G ⧸ E → ℕ
  N : ℕ
  rep : G ⧸ E → G
  rep1 : ∀ v, v ∉ W → (rep v : G ⧸ E) = v
  rep2 : ∀ v, v ∉ W → ((rep v * a : G) : G ⧸ E) = par v
  rkl : ∀ v, v ∉ W → rk (par v) < rk v
  rkN : ∀ v, rk v ≤ N
  MM : ∀ v, M (M v) = v
  sp : ∀ v, v ∉ W → par v = M v ∨ (M v ∉ W ∧ par (M v) = v)

namespace Arms
variable (P : Arms a b z E)

/-- `x` lies in an octagon of the tree. -/
def Sw (x : G) : Prop := ∃ u, u ∉ P.W ∧ ∃ t, V4 b z t ∧ (x = P.rep u * t ∨ x = P.rep u * a * b * t)

/-- `f` is constant along the 2-factor, outside `W`. -/
structure Inv {α : Type*} (c : G) (f : G → α) : Prop where
  fc : ∀ x : G, (x : G ⧸ E) ∉ P.W → f (x * c) = f x
  fa : ∀ x : G, (x : G ⧸ E) ∉ P.W → P.Sw x → f (x * a) = f x
  fb : ∀ x : G, (x : G ⧸ E) ∉ P.W → ¬ P.Sw x → f (x * b) = f x

variable (H : Base a b c z E)
include H

lemma sw_v4 {x t : G} (ht : V4 b z t) (h : P.Sw x) : P.Sw (x * t) := by
  obtain ⟨u, h1, s, hs, h | h⟩ := h
  · exact ⟨u, h1, s * t, H.v4_mul hs ht, Or.inl (by rw [h, mul_assoc])⟩
  · exact ⟨u, h1, s * t, H.v4_mul hs ht, Or.inr (by rw [h, mul_assoc])⟩

lemma sw_v4' {x t : G} (ht : V4 b z t) (h : ¬ P.Sw x) : ¬ P.Sw (x * t) := fun h' => h (by
  have := P.sw_v4 H (H.v4_inv ht) h'
  rwa [mul_inv_cancel_right] at this)

lemma sw_ab {x : G} (h : P.Sw x) : P.Sw (x * a * b) := by
  obtain ⟨u, h1, s, hs, h | h⟩ := h
  · obtain ⟨t, ht, e⟩ := H.v4_ab hs
    exact ⟨u, h1, t, ht, Or.inr (by rw [h, e])⟩
  · obtain ⟨t, ht, e⟩ := H.v4_ab hs
    refine ⟨u, h1, z * t, H.v4_mul (by simp [V4]) ht, Or.inl ?_⟩
    rw [h, e, H.abab]

lemma sw_a {x : G} (h : P.Sw x) : P.Sw (x * a) := by
  have := P.sw_v4 H (t := b) (by simp [V4]) (P.sw_ab H h)
  rwa [H.rb] at this

/-- An octagon of the tree has a side outside `W`. -/
lemma sw_out {x : G} (h : P.Sw x) : (x : G ⧸ E) ∉ P.W ∨ ((x * a : G) : G ⧸ E) ∉ P.W := by
  obtain ⟨u, h1, t, ht, rfl | rfl⟩ := h
  · left; rwa [H.mk_mul (H.v4_mem ht), P.rep1 u h1]
  · right; rwa [Plan.mk_ta H ht, H.mk_aba', P.rep1 u h1]

/-- The strands of the tree octagons at a block. -/
lemma cls {x : G} {v : G ⧸ E} (hx : (x : G ⧸ E) = v) (h : P.Sw x) :
    (v ∉ P.W ∧ ∃ t, V4 b z t ∧ x = P.rep v * t) ∨
    (∃ u, u ∉ P.W ∧ P.par u = v ∧ ∃ t, V4 b z t ∧ x = P.rep u * a * b * t) := by
  obtain ⟨u, h1, t, ht, h | h⟩ := h
  · have : u = v := by rw [← hx, h, H.mk_mul (H.v4_mem ht), P.rep1 u h1]
    subst this
    exact Or.inl ⟨h1, t, ht, h⟩
  · refine Or.inr ⟨u, h1, ?_, t, ht, h⟩
    rw [← hx, h, H.mk_mul (H.v4_mem ht), H.mk_mul H.bE, P.rep2 u h1]

lemma sw_rep {u : G ⧸ E} (h1 : u ∉ P.W) : P.Sw (P.rep u) :=
  ⟨u, h1, 1, by simp [V4], by simp⟩

variable {α : Type*} {f : G → α} (F : P.Inv c f)
include F

lemma fa4 {x : G} (hx : (x : G ⧸ E) ∉ P.W) (h : P.Sw x) :
    f (x * a) = f x ∧ f (x * a * b) = f (x * z * b) ∧ f (x * z * a) = f (x * z) ∧
      f (x * z * a * b) = f (x * b) := by
  have k : ∀ t, V4 b z t → f (x * t * a) = f (x * t) := fun t ht =>
    F.fa _ (by rwa [H.mk_mul (H.v4_mem ht)]) (P.sw_v4 H ht h)
  refine ⟨by simpa using k 1 (by simp [V4]), ?_, k z (by simp [V4]), ?_⟩
  · have := k (z * b) (by simp [V4])
    rw [← mul_assoc] at this
    rw [← this, ← H.aba, H.ra]
  · have := k b (by simp [V4])
    rw [← this, ← H.bab, H.rb]

lemma cross {x : G} (hx : (x : G ⧸ E) ∉ P.W) (h : P.Sw x) :
    Plan.Z0 b z f (x * a * b) ↔ Plan.CR b z f x := by
  obtain ⟨h1, h2, h3, h4⟩ := P.fa4 H F hx h
  have e1 : x * a * b * z = x * z * a * b := by rw [← H.zb, ← H.za]
  rw [Plan.Z0, Plan.CR, H.rb, e1, H.rb, h1, h2, h3, h4]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

lemma cross' {x : G} (hx : (x : G ⧸ E) ∉ P.W) (h : P.Sw x) (h0 : Plan.Z0 b z f x) :
    Plan.CR b z f (x * a * b) := by
  obtain ⟨h1, h2, h3, h4⟩ := P.fa4 H F hx h
  have e1 : x * a * b * z = x * z * a * b := by rw [← H.zb, ← H.za]
  rw [Plan.CR, H.rb, e1, H.rb, h1, h2, h3, h4]
  exact ⟨h0.2, h0.1.symm⟩

lemma nonsw {x : G} (hx : (x : G ⧸ E) ∉ P.W) (h : ¬ P.Sw x) : Plan.Z0 b z f x :=
  ⟨F.fb _ hx h, F.fb _ (by rwa [H.mk_mul H.zE]) (P.sw_v4' H (by simp [V4]) h)⟩

/-- Upwards along the trees. -/
lemma up (hm : 0 < orderOf (b * c)) : ∀ n : ℕ, ∀ v, v ∉ P.W → P.N - P.rk v ≤ n →
    (P.par v = P.M v → Plan.Z0 b z f (P.rep v)) ∧
      (P.par v ≠ P.M v → Plan.Z0 b z f (P.rep v * a * b)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv hn
  have IH : ∀ u, u ∉ P.W → P.par u = v → (P.par u = P.M u → Plan.Z0 b z f (P.rep u)) ∧
      (P.par u ≠ P.M u → Plan.Z0 b z f (P.rep u * a * b)) := by
    intro u h1 h3
    have l := P.rkl u h1
    have l2 := P.rkN u
    rw [h3] at l
    exact ih (P.N - P.rk u) (by omega) u h1 le_rfl
  have rv := P.rep1 v hv
  have S : ∀ x : G, (x : G ⧸ E) ∈ P.Wᶜ → f (x * c) = f x := F.fc
  constructor
  · intro hA
    refine last H S (by change _ ∉ P.W; rwa [rv]) hm fun x hx hx' => ?_
    rw [rv] at hx
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨-, h⟩ | ⟨u, h1, h3, t, ht, rfl⟩
      · exact absurd h hx'
      · refine Plan.Z0_v4 H ht ((IH u h1 h3).2 fun h4 => ?_)
        have e : u = P.par v := by rw [hA, ← h3, h4, P.MM]
        have l1 := P.rkl u h1
        have l2 := P.rkl v hv
        rw [h3] at l1; rw [← e] at l2
        omega
    · exact P.nonsw H F (by rwa [hx]) tg
  · intro hA
    obtain ⟨mW, mp⟩ := (P.sp v hv).resolve_left hA
    have mr := P.rep1 _ mW
    set g := P.rep (P.M v) * a * b with hgdef
    have hg : (g : G ⧸ E) = v := by rw [hgdef, H.mk_mul H.bE, P.rep2 _ mW, mp]
    have cg : Plan.CR b z f g := P.cross' H F (by rwa [mr]) (P.sw_rep H mW)
      ((IH _ mW mp).1 (by rw [mp, P.MM]))
    refine (P.cross H F (by rwa [rv]) (P.sw_rep H hv)).2 ?_
    refine two H S (g := g) (by change _ ∉ P.W; rwa [hg]) (by rw [rv, hg]) hm ?_ ?_ cg
    · rintro ⟨t, ht, e⟩
      have e2 : ((g * a : G) : G ⧸ E) = P.par v := by
        rw [← P.rep2 v hv, e, Plan.mk_ta H ht]
      rw [hgdef, H.mk_aba', mr] at e2
      exact hA e2.symm
    · intro x hx hx1 hx2
      rw [hg] at hx
      by_cases tg : P.Sw x
      · rcases P.cls H hx tg with ⟨-, h⟩ | ⟨u, h1, h3, t, ht, rfl⟩
        · exact absurd h hx2
        · refine Plan.Z0_v4 H ht ((IH u h1 h3).2 fun h4 => hx1 ⟨t, ht, ?_⟩)
          have : u = P.M v := by rw [← h3, h4, P.MM]
          rw [hgdef, ← this]
      · exact P.nonsw H F (by rwa [hx]) tg

/-- The octagon to a child that is not the partner is quiet at the parent. -/
lemma child (hm : 0 < orderOf (b * c)) {u : G ⧸ E} (hu : u ∉ P.W) (h : P.par u ≠ P.M u) :
    Plan.Z0 b z f (P.rep u * a * b) := (P.up H F hm _ u hu le_rfl).2 h

/-- At a block of `W` whose partner is a child, the lines cross at the partner's octagon. -/
lemma partner (hm : 0 < orderOf (b * c)) {u : G ⧸ E} (hu : u ∉ P.W) (h : P.par u = P.M u) :
    Plan.CR b z f (P.rep u * a * b) :=
  P.cross' H F (by rwa [P.rep1 u hu]) (P.sw_rep H hu) ((P.up H F hm _ u hu le_rfl).1 h)

/-- Downwards along the trees. -/
theorem down (hm : 0 < orderOf (b * c)) (u : α) (hW : ∀ x : G, (x : G ⧸ E) ∈ P.W → f x = u) (x : G) :
    f x = u := by
  have S : ∀ x : G, (x : G ⧸ E) ∈ P.Wᶜ → f (x * c) = f x := F.fc
  suffices all : ∀ n : ℕ, ∀ v, P.rk v ≤ n → ∀ x : G, (x : G ⧸ E) = v → f x = u from
    all _ _ le_rfl x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hn
  by_cases hv : v ∈ P.W
  · intro x hx; exact hW x (by rwa [hx])
  have l := P.rkl v hv
  have rv := P.rep1 v hv
  have par := ih _ (by omega) (P.par v) le_rfl
  have k : ∀ t, V4 b z t → f (P.rep v * t) = u := fun t ht => by
    rw [← F.fa _ (by rwa [H.mk_mul (H.v4_mem ht), rv]) (P.sw_v4 H ht (P.sw_rep H hv))]
    exact par _ (by rw [Plan.mk_ta H ht, P.rep2 v hv])
  have k1 := k 1 (by simp [V4])
  have k2 := k b (by simp [V4])
  have k3 := k z (by simp [V4])
  have k4 := k (z * b) (by simp [V4])
  rw [mul_one] at k1
  rw [← mul_assoc] at k4
  have zr : Plan.Z0 b z f (P.rep v) := ⟨by rw [k2, k1], by rw [k4, k3]⟩
  have oth : ∀ x : G, (x : G ⧸ E) = v → (∀ t, V4 b z t → P.par v ≠ P.M v →
      x ≠ P.rep (P.M v) * a * b * t) → Plan.Z0 b z f x := by
    intro x hx hx1
    by_cases tg : P.Sw x
    · rcases P.cls H hx tg with ⟨-, t, ht, rfl⟩ | ⟨u, h1, h3, t, ht, rfl⟩
      · exact Plan.Z0_v4 H ht zr
      · refine Plan.Z0_v4 H ht (P.child H F hm h1 fun h4 => ?_)
        have e : u = P.M v := by rw [← h3, h4, P.MM]
        refine hx1 t ht (fun h5 => ?_) (by rw [← e])
        have l1 := P.rkl u h1
        rw [h3, e, ← h5] at l1
        omega
    · exact P.nonsw H F (by rwa [hx]) tg
  have zv : ∀ x : G, (x : G ⧸ E) = v → Plan.Z0 b z f x := by
    intro x hx
    by_cases h : ∃ t, V4 b z t ∧ P.par v ≠ P.M v ∧ x = P.rep (P.M v) * a * b * t
    · obtain ⟨t, ht, hA, rfl⟩ := h
      obtain ⟨mW, mp⟩ := (P.sp v hv).resolve_left hA
      have hg : ((P.rep (P.M v) * a * b : G) : G ⧸ E) = v := by
        rw [H.mk_mul H.bE, P.rep2 _ mW, mp]
      exact Plan.Z0_v4 H ht (last H S (by change _ ∉ P.W; rwa [hg]) hm fun y hy hy1 =>
        oth y (hy.trans hg) fun s hs _ e => hy1 ⟨s, hs, e⟩)
    · exact oth x hx fun t ht hA e => h ⟨t, ht, hA, e⟩
  intro x hx
  rw [block_const H S hm hv zv rv (by rw [k3, k1]) x hx, k1]

end Arms
end PairLine
