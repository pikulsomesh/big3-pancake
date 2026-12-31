import PairLine.Core

/-! The rooted tree of octagons on the blocks, and the proof that a function that is constant along
the 2-factor is constant. -/

set_option linter.unusedSectionVars false

namespace PairLine

universe u
variable {G : Type u} [Group G] {a b c z : G} {E : Subgroup G}

/-- A rooted tree on the blocks outside `Z`. `rep v` lies in the octagon that joins `v` to its
parent. `A` is the set of blocks whose special neighbour is the parent; all others have exactly one
special neighbour, a child in `A` or a block of `Z`. -/
structure Plan (a b z : G) (E : Subgroup G) where
  Z : Set (G ⧸ E)
  r : G ⧸ E
  par : G ⧸ E → G ⧸ E
  rk : G ⧸ E → ℕ
  N : ℕ
  rep : G ⧸ E → G
  A : Set (G ⧸ E)
  hr : r ∉ Z
  rep1 : ∀ v, v ∉ Z → v ≠ r → (rep v : G ⧸ E) = v
  rep2 : ∀ v, v ∉ Z → v ≠ r → ((rep v * a : G) : G ⧸ E) = par v
  parZ : ∀ v, v ∉ Z → v ≠ r → par v ∉ Z
  rkl : ∀ v, v ∉ Z → v ≠ r → rk (par v) < rk v
  rkN : ∀ v, rk v ≤ N
  ZZ : ∀ x : G, (x : G ⧸ E) ∈ Z → ((x * a : G) : G ⧸ E) ∉ Z
  spec : ∀ v, v ∉ Z → v ∉ A → ∃ g : G, (g : G ⧸ E) = v ∧
    ((∃ u, u ∉ Z ∧ u ≠ r ∧ u ∈ A ∧ par u = v ∧ g = rep u * a * b) ∨ ((g * a : G) : G ⧸ E) ∈ Z) ∧
    (∀ u, u ∉ Z → u ≠ r → u ∈ A → par u = v → ∃ t, V4 b z t ∧ rep u * a * b = g * t) ∧
    (∀ x : G, (x : G ⧸ E) = v → ((x * a : G) : G ⧸ E) ∈ Z → ∃ t, V4 b z t ∧ x = g * t)
  wait : ∀ v, v ∉ Z → v ∈ A → v ≠ r ∧ (∀ u, u ∉ Z → u ≠ r → par u = v → u ∉ A) ∧
    ∀ x : G, (x : G ⧸ E) = v → ((x * a : G) : G ⧸ E) ∉ Z

namespace Plan
variable (P : Plan a b z E)

/-- `x` lies in an octagon of the tree. -/
def Sw (x : G) : Prop := ∃ u, u ∉ P.Z ∧ u ≠ P.r ∧ ∃ t, V4 b z t ∧
  (x = P.rep u * t ∨ x = P.rep u * a * b * t)

/-- `x`, outside the exploded blocks, uses its `a`-edge. -/
def Tog (x : G) : Prop := P.Sw x ∨ ((x * a : G) : G ⧸ E) ∈ P.Z

/-- `f` is constant along the 2-factor. -/
structure Inv {α : Type*} (c : G) (f : G → α) : Prop where
  fc : ∀ x : G, (x : G ⧸ E) ∉ P.Z → f (x * c) = f x
  fa : ∀ x : G, (x : G ⧸ E) ∉ P.Z → P.Tog x → f (x * a) = f x
  fb : ∀ x : G, (x : G ⧸ E) ∉ P.Z → ¬ P.Tog x → f (x * b) = f x
  za : ∀ x : G, (x : G ⧸ E) ∈ P.Z → f (x * a) = f x
  zb : ∀ x : G, (x : G ⧸ E) ∈ P.Z → f (x * b) = f x

variable (H : Base a b c z E)
include H

lemma mk_ta {t : G} (ht : V4 b z t) (x : G) : ((x * t * a : G) : G ⧸ E) = (x * a : G) := by
  obtain ⟨s, hs, h⟩ := H.v4_ab ht
  have := h x
  have e : x * t * a = x * a * b * s * b := by rw [← this, H.rb]
  rw [e, H.mk_mul H.bE, H.mk_mul (H.v4_mem hs), H.mk_mul H.bE]

lemma sw_v4 {x t : G} (ht : V4 b z t) (h : P.Sw x) : P.Sw (x * t) := by
  obtain ⟨u, h1, h2, s, hs, h | h⟩ := h
  · exact ⟨u, h1, h2, s * t, H.v4_mul hs ht, Or.inl (by rw [h, mul_assoc])⟩
  · exact ⟨u, h1, h2, s * t, H.v4_mul hs ht, Or.inr (by rw [h, mul_assoc])⟩

lemma tog_v4 {x t : G} (ht : V4 b z t) (h : P.Tog x) : P.Tog (x * t) := by
  rcases h with h | h
  · exact Or.inl (P.sw_v4 H ht h)
  · exact Or.inr (by rwa [mk_ta H ht])

lemma tog_v4' {x t : G} (ht : V4 b z t) (h : ¬ P.Tog x) : ¬ P.Tog (x * t) := fun h' => h (by
  have := P.tog_v4 H (H.v4_inv ht) h'
  rwa [mul_inv_cancel_right] at this)

lemma tog_ab {x : G} (h : P.Tog x) (hx : ((x * a : G) : G ⧸ E) ∉ P.Z) : P.Tog (x * a * b) := by
  rcases h with ⟨u, h1, h2, s, hs, h | h⟩ | h
  · obtain ⟨t, ht, e⟩ := H.v4_ab hs
    exact Or.inl ⟨u, h1, h2, t, ht, Or.inr (by rw [h, e])⟩
  · obtain ⟨t, ht, e⟩ := H.v4_ab hs
    refine Or.inl ⟨u, h1, h2, z * t, H.v4_mul (by simp [V4]) ht, Or.inl ?_⟩
    rw [h, e, H.abab]
  · exact absurd h hx

/-- Both strands of the octagon at `x`, on the side of `x`, are constant. -/
def Z0 {α : Type*} (b z : G) (f : G → α) (x : G) : Prop :=
  f (x * b) = f x ∧ f (x * z * b) = f (x * z)

/-- The two lines cross at the octagon of `x`. -/
def CR {α : Type*} (b z : G) (f : G → α) (x : G) : Prop :=
  f x = f (x * z * b) ∧ f (x * b) = f (x * z)

variable {α : Type*} {f : G → α}

lemma Z0_v4 {x t : G} (ht : V4 b z t) (h : Z0 b z f x) : Z0 b z f (x * t) := by
  obtain ⟨h1, h2⟩ := h
  have e1 : x * b * z = x * z * b := (H.zb x).symm
  have e2 : x * z * b * z = x * b := by rw [H.zb, H.rz]
  rcases ht with e | e | e | e <;> rw [e]
  · rw [mul_one]; exact ⟨h1, h2⟩
  · exact ⟨by rw [H.rb, h1], by rw [e1, H.rb, h2]⟩
  · exact ⟨h2, by rw [H.rz, h1]⟩
  · rw [← mul_assoc]; exact ⟨by rw [H.rb, h2], by rw [e2, H.rb, h1]⟩

lemma CR_v4 {x t : G} (ht : V4 b z t) (h : CR b z f x) : CR b z f (x * t) := by
  obtain ⟨h1, h2⟩ := h
  rcases ht with e | e | e | e <;> subst_vars <;>
    simp_all [CR, ← mul_assoc, H.rb, H.rz, H.zb]

variable (F : P.Inv c f)
include F

lemma fa4 {x : G} (hx : (x : G ⧸ E) ∉ P.Z) (h : P.Tog x) :
    f (x * a) = f x ∧ f (x * a * b) = f (x * z * b) ∧ f (x * z * a) = f (x * z) ∧
      f (x * z * a * b) = f (x * b) := by
  have k : ∀ t, V4 b z t → f (x * t * a) = f (x * t) := fun t ht =>
    F.fa _ (by rwa [H.mk_mul (H.v4_mem ht)]) (P.tog_v4 H ht h)
  refine ⟨by simpa using k 1 (by simp [V4]), ?_, k z (by simp [V4]), ?_⟩
  · have := k (z * b) (by simp [V4])
    rw [← mul_assoc] at this
    rw [← this, ← H.aba, H.ra]
  · have := k b (by simp [V4])
    rw [← this, ← H.bab, H.rb]

lemma cross {x : G} (hx : (x : G ⧸ E) ∉ P.Z) (h : P.Tog x) :
    Z0 b z f (x * a * b) ↔ CR b z f x := by
  obtain ⟨h1, h2, h3, h4⟩ := P.fa4 H F hx h
  have e1 : x * a * b * z = x * z * a * b := by rw [← H.zb, ← H.za]
  rw [Z0, CR, H.rb, e1, H.rb, h1, h2, h3, h4]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

lemma cross' {x : G} (hx : (x : G ⧸ E) ∉ P.Z) (hx' : ((x * a : G) : G ⧸ E) ∉ P.Z) (h : P.Tog x) :
    Z0 b z f x ↔ CR b z f (x * a * b) := by
  rw [← P.cross H F (by rwa [H.mk_mul H.bE]) (P.tog_ab H h hx')]
  have e : x * a * b * a * b = x * z := by rw [H.hz]; simp only [mul_assoc]
  rw [e]
  refine ⟨Z0_v4 H (by simp [V4]), fun h => ?_⟩
  have := Z0_v4 H (t := z) (by simp [V4]) h
  rwa [H.rz] at this

lemma crossZ {x : G} (hx : (x : G ⧸ E) ∉ P.Z) (h : ((x * a : G) : G ⧸ E) ∈ P.Z) :
    CR b z f x := by
  obtain ⟨h1, h2, h3, h4⟩ := P.fa4 H F hx (Or.inr h)
  have h' : ((x * z * a : G) : G ⧸ E) ∈ P.Z := by rwa [mk_ta H (by simp [V4])]
  exact ⟨by rw [← h1, ← h2, F.zb _ h], by rw [← h3, ← h4, F.zb _ h']⟩

lemma nontog {x : G} (hx : (x : G ⧸ E) ∉ P.Z) (h : ¬ P.Tog x) : Z0 b z f x :=
  ⟨F.fb _ hx h, F.fb _ (by rwa [H.mk_mul H.zE]) (P.tog_v4' H (by simp [V4]) h)⟩

/-- Walking along the line of `g`. -/
lemma walk' {g : G} (hg : (g : G ⧸ E) ∉ P.Z) {n : ℕ} (hn : 0 < n)
    (h : ∀ i : ℕ, 0 < i → i < n → f (g * (b * c) ^ i * b) = f (g * (b * c) ^ i)) :
    f (g * (b * c) ^ n) = f (g * b) :=
  (walk f (fun x => (x : G ⧸ E) ∉ P.Z) (fun x hx => by rwa [H.mk_mul H.bE]) F.fc
    (fun x hx => by
      have e : x * c = x * b * (b * c) := by rw [← mul_assoc, H.rb]
      rwa [e, H.mk_mul H.rE, H.mk_mul H.bE]) g hg n h hn).1

/-- `z` carries a power of `b * c` to a power. -/
lemma pow_z (n : ℕ) : ∃ j : ℤ, ∀ g : G, g * z * (b * c) ^ n = g * (b * c) ^ j * z := by
  obtain ⟨j, hj⟩ := H.pow n
  refine ⟨j, fun g => ?_⟩
  rw [← hj, zpow_natCast]; simp only [← mul_assoc]; rw [H.rz]

/-- If all strands of a block but those of one octagon are constant, so are the last two. -/
lemma last {g : G} (hg : (g : G ⧸ E) ∉ P.Z) (hm : 0 < orderOf (b * c))
    (h : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) → Z0 b z f x) : Z0 b z f g := by
  have key : ∀ i : ℤ, (b * c) ^ i ≠ 1 → Z0 b z f (g * (b * c) ^ i) := fun i hi =>
    h _ (H.mk_mul (E.zpow_mem H.rE i) g) fun ⟨t, ht, e⟩ =>
      hi (H.ind i (by rwa [mul_left_cancel e]))
  have hne : ∀ i : ℕ, 0 < i → i < orderOf (b * c) → (b * c) ^ i ≠ 1 := fun i h1 h2 h3 =>
    pow_ne_one_of_lt_orderOf h1.ne' h2 h3
  constructor
  · have := P.walk' H F hg hm fun i h1 h2 => by
      have := (key i (by rw [zpow_natCast]; exact hne i h1 h2)).1
      rwa [zpow_natCast] at this
    rw [← this, pow_orderOf_eq_one, mul_one]
  · have := P.walk' H F (g := g * z) (by rwa [H.mk_mul H.zE]) hm fun i h1 h2 => by
      obtain ⟨j, hj⟩ := P.pow_z H F i
      rw [hj]
      refine (key j fun h0 => hne i h1 h2 ?_).2
      have := hj z
      rw [h0, mul_one, H.zz, one_mul] at this
      exact this
    rw [← this, pow_orderOf_eq_one, mul_one]

lemma two_aux {g h : G} (hg : (g : G ⧸ E) ∉ P.Z) (hgh : (h : G ⧸ E) = g) (s : ℕ) (s0 : 0 < s)
    (sm : s < orderOf (b * c)) (hs : h = g * (b * c) ^ s)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Z0 b z f x) (hc : CR b z f g) : CR b z f h := by
  set m := orderOf (b * c) with hmdef
  have nt : ∀ k : ℤ, ¬ (m : ℤ) ∣ k → (b * c) ^ k ≠ 1 := fun k hk h =>
    hk (orderOf_dvd_iff_zpow_eq_one.2 h)
  have key : ∀ i : ℤ, ¬ (m : ℤ) ∣ i → ¬ (m : ℤ) ∣ i - s → Z0 b z f (g * (b * c) ^ i) := by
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
  have hh : (h : G ⧸ E) ∉ P.Z := by rwa [hgh]
  -- both lines, from `g` to `h` and from `h` to `g`
  have a1 : f h = f (g * b) := by
    rw [hs]
    refine P.walk' H F hg s0 fun i h1 h2 => ?_
    have := (key i (nd _ (by omega) (by omega)) (nd' _ (by omega) (by omega))).1
    rwa [zpow_natCast] at this
  have back : ∀ i : ℕ, h * (b * c) ^ i = g * (b * c) ^ (s + i) := fun i => by
    rw [hs, mul_assoc, ← pow_add]
  have a2 : f g = f (h * b) := by
    have := P.walk' H F hh (n := m - s) (by omega) fun i h1 h2 => by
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
    obtain ⟨j, hj⟩ := P.pow_z H F i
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
  have hgz : ((g * z : G) : G ⧸ E) ∉ P.Z := by rwa [H.mk_mul H.zE]
  have hhz : ((h * z : G) : G ⧸ E) ∉ P.Z := by rwa [H.mk_mul H.zE]
  have ez : h * z = g * z * (b * c) ^ s' := by rw [hs', hs]
  have b1 : f (h * z) = f (g * z * b) := by
    rw [ez]
    exact P.walk' H F hgz hs'0 fun i h1 h2 => key2 i h1 (by omega) (by omega)
  have b2 : f (g * z) = f (h * z * b) := by
    have back : ∀ i : ℕ, h * z * (b * c) ^ i = g * z * (b * c) ^ (s' + i) := fun i => by
      rw [ez, mul_assoc, ← pow_add]
    have := P.walk' H F hhz (n := m - s') (by omega) fun i h1 h2 => by
      rw [back]; exact key2 _ (by omega) (by omega) (by omega)
    rw [← this, back, show s' + (m - s') = m by omega, hmdef, pow_orderOf_eq_one, mul_one]
  exact ⟨by rw [a1, hc.2, b2], by rw [← a2, hc.1, b1]⟩

/-- If all strands of a block but those of two octagons are constant and the lines cross at one of
the two, they cross at the other. -/
lemma two {g h : G} (hg : (g : G ⧸ E) ∉ P.Z) (hgh : (h : G ⧸ E) = g)
    (hm : 0 < orderOf (b * c)) (hne : ¬ ∃ t, V4 b z t ∧ h = g * t)
    (hz : ∀ x : G, (x : G ⧸ E) = g → (¬ ∃ t, V4 b z t ∧ x = g * t) →
      (¬ ∃ t, V4 b z t ∧ x = h * t) → Z0 b z f x) (hc : CR b z f g) : CR b z f h := by
  obtain ⟨i, t, ht, e⟩ := H.form' hgh.symm
  have hi : (b * c) ^ (i % orderOf (b * c)) = (b * c) ^ i := zpow_mod_orderOf _ _
  have k0 := Int.emod_nonneg i (show (orderOf (b * c) : ℤ) ≠ 0 by omega)
  have k1 := Int.emod_lt_of_pos i (show (0 : ℤ) < orderOf (b * c) by omega)
  have e1 : (b * c) ^ (i % orderOf (b * c)).toNat = (b * c) ^ i := by
    rw [← zpow_natCast, Int.toNat_of_nonneg k0, hi]
  rw [← e1] at e
  have hh : h * t⁻¹ = g * (b * c) ^ (i % orderOf (b * c)).toNat := by
    rw [e, mul_inv_cancel_right]
  have := P.two_aux H F (h := h * t⁻¹) hg (by rw [H.mk_mul (E.inv_mem (H.v4_mem ht)), hgh]) _
    (by
      by_contra h0
      have h0' : (i % orderOf (b * c)).toNat = 0 := by omega
      rw [h0', pow_zero, mul_one] at e
      exact hne ⟨t, ht, e⟩) (by omega) hh
    (fun x hx h1 h2 => hz x hx h1 fun ⟨s, hs, h3⟩ => h2 ⟨t * s, H.v4_mul ht hs, by
      rw [h3, mul_assoc h, inv_mul_cancel_left]⟩) hc
  have := CR_v4 H ht this
  rwa [inv_mul_cancel_right] at this

/-- The strands of the tree octagons at a block. -/
lemma cls {x : G} {v : G ⧸ E} (hx : (x : G ⧸ E) = v) (h : P.Tog x) :
    (v ≠ P.r ∧ ∃ t, V4 b z t ∧ x = P.rep v * t) ∨
    (∃ u, u ∉ P.Z ∧ u ≠ P.r ∧ P.par u = v ∧ ∃ t, V4 b z t ∧ x = P.rep u * a * b * t) ∨
    ((x * a : G) : G ⧸ E) ∈ P.Z := by
  rcases h with ⟨u, h1, h2, t, ht, h | h⟩ | h
  · have : u = v := by rw [← hx, h, H.mk_mul (H.v4_mem ht), P.rep1 u h1 h2]
    subst this
    exact Or.inl ⟨h2, t, ht, h⟩
  · refine Or.inr (Or.inl ⟨u, h1, h2, ?_, t, ht, h⟩)
    rw [← hx, h, H.mk_mul (H.v4_mem ht), H.mk_mul H.bE, P.rep2 u h1 h2]
  · exact Or.inr (Or.inr h)

lemma tog_rep {u : G ⧸ E} (h1 : u ∉ P.Z) (h2 : u ≠ P.r) : P.Tog (P.rep u) :=
  Or.inl ⟨u, h1, h2, 1, by simp [V4], by simp⟩

/-- The lines cross at the special octagon of a block. -/
lemma cr_spec {v : G ⧸ E} (hv : v ∉ P.Z) {g : G} (hg : (g : G ⧸ E) = v)
    (h : (∃ u, u ∉ P.Z ∧ u ≠ P.r ∧ u ∈ P.A ∧ P.par u = v ∧ g = P.rep u * a * b) ∨
      ((g * a : G) : G ⧸ E) ∈ P.Z)
    (up : ∀ u, u ∉ P.Z → u ≠ P.r → u ∈ P.A → P.par u = v → Z0 b z f (P.rep u)) :
    CR b z f g := by
  rcases h with ⟨u, h1, h2, h3, h4, rfl⟩ | h
  · refine (P.cross' H F ?_ ?_ (P.tog_rep H F h1 h2)).1 (up u h1 h2 h3 h4)
    · rwa [P.rep1 u h1 h2]
    · rw [P.rep2 u h1 h2]; exact P.parZ u h1 h2
  · exact P.crossZ H F (by rwa [hg]) h

/-- Upwards along the tree. -/
lemma up (hm : 0 < orderOf (b * c)) : ∀ n : ℕ, ∀ v, v ∉ P.Z → v ≠ P.r → P.N - P.rk v ≤ n →
    (v ∈ P.A → Z0 b z f (P.rep v)) ∧ (v ∉ P.A → Z0 b z f (P.rep v * a * b)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v hv hr hn
  have IH : ∀ u, u ∉ P.Z → u ≠ P.r → P.par u = v →
      (u ∈ P.A → Z0 b z f (P.rep u)) ∧ (u ∉ P.A → Z0 b z f (P.rep u * a * b)) := by
    intro u h1 h2 h3
    have l := P.rkl u h1 h2
    have l2 := P.rkN u
    rw [h3] at l
    exact ih (P.N - P.rk u) (by omega) u h1 h2 le_rfl
  have rv := P.rep1 v hv hr
  constructor
  · intro hA
    obtain ⟨-, w1, w2⟩ := P.wait v hv hA
    refine P.last H F (by rwa [rv]) hm fun x hx hx' => ?_
    rw [rv] at hx
    by_cases tg : P.Tog x
    · rcases P.cls H F hx tg with ⟨-, h⟩ | ⟨u, h1, h2, h3, t, ht, rfl⟩ | h
      · exact absurd h hx'
      · exact Z0_v4 H ht ((IH u h1 h2 h3).2 (w1 u h1 h2 h3))
      · exact absurd h (w2 x hx)
    · exact P.nontog H F (by rwa [hx]) tg
  · intro hA
    obtain ⟨g, hg, g1, g2, g3⟩ := P.spec v hv hA
    have cg : CR b z f g := P.cr_spec H F hv hg g1 fun u h1 h2 h3 h4 => (IH u h1 h2 h4).1 h3
    refine (P.cross H F (by rwa [rv]) (P.tog_rep H F hv hr)).2 ?_
    refine P.two H F (g := g) (by rwa [hg]) (by rw [rv, hg]) hm ?_ ?_ cg
    · rintro ⟨t, ht, e⟩
      have e2 : ((g * a : G) : G ⧸ E) = P.par v := by
        rw [← P.rep2 v hv hr, e, mk_ta H ht]
      rcases g1 with ⟨u, h1, h2, h3, h4, rfl⟩ | h
      · rw [H.mk_aba', P.rep1 u h1 h2] at e2
        have l1 := P.rkl v hv hr
        have l2 := P.rkl u h1 h2
        rw [h4] at l2; rw [← e2] at l1
        omega
      · exact P.parZ v hv hr (e2 ▸ h)
    · intro x hx hx1 hx2
      rw [hg] at hx
      by_cases tg : P.Tog x
      · rcases P.cls H F hx tg with ⟨-, h⟩ | ⟨u, h1, h2, h3, t, ht, rfl⟩ | h
        · exact absurd h hx2
        · by_cases hu : u ∈ P.A
          · obtain ⟨s, hs, e⟩ := g2 u h1 h2 hu h3
            exact absurd ⟨s * t, H.v4_mul hs ht, by rw [e, mul_assoc]⟩ hx1
          · exact Z0_v4 H ht ((IH u h1 h2 h3).2 hu)
        · exact absurd (g3 x hx h) hx1
      · exact P.nontog H F (by rwa [hx]) tg

lemma up' (hm : 0 < orderOf (b * c)) {v : G ⧸ E} (hv : v ∉ P.Z) (hr : v ≠ P.r) :
    (v ∈ P.A → Z0 b z f (P.rep v)) ∧ (v ∉ P.A → Z0 b z f (P.rep v * a * b)) :=
  P.up H F hm _ v hv hr le_rfl

/-- If all strands but those at the special octagon and at the parent octagon are looked at, they
are constant. -/
lemma block_zero (hm : 0 < orderOf (b * c)) {v : G ⧸ E} (hv : v ∉ P.Z)
    (hp : v ≠ P.r → Z0 b z f (P.rep v)) (x : G) (hx : (x : G ⧸ E) = v) : Z0 b z f x := by
  by_cases hA : v ∈ P.A
  · obtain ⟨w0, w1, w2⟩ := P.wait v hv hA
    by_cases tg : P.Tog x
    · rcases P.cls H F hx tg with ⟨h, t, ht, rfl⟩ | ⟨u, h1, h2, h3, t, ht, rfl⟩ | h
      · exact Z0_v4 H ht (hp h)
      · exact Z0_v4 H ht ((P.up' H F hm h1 h2).2 (w1 u h1 h2 h3))
      · exact absurd h (w2 x hx)
    · exact P.nontog H F (by rwa [hx]) tg
  · obtain ⟨g, hg, g1, g2, g3⟩ := P.spec v hv hA
    have oth : ∀ x : G, (x : G ⧸ E) = v → (¬ ∃ t, V4 b z t ∧ x = g * t) → Z0 b z f x := by
      intro x hx hx1
      by_cases tg : P.Tog x
      · rcases P.cls H F hx tg with ⟨h, t, ht, rfl⟩ | ⟨u, h1, h2, h3, t, ht, rfl⟩ | h
        · exact Z0_v4 H ht (hp h)
        · by_cases hu : u ∈ P.A
          · obtain ⟨s, hs, e⟩ := g2 u h1 h2 hu h3
            exact absurd ⟨s * t, H.v4_mul hs ht, by rw [e, mul_assoc]⟩ hx1
          · exact Z0_v4 H ht ((P.up' H F hm h1 h2).2 hu)
        · exact absurd (g3 x hx h) hx1
      · exact P.nontog H F (by rwa [hx]) tg
    by_cases h : ∃ t, V4 b z t ∧ x = g * t
    · obtain ⟨t, ht, rfl⟩ := h
      exact Z0_v4 H ht (P.last H F (by rwa [hg]) hm (by rwa [hg]))
    · exact oth x hx h

/-- If all strands of a block are constant, the function is constant on it. -/
lemma block_const (hm : 0 < orderOf (b * c)) {v : G ⧸ E} (hv : v ∉ P.Z)
    (h0 : ∀ x : G, (x : G ⧸ E) = v → Z0 b z f x) {q : G} (hq : (q : G ⧸ E) = v)
    (h1 : f (q * z) = f q) (x : G) (hx : (x : G ⧸ E) = v) : f x = f q := by
  have line : ∀ y : G, (y : G ⧸ E) = v → ∀ n : ℕ, f (y * (b * c) ^ n) = f y := by
    intro y hy n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [P.walk' H F (by rwa [hy]) hn fun i _ _ =>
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

/-- **The core.** A function that is constant along the 2-factor is constant. -/
theorem const (hm : 0 < orderOf (b * c)) : ∃ u, ∀ x, f x = u := by
  obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective P.r
  have rA : P.r ∉ P.A := fun h => (P.wait _ P.hr h).1 rfl
  have zr := P.block_zero H F hm P.hr fun h => absurd rfl h
  obtain ⟨g, hg, g1, -, -⟩ := P.spec P.r P.hr rA
  have cg : CR b z f g := P.cr_spec H F P.hr hg g1 fun u h1 h2 h3 _ => (P.up' H F hm h1 h2).1 h3
  have cr := P.block_const H F hm P.hr zr hg (by rw [← cg.2, (zr g hg).1])
  have all : ∀ n : ℕ, ∀ v, v ∉ P.Z → P.rk v ≤ n → ∀ x : G, (x : G ⧸ E) = v → f x = f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro v hv hn
    by_cases hr : v = P.r
    · subst hr; exact cr
    have l := P.rkl v hv hr
    have rv := P.rep1 v hv hr
    have par := ih _ (by omega) (P.par v) (P.parZ v hv hr) le_rfl
    have k : ∀ t, V4 b z t → f (P.rep v * t) = f g := fun t ht => by
      rw [← F.fa _ (by rwa [H.mk_mul (H.v4_mem ht), rv]) (P.tog_v4 H ht (P.tog_rep H F hv hr))]
      exact par _ (by rw [mk_ta H ht, P.rep2 v hv hr])
    have k1 := k 1 (by simp [V4])
    have k2 := k b (by simp [V4])
    have k3 := k z (by simp [V4])
    have k4 := k (z * b) (by simp [V4])
    rw [mul_one] at k1
    rw [← mul_assoc] at k4
    have zv := P.block_zero H F hm hv fun _ => ⟨by rw [k2, k1], by rw [k4, k3]⟩
    intro x hx
    rw [P.block_const H F hm hv zv rv (by rw [k3, k1]) x hx, k1]
  refine ⟨f g, fun x => ?_⟩
  by_cases hx : (x : G ⧸ E) ∈ P.Z
  · rw [← F.za x hx]; exact all _ _ (P.ZZ x hx) le_rfl _ rfl
  · exact all _ _ hx le_rfl _ rfl

end Plan
end PairLine
