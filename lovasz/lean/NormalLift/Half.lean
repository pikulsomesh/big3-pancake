import NormalLift.Loops
import NormalLift.Switch

/-! Half of a dihedral group, and the 2-factor of a loop that closes up only after a central
involution `z` of `⟨b, c⟩` (`lovasz/NORMAL_LIFTS.md`, section 5). -/

open TheoremD hiding Good Good.const Good.connected
open HardCase hiding Good

namespace NormalLift

universe u
variable {G : Type u} [Group G]

/-- The path `x, xy, xyx, …` of `2h` vertices. -/
def half (x y : G) (h : ℕ) (t : G) : Prop := ∃ k < h, t = x * (y * x) ^ k ∨ t = x * (y * x) ^ k * y

section Half
variable {x y z : G} {h : ℕ} (hx : x * x = 1) (hy : y * y = 1) (h0 : 0 < h) (hz : (y * x) ^ h = z)
include hx hy h0 hz

omit hx hy hz in
lemma half_x : half x y h x := ⟨0, h0, Or.inl (by simp)⟩

omit hy in
lemma half_z (hc : ∀ g, z * g = g * z) : half x y h z := by
  refine ⟨h - 1, by omega, Or.inr ?_⟩
  have h1 : (y * x) ^ (h - 1) * (y * x) = z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega), hz]
  have h2 : (y * x) ^ (h - 1) * y = z * x := by
    rw [← h1]; simp only [mul_assoc, hx, mul_one]
  rw [mul_assoc, h2, hc, ← mul_assoc, hx, one_mul]

omit hx h0 hz in
lemma half_y {t : G} (ht : half x y h t) : half x y h (t * y) := by
  obtain ⟨k, hk, rfl | rfl⟩ := ht
  · exact ⟨k, hk, Or.inr rfl⟩
  · exact ⟨k, hk, Or.inl (by rw [mul_assoc, hy, mul_one])⟩

omit hy h0 in
lemma half_step (hc : ∀ g, z * g = g * z) {t : G} (ht : half x y h t) :
    half x y h (t * x) ∨ t = x ∨ t = z := by
  obtain ⟨k, hk, rfl | rfl⟩ := ht
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · right; left; simp
    · left
      refine ⟨k - 1, by omega, Or.inr ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ, Nat.add_sub_cancel]; simp only [mul_assoc, hx, mul_one]
  · by_cases hk' : k + 1 = h
    · right; right
      have h1 : (y * x) ^ k * (y * x) = z := by rw [← pow_succ, hk', hz]
      have h2 : (y * x) ^ k * y = z * x := by rw [← h1]; simp only [mul_assoc, hx, mul_one]
      rw [mul_assoc, h2, hc, ← mul_assoc, hx, one_mul]
    · left
      exact ⟨k + 1, by omega, Or.inl (by rw [pow_succ]; simp only [mul_assoc])⟩

omit hx hy h0 in
/-- `half` and its translate by `z` are disjoint. -/
lemma half_disjoint {χ : G →* ℤˣ} (χx : χ x = -1) (χy : χ y = -1) (hord : orderOf (y * x) = 2 * h)
    (hc : ∀ g, z * g = g * z) {t : G} (ht : half x y h t) : ¬ half x y h (z * t) := by
  have χp : ∀ k, χ ((y * x) ^ k) = 1 := fun k => by rw [map_pow, map_mul, χx, χy]; simp
  have χz : χ z = 1 := by rw [← hz, χp]
  have hne : ((-1 : ℤˣ)) ≠ 1 := by decide
  have key : ∀ k < h, ∀ l < h, z * (y * x) ^ k ≠ (y * x) ^ l := by
    intro k hk l hl he
    rw [← hz, ← pow_add] at he
    have := pow_injOn_Iio_orderOf (x := y * x) (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) he
    omega
  rintro ⟨l, hl, h2⟩
  obtain ⟨k, hk, rfl | rfl⟩ := ht
  · rcases h2 with h2 | h2
    · refine key k hk l hl ?_
      rw [← mul_assoc, hc x, mul_assoc] at h2
      exact mul_left_cancel h2
    · have := congrArg χ h2
      simp only [map_mul, χp, χz, χx, χy] at this
      exact hne (by simp at this)
  · rcases h2 with h2 | h2
    · have := congrArg χ h2
      simp only [map_mul, χp, χz, χx, χy] at this
      exact hne (by simpa using this.symm)
    · refine key k hk l hl ?_
      rw [← mul_assoc, ← mul_assoc, hc x, mul_assoc x] at h2
      exact mul_left_cancel (mul_right_cancel h2)

lemma half_cover (hc : ∀ g, z * g = g * z) (z2 : z * z = 1) {t : G}
    (ht : t ∈ Subgroup.closure {x, y}) : half x y h t ∨ half x y h (z * t) := by
  have hX : ∀ t, half x y h t ∨ half x y h (z * t) → half x y h (t * x) ∨ half x y h (z * (t * x)) := by
    have key : ∀ t, half x y h t → half x y h (t * x) ∨ half x y h (z * (t * x)) := by
      intro t ht
      rcases half_step hx hz hc ht with h1 | rfl | rfl
      · exact Or.inl h1
      · right; rw [hx, mul_one]; exact half_z hx h0 hz hc
      · right; rw [← mul_assoc, z2, one_mul]; exact half_x h0
    rintro t (ht | ht)
    · exact key t ht
    · rcases key _ ht with h1 | h1
      · right; rwa [← mul_assoc]
      · left; rwa [← mul_assoc, ← mul_assoc, z2, one_mul] at h1
  have hY : ∀ t, half x y h t ∨ half x y h (z * t) → half x y h (t * y) ∨ half x y h (z * (t * y)) := by
    rintro t (ht | ht)
    · exact Or.inl (half_y hy ht)
    · right; rw [← mul_assoc]; exact half_y hy ht
  have hs : ∀ s ∈ ({x, y} : Set G), s⁻¹ = s ∧ ∀ t, half x y h t ∨ half x y h (z * t) →
      half x y h (t * s) ∨ half x y h (z * (t * s)) := by
    rintro s (rfl | rfl)
    exacts [⟨inv_eq_of_mul_eq_one_left hx, hX⟩, ⟨inv_eq_of_mul_eq_one_left hy, hY⟩]
  induction ht using Subgroup.closure_induction_right with
  | one => right; rw [mul_one]; exact half_z hx h0 hz hc
  | mul_right t _ s hs' ih => exact (hs s hs').2 t ih
  | mul_inv_cancel t _ s hs' ih => rw [(hs s hs').1]; exact (hs s hs').2 t ih

end Half

/-- An involution among the powers of an element of finite order is the middle power. -/
lemma middle {ρ z : G} [Finite G] (hz : z ∈ Subgroup.zpowers ρ) (z1 : z ≠ 1) (z2 : z * z = 1) :
    ∃ h, 0 < h ∧ orderOf ρ = 2 * h ∧ ρ ^ h = z := by
  obtain ⟨k, hk⟩ := (mem_powers_iff_mem_zpowers (x := ρ)).2 hz
  change ρ ^ k = z at hk
  have h1 : orderOf ρ ∣ 2 * k := orderOf_dvd_of_pow_eq_one (by rw [two_mul, pow_add, hk, z2])
  have h2 : ¬ orderOf ρ ∣ k := fun h => z1 (by rw [← hk]; exact orderOf_dvd_iff_pow_eq_one.1 h)
  have h3 : Even (orderOf ρ) := by
    by_contra h
    exact h2 (((Nat.coprime_two_right).2 (Nat.not_even_iff_odd.1 h)).dvd_of_dvd_mul_left h1)
  obtain ⟨h, hh⟩ := h3
  have h4 : 0 < orderOf ρ := orderOf_pos ρ
  refine ⟨h, by omega, by omega, ?_⟩
  obtain ⟨q, hq⟩ : h ∣ k := by
    obtain ⟨q, hq⟩ := h1
    exact ⟨q, by rw [hh] at hq; nlinarith⟩
  have hq2 : ¬ Even q := by
    rintro ⟨s, rfl⟩
    exact h2 ⟨s, by rw [hq, hh]; ring⟩
  obtain ⟨s, rfl⟩ := Nat.not_even_iff_odd.1 hq2
  rw [← hk, hq, show h * (2 * s + 1) = orderOf ρ * s + h by rw [hh]; ring, pow_add, pow_mul,
    pow_orderOf_eq_one, one_pow, one_mul]

/-- The setting: the walk `w = a x₀ ⋯ a x_{r-1}` ends at a central involution `z` of `D = ⟨b, c⟩`
and meets `r` different points. `y i` is the letter other than `x i`. -/
structure Half2 (a b c z : G) (D : Subgroup G) (r h : ℕ) (x y : ℕ → G) (χ : G →* ℤˣ) : Prop where
  I : Invs a b c
  D_eq : D = Subgroup.closure {b, c}
  zc : ∀ g, z * g = g * z
  z2 : z * z = 1
  zD : z ∈ D
  letters : ∀ i, (x i = b ∧ y i = c) ∨ (x i = c ∧ y i = b)
  closed : walk a x r = z
  distinct : ∀ i < r, ∀ j < r, ((walk a x i : G) : G ⧸ D) = (walk a x j : G) → i = j
  h0 : 0 < h
  hz : ∀ i, (y i * x i) ^ h = z
  hord : ∀ i, orderOf (y i * x i) = 2 * h
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  r0 : 0 < r

namespace Half2
variable {a b c z : G} {D : Subgroup G} {r h : ℕ} {x y : ℕ → G} {χ : G →* ℤˣ}

/-- The arc at step `i`. -/
def arc (a : G) (h : ℕ) (x y : ℕ → G) (i : ℕ) (g : G) : Prop :=
  half (x i) (y i) h ((walk a x i * a)⁻¹ * g)

/-- One of the two sides. -/
def side (a z : G) (r h : ℕ) (x y : ℕ → G) (g : G) : Prop := ∃ i < r, arc a h x y i (z ^ i * g)

/-- The ends of the removed edges. -/
def fin (a z : G) (r : ℕ) (x : ℕ → G) (g : G) (i : ℕ) : Prop :=
  i < r ∧ ((g = walk a x i * a ∨ g = walk a x (i + 1)) ∨
    (g = z * (walk a x i * a) ∨ g = z * walk a x (i + 1)))

open Classical in
/-- The 2-factor. -/
noncomputable def colour (a z : G) (r : ℕ) (x : ℕ → G) : G → G := fun g =>
  if h : ∃ i, fin a z r x g i then x h.choose else a

variable (P : Half2 a b c z D r h x y χ)
include P

lemma bD : b ∈ D := P.D_eq ▸ Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := P.D_eq ▸ Subgroup.subset_closure (by simp)
lemma xD (i : ℕ) : x i ∈ D := by
  rcases P.letters i with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [P.bD, P.cD]
lemma xx (i : ℕ) : x i * x i = 1 := by
  rcases P.letters i with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [P.I.b2, P.I.c2]
lemma yy (i : ℕ) : y i * y i = 1 := by
  rcases P.letters i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exacts [P.I.c2, P.I.b2]
lemma cl (i : ℕ) : D = Subgroup.closure {x i, y i} := by
  rw [P.D_eq]
  rcases P.letters i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
  rw [Set.pair_comm]
lemma χx (i : ℕ) : χ (x i) = -1 := by
  rcases P.letters i with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [P.xb, P.xc]
lemma χy (i : ℕ) : χ (y i) = -1 := by
  rcases P.letters i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  exacts [P.xc, P.xb]
lemma xa' (i : ℕ) : x i ≠ a := by
  rcases P.letters i with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [P.I.ab.symm, P.I.ac.symm]
lemma zz (g : G) : z * (z * g) = g := by rw [← mul_assoc, P.z2, one_mul]
lemma zpp (i : ℕ) (g : G) : z ^ i * (z ^ i * g) = g := by
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, pow_two, P.z2, one_pow, one_mul]
lemma mk_z (g : G) : ((z * g : G) : G ⧸ D) = g := by
  rw [P.zc]; exact QuotientGroup.mk_mul_of_mem _ P.zD
lemma mk_zp (i : ℕ) (g : G) : ((z ^ i * g : G) : G ⧸ D) = g := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, P.mk_z, ih]
lemma zout (g t : G) : g⁻¹ * (z * t) = z * (g⁻¹ * t) := by
  rw [← mul_assoc, ← P.zc, mul_assoc]

lemma mk_succ (i : ℕ) : ((walk a x (i + 1) : G) : G ⧸ D) = (walk a x i * a : G) :=
  QuotientGroup.mk_mul_of_mem _ (P.xD i)

lemma mk_r : ((walk a x r : G) : G ⧸ D) = (walk a x 0 : G) := by
  rw [P.closed]
  have := P.mk_z 1
  rwa [mul_one] at this

lemma distinct' {i j : ℕ} (hi : i < r) (hj : j < r)
    (h : ((walk a x i * a : G) : G ⧸ D) = (walk a x j * a : G)) : i = j := by
  rw [← P.mk_succ, ← P.mk_succ] at h
  have key : ∀ i < r, ∀ j < r, i + 1 = r → ((walk a x (i + 1) : G) : G ⧸ D) =
      (walk a x (j + 1) : G) → i = j := by
    intro i hi j hj h1 h
    by_cases h2 : j + 1 = r
    · omega
    · rw [h1, P.mk_r] at h
      have := P.distinct 0 (by omega) (j + 1) (by omega) h
      omega
  by_cases h1 : i + 1 = r
  · exact key i hi j hj h1 h
  by_cases h2 : j + 1 = r
  · exact (key j hj i hi h2 h.symm).symm
  · have := P.distinct (i + 1) (by omega) (j + 1) (by omega) h; omega

lemma fin_mk {g : G} {i : ℕ} (hg : fin a z r x g i) : (g : G ⧸ D) = (walk a x i * a : G) := by
  obtain ⟨-, (rfl | rfl) | (rfl | rfl)⟩ := hg
  · rfl
  · exact P.mk_succ i
  · exact P.mk_z _
  · rw [P.mk_z]; exact P.mk_succ i

lemma half_mem {i : ℕ} {t : G} (ht : half (x i) (y i) h t) : t ∈ D := by
  have hy : y i ∈ D := by rw [P.cl i]; exact Subgroup.subset_closure (by simp)
  have hp : ∀ k, x i * (y i * x i) ^ k ∈ D := fun k =>
    D.mul_mem (P.xD i) (D.pow_mem (D.mul_mem hy (P.xD i)) k)
  obtain ⟨k, -, rfl | rfl⟩ := ht
  exacts [hp k, D.mul_mem (hp k) hy]

lemma arc_mk {g : G} {i : ℕ} (hg : arc a h x y i g) : (g : G ⧸ D) = (walk a x i * a : G) :=
  (QuotientGroup.eq.2 (P.half_mem hg)).symm

lemma colour_fin {g : G} {i : ℕ} (hg : fin a z r x g i) : colour a z r x g = x i := by
  have h' : ∃ i, fin a z r x g i := ⟨i, hg⟩
  simp only [colour, dite_eq_left h']
  rw [P.distinct' h'.choose_spec.1 hg.1 ((P.fin_mk h'.choose_spec).symm.trans (P.fin_mk hg))]

omit P in
lemma colour_not {g : G} (hg : ¬ ∃ i, fin a z r x g i) : colour a z r x g = a := by
  simp only [colour, dite_eq_right hg]

lemma fin_x {g : G} {i : ℕ} (hg : fin a z r x g i) : fin a z r x (g * x i) i := by
  obtain ⟨hi, (rfl | rfl) | (rfl | rfl)⟩ := hg
  · exact ⟨hi, Or.inl (Or.inr rfl)⟩
  · exact ⟨hi, Or.inl (Or.inl (by rw [walk, mul_assoc, P.xx, mul_one]))⟩
  · exact ⟨hi, Or.inr (Or.inr (by rw [walk, mul_assoc z]))⟩
  · exact ⟨hi, Or.inr (Or.inl (by rw [walk, mul_assoc, mul_assoc _ (x i), P.xx, mul_one]))⟩

lemma fin_z {g : G} {i : ℕ} (hg : fin a z r x g i) : fin a z r x (z * g) i := by
  obtain ⟨hi, (rfl | rfl) | (rfl | rfl)⟩ := hg
  · exact ⟨hi, Or.inr (Or.inl rfl)⟩
  · exact ⟨hi, Or.inr (Or.inr rfl)⟩
  · exact ⟨hi, Or.inl (Or.inl (P.zz _))⟩
  · exact ⟨hi, Or.inl (Or.inr (P.zz _))⟩

lemma fin_a {g : G} (hg : ∃ i, fin a z r x g i) : ∃ i, fin a z r x (g * a) i := by
  have aa : ∀ g : G, g * a * a = g := fun g => by rw [mul_assoc, P.I.a2, mul_one]
  have r0 := P.r0
  have h1 : ∀ i < r, ∃ j, fin a z r x (walk a x i * a * a) j := by
    intro i hi
    rw [aa]
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · refine ⟨r - 1, by omega, Or.inr (Or.inr ?_)⟩
      rw [Nat.sub_add_cancel (by omega), P.closed, P.z2]; rfl
    · exact ⟨i - 1, by omega, Or.inl (Or.inr (by rw [Nat.sub_add_cancel h0]))⟩
  have h2 : ∀ i < r, ∃ j, fin a z r x (walk a x (i + 1) * a) j := by
    intro i hi
    by_cases h : i + 1 = r
    · refine ⟨0, by omega, Or.inr (Or.inl ?_)⟩
      rw [h, P.closed]; simp [walk]
    · exact ⟨i + 1, by omega, Or.inl (Or.inl rfl)⟩
  obtain ⟨i, hi, (rfl | rfl) | (rfl | rfl)⟩ := hg
  · exact h1 i hi
  · exact h2 i hi
  · obtain ⟨j, hj⟩ := h1 i hi; exact ⟨j, by rw [mul_assoc z]; exact P.fin_z hj⟩
  · obtain ⟨j, hj⟩ := h2 i hi; exact ⟨j, by rw [mul_assoc z]; exact P.fin_z hj⟩

lemma valid : Valid a b c (colour a z r x) := by
  intro g
  by_cases h : ∃ i, fin a z r x g i
  · obtain ⟨i, hi⟩ := h
    rw [P.colour_fin hi, P.colour_fin (P.fin_x hi)]
    exact ⟨Or.inr ((P.letters i).imp And.left And.left), rfl⟩
  · rw [colour_not h]
    refine ⟨Or.inl rfl, colour_not fun h' => h ?_⟩
    have := P.fin_a h'
    rwa [mul_assoc, P.I.a2, mul_one] at this

/-- `fac` for the colouring. -/
local notation "F" => fac a b c (colour a z r x)

lemma arc_succ (i : ℕ) : arc a h x y i (walk a x (i + 1)) := by
  rw [arc, walk, inv_mul_cancel_left]; exact half_x P.h0

lemma arc_zu (i : ℕ) : arc a h x y i (z * (walk a x i * a)) := by
  rw [arc, P.zout, inv_mul_cancel, mul_one]
  exact half_z (P.xx i) P.h0 (P.hz i) P.zc

lemma arc_not {i : ℕ} {g : G} (hg : arc a h x y i g) : ¬ arc a h x y i (z * g) := by
  rw [arc, P.zout]
  exact half_disjoint (P.hz i) (P.χx i) (P.χy i) (P.hord i) P.zc hg

lemma arc_cover {i : ℕ} {g : G} (hg : (g : G ⧸ D) = (walk a x i * a : G)) :
    arc a h x y i g ∨ arc a h x y i (z * g) := by
  rw [arc, arc, P.zout]
  refine half_cover (P.xx i) (P.yy i) P.h0 (P.hz i) P.zc P.z2 ?_
  rw [← P.cl i]; exact QuotientGroup.eq.1 hg.symm

/-- Steps `b` and `c` of the 2-factor stay on the arc. -/
lemma arc_step {i : ℕ} (hi : i < r) {g s : G} (hg : arc a h x y i g) (hs : s = b ∨ s = c)
    (hs' : s ≠ colour a z r x g) : arc a h x y i (g * s) := by
  have hxy : s = x i ∨ s = y i := by
    rcases P.letters i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [hs, hs.symm]
  rcases hxy with rfl | rfl
  · rcases half_step (P.xx i) (P.hz i) P.zc hg with h1 | h1 | h1
    · rwa [mul_assoc] at h1
    · refine absurd (P.colour_fin (i := i) ⟨hi, Or.inl (Or.inr ?_)⟩).symm hs'
      rw [inv_mul_eq_iff_eq_mul] at h1; exact h1
    · refine absurd (P.colour_fin (i := i) ⟨hi, Or.inr (Or.inl ?_)⟩).symm hs'
      rw [inv_mul_eq_iff_eq_mul] at h1; rw [h1, P.zc]
  · have := half_y (P.yy i) hg
    rwa [mul_assoc] at this

/-- An arc is connected. -/
lemma arc_reach {i : ℕ} (hi : i < r) {g : G} (hg : arc a h x y i g) :
    (F).Reachable (walk a x (i + 1)) g := by
  set p := walk a x i * a with hp
  have hs : ∀ t, half (x i) (y i) h t → y i ≠ colour a z r x (p * t) := by
    intro t ht he
    have hya : y i ≠ a := by
      rcases P.letters i with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      exacts [P.I.ac.symm, P.I.ab.symm]
    have hyx : y i ≠ x i := by
      rcases P.letters i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
      exacts [P.I.bc.symm, P.I.bc]
    by_cases hf : ∃ j, fin a z r x (p * t) j
    · obtain ⟨j, hj⟩ := hf
      have h1 := P.distinct' hj.1 hi ((P.fin_mk hj).symm.trans
        (QuotientGroup.mk_mul_of_mem _ (P.half_mem ht)))
      rw [P.colour_fin hj, h1] at he; exact hyx he
    · rw [colour_not hf] at he; exact hya he
  have hyl : y i = a ∨ y i = b ∨ y i = c := Or.inr ((P.letters i).elim (fun h => Or.inr h.2)
    fun h => Or.inl h.2)
  have hxl : x i = a ∨ x i = b ∨ x i = c := Or.inr ((P.letters i).imp And.left And.left)
  have hY : ∀ k < h, (F).Reachable (p * (x i * (y i * x i) ^ k)) (p * (x i * (y i * x i) ^ k * y i)) := by
    intro k hk
    have e : p * (x i * (y i * x i) ^ k * y i) = p * (x i * (y i * x i) ^ k) * y i :=
      (mul_assoc _ _ _).symm
    rw [e]
    exact (P.I.adj P.valid hyl _ (hs _ ⟨k, hk, Or.inl rfl⟩)).reachable
  have hX : ∀ k < h, (F).Reachable (walk a x (i + 1)) (p * (x i * (y i * x i) ^ k)) := by
    intro k
    induction k with
    | zero => intro _; rw [pow_zero, mul_one]; exact .refl _
    | succ k ih =>
      intro hk
      refine ((ih (by omega)).trans (hY k (by omega))).trans ?_
      set g' := p * (x i * (y i * x i) ^ k * y i) with hg'
      have e : p * (x i * (y i * x i) ^ (k + 1)) = g' * x i := by
        rw [hg', pow_succ]; simp only [mul_assoc]
      rw [e]
      refine (P.I.adj P.valid hxl g' fun he => ?_).reachable
      have hf : ∃ j, fin a z r x g' j := by
        by_contra hf
        rw [colour_not hf] at he; exact P.xa' i he
      -- the edge would be removed, so `g' * x i` would leave the arc on both sides
      obtain ⟨j, hj⟩ := hf
      have hA : arc a h x y i g' := by
        rw [arc, ← hp, hg', inv_mul_cancel_left]; exact ⟨k, by omega, Or.inr rfl⟩
      have hB : arc a h x y i (g' * x i) := by
        rw [arc, ← hp, ← e, inv_mul_cancel_left]; exact ⟨k + 1, hk, Or.inl rfl⟩
      have hij := P.distinct' hj.1 hi ((P.fin_mk hj).symm.trans (P.arc_mk hA))
      subst hij
      obtain ⟨-, (h1 | h1) | (h1 | h1)⟩ := hj
      · rw [h1] at hA; exact P.arc_not hA (P.arc_zu j)
      · have : g' * x j = walk a x j * a := by rw [h1, walk, mul_assoc, P.xx, mul_one]
        rw [this] at hB; exact P.arc_not hB (P.arc_zu j)
      · have : g' * x j = z * walk a x (j + 1) := by rw [h1, walk, mul_assoc z]
        rw [this] at hB
        have h2 := P.arc_not hB
        rw [P.zz] at h2; exact h2 (P.arc_succ j)
      · rw [h1] at hA
        have h2 := P.arc_not hA
        rw [P.zz] at h2; exact h2 (P.arc_succ j)
  obtain ⟨k, hk, h1 | h1⟩ := hg
  · rw [inv_mul_eq_iff_eq_mul] at h1; rw [h1]; exact hX k hk
  · rw [inv_mul_eq_iff_eq_mul] at h1; rw [h1]; exact (hX k hk).trans (hY k hk)

lemma colour_z (g : G) : colour a z r x (z * g) = colour a z r x g := by
  by_cases hg : ∃ i, fin a z r x g i
  · obtain ⟨i, hi⟩ := hg
    rw [P.colour_fin hi, P.colour_fin (P.fin_z hi)]
  · rw [colour_not hg, colour_not]
    rintro ⟨i, hi⟩
    have := P.fin_z hi
    rw [P.zz] at this; exact hg ⟨i, this⟩

lemma reach_z {g g' : G} (hg : (F).Reachable g g') : (F).Reachable (z * g) (z * g') := by
  refine hg.map ⟨fun g => z * g, ?_⟩
  rintro g h ⟨s, hs, rfl, h1, h2, h3, h4⟩
  exact ⟨s, hs, by rw [mul_assoc], by rwa [P.colour_z], fun h => h2 (mul_left_cancel h), h3,
    by rw [P.colour_z]; exact h4⟩

lemma reach_zp (n : ℕ) {g g' : G} (hg : (F).Reachable g g') :
    (F).Reachable (z ^ n * g) (z ^ n * g') := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ', mul_assoc, mul_assoc]; exact P.reach_z ih

lemma colour_zp (n : ℕ) (g : G) : colour a z r x (z ^ n * g) = colour a z r x g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, P.colour_z, ih]

lemma fin_zp (n : ℕ) {g : G} {i : ℕ} (hg : fin a z r x g i) : fin a z r x (z ^ n * g) i := by
  induction n with
  | zero => simpa using hg
  | succ n ih => rw [pow_succ', mul_assoc]; exact P.fin_z ih

omit P in
lemma zcomm (n : ℕ) (g : G) : z ^ n * (z * g) = z * (z ^ n * g) := by
  rw [← mul_assoc, ← pow_succ, pow_succ', mul_assoc]

lemma side_mk {g : G} (hg : side a z r h x y g) : ∃ i < r, (g : G ⧸ D) = (walk a x i * a : G) := by
  obtain ⟨i, hi, h1⟩ := hg
  exact ⟨i, hi, by rw [← P.arc_mk h1, P.mk_zp]⟩

lemma side_cover {g : G} (hg : ∃ i < r, (g : G ⧸ D) = (walk a x i * a : G)) :
    side a z r h x y g ∨ side a z r h x y (z * g) := by
  obtain ⟨i, hi, h1⟩ := hg
  rcases P.arc_cover (g := z ^ i * g) (by rw [P.mk_zp, h1]) with h2 | h2
  · exact Or.inl ⟨i, hi, h2⟩
  · exact Or.inr ⟨i, hi, by rw [zcomm]; exact h2⟩

lemma side_not {g : G} (hg : side a z r h x y g) : ¬ side a z r h x y (z * g) := by
  rintro ⟨j, hj, h2⟩
  obtain ⟨i, hi, h1⟩ := hg
  have h3 := P.arc_mk h1
  have h4 := P.arc_mk h2
  rw [P.mk_zp] at h3 h4
  rw [P.mk_z] at h4
  have := P.distinct' hi hj (h3.symm.trans h4)
  subst this
  rw [zcomm] at h2
  exact P.arc_not h1 h2

lemma step_a {g : G} (hg : ∃ i, fin a z r x g i) : (F).Reachable g (g * a) := by
  obtain ⟨i, hi⟩ := hg
  exact (P.I.adj P.valid (Or.inl rfl) g (by rw [P.colour_fin hi]; exact (P.xa' i).symm)).reachable

/-- One side is connected. -/
lemma side_reach {g g' : G} (hg : side a z r h x y g) (hg' : side a z r h x y g') :
    (F).Reachable g g' := by
  have key : ∀ i < r, (F).Reachable (walk a x 1) (z ^ i * walk a x (i + 1)) := by
    intro i
    induction i with
    | zero => intro _; rw [pow_zero, one_mul]
    | succ i ih =>
      intro hi
      refine (ih (by omega)).trans ?_
      have h1 := P.reach_zp i (P.step_a ⟨i, by omega, Or.inl (Or.inr rfl)⟩ (g := walk a x (i + 1)))
      have h2 := P.reach_zp (i + 1) (P.arc_reach hi (P.arc_zu (i + 1)))
      have e : z ^ (i + 1) * (z * (walk a x (i + 1) * a)) = z ^ i * (walk a x (i + 1) * a) := by
        rw [zcomm, pow_succ', mul_assoc, P.zz]
      rw [e] at h2
      exact h1.trans h2.symm
  have all : ∀ g, side a z r h x y g → (F).Reachable (walk a x 1) g := by
    rintro g ⟨i, hi, h1⟩
    have h2 := P.reach_zp i (P.arc_reach hi h1)
    rw [P.zpp] at h2
    exact (key i hi).trans h2
  exact (all g hg).symm.trans (all g' hg')

lemma zp_even {n : ℕ} (hn : Even n) : z ^ n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul, pow_mul, pow_two, P.z2, one_pow]

/-- For even `r` both sides are on one cycle. -/
lemma even_reach (hr : Even r) {g g' : G} (hg : ∃ i < r, (g : G ⧸ D) = (walk a x i * a : G))
    (hg' : ∃ i < r, (g' : G ⧸ D) = (walk a x i * a : G)) : (F).Reachable g g' := by
  have r0 := P.r0
  have s1 : side a z r h x y 1 := by
    refine ⟨r - 1, by omega, ?_⟩
    have h1 : z ^ (r - 1) * 1 = walk a x (r - 1 + 1) := by
      rw [Nat.sub_add_cancel (by omega), P.closed, mul_one]
      have h2 : z ^ (r - 1) * z = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), P.zp_even hr]
      calc z ^ (r - 1) = z ^ (r - 1) * (z * z) := by rw [P.z2, mul_one]
        _ = z := by rw [← mul_assoc, h2, one_mul]
    rw [h1]; exact P.arc_succ _
  have s2 : side a z r h x y (z * a) := ⟨0, by omega, by
    have := P.arc_zu 0
    simpa [walk] using this⟩
  have h1 : (F).Reachable 1 a := by
    have h2 := P.step_a (g := z * 1)
      ⟨r - 1, by omega, Or.inl (Or.inr (by rw [Nat.sub_add_cancel (by omega), P.closed, mul_one]))⟩
    have h3 := P.reach_z h2
    rwa [mul_assoc, P.zz, P.zz, one_mul] at h3
  have h2 : (F).Reachable 1 (z * 1) := (P.side_reach s1 s2).trans (P.reach_z h1).symm
  have all : ∀ g : G, (∃ i < r, (g : G ⧸ D) = (walk a x i * a : G)) → (F).Reachable 1 g := by
    intro g hg
    rcases P.side_cover hg with h3 | h3
    · exact P.side_reach s1 h3
    · have h4 := P.reach_z (P.side_reach s1 h3)
      rw [P.zz] at h4
      exact h2.trans h4
  exact (all g hg).symm.trans (all g' hg')

/-- For odd `r` the 2-factor does not leave a side. -/
lemma side_step (hr : Odd r) {g s : G} (hg : side a z r h x y g) (hs : s = a ∨ s = b ∨ s = c)
    (hs' : s ≠ colour a z r x g) : side a z r h x y (g * s) := by
  have r0 := P.r0
  obtain ⟨i, hi, h1⟩ := hg
  have hbc : s = b ∨ s = c → side a z r h x y (g * s) := fun h => by
    have := P.arc_step hi h1 h (by rwa [P.colour_zp])
    exact ⟨i, hi, by rwa [← mul_assoc]⟩
  rcases hs with rfl | hs
  swap
  · exact hbc hs
  have hf : ∃ j, fin s z r x g j := by
    by_contra hf
    rw [colour_not hf] at hs'; exact hs' rfl
  obtain ⟨j, hj⟩ := hf
  have h2 := P.arc_mk h1
  rw [P.mk_zp] at h2
  have hij := P.distinct' hj.1 hi ((P.fin_mk hj).symm.trans h2)
  subst hij
  have hlast : z ^ (r - 1) = 1 := P.zp_even (by
    obtain ⟨m, hm⟩ := hr; exact ⟨m, by omega⟩)
  obtain ⟨-, (h3 | h3) | (h3 | h3)⟩ := P.fin_zp j hj
  · rw [h3] at h1; exact absurd (P.arc_zu j) (P.arc_not h1)
  · by_cases hjr : j + 1 = r
    · have hj' : j = r - 1 := by omega
      rw [hjr, P.closed, hj', hlast, one_mul] at h3
      refine ⟨0, by omega, ?_⟩
      have := P.arc_zu 0
      rw [h3]; simpa [walk] using this
    · refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', mul_assoc, ← mul_assoc (z ^ j), h3]
      exact P.arc_zu (j + 1)
  · have h4 : z ^ j * (g * s) = z * walk s x j := by
      rw [← mul_assoc, h3, mul_assoc, mul_assoc _ s s, P.I.a2, mul_one]
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · refine ⟨r - 1, by omega, ?_⟩
      have h5 : g * s = walk s x (r - 1 + 1) := by
        rw [Nat.sub_add_cancel (by omega), P.closed]
        simpa [walk] using h4
      rw [hlast, one_mul, h5]
      exact P.arc_succ _
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      refine ⟨k, by omega, ?_⟩
      have h5 : z ^ k * (g * s) = walk s x (k + 1) := by
        have := congrArg (z * ·) h4
        simp only [P.zz] at this
        rw [← this, pow_succ', mul_assoc z, P.zz]
      rw [h5]; exact P.arc_succ k
  · have h4 := P.arc_not h1
    rw [h3, P.zz] at h4; exact absurd (P.arc_succ j) h4

end Half2
end NormalLift
