import ShortRel.Switch

/-! One cycle at a face and three hexagons (`lovasz/VERTEX_LINK.md`, Lemma 1), in a more general form.
`ρ = bc` has order `m`, and `r = ρʲc` commutes with `a`. The face is the closed walk `(ca)ˡ`, it passes `l`
different points. We toggle it and switch the hexagons of `ρ`, `ρʲ` and `y·ρ⁻ʲ`, where `y = 1` or `y = ac`. -/

namespace VertexLink

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected
open Classical

universe u

variable {G : Type u} [Group G]

/-- The relations: `ρ = bc` has order `m`, and `ρʲc` commutes with `a`. -/
structure Base (a b c : G) (D : Subgroup G) (m j : ℕ) : Prop where
  I : Invs a b c
  braid : a * b * a = b * a * b
  hD : D = Subgroup.closure {b, c}
  ord : orderOf (b * c) = m
  j2 : 2 < j
  jm : j + 1 < m
  comm : (b * c) ^ j * c * a = a * ((b * c) ^ j * c)

/-- The face `(ca)ˡ` is closed and passes `l` different points. -/
structure Rim (a b c : G) (D : Subgroup G) (m j l : ℕ) : Prop extends Base a b c D m j where
  l3 : 3 ≤ l
  pow : (c * a) ^ l = 1
  dist : ∀ i : ℕ, 0 < i → i < l → (c * a) ^ i ∉ D

/-- The setting. The points off the face are `w = y ρ⁻ʲ b a D`, `x₃ = ρ^q a D`, `x₄ = ρᵖ a D`, `x₅ = ρᵖ b a D`, with `q = p + j - 1`. -/
structure Link (a b c y : G) (D : Subgroup G) (m j l p q : ℕ) : Prop
    extends Rim a b c D m j l where
  p0 : 0 < p
  hq : q + 1 = p + j
  qm : q + 1 < m
  y_eq : y = 1 ∧ p + j < m ∧ m < 2 * j ∨ y = a * c ∧ p + 1 < j ∧ 2 * j ≤ m
  w_off : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * (y * (c * ((b * c) ^ j * c)) * b * a) ∉ D
  x3_off : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * ((b * c) ^ q * a) ∉ D
  x4_off : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * ((b * c) ^ p * a) ∉ D
  x5_off : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * ((b * c) ^ p * b * a) ∉ D
  w3 : (y * (c * ((b * c) ^ j * c)) * b * a)⁻¹ * ((b * c) ^ q * a) ∉ D
  w4 : (y * (c * ((b * c) ^ j * c)) * b * a)⁻¹ * ((b * c) ^ p * a) ∉ D
  w5 : (y * (c * ((b * c) ^ j * c)) * b * a)⁻¹ * ((b * c) ^ p * b * a) ∉ D
  x34 : ((b * c) ^ q * a)⁻¹ * ((b * c) ^ p * a) ∉ D
  x35 : ((b * c) ^ q * a)⁻¹ * ((b * c) ^ p * b * a) ∉ D
  x45 : ((b * c) ^ p * a)⁻¹ * ((b * c) ^ p * b * a) ∉ D

namespace Base

variable {a b c : G} {D : Subgroup G} {m j : ℕ} (L : Base a b c D m j)
include L

lemma bD : b ∈ D := by rw [L.hD]; exact Subgroup.subset_closure (by simp)
lemma cD : c ∈ D := by rw [L.hD]; exact Subgroup.subset_closure (by simp)
lemma ρD (k : ℕ) : (b * c) ^ k ∈ D := D.pow_mem (D.mul_mem L.bD L.cD) k
lemma ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left L.I.a2
lemma ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left L.I.b2
lemma ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left L.I.c2
lemma aa (x : G) : a * (a * x) = x := by rw [← mul_assoc, L.I.a2, one_mul]
lemma bb (x : G) : b * (b * x) = x := by rw [← mul_assoc, L.I.b2, one_mul]
lemma cc (x : G) : c * (c * x) = x := by rw [← mul_assoc, L.I.c2, one_mul]
lemma aba (x : G) : a * (b * (a * x)) = b * (a * (b * x)) := by
  simpa only [mul_assoc] using congrArg (· * x) L.braid
lemma hex : Hex a b D := ⟨L.I.a2, L.I.b2, L.braid, L.bD⟩
lemma ρm : (b * c) ^ m = 1 := by rw [← L.ord]; exact pow_orderOf_eq_one _

lemma ρ_inj {k k' : ℕ} (hk : k < m) (hk' : k' < m) (h : (b * c) ^ k = (b * c) ^ k') : k = k' :=
  pow_injOn_Iio_orderOf (by rw [L.ord]; exact hk) (by rw [L.ord]; exact hk') h

/-- A rotation is not a reflection. -/
lemma ρ_ne (k k' : ℕ) : (b * c) ^ k ≠ (b * c) ^ k' * b := by
  intro h
  have h0 : ((b * c) ^ k')⁻¹ * (b * c) ^ k = b := by rw [h, inv_mul_cancel_left]
  have h1 : b * c * b = b * (b * c) := by
    have : Commute (b * c) (((b * c) ^ k')⁻¹ * (b * c) ^ k) :=
      ((Commute.refl _).pow_right _).inv_right.mul_right ((Commute.refl _).pow_right _)
    rw [h0] at this
    exact this.eq
  have h4 : c * b = b * c := by
    have := congrArg (b * ·) h1
    simpa only [mul_assoc, L.bb] using this
  have h2 : (b * c) ^ 2 = 1 := by
    rw [pow_two, mul_assoc, ← mul_assoc c, h4, mul_assoc b c c, L.I.c2, mul_one, L.I.b2]
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [L.ord] at h3
  have := Nat.le_of_dvd (by omega) h3
  have := L.j2; have := L.jm
  omega

/-- `ρᵏb` moved past `ρ`. -/
lemma bρ (k : ℕ) : b * (b * c) ^ k = ((b * c) ^ k)⁻¹ * b := by
  have : b * (b * c) ^ k * b⁻¹ = (b * (b * c) * b⁻¹) ^ k := conj_pow.symm
  rw [L.ib] at this
  have h2 : b * (b * c) * b = (b * c)⁻¹ := by
    rw [mul_inv_rev, L.ib, L.ic, L.bb]
  rw [h2, inv_pow] at this
  rw [← this, mul_assoc, L.I.b2, mul_one]

lemma r2 : (b * c) ^ j * c * ((b * c) ^ j * c) = 1 := by
  have h : c * (b * c) ^ j = ((b * c) ^ j)⁻¹ * c := by
    have : c * (b * c) ^ j * c⁻¹ = (c * (b * c) * c⁻¹) ^ j := conj_pow.symm
    rw [L.ic] at this
    have h2 : c * (b * c) * c = (b * c)⁻¹ := by
      rw [mul_inv_rev, L.ib, L.ic, mul_assoc, mul_assoc, L.I.c2, mul_one]
    rw [h2, inv_pow] at this
    rw [← this, mul_assoc, L.I.c2, mul_one]
  rw [mul_assoc, ← mul_assoc c, h, mul_assoc _ c c, L.I.c2, mul_one, mul_inv_cancel]

/-- `r = ρʲ⁻¹b`. -/
lemma r_eq : (b * c) ^ j * c = (b * c) ^ (j - 1) * b := by
  have := L.j2
  conv_lhs => rw [show j = j - 1 + 1 by omega, pow_succ]
  simp only [mul_assoc, L.I.c2, mul_one]

/-- `cr = ρᵐ⁻ʲ`. -/
lemma cr_eq : c * ((b * c) ^ j * c) = (b * c) ^ (m - j) := by
  have h : (b * c) ^ (m - j) * (b * c) ^ j = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by have := L.jm; omega), L.ρm]
  have h1 := L.r2
  have h2 : c * ((b * c) ^ j * c) * (b * c) ^ j = 1 := by
    have := congrArg (fun x => c * x * c) h1
    simpa only [mul_assoc, L.I.c2, L.cc, mul_one] using this
  exact mul_right_cancel (h2.trans h.symm)

lemma c_eq : c = (b * c) ^ (m - 1) * b := by
  have h : (b * c) ^ (m - 1) * (b * c) = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel (by have := L.jm; omega), L.ρm]
  have := congrArg (· * c) h
  simpa only [mul_assoc, L.I.c2, mul_one, one_mul] using this.symm

/-- Every element of `D` is `ρᵏ` or `ρᵏb`. -/
lemma mem_D {d : G} (hd : d ∈ D) : ∃ k < m, d = (b * c) ^ k ∨ d = (b * c) ^ k * b := by
  have hm : (0 : ℤ) < m := by have := L.jm; omega
  have hred : ∀ n : ℤ, ∃ k < m, (b * c) ^ n = (b * c) ^ k := fun n => by
    refine ⟨(n % m).toNat, by have := Int.emod_lt_of_pos n hm; have := Int.emod_nonneg n hm.ne'; omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hm.ne')]
    conv_lhs => rw [← Int.emod_add_mul_ediv n m, zpow_add, zpow_mul, zpow_natCast, L.ρm, one_zpow, mul_one]
  rw [L.hD] at hd
  obtain ⟨n, h | h⟩ := (mem_dihedral L.I.b2 L.I.c2).1 hd
  · obtain ⟨k, hk, h1⟩ := hred n
    exact ⟨k, hk, Or.inl (h.trans h1)⟩
  · obtain ⟨k, hk, h1⟩ := hred (n - 1)
    refine ⟨k, hk, Or.inr ?_⟩
    rw [h, ← h1, zpow_sub, zpow_one, mul_inv_rev, L.ib, L.ic, mul_assoc, mul_assoc, L.I.b2, mul_one]

end Base


namespace Rim

variable {a b c : G} {D : Subgroup G} {m j l : ℕ} (L : Rim a b c D m j l)

/-- The flags of the face. -/
def Face (a c g : G) : Prop := ∃ i : ℕ, g = (c * a) ^ i ∨ g = (c * a) ^ i * c

/-- The places of the face in one row. -/
def row (a b c : G) (m s : ℕ) : G := (c * a) ^ (s / m) * (b * c) ^ (s % m)

lemma row_eq {i k : ℕ} (hk : k < m) : row a b c m (m * i + k) = (c * a) ^ i * (b * c) ^ k := by
  have hm : 0 < m := by omega
  unfold row
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

lemma apart {x x' d d' : G} (hn : x⁻¹ * x' ∉ D) (hd : d ∈ D) (hd' : d' ∈ D) : x * d ≠ x' * d' := by
  intro h
  refine hn ?_
  rw [eq_mul_inv_of_mul_eq h.symm, mul_assoc, inv_mul_cancel_left]
  exact D.mul_mem hd (D.inv_mem hd')

lemma apart' {x x' d d' : G} (hn : x'⁻¹ * x ∉ D) (hd : d ∈ D) (hd' : d' ∈ D) : x * d ≠ x' * d' :=
  fun h => apart hn hd' hd h.symm

include L

lemma face_c {g : G} (h : Face a c g) : Face a c (g * c) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl (by rw [mul_assoc, L.I.c2, mul_one])⟩

lemma face_a {g : G} (h : Face a c g) : Face a c (g * a) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · rcases i with _ | i
    · refine ⟨l - 1, Or.inr ?_⟩
      have h1 : (c * a) ^ (l - 1) * (c * a) = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by have := L.l3; omega), L.pow]
      have := congrArg (· * a) h1
      simp only [mul_assoc, L.I.a2, mul_one, one_mul] at this
      rw [pow_zero, one_mul, this]
    · exact ⟨i, Or.inr (by rw [pow_succ]; simp only [mul_assoc, L.I.a2, mul_one])⟩
  · exact ⟨i + 1, Or.inl (by rw [pow_succ]; simp only [mul_assoc])⟩

/-- The powers of `ca` repeat with period `l`. -/
lemma pow_mod (i : ℕ) : (c * a) ^ i = (c * a) ^ (i % l) := by
  conv_lhs => rw [← Nat.mod_add_div i l, pow_add, pow_mul, L.pow, one_pow, mul_one]

/-- The points of the face are different. -/
lemma face_inj {i i' : ℕ} {d d' : G} (hd : d ∈ D) (hd' : d' ∈ D)
    (h : (c * a) ^ i * d = (c * a) ^ i' * d') : i % l = i' % l ∧ d = d' := by
  have h3 := L.l3
  have key : ∀ i i' : ℕ, i ≤ i' → i' < l → ∀ d ∈ D, ∀ d' ∈ D,
      (c * a) ^ i * d = (c * a) ^ i' * d' → i = i' := by
    intro i i' hi hi' d hd d' hd' h
    by_contra hne
    refine L.dist (i' - i) (by omega) (by omega) ?_
    have h1 : (c * a) ^ (i' - i) = d * d'⁻¹ := by
      rw [show i' = i + (i' - i) by omega, pow_add, mul_assoc] at h
      rw [mul_left_cancel h, mul_inv_cancel_right]
    rw [h1]; exact D.mul_mem hd (D.inv_mem hd')
  rw [L.pow_mod i, L.pow_mod i'] at h
  have h1 := Nat.mod_lt i (by omega : l > 0)
  have h2 := Nat.mod_lt i' (by omega : l > 0)
  have e : i % l = i' % l := by
    rcases le_total (i % l) (i' % l) with hh | hh
    · exact key _ _ hh h2 d hd d' hd' h
    · exact (key _ _ hh h1 d' hd' d hd h.symm).symm
  exact ⟨e, by rw [e] at h; exact mul_left_cancel h⟩

lemma face_iff (i : ℕ) {d : G} (hd : d ∈ D) : Face a c ((c * a) ^ i * d) ↔ d = 1 ∨ d = c := by
  constructor
  · rintro ⟨i', h | h⟩
    · exact Or.inl (L.face_inj hd D.one_mem (h.trans (mul_one _).symm)).2
    · exact Or.inr (L.face_inj hd L.cD h).2
  · rintro (rfl | rfl)
    · exact ⟨i, Or.inl (mul_one _)⟩
    · exact ⟨i, Or.inr rfl⟩

/-- A point off the face carries no flag of the face. -/
lemma not_face {x d : G} (hx : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D) (hd : d ∈ D) : ¬ Face a c (x * d) := by
  rintro ⟨i, h | h⟩ <;> refine hx i ?_
  · rw [eq_mul_inv_of_mul_eq h, inv_mul_cancel_left]; exact D.inv_mem hd
  · rw [eq_mul_inv_of_mul_eq h, mul_assoc, inv_mul_cancel_left]; exact D.mul_mem L.cD (D.inv_mem hd)

end Rim

namespace Link

open Rim

variable {a b c y : G} {D : Subgroup G} {m j l p q : ℕ} (L : Link a b c y D m j l p q)
include L

/-! ### The changed flags -/

/-- The flags of the three hexagons. -/
def Hexs (a b c y : G) (j p q : ℕ) (g : G) : Prop :=
  g ∈ hexagon a b (y * (c * ((b * c) ^ j * c))) ∨ g ∈ hexagon a b ((b * c) ^ q) ∨ g ∈ hexagon a b ((b * c) ^ p)

/-- The edge that is left out at each flag. -/
noncomputable def col (a b c y : G) (j p q : ℕ) (g : G) : G :=
  if Face a c g then c else if Hexs a b c y j p q g then b else a

lemma hexs_b {g : G} (h : Hexs a b c y j p q g) : Hexs a b c y j p q (g * b) := by
  have : ∀ e : G, g ∈ hexagon a b e → g * b ∈ hexagon a b e := fun e he => by
    rw [mem_hexagon] at he ⊢
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mul_assoc, L.I.b2]
  exact h.imp (this _) (Or.imp (this _) (this _))

lemma hexs_a {g : G} (h : Hexs a b c y j p q g) : Hexs a b c y j p q (g * a) :=
  h.imp (hexagon_a L.hex) (Or.imp (hexagon_a L.hex) (hexagon_a L.hex))

/-- The point `y` is on the face. -/
lemma y_face : ∃ i < l, y = (c * a) ^ i ∧ (y = 1 ∧ i = 0 ∨ y = a * c ∧ i = l - 1) := by
  have h3 := L.l3
  rcases L.y_eq with ⟨h, -⟩ | ⟨h, -⟩
  · exact ⟨0, by omega, by rw [h, pow_zero], Or.inl ⟨h, rfl⟩⟩
  · refine ⟨l - 1, by omega, ?_, Or.inr ⟨h, rfl⟩⟩
    have h1 : (c * a) ^ (l - 1) * (c * a) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), L.pow]
    rw [h, eq_inv_of_mul_eq_one_left h1, mul_inv_rev, L.ia, L.ic]

/-- The flags of the hexagons, sorted by points. -/
lemma hexs_iff (g : G) : Hexs a b c y j p q g ↔
    (g = y * (b * c) ^ (m - j) ∨ g = y * ((b * c) ^ (m - j) * b) ∨
      g = y * (c * a) * ((b * c) ^ (j - 1) * b) ∨ g = y * (c * a) * (b * c) ^ (j - 1)) ∨
    (g = (b * c) ^ q ∨ g = (b * c) ^ q * b ∨ g = (b * c) ^ p ∨ g = (b * c) ^ p * b) ∨
    (g = y * (c * ((b * c) ^ j * c)) * b * a ∨ g = y * (c * ((b * c) ^ j * c)) * b * a * b) ∨
    (g = (b * c) ^ q * a ∨ g = (b * c) ^ q * a * b) ∨ (g = (b * c) ^ p * b * a ∨ g = (b * c) ^ p * b * a * b) ∨
    ((g = (b * c) ^ q * b * a ∨ g = (b * c) ^ q * b * a * b) ∨ (g = (b * c) ^ p * a ∨ g = (b * c) ^ p * a * b)) := by
  have e1 : y * (c * ((b * c) ^ j * c)) * a = y * (c * a) * ((b * c) ^ (j - 1) * b) := by
    rw [← L.r_eq]
    calc y * (c * ((b * c) ^ j * c)) * a = y * c * ((b * c) ^ j * c * a) := by simp only [mul_assoc]
      _ = _ := by rw [L.comm]; simp only [mul_assoc]
  have e2 : y * (c * ((b * c) ^ j * c)) * a * b = y * (c * a) * (b * c) ^ (j - 1) := by
    rw [e1]; simp only [mul_assoc, L.I.b2, mul_one]
  have e3 : y * (c * ((b * c) ^ j * c)) = y * (b * c) ^ (m - j) := by rw [L.cr_eq]
  have e4 : y * (c * ((b * c) ^ j * c)) * b = y * ((b * c) ^ (m - j) * b) := by
    rw [L.cr_eq, mul_assoc]
  unfold Hexs
  rw [mem_hexagon, mem_hexagon, mem_hexagon, e2, e1]
  constructor
  · rintro ((h | h | h | h | h | h) | (h | h | h | h | h | h) | (h | h | h | h | h | h)) <;>
      first
        | (rw [e3] at h; simp only [h, true_or, or_true]; done)
        | (rw [e4] at h; simp only [h, true_or, or_true]; done)
        | simp only [h, true_or, or_true]
  · rintro ((h | h | h | h) | (h | h | h | h) | (h | h) | (h | h) | (h | h) | ((h | h) | (h | h))) <;>
      first
        | (rw [← e3] at h; simp only [h, true_or, or_true]; done)
        | (rw [← e4] at h; simp only [h, true_or, or_true]; done)
        | simp only [h, true_or, or_true]


/-- The places on the face where a hexagon cuts it: `(i, k)` stands for the flags `(ca)ⁱρᵏ`, `(ca)ⁱρᵏb`. -/
def Cut (m j p q i₀ i k : ℕ) : Prop :=
  i = i₀ ∧ k = m - j ∨ i = i₀ + 1 ∧ k = j - 1 ∨ i = 0 ∧ k = q ∨ i = 0 ∧ k = p

/-- The flags of the hexagons, written as point times element of `D`. -/
lemma hexs_cases {i₀ : ℕ} (hi : y = (c * a) ^ i₀) {g : G} (h : Hexs a b c y j p q g) :
    (∃ i k, Cut m j p q i₀ i k ∧ (g = (c * a) ^ i * (b * c) ^ k ∨ g = (c * a) ^ i * ((b * c) ^ k * b))) ∨
    (g = y * (c * ((b * c) ^ j * c)) * b * a * 1 ∨ g = y * (c * ((b * c) ^ j * c)) * b * a * b) ∨
    (g = (b * c) ^ q * a * 1 ∨ g = (b * c) ^ q * a * b) ∨
    (g = (b * c) ^ p * b * a * 1 ∨ g = (b * c) ^ p * b * a * b) ∨
    (g = (b * c) ^ p * a * 1 ∨ g = (b * c) ^ p * a * b ∨ g = (b * c) ^ p * a * ((b * c) ^ (j - 1) * b) ∨
      g = (b * c) ^ p * a * (b * c) ^ (j - 1)) := by
  have e1 : (b * c) ^ q * b * a = (b * c) ^ p * a * ((b * c) ^ (j - 1) * b) := by
    rw [← L.r_eq]
    have h1 : (b * c) ^ q * b = (b * c) ^ p * ((b * c) ^ j * c) := by
      rw [L.r_eq, show q = p + (j - 1) by have := L.j2; have := L.hq; omega, pow_add]
      simp only [mul_assoc]
    rw [h1, mul_assoc ((b * c) ^ p), L.comm]; simp only [mul_assoc]
  have e2 : (b * c) ^ q * b * a * b = (b * c) ^ p * a * (b * c) ^ (j - 1) := by
    rw [e1]; simp only [mul_assoc, L.I.b2, mul_one]
  rw [L.hexs_iff, e2, e1] at h
  simp only [mul_one]
  rcases h with (h | h | h | h) | (h | h | h | h) | h | h | h | ((h | h) | (h | h))
  · exact Or.inl ⟨i₀, _, Or.inl ⟨rfl, rfl⟩, Or.inl (by rw [h, hi])⟩
  · exact Or.inl ⟨i₀, _, Or.inl ⟨rfl, rfl⟩, Or.inr (by rw [h, hi])⟩
  · exact Or.inl ⟨i₀ + 1, _, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (by rw [h, hi, pow_succ])⟩
  · exact Or.inl ⟨i₀ + 1, _, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inl (by rw [h, hi, pow_succ])⟩
  · exact Or.inl ⟨0, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inl (by rw [h, pow_zero, one_mul])⟩
  · exact Or.inl ⟨0, _, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (by rw [h, pow_zero, one_mul])⟩
  · exact Or.inl ⟨0, p, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl (by rw [h, pow_zero, one_mul])⟩
  · exact Or.inl ⟨0, p, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inr (by rw [h, pow_zero, one_mul])⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

lemma cut_bounds {i₀ i k : ℕ} (h : Cut m j p q i₀ i k) : 0 < k ∧ k + 1 < m := by
  have := L.j2; have := L.jm; have := L.p0; have := L.hq; have := L.qm
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> omega

/-- The face and the hexagons have no common flag. -/
lemma disj {g : G} (h : Hexs a b c y j p q g) : ¬ Face a c g := by
  obtain ⟨i₀, -, hi, -⟩ := L.y_face
  have hb := L.bD
  have hr : (b * c) ^ (j - 1) * b ∈ D := D.mul_mem (L.ρD _) hb
  rcases L.hexs_cases hi h with ⟨i, k, hc, h | h⟩ | (h | h) | (h | h) | (h | h) | (h | h | h | h)
  · obtain ⟨h0, h1⟩ := L.cut_bounds hc
    rw [h, L.face_iff _ (L.ρD _)]
    rintro (h2 | h2)
    · have := L.ρ_inj (k := k) (k' := 0) (by omega) (by omega) (by rw [h2, pow_zero]); omega
    · exact L.ρ_ne k (m - 1) (h2.trans L.c_eq)
  · obtain ⟨h0, h1⟩ := L.cut_bounds hc
    rw [h, L.face_iff _ (D.mul_mem (L.ρD _) hb)]
    rintro (h2 | h2)
    · exact L.ρ_ne 0 k (by rw [h2, pow_zero])
    · have := L.ρ_inj (k := k) (k' := m - 1) (by omega) (by omega)
        (mul_right_cancel (h2.trans L.c_eq)); omega
  all_goals rw [h]
  · exact L.not_face L.w_off D.one_mem
  · exact L.not_face L.w_off hb
  · exact L.not_face L.x3_off D.one_mem
  · exact L.not_face L.x3_off hb
  · exact L.not_face L.x5_off D.one_mem
  · exact L.not_face L.x5_off hb
  · exact L.not_face L.x4_off D.one_mem
  · exact L.not_face L.x4_off hb
  · exact L.not_face L.x4_off hr
  · exact L.not_face L.x4_off (L.ρD _)

lemma valid : Valid a b c (col a b c y j p q) := by
  intro g
  unfold col
  by_cases h1 : Face a c g
  · simp [h1, L.face_c h1]
  by_cases h2 : Hexs a b c y j p q g
  · have h3 := L.hexs_b h2
    simp [h1, h2, h3, L.disj h3]
  have h3 : ¬ Face a c (g * a) := fun h => h1 (by have := L.face_a h; rwa [mul_assoc, L.I.a2, mul_one] at this)
  have h4 : ¬ Hexs a b c y j p q (g * a) := fun h => h2 (by
    have := L.hexs_a h; rwa [mul_assoc, L.I.a2, mul_one] at this)
  simp [h1, h2, h3, h4]

/-- Being on one cycle. -/
local notation "R" => SimpleGraph.Reachable (fac a b c (col a b c y j p q))

lemma step_a {g : G} (h : Face a c g ∨ Hexs a b c y j p q g) : R g (g * a) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Face a c g
  · simp only [h1, ite_true]; exact L.I.ac
  · simp only [h1, h.resolve_left h1, ite_true, ite_false]; exact L.I.ab

lemma step_b {g : G} (h : ¬ Hexs a b c y j p q g) : R g (g * b) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Face a c g
  · simp only [h1, ite_true]; exact L.I.bc
  · simp only [h1, h, ite_false]; exact L.I.ab.symm

lemma step_c {g : G} (h : ¬ Face a c g) : R g (g * c) := by
  refine (L.I.adj L.valid (by simp) g ?_).reachable
  unfold col
  by_cases h1 : Hexs a b c y j p q g
  · simp only [h, h1, ite_true, ite_false]; exact L.I.bc.symm
  · simp only [h, h1, ite_false]; exact L.I.ac.symm

omit L in
/-- Going along places without a cut. -/
lemma arc {F : ℕ → G} (h1 : ∀ s, R (F s * b) (F (s + 1))) {s t : ℕ}
    (h2 : ∀ u, s < u → u < t → ¬ Hexs a b c y j p q (F u)) (h3 : ∀ g, ¬ Hexs a b c y j p q g → R g (g * b)) :
    ∀ u, s < u → u ≤ t → R (F s * b) (F u) := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro h4 h5
    rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h | rfl
    · exact ((ih h (by omega)).trans (h3 _ (h2 u h (by omega)))).trans (h1 u)
    · exact h1 _

/-! ### The points off the face -/

lemma off_link {x : G} (hx : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D) (s : ℕ) :
    R (x * (b * c) ^ s * b) (x * (b * c) ^ (s + 1)) := by
  have h := L.step_c (g := x * (b * c) ^ s * b) (by
    rw [mul_assoc]; exact L.not_face hx (D.mul_mem (L.ρD _) L.bD))
  rwa [mul_assoc _ b c, mul_assoc x _ (b * c), ← pow_succ] at h

/-- A point off the face with one cut: everything is on one cycle. -/
lemma off_one {x : G} (hx : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D)
    (hc : ∀ k, 0 < k → k < m → ¬ Hexs a b c y j p q (x * (b * c) ^ k)) {d : G} (hd : d ∈ D) :
    R (x * b) (x * d) := by
  have h := arc (F := fun s => x * (b * c) ^ s) (L.off_link hx) hc (fun _ => L.step_b)
  simp only [pow_zero, mul_one] at h
  have hm := L.jm
  have h0 := h m (by omega) le_rfl
  rw [L.ρm, mul_one] at h0
  obtain ⟨k, hk, rfl | rfl⟩ := L.mem_D hd
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · rwa [pow_zero, mul_one]
    · exact h k h1 hk.le
  · rcases Nat.eq_zero_or_pos k with rfl | h1
    · rw [pow_zero, one_mul]
    · rw [← mul_assoc]; exact (h k h1 hk.le).trans (L.step_b (hc k h1 hk))

/-- Off the face, hexagon flags at a point `x` that is one of `w, x₃, x₅`. -/
lemma cut_free {x : G} (hx : ∀ i : ℕ, ((c * a) ^ i)⁻¹ * x ∉ D)
    (h0 : x = y * (c * ((b * c) ^ j * c)) * b * a ∨ x⁻¹ * (y * (c * ((b * c) ^ j * c)) * b * a) ∉ D)
    (h3 : x = (b * c) ^ q * a ∨ x⁻¹ * ((b * c) ^ q * a) ∉ D)
    (h5 : x = (b * c) ^ p * b * a ∨ x⁻¹ * ((b * c) ^ p * b * a) ∉ D)
    (h4 : x⁻¹ * ((b * c) ^ p * a) ∉ D) (k : ℕ) (hk : 0 < k) (hkm : k < m) :
    ¬ Hexs a b c y j p q (x * (b * c) ^ k) := by
  intro h
  obtain ⟨i₀, -, hi, -⟩ := L.y_face
  have hb := L.bD
  have hr : (b * c) ^ (j - 1) * b ∈ D := D.mul_mem (L.ρD _) hb
  have two : ∀ x' : G, (x = x' ∨ x⁻¹ * x' ∉ D) →
      ¬ (x * (b * c) ^ k = x' * 1 ∨ x * (b * c) ^ k = x' * b) := by
    rintro x' (rfl | hn) (h | h)
    · have := L.ρ_inj (k := k) (k' := 0) hkm (by omega) (by rw [mul_left_cancel h, pow_zero]); omega
    · exact L.ρ_ne k 0 (by rw [mul_left_cancel h, pow_zero, one_mul])
    · exact apart hn (L.ρD _) D.one_mem h
    · exact apart hn (L.ρD _) hb h
  rcases L.hexs_cases hi h with ⟨i, k', -, h | h⟩ | h | h | h | (h | h | h | h)
  · exact apart' (hx i) (L.ρD _) (L.ρD _) h
  · exact apart' (hx i) (L.ρD _) (D.mul_mem (L.ρD _) hb) h
  · exact two _ h0 h
  · exact two _ h3 h
  · exact two _ h5 h
  · exact apart h4 (L.ρD _) D.one_mem h
  · exact apart h4 (L.ρD _) hb h
  · exact apart h4 (L.ρD _) hr h
  · exact apart h4 (L.ρD _) (L.ρD _) h

omit L in
lemma flip {x x' : G} (h : x⁻¹ * x' ∉ D) : x'⁻¹ * x ∉ D := fun h' => h (by
  have := D.inv_mem h'; rwa [mul_inv_rev, inv_inv] at this)

lemma on_w {d : G} (hd : d ∈ D) : R (y * (c * ((b * c) ^ j * c)) * b * a * b)
    (y * (c * ((b * c) ^ j * c)) * b * a * d) :=
  L.off_one L.w_off (L.cut_free L.w_off (Or.inl rfl) (Or.inr L.w3) (Or.inr L.w5) L.w4) hd

lemma on_x3 {d : G} (hd : d ∈ D) : R ((b * c) ^ q * a * b) ((b * c) ^ q * a * d) :=
  L.off_one L.x3_off (L.cut_free L.x3_off (Or.inr (flip L.w3)) (Or.inl rfl) (Or.inr L.x35) L.x34) hd

lemma on_x5 {d : G} (hd : d ∈ D) : R ((b * c) ^ p * b * a * b) ((b * c) ^ p * b * a * d) :=
  L.off_one L.x5_off
    (L.cut_free L.x5_off (Or.inr (flip L.w5)) (Or.inr (flip L.x35)) (Or.inl rfl) (flip L.x45)) hd

/-- The cuts at `x₄`. -/
lemma cut_x4 {k : ℕ} (hk : 0 < k) (hkm : k < m) (h : Hexs a b c y j p q ((b * c) ^ p * a * (b * c) ^ k)) :
    k = j - 1 := by
  obtain ⟨i₀, -, hi, -⟩ := L.y_face
  have hb := L.bD
  have := L.jm
  rcases L.hexs_cases hi h with ⟨i, k', -, h | h⟩ | (h | h) | (h | h) | (h | h) | (h | h | h | h)
  · exact absurd h (apart' (L.x4_off i) (L.ρD _) (L.ρD _))
  · exact absurd h (apart' (L.x4_off i) (L.ρD _) (D.mul_mem (L.ρD _) hb))
  · exact absurd h (apart' L.w4 (L.ρD _) D.one_mem)
  · exact absurd h (apart' L.w4 (L.ρD _) hb)
  · exact absurd h (apart' L.x34 (L.ρD _) D.one_mem)
  · exact absurd h (apart' L.x34 (L.ρD _) hb)
  · exact absurd h (apart L.x45 (L.ρD _) D.one_mem)
  · exact absurd h (apart L.x45 (L.ρD _) hb)
  · have := L.ρ_inj (k := k) (k' := 0) hkm (by omega) (by rw [mul_left_cancel h, pow_zero]); omega
  · exact absurd (by rw [mul_left_cancel h, pow_zero, one_mul]) (L.ρ_ne k 0)
  · exact absurd (mul_left_cancel h) (L.ρ_ne k _)
  · exact L.ρ_inj hkm (by omega) (mul_left_cancel h)

/-- The two arcs at `x₄`. -/
lemma on_x4 : R ((b * c) ^ p * a * b) ((b * c) ^ p * a * (b * c) ^ (j - 1)) ∧
    R ((b * c) ^ p * a * ((b * c) ^ (j - 1) * b)) ((b * c) ^ p * a) ∧ ∀ d ∈ D,
      R ((b * c) ^ p * a * b) ((b * c) ^ p * a * d) ∨ R ((b * c) ^ p * a * ((b * c) ^ (j - 1) * b)) ((b * c) ^ p * a * d) := by
  have hj := L.j2; have hm := L.jm
  have h1 := arc (F := fun s => (b * c) ^ p * a * (b * c) ^ s) (s := 0) (t := j - 1) (L.off_link L.x4_off)
    (fun u h1 h2 h => by have := L.cut_x4 h1 (by omega) h; omega) (fun _ => L.step_b)
  have h2 := arc (F := fun s => (b * c) ^ p * a * (b * c) ^ s) (s := j - 1) (t := m) (L.off_link L.x4_off)
    (fun u h1 h2 h => by have := L.cut_x4 (by omega) h2 h; omega) (fun _ => L.step_b)
  simp only [pow_zero, mul_one] at h1
  have h3 := h2 m (by omega) le_rfl
  simp only [L.ρm, mul_one] at h3
  simp only [mul_assoc _ _ b] at h2 h3
  refine ⟨by simpa only [mul_assoc] using h1 _ (by omega) le_rfl, by simpa only [mul_assoc] using h3, fun d hd => ?_⟩
  obtain ⟨k, hk, rfl | rfl⟩ := L.mem_D hd
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · right; rw [pow_zero, mul_one]; simpa only [mul_assoc] using h3
    · rcases le_or_gt k (j - 1) with h4 | h4
      · left; simpa only [mul_assoc] using h1 k h0 h4
      · right; simpa only [mul_assoc] using h2 k h4 hk.le
  · rcases Nat.eq_zero_or_pos k with rfl | h0
    · left; rw [pow_zero, one_mul]
    · rcases lt_trichotomy k (j - 1) with h4 | rfl | h4
      · left
        have := (h1 k h0 h4.le).trans (L.step_b fun h => by have := L.cut_x4 h0 hk h; omega)
        simpa only [mul_assoc] using this
      · right; rfl
      · right
        have := (h2 k h4 hk.le).trans (L.step_b fun h => by have := L.cut_x4 h0 hk h; omega)
        simpa only [mul_assoc] using this


/-! ### The face -/

lemma row_link (s : ℕ) : R (row a b c m s * b) (row a b c m (s + 1)) := by
  have hm : 0 < m := by have := L.jm; omega
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < m ∧ s = m * i + k :=
    ⟨s / m, s % m, Nat.mod_lt _ hm, (Nat.div_add_mod s m).symm⟩
  rw [row_eq hk]
  by_cases h1 : k + 1 < m
  · rw [add_assoc, row_eq h1]
    have h := L.step_c (g := (c * a) ^ i * (b * c) ^ k * b) (by
      rw [mul_assoc, L.face_iff _ (D.mul_mem (L.ρD _) L.bD)]
      rintro (h2 | h2)
      · exact L.ρ_ne 0 k (by rw [h2, pow_zero])
      · have := L.ρ_inj (k := k) (k' := m - 1) (by omega) (by omega)
          (mul_right_cancel (h2.trans L.c_eq)); omega)
    rwa [mul_assoc _ b c, mul_assoc _ _ (b * c), ← pow_succ] at h
  · obtain rfl : k = m - 1 := by omega
    rw [show m * i + (m - 1) + 1 = m * (i + 1) + 0 by rw [Nat.mul_succ]; omega, row_eq hm, pow_zero,
      mul_one, mul_assoc, ← L.c_eq, pow_succ, ← mul_assoc]
    exact L.step_a (Or.inl ⟨i, Or.inr rfl⟩)

/-- The cuts on the face. -/
lemma cut_row {i₀ i k : ℕ} (hi : y = (c * a) ^ i₀) (hk : k < m)
    (h : Hexs a b c y j p q ((c * a) ^ i * (b * c) ^ k)) :
    ∃ i', Cut m j p q i₀ i' k ∧ i % l = i' % l := by
  have hb := L.bD
  rcases L.hexs_cases hi h with ⟨i', k', hc, h | h⟩ | (h | h) | (h | h) | (h | h) | (h | h | h | h)
  · obtain ⟨h1, h2⟩ := L.face_inj (L.ρD _) (L.ρD _) h
    obtain rfl := L.ρ_inj hk (by have := L.cut_bounds hc; omega) h2
    exact ⟨i', hc, h1⟩
  · exact absurd (L.face_inj (L.ρD _) (D.mul_mem (L.ρD _) hb) h).2 (L.ρ_ne _ _)
  · exact absurd h (apart (L.w_off i) (L.ρD _) D.one_mem)
  · exact absurd h (apart (L.w_off i) (L.ρD _) hb)
  · exact absurd h (apart (L.x3_off i) (L.ρD _) D.one_mem)
  · exact absurd h (apart (L.x3_off i) (L.ρD _) hb)
  · exact absurd h (apart (L.x5_off i) (L.ρD _) D.one_mem)
  · exact absurd h (apart (L.x5_off i) (L.ρD _) hb)
  · exact absurd h (apart (L.x4_off i) (L.ρD _) D.one_mem)
  · exact absurd h (apart (L.x4_off i) (L.ρD _) hb)
  · exact absurd h (apart (L.x4_off i) (L.ρD _) (D.mul_mem (L.ρD _) hb))
  · exact absurd h (apart (L.x4_off i) (L.ρD _) (L.ρD _))

/-- The cuts of the row, up to one full turn. -/
lemma cut_places {s : ℕ} (h1 : p < s) (h2 : s < m * l + p) (h : Hexs a b c y j p q (row a b c m s)) :
    (y = 1 ∧ (s = m - j ∨ s = q ∨ s = m + (j - 1))) ∨
      (y = a * c ∧ (s = j - 1 ∨ s = q ∨ s = m * (l - 1) + (m - j))) := by
  have hj := L.j2; have hjm := L.jm; have hl := L.l3
  have hm : 0 < m := by omega
  obtain ⟨i, k, hk, rfl⟩ : ∃ i k, k < m ∧ s = m * i + k :=
    ⟨s / m, s % m, Nat.mod_lt _ hm, (Nat.div_add_mod s m).symm⟩
  rw [row_eq hk] at h
  obtain ⟨i₀, -, hi, hy⟩ := L.y_face
  obtain ⟨i', hc, h3⟩ := L.cut_row hi hk h
  have hb := L.cut_bounds hc
  have hp := L.p0; have hq := L.hq
  have hkp : p ≤ k := by
    rcases L.y_eq with h | h <;> rcases hc with h' | h' | h' | h' <;> omega
  have hil : i < l := by
    by_contra h4
    have := Nat.mul_le_mul_left m (not_lt.1 h4)
    omega
  rw [Nat.mod_eq_of_lt hil] at h3
  rcases hy with ⟨hy, rfl⟩ | ⟨hy, rfl⟩
  · refine Or.inl ⟨hy, ?_⟩
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.zero_mod] at h3; subst h3; left; simp
    · rw [Nat.mod_eq_of_lt (by omega)] at h3; subst h3; right; right; simp
    · rw [Nat.zero_mod] at h3; subst h3; right; left; simp
    · rw [Nat.zero_mod] at h3; subst h3; simp at h1
  · refine Or.inr ⟨hy, ?_⟩
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Nat.mod_eq_of_lt (by omega)] at h3; subst h3; right; right; rfl
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_self] at h3; subst h3; left; simp
    · rw [Nat.zero_mod] at h3; subst h3; right; left; simp
    · rw [Nat.zero_mod] at h3; subst h3; simp at h1

/-- An arc of the row covers the flags between its ends. -/
lemma row_arc {s t : ℕ} (h : ∀ u, s < u → u < t → ¬ Hexs a b c y j p q (row a b c m u)) :
    ∀ u, s < u → u ≤ t → R (row a b c m s * b) (row a b c m u) :=
  arc L.row_link h fun _ => L.step_b

/-- **The three hexagons join the arcs.** Everything on the face is on the cycle of `x₄`, and so are `w`, `x₃`, `x₅`. -/
lemma joined : (∀ s, p ≤ s → s < m * l + p → R ((b * c) ^ p * a) (row a b c m s) ∧
      R ((b * c) ^ p * a) (row a b c m s * b)) ∧
    R ((b * c) ^ p * a) ((b * c) ^ p * a * b) ∧ R ((b * c) ^ p * a) (y * (c * ((b * c) ^ j * c)) * b * a * b) ∧
    R ((b * c) ^ p * a) ((b * c) ^ q * a * b) ∧ R ((b * c) ^ p * a) ((b * c) ^ p * b * a * b) := by
  have hj := L.j2; have hjm := L.jm; have hl := L.l3; have hp := L.p0; have hq := L.hq; have hqm := L.qm
  have hm : 0 < m := by omega
  have hb := L.bD
  -- names
  set A := (b * c) ^ q with hA
  set B := (b * c) ^ p with hB
  set U := y * (c * ((b * c) ^ j * c)) with hU
  have hA0 : Hexs a b c y j p q A := Or.inr (Or.inl (mem_hexagon_self _))
  have hB0 : Hexs a b c y j p q B := Or.inr (Or.inr (mem_hexagon_self _))
  have hU0 : Hexs a b c y j p q U := Or.inl (mem_hexagon_self _)
  have aba' : ∀ g : G, g * a * b * a = g * b * a * b := L.hex.aba
  -- the hexagon of `ρ^q`
  have e1 : A * b * a = B * a * ((b * c) ^ (j - 1) * b) := by
    have h1 : A * b = B * ((b * c) ^ j * c) := by
      rw [hA, L.r_eq, hB, show q = p + (j - 1) by omega, pow_add]
      simp only [mul_assoc]
    rw [h1, mul_assoc B, L.comm, ← L.r_eq]; simp only [mul_assoc]
  have e2 : A * b * a * b = B * a * (b * c) ^ (j - 1) := by
    rw [e1]; simp only [mul_assoc, L.I.b2, mul_one]
  obtain ⟨x1, x2, -⟩ := L.on_x4
  have a1 := L.step_a (Or.inr hA0)
  have a2 := L.step_a (Or.inr (L.hexs_b hA0))
  have a3 := L.step_a (Or.inr (L.hexs_b (L.hexs_a hA0)))
  rw [aba', e2] at a3
  rw [e1] at a2
  have x3 := L.on_x3 D.one_mem
  rw [mul_one] at x3
  -- the hexagon of `ρᵖ`
  have b1 := L.step_a (Or.inr hB0)
  have b2 := L.step_a (Or.inr (L.hexs_b hB0))
  have b3 := L.step_a (Or.inr (L.hexs_b (L.hexs_a hB0)))
  rw [aba'] at b3
  have x5 := L.on_x5 D.one_mem
  rw [mul_one] at x5
  -- the hexagon at `w`
  have u1 := L.step_a (Or.inr hU0)
  have u2 := L.step_a (Or.inr (L.hexs_b hU0))
  have u3 := L.step_a (Or.inr (L.hexs_b (L.hexs_a hU0)))
  rw [aba'] at u3
  have xw := L.on_w D.one_mem
  rw [mul_one] at xw
  -- `V`
  have hV : U * a = y * (c * a) * ((b * c) ^ (j - 1) * b) := by
    rw [hU, ← L.r_eq]
    calc y * (c * ((b * c) ^ j * c)) * a = y * c * ((b * c) ^ j * c * a) := by simp only [mul_assoc]
      _ = _ := by rw [L.comm]; simp only [mul_assoc]
  have hV' : U * a * b = y * (c * a) * (b * c) ^ (j - 1) := by
    rw [hV]; simp only [mul_assoc, L.I.b2, mul_one]
  have hUe : U = y * (b * c) ^ (m - j) := by rw [hU, L.cr_eq]
  -- six relations between the ends of the arcs
  have r1 : R A (B * a * b) := a1.trans (x3.symm.trans (a3.trans x1.symm))
  have r2 : R (A * b) (B * a) := a2.trans x2
  have r3 : R B (B * a) := b1
  have r4 : R (B * b) (B * a * b) := b2.trans (x5.symm.trans b3.symm)
  have r5 : R U (U * a) := u1
  have r6 : R (U * b) (U * a * b) := u2.trans (xw.symm.trans u3.symm)
  have t1 : row a b c m p = B := by
    have := row_eq (a := a) (b := b) (c := c) (m := m) (i := 0) (k := p) (by omega)
    simpa using this
  have tj : row a b c m q = A := by
    have := row_eq (a := a) (b := b) (c := c) (m := m) (i := 0) (k := q) (by omega)
    simpa using this
  have tl : row a b c m (m * l + p) = B := by
    rw [row_eq (by omega), L.pow, one_mul]
  have cover : ∀ s t : ℕ, (∀ u, s < u → u < t → ¬ Hexs a b c y j p q (row a b c m u)) →
      R (B * a) (row a b c m s * b) → ∀ u, s < u → u ≤ t → R (B * a) (row a b c m u) ∧
        (u < t → R (B * a) (row a b c m u * b)) := fun s t h1 h2 u h3 h4 => by
    have h5 := h2.trans (L.row_arc h1 u h3 h4)
    exact ⟨h5, fun h6 => h5.trans (L.step_b (h1 u h3 h6))⟩
  have hml : m * l = m * (l - 1) + m := by
    conv_lhs => rw [show l = l - 1 + 1 by omega, Nat.mul_succ]
  have hml2 : 2 * m ≤ m * (l - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  rcases L.y_eq with ⟨hy, hlt⟩ | ⟨hy, hlt⟩
  · have hac : (1 : G) ≠ a * c := fun h => L.I.ac (by
      have := congrArg (a * ·) h; simp only [L.aa, mul_one] at this; exact this)
    have cp : ∀ s, p < s → s < m * l + p → Hexs a b c y j p q (row a b c m s) →
        s = m - j ∨ s = q ∨ s = m + (j - 1) := fun s h1 h2 h =>
      (L.cut_places h1 h2 h).elim (fun h => h.2) fun h => absurd (hy.symm.trans h.1) hac
    have tU : row a b c m (m - j) = U := by
      have := row_eq (a := a) (b := b) (c := c) (m := m) (i := 0) (k := m - j) (by omega)
      rw [hUe, hy]; simpa using this
    have tV : row a b c m (m + (j - 1)) = U * a * b := by
      have := row_eq (a := a) (b := b) (c := c) (m := m) (i := 1) (k := j - 1) (by omega)
      rw [hV', hy]; simpa using this
    have tV' : row a b c m (m + (j - 1)) * b = U * a := by rw [tV]; simp only [mul_assoc, L.I.b2, mul_one]
    have g1 : ∀ u, p < u → u < m - j → ¬ Hexs a b c y j p q (row a b c m u) := fun u h1 h2 h => by
      rcases cp u h1 (by omega) h with h | h | h <;> omega
    have g2 : ∀ u, m - j < u → u < q → ¬ Hexs a b c y j p q (row a b c m u) := fun u h1 h2 h => by
      rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have g3 : ∀ u, q < u → u < m + (j - 1) → ¬ Hexs a b c y j p q (row a b c m u) := fun u h1 h2 h => by
      rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have g4 : ∀ u, m + (j - 1) < u → u < m * l + p → ¬ Hexs a b c y j p q (row a b c m u) :=
      fun u h1 h2 h => by rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have s1 := L.row_arc g1 _ (by omega) le_rfl
    have s2 := L.row_arc g2 _ (by omega) le_rfl
    have s3 := L.row_arc g3 _ (by omega) le_rfl
    have s4 := L.row_arc g4 _ (by omega) le_rfl
    rw [t1, tU] at s1; rw [tU, tj] at s2; rw [tj, tV] at s3; rw [tV', tl] at s4
    have k1 : R (B * a) (A * b) := r2.symm
    have k2 : R (B * a) (U * a * b) := k1.trans s3
    have k3 : R (B * a) (U * b) := k2.trans r6.symm
    have k4 : R (B * a) A := k3.trans s2
    have k5 : R (B * a) (B * a * b) := k4.trans r1
    have k6 : R (B * a) (B * b) := k5.trans r4.symm
    have k7 : R (B * a) U := k6.trans s1
    have k8 : R (B * a) (U * a) := k7.trans r5
    have k9 : R (B * a) B := r3.symm
    refine ⟨fun s h1 h2 => ?_, k5, k3.trans (u2.trans xw.symm), k4.trans (a1.trans x3.symm), k6.trans (b2.trans x5.symm)⟩
    rcases h1.eq_or_lt with rfl | h1
    · rw [t1]; exact ⟨k9, k6⟩
    rcases lt_trichotomy s (m - j) with h3 | rfl | h3
    · have := cover _ _ g1 (by rw [t1]; exact k6) s h1 h3.le; exact ⟨this.1, this.2 h3⟩
    · rw [tU]; exact ⟨k7, k3⟩
    rcases lt_trichotomy s q with h4 | rfl | h4
    · have := cover _ _ g2 (by rw [tU]; exact k3) s h3 h4.le; exact ⟨this.1, this.2 h4⟩
    · rw [tj]; exact ⟨k4, k1⟩
    rcases lt_trichotomy s (m + (j - 1)) with h5 | rfl | h5
    · have := cover _ _ g3 (by rw [tj]; exact k1) s h4 h5.le; exact ⟨this.1, this.2 h5⟩
    · rw [tV', tV]; exact ⟨k2, k8⟩
    · have := cover _ _ g4 (by rw [tV']; exact k8) s h5 h2.le; exact ⟨this.1, this.2 h2⟩
  · have hac : a * c ≠ 1 := fun h => L.I.ac (by
      have := congrArg (a * ·) h; simp only [L.aa, mul_one] at this; exact this.symm)
    have cp : ∀ s, p < s → s < m * l + p → Hexs a b c y j p q (row a b c m s) →
        s = j - 1 ∨ s = q ∨ s = m * (l - 1) + (m - j) := fun s h1 h2 h =>
      (L.cut_places h1 h2 h).elim (fun h => absurd (hy.symm.trans h.1) hac) fun h => h.2
    have hyi : y = (c * a) ^ (l - 1) := by
      obtain ⟨i₀, -, hi, ⟨h, -⟩ | ⟨-, h⟩⟩ := L.y_face
      · exact absurd (hy.symm.trans h) hac
      · rw [hi, h]
    have tU : row a b c m (m * (l - 1) + (m - j)) = U := by rw [row_eq (by omega), hUe, hyi]
    have tV : row a b c m (j - 1) = U * a * b := by
      have := row_eq (a := a) (b := b) (c := c) (m := m) (i := 0) (k := j - 1) (by omega)
      rw [hV', hy]
      simp only [mul_assoc, L.cc, L.I.a2, L.aa, mul_one, one_mul]
      simpa using this
    have tV' : row a b c m (j - 1) * b = U * a := by rw [tV]; simp only [mul_assoc, L.I.b2, mul_one]
    have g1 : ∀ u, p < u → u < j - 1 → ¬ Hexs a b c y j p q (row a b c m u) := fun u h1 h2 h => by
      rcases cp u h1 (by omega) h with h | h | h <;> omega
    have g2 : ∀ u, j - 1 < u → u < q → ¬ Hexs a b c y j p q (row a b c m u) := fun u h1 h2 h => by
      rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have g3 : ∀ u, q < u → u < m * (l - 1) + (m - j) → ¬ Hexs a b c y j p q (row a b c m u) :=
      fun u h1 h2 h => by rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have g4 : ∀ u, m * (l - 1) + (m - j) < u → u < m * l + p → ¬ Hexs a b c y j p q (row a b c m u) :=
      fun u h1 h2 h => by rcases cp u (by omega) (by omega) h with h | h | h <;> omega
    have s2 := L.row_arc g2 _ (by omega) le_rfl
    have s3 := L.row_arc g3 _ (by omega) le_rfl
    have s4 := L.row_arc g4 _ (by omega) le_rfl
    rw [tV', tj] at s2; rw [tj, tU] at s3; rw [tU, tl] at s4
    have k1 : R (B * a) (A * b) := r2.symm
    have k2 : R (B * a) U := k1.trans s3
    have k3 : R (B * a) (U * a) := k2.trans r5
    have k4 : R (B * a) A := k3.trans s2
    have k5 : R (B * a) (B * a * b) := k4.trans r1
    have k6 : R (B * a) (B * b) := k5.trans r4.symm
    have k9 : R (B * a) B := r3.symm
    have k7 : R (B * a) (U * b) := k9.trans s4.symm
    have k8 : R (B * a) (U * a * b) := k7.trans r6
    refine ⟨fun s h1 h2 => ?_, k5, k7.trans (u2.trans xw.symm), k4.trans (a1.trans x3.symm), k6.trans (b2.trans x5.symm)⟩
    rcases h1.eq_or_lt with rfl | h1
    · rw [t1]; exact ⟨k9, k6⟩
    rcases lt_trichotomy s (j - 1) with h3 | rfl | h3
    · have := cover _ _ g1 (by rw [t1]; exact k6) s h1 h3.le; exact ⟨this.1, this.2 h3⟩
    · rw [tV', tV]; exact ⟨k8, k3⟩
    rcases lt_trichotomy s q with h4 | rfl | h4
    · have := cover _ _ g2 (by rw [tV']; exact k3) s h3 h4.le; exact ⟨this.1, this.2 h4⟩
    · rw [tj]; exact ⟨k4, k1⟩
    rcases lt_trichotomy s (m * (l - 1) + (m - j)) with h5 | rfl | h5
    · have := cover _ _ g3 (by rw [tj]; exact k1) s h4 h5.le; exact ⟨this.1, this.2 h5⟩
    · rw [tU]; exact ⟨k2, k7⟩
    · have := cover _ _ g4 (by rw [tU]; exact k7) s h5 h2.le; exact ⟨this.1, this.2 h2⟩


omit L in
/-- The points of the face, and the four points `w, x₃, x₄, x₅`. -/
def OnZ (a b c y : G) (D : Subgroup G) (j p q : ℕ) (x : G ⧸ D) : Prop :=
  (∃ i : ℕ, x = ((c * a) ^ i : G)) ∨ x = (y * (c * ((b * c) ^ j * c)) * b * a : G) ∨
    x = ((b * c) ^ q * a : G) ∨ x = ((b * c) ^ p * a : G) ∨ x = ((b * c) ^ p * b * a : G)

/-- All flags at the points of `Z` are on one cycle. -/
lemma reach_Z {g : G} (h : OnZ a b c y D j p q (g : G ⧸ D)) : R ((b * c) ^ p * a) g := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := L.joined
  have hjm := L.jm; have hl := L.l3
  have hm : 0 < m := by omega
  have get : ∀ x : G, (g : G ⧸ D) = (x : G) → ∃ d ∈ D, g = x * d := fun x hx =>
    ⟨x⁻¹ * g, QuotientGroup.eq.1 hx.symm, (mul_inv_cancel_left _ _).symm⟩
  rcases h with ⟨i, h⟩ | h | h | h | h <;> obtain ⟨d, hd, rfl⟩ := get _ h
  · have hil := Nat.mod_lt i (by omega : l > 0)
    have h6 : m * (i % l) + m ≤ m * l := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hil
    rw [L.pow_mod i]
    have key : ∀ k < m, R ((b * c) ^ p * a) ((c * a) ^ (i % l) * (b * c) ^ k) ∧
        R ((b * c) ^ p * a) ((c * a) ^ (i % l) * (b * c) ^ k * b) := fun k hk => by
      by_cases h0 : m * (i % l) + k < p
      · have h8 : i % l = 0 := by
          by_contra h
          have := Nat.mul_le_mul_left m (Nat.one_le_iff_ne_zero.2 h)
          have := L.hq; have := L.qm; omega
        have h7 := h1 (m * l + k) (by have := L.hq; have := L.qm; nlinarith) (by rw [h8] at h0; omega)
        rw [row_eq hk, L.pow] at h7
        rwa [h8, pow_zero]
      · have h7 := h1 (m * (i % l) + k) (by omega) (by omega)
        rwa [row_eq hk] at h7
    obtain ⟨k, hk, rfl | rfl⟩ := L.mem_D hd
    · exact (key k hk).1
    · rw [← mul_assoc]; exact (key k hk).2
  · exact h3.trans (L.on_w hd)
  · exact h4.trans (L.on_x3 hd)
  · obtain ⟨x1, x2, x3⟩ := L.on_x4
    exact (x3 d hd).elim (fun h => h2.trans h) fun h => x2.symm.trans h
  · exact h5.trans (L.on_x5 hd)

lemma face_Z {g : G} (h : Face a c g) : OnZ a b c y D j p q (g : G ⧸ D) := by
  obtain ⟨i, rfl | rfl⟩ := h
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨i, QuotientGroup.mk_mul_of_mem _ L.cD⟩

lemma hexs_Z {g : G} (h : Hexs a b c y j p q g) : OnZ a b c y D j p q (g : G ⧸ D) := by
  obtain ⟨i₀, -, hi, -⟩ := L.y_face
  have hb := L.bD
  have hr : (b * c) ^ (j - 1) * b ∈ D := D.mul_mem (L.ρD _) hb
  rcases L.hexs_cases hi h with ⟨i, k, -, rfl | rfl⟩ | (rfl | rfl) | (rfl | rfl) | (rfl | rfl) |
      (rfl | rfl | rfl | rfl)
  · exact Or.inl ⟨i, QuotientGroup.mk_mul_of_mem _ (L.ρD _)⟩
  · exact Or.inl ⟨i, QuotientGroup.mk_mul_of_mem _ (D.mul_mem (L.ρD _) hb)⟩
  · exact Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ D.one_mem))
  · exact Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ hb))
  · exact Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ D.one_mem)))
  · exact Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ hb)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (QuotientGroup.mk_mul_of_mem _ D.one_mem))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (QuotientGroup.mk_mul_of_mem _ hb))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ D.one_mem))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ hb))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ hr))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (QuotientGroup.mk_mul_of_mem _ (L.ρD _)))))

/-- **Lemma 1.** Toggling the face and switching the three hexagons leaves one cycle on `Z`, and nothing
changes outside `Z`. -/
theorem good {Z : Set (G ⧸ D)} (hZ : ∀ x, x ∈ Z ↔ OnZ a b c y D j p q x) :
    HardCase.Good a b c Z ∅ (col a b c y j p q) := by
  have hb := L.bD; have hc := L.cD
  have hcol : ∀ g : G, (g : G ⧸ D) ∉ Z → col a b c y j p q g = a := fun g hg => by
    have h1 : ¬ Face a c g := fun h => hg ((hZ _).2 (L.face_Z h))
    have h2 : ¬ Hexs a b c y j p q g := fun h => hg ((hZ _).2 (L.hexs_Z h))
    simp [col, h1, h2]
  have rZ : ∀ g g' : G, (g : G ⧸ D) ∈ Z → (g' : G ⧸ D) ∈ Z → R g g' := fun g g' h h' =>
    (L.reach_Z ((hZ _).1 h)).symm.trans (L.reach_Z ((hZ _).1 h'))
  have pb : ∀ g : G, ((g * b : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g hb
  have pc : ∀ g : G, ((g * c : G) : G ⧸ D) = g := fun g => QuotientGroup.mk_mul_of_mem g hc
  refine ⟨L.valid, fun g => ?_, fun g => ?_, rZ, by simp, fun g => ?_⟩
  · by_cases hg : (g : G ⧸ D) ∈ Z
    · exact rZ _ _ hg (by rwa [pb])
    · exact (L.I.adj L.valid (by simp) g (by rw [hcol g hg]; exact L.I.ab.symm)).reachable
  · by_cases hg : (g : G ⧸ D) ∈ Z
    · exact rZ _ _ hg (by rwa [pc])
    · exact (L.I.adj L.valid (by simp) g (by rw [hcol g hg]; exact L.I.ac.symm)).reachable
  · by_cases h : Face a c g ∨ Hexs a b c y j p q g
    · refine Or.inr fun S hS => hS.1 _ ((hZ _).2 ?_) _ ((hZ _).2 ?_)
      · exact h.elim L.face_Z L.hexs_Z
      · exact h.elim (fun h => L.face_Z (L.face_a h)) fun h => L.hexs_Z (L.hexs_a h)
    · left
      rw [not_or] at h
      simp [col, h.1, h.2]

end Link

end VertexLink

#print axioms VertexLink.Link.good
