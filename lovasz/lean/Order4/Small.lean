import Order4.Forest
import Order4.Two
import Order4.Families
import Order4.Collapse

/-! At most six neighbours. The rotation `bc` acts on the neighbours of the point `D = ⟨b, c⟩`; let
`n` be the length of its cycle through `aD`. Then `N = ⟨(bc)ⁿ⟩` is normal in `G`, and `G/N`
satisfies short relations. They contradict the assumptions or give one of the two families of
`Order4/Families.lean`. This replaces the coset enumerations of `lovasz/ORDER4.md`. -/

namespace Order4

universe u

open HardCase PathTheorem
open TheoremD hiding Good Good.const Good.connected

variable {G : Type u} [Group G] {a b c : G}

/-- The assumptions from here on: `(ab)³ = (ac)⁴ = 1`, all relations have even length, and
`a, aca ∉ ⟨b, c⟩`. -/
structure Four4 (a b c : G) (χ : G →* ℤˣ) : Prop where
  B : Base a b c (Subgroup.closure {b, c})
  h3 : (a * b) ^ 3 = 1
  h4 : (a * c) ^ 4 = 1
  xa : χ a = -1
  xb : χ b = -1
  xc : χ c = -1
  aca : a * c * a ∉ Subgroup.closure {b, c}

/-- the neighbour `aD` of `D` -/
abbrev pt (a b c : G) : G ⧸ Subgroup.closure ({b, c} : Set G) := (a : G)

namespace Four4
variable {χ : G →* ℤˣ} (H : Four4 a b c χ)
include H

lemma r_mem (k : ℤ) : (b * c) ^ k ∈ Subgroup.closure {b, c} :=
  Subgroup.zpow_mem _ (Subgroup.mul_mem _ H.B.b_mem H.B.c_mem) k

omit H in
lemma smul_h (x : G) : x • pt a b c = ((x * a : G) : G ⧸ Subgroup.closure {b, c}) := rfl

/-- `x` fixes `aD` exactly when `axa ∈ Subgroup.closure {b, c}`. -/
lemma fix_iff (x : G) : x • pt a b c = pt a b c ↔ a * x * a ∈ Subgroup.closure {b, c} := by
  rw [smul_h, eq_comm, QuotientGroup.eq, inv_eq_of_mul_eq_one_left H.B.I.a2, mul_assoc]

lemma χr (k : ℤ) : χ ((b * c) ^ k) = 1 := by
  rw [map_zpow, map_mul, H.xb, H.xc]; simp

/-- The even elements of `D` are the rotations. -/
lemma even_mem {x : G} (hx : x ∈ Subgroup.closure {b, c}) (h1 : χ x = 1) :
    ∃ k : ℤ, x = (b * c) ^ k := by
  rcases ((dihedral H.B.I).2.2 x).1 hx with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k, hk.symm⟩
  · exfalso
    have h2 := congrArg χ hk
    change χ ((b * c) ^ k) = χ (b * x) at h2
    rw [H.χr, map_mul, H.xb, h1] at h2
    exact absurd h2 (by decide)

lemma b_ne : b • pt a b c ≠ pt a b c := fun e => by
  rw [H.fix_iff, H.B.braid] at e
  apply H.B.a_notMem
  have := Subgroup.mul_mem _ (Subgroup.mul_mem _ H.B.b_mem e) H.B.b_mem
  have h1 : b * (b * a * b) * b = a := by
    simp only [← mul_assoc, H.B.I.b2, one_mul]; rw [mul_assoc, H.B.I.b2, mul_one]
  rwa [h1] at this

lemma c_ne : c • pt a b c ≠ pt a b c := fun e => H.aca ((H.fix_iff c).1 e)

lemma bc_smul (p : G ⧸ Subgroup.closure {b, c}) : b • p = (b * c) • c • p := by
  rw [smul_smul, mul_assoc, H.B.I.c2, mul_one]

lemma flip (k : ℤ) : b * (b * c) ^ k = (b * c) ^ (-k) * b := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.B.I.b2
  have h1 : b * (b * c) * b⁻¹ = (b * c)⁻¹ := by
    rw [mul_inv_rev, ib, inv_eq_of_mul_eq_one_left H.B.I.c2, ← mul_assoc, H.B.I.b2, one_mul]
  have h2 : (b * (b * c) * b⁻¹) ^ k = b * (b * c) ^ k * b⁻¹ := conj_zpow
  rw [h1, inv_zpow, ← zpow_neg] at h2
  rw [h2, inv_mul_cancel_right]

section Period
variable {n : ℕ} (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ (n : ℤ) ∣ k)
include hn

/-- Rotations that fix `aD`. -/
lemma mem_N {x : G} (hx : x ∈ Subgroup.closure {b, c}) (h1 : χ x = 1)
    (h2 : x • pt a b c = pt a b c) :
    x ∈ Subgroup.zpowers ((b * c) ^ n) := by
  obtain ⟨k, rfl⟩ := H.even_mem hx h1
  obtain ⟨l, rfl⟩ := (hn k).1 h2
  exact ⟨l, by change ((b * c) ^ n) ^ l = _; rw [zpow_mul, zpow_natCast]⟩

omit hn in
lemma N_le : Subgroup.zpowers ((b * c) ^ n) ≤ Subgroup.closure {b, c} := by
  rw [Subgroup.zpowers_le, ← zpow_natCast]; exact H.r_mem _

lemma conj_a : a * (b * c) ^ n * a ∈ Subgroup.zpowers ((b * c) ^ n) := by
  have h1 : (b * c) ^ n • pt a b c = pt a b c := by
    rw [← zpow_natCast]; exact (hn _).2 dvd_rfl
  refine H.mem_N hn ((H.fix_iff _).1 h1) ?_ ?_
  · rw [map_mul, map_mul, H.xa, ← zpow_natCast, H.χr]; decide
  · rw [H.fix_iff]
    have : a * (a * (b * c) ^ n * a) * a = (b * c) ^ n := by
      simp only [← mul_assoc, H.B.I.a2, one_mul]; rw [mul_assoc, H.B.I.a2, mul_one]
    rw [this, ← zpow_natCast]; exact H.r_mem _

/-- `N` is normal. -/
lemma normal : (Subgroup.zpowers ((b * c) ^ n)).Normal := by
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.B.I.b2
  have ic : c⁻¹ = c := inv_eq_of_mul_eq_one_left H.B.I.c2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.B.I.a2
  set N := Subgroup.zpowers ((b * c) ^ n) with hN
  have key : ∀ y : G, y * (b * c) ^ n * y⁻¹ ∈ N → ∀ x ∈ N, y * x * y⁻¹ ∈ N := by
    rintro y hy _ ⟨k, rfl⟩
    change y * ((b * c) ^ n) ^ k * y⁻¹ ∈ N
    rw [← conj_zpow]; exact N.zpow_mem hy k
  have inv : ∀ y : G, y * (b * c) * y⁻¹ = (b * c)⁻¹ → y * (b * c) ^ n * y⁻¹ ∈ N := by
    intro y hy
    rw [← conj_pow, hy, inv_pow]; exact N.inv_mem (Subgroup.mem_zpowers _)
  have hs : ∀ y ∈ ({a, b, c} : Set G), y⁻¹ = y ∧ ∀ x ∈ N, y * x * y⁻¹ ∈ N := by
    rintro y (rfl | rfl | rfl)
    · exact ⟨ia, key _ (by rw [ia]; exact H.conj_a hn)⟩
    · refine ⟨ib, key _ (inv _ ?_)⟩
      rw [mul_inv_rev, ib, ic, ← mul_assoc, H.B.I.b2, one_mul]
    · refine ⟨ic, key _ (inv _ ?_)⟩
      rw [mul_inv_rev, ib, ic, mul_assoc, mul_assoc, H.B.I.c2, mul_one]
  refine ⟨fun x hx g => ?_⟩
  have hg : g ∈ Subgroup.closure ({a, b, c} : Set G) := by rw [H.B.gen]; trivial
  induction hg using Subgroup.closure_induction_left generalizing x with
  | one => simpa using hx
  | mul_left y hy z _ ih =>
    have := (hs y hy).2 _ (ih x hx)
    convert this using 1; group
  | inv_mul_cancel y hy z _ ih =>
    rw [(hs y hy).1]
    have := (hs y hy).2 _ (ih x hx)
    convert this using 1; group

/-- `a` inverts `(bc)ⁿ`. -/
lemma conj_a_eq : a * (b * c) ^ n * a = ((b * c) ^ n)⁻¹ := by
  obtain ⟨u, hu⟩ := H.conj_a hn
  have ib : b⁻¹ = b := inv_eq_of_mul_eq_one_left H.B.I.b2
  have ia : a⁻¹ = a := inv_eq_of_mul_eq_one_left H.B.I.a2
  set z := (b * c) ^ n with hz
  change z ^ u = a * z * a at hu
  have ha : ∀ k : ℤ, a * z ^ k * a = z ^ (u * k) := by
    intro k
    have : (a * z * a⁻¹) ^ k = a * z ^ k * a⁻¹ := conj_zpow
    rw [ia, ← hu, ← zpow_mul] at this
    exact this.symm
  have hb : ∀ k : ℤ, b * z ^ k * b = z ^ (-k) := by
    intro k
    rw [hz, ← zpow_natCast, ← zpow_mul, H.flip, mul_assoc, H.B.I.b2, mul_one, ← zpow_mul]
    congr 1; ring
  -- conjugate by `aba = bab`
  have e1 : a * (b * (a * z ^ (1 : ℤ) * a) * b) * a = a * b * a * z ^ (1 : ℤ) * (a * b * a) := by
    simp only [mul_assoc]
  have e2 : b * (a * (b * z ^ (1 : ℤ) * b) * a) * b = b * a * b * z ^ (1 : ℤ) * (b * a * b) := by
    simp only [mul_assoc]
  have e3 : a * (a * z ^ (1 : ℤ) * a) * a = z ^ (1 : ℤ) := by
    simp only [← mul_assoc, H.B.I.a2, one_mul]; rw [mul_assoc, H.B.I.a2, mul_one]
  rw [ha, hb, ha] at e1
  rw [hb, ha, hb] at e2
  rw [ha, ha] at e3
  rw [H.B.braid, ← e2] at e1
  -- `z^(-u²) = z^u` and `z^(u²) = z`
  rw [← hu]
  have e4 : z ^ (u * -(u * 1)) = (z ^ (u * (u * 1)))⁻¹ := by rw [← zpow_neg]; congr 1; ring
  rw [e4, e3, zpow_one] at e1
  rw [e1]; congr 1; ring

omit hn in
/-- In the group of the points, the relators in a job give its conclusion. -/
lemma job {N : Subgroup G} (hN : N.Normal) (j : Job) (hj : j.ok = true)
    (hr : ∀ r ∈ j.rel, ev ![a, b, c] r ∈ N) :
    (ev ![a, b, c] j.u)⁻¹ * ev ![a, b, c] j.v ∈ N := by
  have h1 := j.eq (x := fun s => ((![a, b, c] s : G) : G ⧸ N)) hj (fun s => by
    rw [← QuotientGroup.mk_mul, vec_sq H.B.I]; rfl) fun r h1 => by
      rw [ev_mk, QuotientGroup.eq_one_iff]; exact hr r h1
  rw [ev_mk, ev_mk] at h1
  exact QuotientGroup.eq.1 h1

omit hn in
lemma main_mem (N : Subgroup G) : ∀ r ∈ mainRel, ev ![a, b, c] r ∈ N := fun r hr => by
  rw [ev_main H.B.I H.h3 H.h4 r hr]; exact N.one_mem

omit hn in
lemma no_ab (e : a⁻¹ * b ∈ Subgroup.zpowers ((b * c) ^ n)) : False := by
  refine H.B.a_notMem ?_
  have := Subgroup.mul_mem _ H.B.b_mem (Subgroup.inv_mem _ (H.N_le e))
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] at this

/-- If `b` moves `aD` like `(bc)^(k+1)`, then `a` commutes with the reflection `c(bc)^k` in the
group of the points. -/
lemma rho_mem {k : ℕ} (hk : b • pt a b c = (b * c) ^ (k + 1) • pt a b c) :
    (a * (c * (b * c) ^ k)) ^ 2 ∈ Subgroup.zpowers ((b * c) ^ n) := by
  set ρ := c * (b * c) ^ k with hρ
  have h1 : ρ • pt a b c = pt a b c := by
    have : ρ = b * (b * c) ^ (k + 1) := by
      rw [hρ, pow_succ', ← mul_assoc, ← mul_assoc, H.B.I.b2, one_mul]
    rw [this, mul_smul, ← hk, smul_smul, H.B.I.b2, one_smul]
  have hρD : ρ ∈ Subgroup.closure {b, c} := Subgroup.mul_mem _ H.B.c_mem (by
    rw [← zpow_natCast]; exact H.r_mem _)
  have h2 := (H.fix_iff ρ).1 h1
  have hodd : χ ρ = -1 := by rw [hρ, map_mul, H.xc, ← zpow_natCast, H.χr, mul_one]
  have e : (a * ρ) ^ 2 = a * ρ * a * ρ := by rw [pow_two]; simp only [mul_assoc]
  rw [e]
  refine H.mem_N hn (Subgroup.mul_mem _ h2 hρD) ?_ ?_
  · rw [map_mul, map_mul, map_mul, H.xa, hodd]; decide
  · rw [mul_smul, h1, H.fix_iff]
    have : a * (a * ρ * a) * a = ρ := by
      simp only [← mul_assoc, H.B.I.a2, one_mul]; rw [mul_assoc, H.B.I.a2, mul_one]
    rwa [this]

/-- The cases that collapse because of the order of the rotation and the reflection. -/
lemma collapse {k : ℕ} (hk : b • pt a b c = (b * c) ^ (k + 1) • pt a b c) (j : Job)
    (hj : j.ok = true)
    (w₁ w₂ : Word) (hr : j.rel = mainRel ++ [w₁, w₂]) (e₁ : ev ![a, b, c] w₁ = (b * c) ^ n)
    (e₂ : ev ![a, b, c] w₂ = (a * (c * (b * c) ^ k)) ^ 2) :
    (ev ![a, b, c] j.u)⁻¹ * ev ![a, b, c] j.v ∈ Subgroup.zpowers ((b * c) ^ n) := by
  refine H.job (H.normal hn) j hj fun r h1 => ?_
  rw [hr, List.mem_append] at h1
  rcases h1 with h1 | h1
  · exact H.main_mem _ r h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl
    · rw [e₁]; exact Subgroup.mem_zpowers _
    · rw [e₂]; exact H.rho_mem hn hk

end Period

/-- evaluate a word -/
macro "word" : tactic => `(tactic| simp only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero,
  Matrix.cons_val_one, Matrix.cons_val, pow_succ, pow_zero, one_mul, mul_assoc])

lemma case32 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((3 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (1 + 1) • pt a b c) : False := by
  refine H.no_ab (n := 3) ?_
  have := H.collapse hn hk job32 job32_ok _ _ rfl (by word) (by word)
  change (ev ![a, b, c] [0])⁻¹ * ev ![a, b, c] [1] ∈ _ at this
  simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] using this

lemma case52 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((5 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (1 + 1) • pt a b c) : False := by
  refine H.no_ab (n := 5) ?_
  have := H.collapse hn hk job52 job52_ok _ _ rfl (by word) (by word)
  change (ev ![a, b, c] [0])⁻¹ * ev ![a, b, c] [1] ∈ _ at this
  simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] using this

lemma case53 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((5 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (2 + 1) • pt a b c) : False := by
  refine H.no_ab (n := 5) ?_
  have := H.collapse hn hk job53 job53_ok _ _ rfl (by word) (by word)
  change (ev ![a, b, c] [0])⁻¹ * ev ![a, b, c] [1] ∈ _ at this
  simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] using this

lemma case54 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((5 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (3 + 1) • pt a b c) : False := by
  refine H.no_ab (n := 5) ?_
  have := H.collapse hn hk job54 job54_ok _ _ rfl (by word) (by word)
  change (ev ![a, b, c] [0])⁻¹ * ev ![a, b, c] [1] ∈ _ at this
  simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] using this

lemma case65 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((6 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (4 + 1) • pt a b c) : False := by
  have h1 : (a * (c * a))⁻¹ * c ∈ Subgroup.zpowers ((b * c) ^ 6) := by
    have := H.collapse hn hk job65 job65_ok _ _ rfl (by word) (by word)
    change (ev ![a, b, c] [0, 2, 0])⁻¹ * ev ![a, b, c] [2] ∈ _ at this
    simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using this
  apply H.aca
  have := Subgroup.mul_mem _ H.B.c_mem (Subgroup.inv_mem _ (H.N_le h1))
  rwa [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, ← mul_assoc] at this

/-- `c` fixes the point `acaD`. -/
lemma c_aca : c • a • c • pt a b c = a • c • pt a b c := by
  have h1 : c * (a * (c * a)) = a * (c * a) * c := by
    have h2 : (a * c) ^ 4 = (a * (c * a) * c) * (c * (a * (c * a)))⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_left H.B.I.a2,
        inv_eq_of_mul_eq_one_left H.B.I.c2]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [H.h4] at h2
    exact (mul_inv_eq_one.1 h2.symm).symm
  change ((c * (a * (c * a)) : G) : G ⧸ Subgroup.closure {b, c}) = (a * (c * a) : G)
  rw [h1]; exact QuotientGroup.mk_mul_of_mem _ H.B.c_mem

/-- `n = 6`, `β = 3`: here `acaD` is a neighbour of `D`. -/
lemma case63 (hn : ∀ k : ℤ, (b * c) ^ k • pt a b c = pt a b c ↔ ((6 : ℕ) : ℤ) ∣ k)
    (hk : b • pt a b c = (b * c) ^ (2 + 1) • pt a b c) (i : ℕ) (hi : i = 1 ∨ i = 4)
    (hq : a • c • pt a b c = (b * c) ^ i • pt a b c) : False := by
  have hib : ((b * c) ^ i)⁻¹ = (c * b) ^ i := by
    rw [← inv_pow, mul_inv_rev, inv_eq_of_mul_eq_one_left H.B.I.b2,
      inv_eq_of_mul_eq_one_left H.B.I.c2]
  -- the extra relation
  obtain ⟨k, hk6, hr⟩ : ∃ k < 6, a * (c * b) ^ i * (a * c * a) * (c * b) ^ k ∈
      Subgroup.zpowers ((b * c) ^ 6) := by
    have h1 : a * (c * b) ^ i * (a * c * a) ∈ Subgroup.closure {b, c} := by
      have h2 := QuotientGroup.eq.1 (show (((b * c) ^ i * a : G) : G ⧸ Subgroup.closure {b, c}) =
        (a * (c * a) : G) from hq.symm)
      rw [mul_inv_rev, hib, inv_eq_of_mul_eq_one_left H.B.I.a2, ← mul_assoc a c a] at h2
      exact h2
    obtain ⟨l, hl⟩ := H.even_mem h1 (by
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, H.xa, H.xb, H.xc]; simp)
    refine ⟨(l % 6).toNat, by omega, l / 6, ?_⟩
    rw [hl]
    have h3 : (c * b) ^ (l % 6).toNat = (b * c) ^ (-(l % 6)) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, ← inv_zpow, mul_inv_rev,
        inv_eq_of_mul_eq_one_left H.B.I.b2, inv_eq_of_mul_eq_one_left H.B.I.c2]
    change ((b * c) ^ 6) ^ (l / 6) = _
    rw [h3, ← zpow_add, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    omega
  have hρ := H.rho_mem hn hk
  have key : ∀ j : Job, j.ok = true → ∀ w₁ w₂ w₃ : Word, j.rel = mainRel ++ [w₁, w₂, w₃] →
      ev ![a, b, c] w₁ = (b * c) ^ 6 → ev ![a, b, c] w₂ = (a * (c * (b * c) ^ 2)) ^ 2 →
      ev ![a, b, c] w₃ = a * (c * b) ^ i * (a * c * a) * (c * b) ^ k → j.u = [0] → j.v = [1] →
      False := by
    intro j hj w₁ w₂ w₃ hr' e₁ e₂ e₃ eu ev'
    refine H.no_ab (n := 6) ?_
    have := H.job (H.normal hn) j hj fun r h1 => by
      rw [hr', List.mem_append] at h1
      rcases h1 with h1 | h1
      · exact H.main_mem _ r h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl
        · rw [e₁]; exact Subgroup.mem_zpowers _
        · rw [e₂]; exact hρ
        · rw [e₃]; exact hr
    rw [eu, ev'] at this
    simpa only [ev_cons, ev_nil, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one] using this
  rcases hi with rfl | rfl <;> interval_cases k
  · exact key job6310 job6310_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6311 job6311_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6312 job6312_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6313 job6313_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6314 job6314_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6315 job6315_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6340 job6340_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6341 job6341_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6342 job6342_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6343 job6343_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6344 job6344_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl
  · exact key job6345 job6345_ok _ _ _ rfl (by word) (by word) (by word) rfl rfl

end Four4

end Order4
