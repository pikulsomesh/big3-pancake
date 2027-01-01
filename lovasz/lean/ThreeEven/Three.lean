import ThreeEven.CaseTwo

/-! The quotient by the commutator of `ab` and the reflection of the overlap (`THREE_ORDERS.md`, section 8). -/

namespace ThreeEven

set_option linter.unusedSectionVars false

open HardCase Explode EvenOverlap Finset
open TheoremD hiding Good Good.const Good.connected
open ThreeRefl (Down nu π_nu kap kap_one conj_sign)
open Classical

attribute [-instance] QuotientGroup.instDecidableEqQuotientSubgroupOfDecidablePredMem

universe u

variable {G Q : Type u} [Group G] [Group Q] {a b c : G} {D : Subgroup G} {n : ℤ} {χ : G →* ℤˣ} {φ : G →* Q}
  {D' : Subgroup Q} {χ' : Q →* ℤˣ}

/-- The overlap consists of the rotations `sʲ` with `2n ∣ j` and the reflections `sʲb` with `2n ∣ j - n`. -/
structure Half (a b c : G) (D : Subgroup G) (n : ℤ) : Prop where
  pos : 0 < n
  rot : ∀ i : ℤ, a * (c * b) ^ i * a ∈ D ↔ 2 * n ∣ i
  ref : ∀ i : ℤ, a * ((c * b) ^ i * b) * a ∈ D ↔ 2 * n ∣ i - n

section
variable (H : Pts a b c D) (hh : Half a b c D n)
include H hh

/-- The hexagons at a neighbour of `D` that contain `D`. -/
lemma Half.tog {x : G} (hx : x ∈ D) (j : ℤ) :
    ((1 : G) : G ⧸ D) ∈ tri a b D (x * a * (c * b) ^ j) ↔ n ∣ j := by
  have e1 : x * a * (c * b) ^ j * a = x * (a * (c * b) ^ j * a) := by simp only [mul_assoc]
  have e2 : x * a * (c * b) ^ j * b * a = x * (a * ((c * b) ^ j * b) * a) := by simp only [mul_assoc]
  rw [one_mem_tri H, e1, e2, D.mul_mem_cancel_left hx, D.mul_mem_cancel_left hx, hh.rot, hh.ref]
  constructor
  · rintro (h | h | h)
    · rw [mul_assoc, D.mul_mem_cancel_left hx, D.mul_mem_cancel_right (s_mem H j)] at h
      exact absurd h H.a_notMem
    · exact (Dvd.intro_left 2 rfl).trans h
    · have := dvd_add ((Dvd.intro_left 2 rfl : n ∣ 2 * n).trans h) (dvd_refl n)
      rwa [sub_add_cancel] at this
  · rintro ⟨t, rfl⟩
    rcases Int.even_or_odd' t with ⟨m, rfl | rfl⟩
    · exact Or.inr (Or.inl ⟨m, by ring⟩)
    · exact Or.inr (Or.inr ⟨m, by ring⟩)

end

/-- **The pattern over the quotient by the commutator.** For every factor `k ≠ 1` only zero respects it. -/
theorem zero_three [Finite G] [Finite Q] (S : Down a b c D χ φ D' χ') (hh : Half a b c D n) {κ : G}
    (hκ : κ = (a * b)⁻¹ * ((c * b) ^ n * b) * (a * b) * ((c * b) ^ n * b)⁻¹) (κ3 : κ ^ 3 = 1)
    (hker : φ.ker = Subgroup.zpowers κ) {F : Type*} [Field F] {k : F} (k0 : k ≠ 0) (k1 : k ≠ 1) {f : G → F}
    (Sf : Fk a b c D (nu b c φ) (fun _ => 2) k f) : ∀ x, f x = 0 := by
  have H := S.H
  have hn := hh.pos
  have hb := H.b_mem
  have κK : κ ∈ φ.ker := by rw [hker]; exact Subgroup.mem_zpowers κ
  have conj := conj_sign S.H S.I S.xa S.xb S.xc S.ker
  obtain ⟨r, hr⟩ : ∃ r, r = (c * b) ^ n * b := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = a * r * a := ⟨_, rfl⟩
  have r'D : r' ∈ D := by rw [hr', hr]; exact (hh.ref n).2 (by simp)
  have z1 : a * (c * b) ^ (2 * n) * a = (c * b) ^ (-(2 * n)) := a_inverts H S.xa S.xb S.xc hh.rot dvd_rfl
  have zD : (c * b) ^ (2 * n) ∈ D := s_mem H _
  have rr : r * r = 1 := by
    rw [hr, ← mul_assoc, mul_assoc _ b, bs H, mul_assoc, mul_assoc _ b b, H.b2, mul_one, ← zpow_add, add_neg_cancel,
      zpow_zero]
  have ir : r⁻¹ = r := inv_eq_of_mul_eq_one_left rr
  have rb : r * b = (c * b) ^ n := by rw [hr, mul_assoc, H.b2, mul_one]
  have br' : b * r' * b = κ * r := by
    rw [hκ, ← hr, mul_inv_rev, ia H, ib H, hr']
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have sκ : ∀ j : ℤ, (c * b) ^ j * κ = κ * (c * b) ^ j := fun j =>
    (conj _).1 (by simp [S.xb, S.xc]) κ κK
  have hT : b * (c * b) ^ (2 * n) * r' * b * r' = κ * κ := by
    have e1 : b * (c * b) ^ (2 * n) * r' * b * r' = (c * b) ^ (-(2 * n)) * (b * r' * b) * (b * (b * r' * b) * b) := by
      rw [bs H]
      simp only [mul_assoc, ← mul_assoc b b, H.b2, one_mul, mul_one]
    rw [e1, br']
    calc (c * b) ^ (-(2 * n)) * (κ * r) * (b * (κ * r) * b) = (c * b) ^ (-(2 * n)) * κ * ((r * b) * κ * (r * b)) := by
          simp only [mul_assoc]
      _ = κ * κ * ((c * b) ^ (-(2 * n)) * (c * b) ^ n * (c * b) ^ n) := by
          rw [rb, sκ, sκ]; simp only [mul_assoc]; rw [← mul_assoc _ κ, sκ]; simp only [mul_assoc]
      _ = κ * κ := by
          rw [← zpow_add, ← zpow_add, show -(2 * n) + n + n = 0 by ring, zpow_zero, mul_one]
  -- the strands at the neighbours of `D`
  have pl : ∀ w ∈ D, ∀ i : ℤ, ¬ n ∣ i → Pl a b D (fun _ => 2) (w * a * (c * b) ^ i) := fun w hw i hi =>
    ⟨fun h => hi ((hh.tog H hw i).1 h), rfl⟩
  have hnd : ∀ i : ℤ, 0 < i → i < n → ¬ n ∣ i := fun i h3 h4 h5 => by
    have := Int.le_of_dvd h3 h5; omega
  have st1 : ∀ w ∈ D, ∀ q : ℤ, 0 ≤ q → q < n → f (w * a * (c * b) ^ q) = f (w * a) := fun w hw q h1 h2 => by
    have h3 := Sf.strand H (x := w * a) h1 fun i h4 h5 => pl w hw i (hnd i h4 (by omega))
    rwa [zpow_zero, mul_one] at h3
  have st2 : ∀ w ∈ D, ∀ q : ℤ, n ≤ q → q < 2 * n → f (w * a * (c * b) ^ q) = f (w * a * (c * b) ^ n) := fun w hw q h1 h2 =>
    Sf.strand H (x := w * a) h1 fun i h4 h5 => pl w hw i fun h6 =>
      hnd (i - n) (by omega) (by omega) (dvd_sub h6 dvd_rfl)
  have ab : ∀ w ∈ D, f (w * a * b) = f (w * b * a) := fun w hw => by
    have h1 := Sf.at_ _ (D.mul_mem hw hb)
    rw [H.bb] at h1; exact h1.symm
  have an : ∀ w, w * a * (c * b) ^ n = w * r' * a * b := fun w => by
    rw [← rb, hr', mul_assoc w (a * r * a), mul_assoc (a * r), H.a2, mul_one]; simp only [mul_assoc]
  have atn : ∀ w ∈ D, f (w * a * (c * b) ^ n) = f (w * r' * b * a) := fun w hw => by
    rw [an, ab _ (D.mul_mem hw r'D)]
  -- the two relations
  have u1 : ∀ w ∈ D, f (w * r' * a) = f (w * a) := fun w hw => by
    have h1 := st1 w hw (n - 1) (by omega) (by omega)
    rw [← Sf.sb H, an, H.bb] at h1; exact h1
  have u2 : ∀ v ∈ D, f (v * b * (c * b) ^ (2 * n) * r' * b * a) = f (v * a) := fun v hv => by
    have hw : v * b * (c * b) ^ (2 * n) ∈ D := D.mul_mem (D.mul_mem hv hb) zD
    have h1 := st2 _ hw (2 * n - 1) (by omega) (by omega)
    rw [atn _ hw, ← Sf.sb H] at h1
    rw [← h1]
    have e : v * b * (c * b) ^ (2 * n) * a * (c * b) ^ (2 * n) * b = v * b * a * b := by
      have h3 : a * (c * b) ^ (2 * n) = (c * b) ^ (-(2 * n)) * a := by
        rw [← z1, mul_assoc _ a a, H.a2, mul_one]
      rw [mul_assoc (v * b * _) a, h3, ← mul_assoc, mul_assoc (v * b), ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rw [e, ab _ (D.mul_mem hv hb), H.bb]
  have u3 : ∀ v ∈ D, f (v * κ * κ * a) = f (v * a) := fun v hv => by
    have h1 := u1 (v * b * (c * b) ^ (2 * n) * r' * b)
      (D.mul_mem (D.mul_mem (D.mul_mem (D.mul_mem hv hb) zD) r'D) hb)
    rw [u2 v hv] at h1
    rw [← h1, mul_assoc v, ← hT]; simp only [mul_assoc]
  have κD : κ ∈ D := (S.ker.trans (ReflEvenCore.zpowers_le H S.I S.xa S.xb S.xc)) κK
  have u4 : ∀ (j : ℕ), ∀ v ∈ D, f (v * κ ^ j * a) = f (v * a) := fun j => by
    induction j with
    | zero => intro v _; simp
    | succ j ih =>
      intro v hv
      have h1 := u3 _ (D.mul_mem hv κD)
      have h2 : v * κ * κ * κ = v := by
        have : κ * κ * κ = 1 := by rw [← κ3]; simp only [pow_succ, pow_zero, one_mul]
        rw [mul_assoc, mul_assoc, ← mul_assoc κ, this, mul_one]
      rw [h2] at h1
      rw [pow_succ', ← mul_assoc, ih _ (D.mul_mem hv κD), h1]
  have fa : ∀ v ∈ D, f (v * a) = 0 := fun v hv => by
    have h1 : v⁻¹ * nu b c φ * v ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, π_nu, mul_one, map_inv, inv_mul_cancel]
    rw [hker] at h1
    obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.2 h1
    beta_reduce at hj
    have h2 := u4 j v hv
    have h3 : v * κ ^ j * a = nu b c φ * (v * a) := by rw [hj]; group
    rw [h3, Sf.nu] at h2
    have h4 : (k - 1) * f (v * a) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 k1)
  have fas : ∀ d ∈ D, ∀ j : ℤ, f (d * a * (c * b) ^ j) = 0 := fun d hd j => by
    have h0 := Int.emod_nonneg j (by omega : 2 * n ≠ 0)
    have h1 := Int.emod_lt_of_pos j (by omega : 0 < 2 * n)
    have h2 : d * a * (c * b) ^ j = d * (a * (c * b) ^ (2 * n * (j / (2 * n))) * a) * a * (c * b) ^ (j % (2 * n)) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod j (2 * n), zpow_add]
      rw [mul_assoc d (a * (c * b) ^ _ * a), mul_assoc (a * (c * b) ^ _), H.a2, mul_one]; simp only [mul_assoc]
    have h3 := D.mul_mem hd ((hh.rot (2 * n * (j / (2 * n)))).2 (Dvd.intro _ rfl))
    rw [h2]
    rcases lt_or_ge (j % (2 * n)) n with h4 | h4
    · rw [st1 _ h3 _ h0 h4, fa _ h3]
    · rw [st2 _ h3 _ h4 h1, atn _ h3, fa _ (D.mul_mem (D.mul_mem h3 r'D) hb)]
  -- all points
  intro x
  by_cases hx : ∃ i : ℤ, ((1 : G) : G ⧸ D) ∈ tri a b D (x * (c * b) ^ i)
  · obtain ⟨i, hi⟩ := hx
    have e : x = x * (c * b) ^ i * (c * b) ^ (-i) := by rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rcases tri_cases H hi with h | ⟨d, hd, h | h⟩
    · rw [e]; exact Sf.zero _ (D.mul_mem h (s_mem H _))
    · rw [e, h]; exact fas d hd _
    · rw [e, h, mul_assoc _ b, bs H, ← mul_assoc, Sf.sb H]; exact fas d hd _
  · push Not at hx
    have hp : ∀ i : ℤ, Pl a b D (fun _ => 2) (x * (c * b) ^ i) := fun i => ⟨hx i, rfl⟩
    have h1 := S.turn k0 Sf.lk Sf.nu (x := x) (μ := fun _ => 1) fun j _ => by
      have h2 := Sf.pl H (hp (j + 1))
      have h3 := Sf.sb H x (j + 1)
      rw [add_sub_cancel_right] at h3
      rw [h3] at h2
      rw [one_mul, mul_assoc _ c b, Sf.lk, mul_assoc x, ← pow_succ, ← zpow_natCast, ← zpow_natCast (c * b) j]
      push_cast
      exact h2.symm
    have h2 := Sf.pl H (hp 0)
    rw [zpow_zero, mul_one] at h2
    rw [Finset.prod_const_one, one_mul, h2] at h1
    have h4 : (kap k (χ x) - 1) * f x = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 (kap_one k1 _))

end ThreeEven
